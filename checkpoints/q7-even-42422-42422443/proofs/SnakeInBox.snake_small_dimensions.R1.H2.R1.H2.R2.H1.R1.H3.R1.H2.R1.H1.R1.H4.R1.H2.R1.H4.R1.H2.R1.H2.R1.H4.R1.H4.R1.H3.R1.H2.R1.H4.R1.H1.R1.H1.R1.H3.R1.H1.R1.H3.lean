import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29705 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260781) (lf 90117) (lf 90117)) (node (lf 1564823) (lf 98966515908636) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 105012756250636) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248952553) (lf 747687700647411732) (lf 17248952553) (lf 17248952553))) (node (node (lf 22541666230281) (lf 1116999920173121560) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333122667058069512) (lf 109955995140136) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 2040023) (lf 105015306502194) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 103365099356196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154239495) (lf 963869282075574307) (lf 3154239495) (lf 3154239495)) (node (lf 103916265447589) (lf 119860189937736) (lf 103916265447589) (lf 103916265447589)) (node (lf 1585337444088922144) (lf 1826924) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3244301) (lf 1044928579018194986) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527685128) (lf 109960827043856) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 33539064504349) (lf 1117004865827602496) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129453998121) (lf 101164197445640) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440955) (lf 108864268189756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 10805813401) (lf 8264979100320919928860) (lf 10805813401) (lf 10805813401)) (node (lf 50033081278475) (lf 122608163454996) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724936101522781798452) (lf 97861098684436) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 900803498022609030) (lf 1080971123422527516) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61026049810471) (lf 1117015860944044072) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711950489) (lf 1827000) (lf 16711950489) (lf 16711950489)) (node (lf 974959) (lf 11006804004) (lf 974959) (lf 974959))) (node (node (lf 1224996691971784716) (lf 927851487487967304) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669463) (lf 123159932829786) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990887) (lf 630578720125583368) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 846774591044419634) (lf 3473689) (lf 3473689))) (node (node (lf 3959644171) (lf 8265060158517142978576) (lf 3959644171) (lf 3959644171)) (node (lf 1135011022429913244) (lf 8855446071655795523656) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925227) (lf 108860778528776) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 111057922768964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 8265105201110486532124) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980237) (lf 105015709827108) (lf 13758980237) (lf 13758980237)) (node (lf 16577650871) (lf 557076) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624270987) (lf 12080021539) (lf 13624270987) (lf 13624270987)) (node (lf 1966224) (lf 119858847760436) (lf 1966224) (lf 1966224)) (node (lf 15101288653) (lf 122608163848252) (lf 15101288653) (lf 15101288653)) (node (lf 8658067577) (lf 846767993974652966) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013756563) (lf 981902379597906006) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424628740248) (lf 900818886352961588) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7315693605) (lf 7305649318299359805448) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 11946328114) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 10201071640) (lf 18143888187405) (lf 18143888187405)) (node (lf 565315) (lf 14966784063) (lf 565315) (lf 565315)) (node (lf 13429734148749317144652) (lf 90169349013516) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3539279) (lf 127556905664586) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208302727) (lf 1008913528579162128) (lf 11208302727) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 16107044904) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 63228026183699) (lf 14966636582) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153058410315186360) (lf 747687705345048612) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 112710479093899) (lf 14362632278) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061900174174208146) (lf 112162668904506) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2072733) (lf 14966227012) (lf 2072733) (lf 2072733)) (node (lf 3162371) (lf 1044926380263669798) (lf 3162371) (lf 3162371))) (node (node (lf 3691175955) (lf 6862891436130552741904) (lf 3691175955) (lf 3691175955)) (node (lf 103916399583387) (lf 8265042167208377647162) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638257831) (lf 8560054936911655288840) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 111063023321162) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 7527172385566955733016) (lf 221207) (lf 221207)) (node (lf 56630687899719) (lf 122604673859592) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194319) (lf 103363488743436) (lf 16175194319) (lf 16175194319)) (lf 3408225)))) (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 8191210140627507527822) (lf 112160655638556) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857281687560) (lf 105012756365324) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7852679219) (lf 11006148628) (lf 7852679219) (lf 7852679219))) (node (node (lf 79790579942186610048679940) (lf 10469531676) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 136347495432232) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101255833) (lf 105015306780722) (lf 15101255833) (lf 15101255833)) (node (lf 70926889558125) (lf 909817289648930852) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9731956871) (lf 963877534855512118) (lf 9731956871) (lf 9731956871)) (node (lf 103366241173668) (lf 138551887888456) (lf 103366241173668) (lf 103366241173668)) (node (lf 876645) (lf 14966161490) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 127554758180906) (lf 3440913) (lf 3440913))) (node (node (lf 12416393367) (lf 136349106503696) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311925) (lf 1008923970718318656) (lf 68723839311925) (lf 68723839311925)) (node (lf 136905372803303) (lf 103363220307976) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 12617416764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 1008894837687255184) (lf 918820090991345692) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129206509478091) (lf 122609103093780) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121147495) (lf 103366441533460) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812045835) (lf 1335336) (lf 1812045835) (lf 1812045835)) (node (lf 11745452199) (lf 11677466670) (lf 11745452199) (lf 11745452199)) (node (lf 67626072694859) (lf 14966784108) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105583) (lf 765703200681836582) (lf 2105583) (lf 2105583))) (node (node (lf 9731956873) (lf 1117002671837872200) (lf 9731956873) (lf 9731956873)) (node (lf 135801968320663) (lf 136355548954736) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 801715503818244104) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 846774594265645106) (lf 3391773) (lf 3391773))) (node (node (lf 10537361547) (lf 702645109048705048) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 8855401037858544992332) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 909801899304763400) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 884804) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 107214597963811) (lf 11074117765) (lf 11074117765)) (node (lf 98967120789636) (lf 9298275991627431346204) (lf 98967120789636) (lf 98967120789636)) (node (lf 12322848423038629232654) (lf 105014366863396) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 70926621122665) (lf 108857154650132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7453250302387237781643) (lf 12215148598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 138550545711156) (lf 63225878470707) (lf 63225878470707)) (node (lf 2072795) (lf 111055641018431) (lf 2072795) (lf 2072795)) (node (lf 8658034801) (lf 846767996659007526) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944596496389) (lf 1008926176385433690) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 7896125296833490157620) (lf 1531963) (lf 1531963)) (node (lf 15638241445) (lf 738665112927502344) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 909830491170488380) (lf 3162407) (lf 3162407))) (node (node (lf 10478020867438799962132) (lf 117657945423896) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630403) (lf 1826879) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 91268860657676) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 111058459918410) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 837768490630152232) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761367) (lf 105014769516586) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 7453250307880231714852) (lf 8255332443) (lf 8255332443))) (node (node (lf 702640716170477700) (lf 15033720928) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834773) (lf 13422362688) (lf 33538661834773) (lf 33538661834773)) (node (lf 794719) (lf 122608835002438) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 97867943788586) (lf 3252619) (lf 3252619))) (node (node (lf 12282175639) (lf 9297861653864642740240) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 9298167921729048674362) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 6936777487219280986120) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 1507444) (lf 3162419) (lf 3162419))) (node (node (lf 516119) (lf 8265123213309972791320) (lf 516119) (lf 516119)) (node (lf 98531217821732469624815622) (lf 14966390792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 9395798028) (lf 16040911055) (lf 16040911055)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 131951865233436) (lf 4362346525) (lf 4362346525)) (node (lf 15638012041) (lf 122604942688268) (lf 15638012041) (lf 15638012041)) (node (lf 16846315699) (lf 846767993437601812) (lf 16846315699) (lf 16846315699))) (node (node (lf 110510650499207) (lf 878304192388087836) (lf 110510650499207) (lf 110510650499207)) (node (lf 129204361715851) (lf 1117002666804314152) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843401) (lf 12819300420) (lf 1843401) (lf 1843401)) (node (lf 14020102025499227553852) (lf 90167201792036) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13892706443) (lf 1116999922186387510) (lf 13892706443) (lf 13892706443)) (node (lf 11437512784544503578662) (lf 131955086458956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 876611) (lf 14966227052) (lf 876611) (lf 876611)) (node (lf 3178773) (lf 1044928579286925354) (lf 3178773) (lf 3178773))) (node (node (lf 12416393353) (lf 8264952072126085890064) (lf 12416393353) (lf 12416393353)) (node (lf 11658900736126696718364) (lf 1117024657037197376) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 136904835899593) (lf 846751504521461768) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473729) (lf 103361878523964) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 1116978477548437532) (lf 417827) (lf 417827)) (node (lf 8634058123378647646346) (lf 14965948436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986667575) (lf 12348915732) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033287691) (lf 112161125400616) (lf 5033287691) (lf 5033287691)) (node (lf 16040452263) (lf 138550143057966) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002650) (lf 1004413780195098684) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056431) (lf 6936777503711955402790) (lf 2056431) (lf 2056431))) (node (node (lf 720655664502898824) (lf 1008918479804039244) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 810743594733699118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 74774038609928) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 1044932977064706098) (lf 3359007) (lf 3359007))) (node (node (lf 14698111123) (lf 9297861658262689251352) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 9298276018015710412876) (lf 1564855) (lf 1564855)) (node (lf 16846250155) (lf 9127755784) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 127550597431364) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543577607) (lf 123158389325859) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682161262724) (lf 12482723880) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1071978770998051014) (lf 14966620196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693423836756607080) (lf 950292) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 9887580933094851559428) (lf 1335360) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 112162400469046) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843405) (lf 778308) (lf 1843405) (lf 1843405)) (node (lf 8657969217) (lf 1044926379994939430) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182728842672787832836) (lf 1117015865977405536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064422427) (lf 8265042165009354391606) (lf 33539064422427) (lf 33539064422427)) (node (lf 7986815079) (lf 6936723444023752441864) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 111063023042628) (lf 3326247) (lf 3326247))) (node (node (lf 12684861595) (lf 138548666662936) (lf 12684861595) (lf 12684861595)) (node (lf 11953832472922519257092) (lf 122604673466376) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584210991) (lf 97865930522636) (lf 7584210991) (lf 7584210991)) (node (lf 3473751) (lf 15570206824) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122313) (lf 918841536568459288) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 981883680853491752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104422856248573974) (lf 105014769909802) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 801730898189238308) (lf 16980599019) (lf 16980599019))) (node (node (lf 918820095354028164) (lf 16644595832) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412501) (lf 14630469696) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843423) (lf 122609103437898) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 12349423658) (lf 3326211) (lf 3326211))) (node (node (lf 14429905047) (lf 981863889644093456) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 1008916274136809536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642343) (lf 801715507710803976) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309875) (lf 127555697803368) (lf 3309875) (lf 3309875))) (node (node (lf 1319055) (lf 10469310492) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 105012488208392) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856946281) (lf 76973599129612) (lf 62129856946281) (lf 62129856946281)) (lf 3260771)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 6509830169) (lf 7379508363183486566428) (lf 6509830169) (lf 6509830169)) (node (lf 58829174317131) (lf 105015306240020) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727597867061) (lf 93463052107796) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 684626317392527492) (lf 918841536836894748) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053944578863022218) (lf 1080976068271767592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646745) (lf 122609103994954) (lf 1646745) (lf 1646745)) (node (lf 1056887) (lf 111061680865316) (lf 1056887) (lf 1056887))) (node (node (lf 1187857) (lf 123156241842240) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 138552290541646) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 6936606350433440595976) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 12349489202) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 981863889644290064) (lf 3959660571) (lf 3959660571)) (node (lf 139100905971869) (lf 8265060189303468556360) (lf 139100905971869) (lf 139100905971869)) (node (lf 1080992019110461640) (lf 74772294172680) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178821) (lf 108858899480644) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 9298059818845317169180) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 14966226964) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 1044938474622779412) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403029131) (lf 136352529055784) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 109963242962996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16846119067) (lf 103360469024828) (lf 16846119067) (lf 16846119067)) (node (lf 1958111) (lf 101166210383910) (lf 1958111) (lf 1958111))) (node (node (lf 3422724115) (lf 1135019269370642508) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297241) (lf 837768491032854580) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047258181) (lf 6567779555349635563528) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 891810590002561074) (lf 3490079) (lf 3490079))) (node (node (lf 8043618171440365453450) (lf 95667712540696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 122604673818632) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68726792478797) (lf 1044909888126124040) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408207) (lf 127556637229126) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764852231) (lf 878301992559493136) (lf 4764852231) (lf 4764852231)) (node (lf 30239321546759) (lf 13825065000) (lf 30239321546759) (lf 30239321546759)) (node (lf 8781650092016033906830) (lf 122607895887910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17249018089) (lf 6936723459416915230756) (lf 17249018089) (lf 17249018089))) (node (node (lf 9887797112474035109892) (lf 13423370312) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 102816619585683) (lf 136351656640566) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101173917) (lf 127556167467076) (lf 15101173917) (lf 15101173917)) (node (lf 17249018097) (lf 111061815083046) (lf 17249018097) (lf 17249018097))) (node (node (lf 1677910035) (lf 6641512492847125954576) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550600218) (lf 927843783054721082) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 6936741458422261956616) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 12348915780) (lf 3195179) (lf 3195179))) (node (node (lf 12684861581) (lf 918817891968090136) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 860290892048072712) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 12349177868) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 127551134335080) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852209159) (lf 981891931351760920) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727112241161) (lf 102258876825640) (lf 57727112241161) (lf 57727112241161)) (node (lf 135804116066455) (lf 1004406082942500914) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 12349374500) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154255887) (lf 16913031292) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 16912449600) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843297) (lf 15571083368) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 103365502009386) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 98965710602256) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548349) (lf 927853678659469376) (lf 1548349) (lf 1548349)) (node (lf 57731273269289) (lf 909828288926007304) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506487) (lf 12617023548) (lf 3506487) (lf 3506487))) (node (node (lf 1269903) (lf 918820090991149084) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 860285394758287372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657395039200723052) (lf 9396125708) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 1826967) (lf 102265050841116) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 122604942295052) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753663541480) (lf 801730896981164052) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 40133852274697) (lf 85764591607836) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 112155286831144) (lf 1400875) (lf 1400875)) (node (lf 1761433) (lf 122607492546610) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 8560136017098110894116) (lf 2072701) (lf 2072701))) (node (node (lf 5301723143) (lf 900827140072210486) (lf 5301723143) (lf 5301723143)) (node (lf 846777897163571364) (lf 123158724870216) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1585337444088922144) (lf 1564788) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293453) (lf 93465736675370) (lf 3293453) (lf 3293453))) (node (node (lf 1261025489527668744) (lf 112159850332176) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 68723570860085) (lf 1135019264605519936) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500509225) (lf 101164197511176) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 8560181066288524214332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 8855274910680699322396) (lf 10805813393) (lf 10805813393)) (node (lf 58829979607051) (lf 12818350100) (lf 58829979607051) (lf 58829979607051)) (node (lf 13724936103172250566708) (lf 909824986230177812) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 900803498022609028) (lf 1116999920441557020) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711753881) (lf 14966784082) (lf 16711753881) (lf 16711753881)) (node (lf 115457138689183988937637950) (lf 1044925280752042020) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224996691971784712) (lf 981894683016511560) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 100617327796375) (lf 131956428636256) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892547) (lf 630578721870413832) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 103366038880306) (lf 3490073) (lf 3490073))) (node (node (lf 6107127819) (lf 8265123208911926280208) (lf 6107127819) (lf 6107127819)) (node (lf 138551150149788) (lf 9150593976835685220424) (lf 138551150149788) (lf 138551150149788)) (node (lf 7449976939) (lf 891787500795248648) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 111058459639876) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 9150593952646429409308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758972044) (lf 122607895871524) (lf 13758972044) (lf 13758972044)) (node (lf 9150697582724241866934) (lf 5503483924) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476885643) (lf 12080930868) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 16980386011) (lf 105015977869372) (lf 16980386011) (lf 16980386011)) (node (lf 8658067569) (lf 7453331373773036159014) (lf 8658067569) (lf 8658067569))) (node (node (lf 97866870866067) (lf 1008923977362178134) (lf 97866870866067) (lf 97866870866067)) (node (lf 1116994424628740248) (lf 918833285130879028) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7852564549) (lf 7453223270889304653832) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 97863783301170) (lf 3260709) (lf 3260709))) (node (node (lf 33537319477269) (lf 109961363914776) (lf 33537319477269) (lf 33537319477269)) (node (lf 581699) (lf 122608163479612) (lf 581699) (lf 581699)) (node (lf 13429788193594314408012) (lf 828753600296828940) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162451) (lf 13556875338) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 1080971122617221136) (lf 13355786375) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 16643981352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512453668972421186) (lf 122606687518758) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 747687705881919524) (lf 2056315) (lf 2056315))) (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 123157785346106) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980222109) (lf 13289119814) (lf 16980222109) (lf 16980222109)) (node (lf 3187075) (lf 91267250618406) (lf 3187075) (lf 3187075))) (node (node (lf 5838921751) (lf 702640711002193936) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 8855355991966666555450) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911047) (lf 765686710691774472) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 1507410) (lf 3440943) (lf 3440943))) (node (node (lf 221199) (lf 8265060162915189489688) (lf 221199) (lf 221199)) (node (lf 56630687948871) (lf 1004411577682149384) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194287) (lf 846753703007846412) (lf 16175194287) (lf 16175194287)) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 113260167282716) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 122604942409740) (lf 15638012103) (lf 15638012103)) (node (lf 7986896979) (lf 90167201529876) (lf 7986896979) (lf 7986896979))) (node (node (lf 79791760605864921497911300) (lf 13087506460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 138546787123240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16711868617) (lf 122607492825138) (lf 16711868617) (lf 16711868617)) (node (lf 70926889558077) (lf 11006410788) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 11745239183) (lf 981891933365026870) (lf 11745239183) (lf 11745239183)) (node (lf 103366442524836) (lf 113263388508236) (lf 103366442524836) (lf 103366442524836)) (node (lf 876647) (lf 12818743378) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 11409391658) (lf 3457297) (lf 3457297))) (node (node (lf 101715631349897) (lf 138548129792016) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311901) (lf 1080987063388209216) (lf 68723839311901) (lf 68723839311901)) (node (lf 132506789404873) (lf 846751502239760392) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 103361878310972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 927827290380304412) (lf 303139) (lf 303139)) (node (lf 8634058124478226456770) (lf 1564692) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147479) (lf 12348588052) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885787659) (lf 548904) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 109962840309806) (lf 11745452175) (lf 11745452175)) (node (lf 67626072694811) (lf 14966784116) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105567) (lf 93469628776486) (lf 2105567) (lf 2105567))) (node (node (lf 9731940489) (lf 927853678659469347) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 138554572243056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 101164196724744) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 909824986230325298) (lf 3440925) (lf 3440925))) (node (node (lf 12550643867) (lf 7379400274593406222360) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 9150593979034708475980) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 9127477256) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 950340) (lf 3342663) (lf 3342663)))) (node (node (node (lf 90169349832837) (lf 112163272884259) (lf 90169349832837) (lf 90169349832837)) (node (lf 125356406513826) (lf 11677319208) (lf 125356406513826) (lf 125356406513826)) (node (lf 12322920488879339945998) (lf 1004411579561197604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1693423836756623476) (lf 13556596756) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1155085) (lf 12214362166) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 102266795671606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794205) (lf 111063492804676) (lf 1794205) (lf 1794205)) (node (lf 8658034785) (lf 846767997195878438) (lf 8658034785) (lf 8658034785))) (node (node (lf 29139004497941) (lf 1117012567442522202) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 8265060178308352278580) (lf 33539064487979) (lf 33539064487979)) (node (lf 15571132580) (lf 738665113464373256) (lf 15571132580) (lf 15571132580)) (node (lf 3211559) (lf 12617973820) (lf 3211559) (lf 3211559))) (node (node (lf 10478020867438799962124) (lf 123155503644696) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1663171) (lf 12818743391) (lf 1663171) (lf 1663171)) (node (lf 7584211051) (lf 765688907030675468) (lf 7584211051) (lf 7584211051)) (node (lf 3342675) (lf 15570108498) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355901063) (lf 878301993096364056) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 98960341893160) (lf 127005875364007) (lf 127005875364007)) (node (lf 65426781003847) (lf 12819185706) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255266907) (lf 93469494558756) (lf 8255266907) (lf 8255266907))) (node (node (lf 7526974222789667537028) (lf 15033983072) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325524299827) (lf 13690830912) (lf 64325524299827) (lf 64325524299827)) (node (lf 778331) (lf 13556768842) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 846777896424407082) (lf 3260675) (lf 3260675))) (node (node (lf 14429659287) (lf 9664004112) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109979) (lf 9298239979323086733370) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 801715505026449416) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 12348915794) (lf 3195187) (lf 3195187))) (node (node (lf 86441664369572614215221262) (lf 8855446045267516456984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 105012487929864) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911023) (lf 76971317428236) (lf 16040911023) (lf 16040911023)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 6509830173) (lf 136349911810076) (lf 6509830173) (lf 6509830173)) (node (lf 127556839325832) (lf 122606552645652) (lf 127556839325832) (lf 127556839325832)) (node (lf 137455464243378) (lf 11140382740) (lf 137455464243378) (lf 137455464243378))) (node (node (lf 84122371432581) (lf 89620667170844) (lf 84122371432581) (lf 84122371432581)) (node (lf 837765199679471754) (lf 1135017065582231592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2040033) (lf 14966784068) (lf 2040033) (lf 2040033)) (node (lf 16980598973) (lf 90167738662948) (lf 16980598973) (lf 16980598973))) (node (node (lf 11745222791) (lf 102265520652346) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544503578646) (lf 136353133035596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 106994141370981130044981282) (lf 6272523563778688778248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227925) (lf 93466273873962) (lf 3227925) (lf 3227925))) (node (node (lf 828750302635278472) (lf 837748699823554576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916399665309) (lf 1135039055815114816) (lf 103916399665309) (lf 103916399665309)) (node (lf 136905372803273) (lf 891787497708224520) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 909835981346619460) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 7527172387765978988572) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 12818677780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130803) (lf 12348981268) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885902347) (lf 113260637044776) (lf 2885902347) (lf 2885902347)) (node (lf 96218744414351) (lf 100067638165556) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765696389844702937114) (lf 12616982588) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056415) (lf 97867675353126) (lf 2056415) (lf 2056415))) (node (node (lf 1204243) (lf 1117004865827602467) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 6863008549512073887796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 74774575480840) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 97863783186482) (lf 3408159) (lf 3408159))) (node (node (lf 12550627467) (lf 10200875032) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 9298167937122211463254) (lf 1564847) (lf 1564847)) (node (lf 15772246187) (lf 74774039117832) (lf 15772246187) (lf 15772246187)) (node (lf 3244363) (lf 127551134302276) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 136352529055779) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 524328) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 105014367191076) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130793) (lf 6272640672762163413028) (lf 16712130793) (lf 16712130793))) (node (node (lf 81000833945388945089052676) (lf 548928) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617462112403) (lf 117659958689846) (lf 100617462112403) (lf 100617462112403)) (node (lf 2072801) (lf 1826884) (lf 2072801) (lf 2072801)) (node (lf 8657838145) (lf 91266713419814) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182836929063844724740) (lf 1135030264486920288) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 32439015923739) (lf 8265060179407863906358) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 747672309497905160) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 1507396) (lf 3424553) (lf 3424553))) (node (node (lf 103914654638221) (lf 7527082313574408159256) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681079912863791333380) (lf 1004393985495842824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960527) (lf 801717706734059532) (lf 7449960527) (lf 7449960527)) (node (lf 3539287) (lf 950380) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13745036271623) (lf 927848735823216664) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035927981061849222) (lf 1008905279020367912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16577650887) (lf 122606955954218) (lf 16577650887) (lf 16577650887)) (node (lf 16980599003) (lf 97867541135396) (lf 16980599003) (lf 16980599003))) (node (node (lf 918820095555379332) (lf 16912449571) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538661720085) (lf 15033172032) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827035) (lf 1564754) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 1044936280029069354) (lf 3350935) (lf 3350935))) (node (node (lf 7896026202252887867526) (lf 1008885487810969616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 1080973869248479296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129454243881) (lf 801715508247674888) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326259) (lf 12348981356) (lf 3326259) (lf 3326259))) (node (node (lf 1564833) (lf 837755296490520604) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 122604674252808) (lf 118211393151111) (lf 118211393151111)) (node (lf 70926084186217) (lf 111060070252556) (lf 70926084186217) (lf 70926084186217)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 4362346513) (lf 7527082315773431414812) (lf 4362346513) (lf 4362346513)) (node (lf 58829979623499) (lf 122607492284436) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528306044981) (lf 909820588183601172) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7379382255801213173892) (lf 927848736091652124) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913991695749628042) (lf 1117004865827602472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2039961) (lf 1507391) (lf 2039961) (lf 2039961)) (node (lf 1056879) (lf 11006525476) (lf 1056879) (lf 1056879))) (node (node (lf 9346855575561) (lf 136350381572160) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 123159664394326) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 630578719186059272) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 1044936280565940274) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 1008885487811166224) (lf 6107144219) (lf 6107144219)) (node (lf 103916332548252) (lf 8855355999663247949896) (lf 103916332548252) (lf 103916332548252)) (node (lf 1117020816129425608) (lf 1044909887320522760) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195205) (lf 108859436351556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 8855355975473992138780) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 1004393987374891044) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880279) (lf 103361341259796) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 138549404860456) (lf 11476770955) (lf 11476770955)) (node (lf 16174669969) (lf 112162266251316) (lf 16174669969) (lf 16174669969)) (node (lf 138003407790235) (lf 122608163635260) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958079) (lf 12349390886) (lf 1958079) (lf 1958079))) (node (node (lf 5570207763) (lf 963883583041880142) (lf 5570207763) (lf 5570207763)) (node (lf 136901614280857) (lf 7527109350565335220276) (lf 136901614280857) (lf 136901614280857)) (node (lf 7047258149) (lf 828752500516749320) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 11946049586) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 105012488036360) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68727060930637) (lf 74774576201736) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440975) (lf 13288439878) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 900827137522073616) (lf 4765048839) (lf 4765048839)) (node (lf 30239724199943) (lf 14362001448) (lf 30239724199943) (lf 30239724199943)) (node (lf 63228026216531) (lf 122606687125542) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303956185273) (lf 747687702660694052) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9887797112474236461060) (lf 13691543628) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 6863008549520194945170) (lf 138550679928886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16980385949) (lf 12818677828) (lf 16980385949) (lf 16980385949)) (node (lf 17249018081) (lf 127554489745446) (lf 17249018081) (lf 17249018081))) (node (node (lf 1677910023) (lf 7526956208386795044880) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648939) (lf 1008908577555349562) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040927463) (lf 765686708007419912) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 13289062470) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228684) (lf 1008889885857677336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 47834058006599) (lf 846751503112175624) (lf 47834058006599) (lf 47834058006599)) (node (lf 110620845065368920025317422) (lf 1044936278015803404) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539291))) (node (node (node (lf 13745036271621) (lf 1008895936929988632) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112224777) (lf 900822184887795752) (lf 57727112224777) (lf 57727112224777)) (node (lf 1108007568553853078) (lf 105015306387506) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 1044936279626416164) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 1008913530592428078) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447603) (lf 112163608428616) (lf 103916265447603) (lf 103916265447603)) (node (lf 193522637217886) (lf 884799) (lf 193522637217886) (lf 193522637217886)) (node (lf 3326217) (lf 8560136020396645777450) (lf 3326217) (lf 3326217))) (node (node (lf 10330320810210796666888) (lf 100065222246416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026805) (lf 963882476215304256) (lf 35738222026805) (lf 35738222026805)) (node (lf 66527500738601) (lf 12349145096) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522871) (lf 1044938474622844988) (lf 3522871) (lf 3522871))) (node (node (lf 1564827) (lf 1008892084880736284) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 122607895674892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395039200723048) (lf 9396191244) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309929))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (node (lf 1564815) (lf 10469507100) (lf 1564815) (lf 1564815)) (node (lf 57729259986953) (lf 12818939916) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 90164517175316) (lf 1990771) (lf 1990771))) (node (node (lf 40134926016521) (lf 10469269532) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736881380318601250) (lf 123151745286184) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15101255881) (lf 97863783407666) (lf 15101255881) (lf 15101255881)) (node (lf 68727732084845) (lf 846766897147379748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301985295) (lf 918841538581725238) (lf 5301985295) (lf 5301985295)) (node (lf 103366442524850) (lf 131954818023496) (lf 103366442524850) (lf 103366442524850)) (node (lf 1843361) (lf 950367) (lf 1843361) (lf 1843361)) (node (lf 3326221) (lf 93466273546282) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462601) (lf 119856431841296) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570860061) (lf 981897974504865856) (lf 68723570860061) (lf 68723570860061)) (node (lf 108807456308923179341512744) (lf 846751501300236296) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178813) (lf 127555966140476) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 10805780625) (lf 9150422815860589019164) (lf 10805780625) (lf 10805780625)) (node (lf 99740291179273090748661770) (lf 14965833748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 11945787412) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 100067235512366) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117015867253129368) (lf 127556168122472) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2105595) (lf 828755801064947750) (lf 2105595) (lf 2105595))) (node (node (lf 1224996691971768328) (lf 1008916280780783688) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 136354475212896) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892515) (lf 630578722407284744) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 8560136024794692288562) (lf 3522841) (lf 3522841))) (node (node (lf 6107389979) (lf 85772107743256) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 9298167929425630068808) (lf 1564735) (lf 1564735)) (node (lf 7315742795) (lf 111059801817096) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 671812) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 9298167905236374257692) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028197556295) (lf 860290893927120932) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 7248314388) (lf 2039929) (lf 2039929))) (node (node (lf 13624369291) (lf 12080144436) (lf 13624369291) (lf 13624369291)) (node (lf 32439284441139) (lf 131953475846196) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101288605) (lf 122608163913788) (lf 15101288605) (lf 15101288605)) (node (lf 8658067553) (lf 103365233573926) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944596496403) (lf 1080981571400237142) (lf 15944596496403) (lf 15944596496403)) (node (lf 136351858475160) (lf 8855337974269622157364) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852564517) (lf 90169080578056) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 1044932977333436466) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 112160387203096) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 12818571332) (lf 614467) (lf 614467)) (node (lf 13429788191944845590604) (lf 6936723446222775697420) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227987) (lf 13556940874) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208351879) (lf 1116999919636250640) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 16912449576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470512451469747699730) (lf 122607895920682) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615707) (lf 6936741473815424745508) (lf 8389615707) (lf 8389615707))) (node (node (lf 112709673787525) (lf 14631067738) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (node (lf 1135030266031079580) (lf 14966898758) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3195139) (lf 828760199379959850) (lf 3195139) (lf 3195139))) (node (node (lf 10268893331) (lf 7379400270195359711248) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 9150503897146556252218) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911015) (lf 765686711228645384) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 15570763880) (lf 3506479) (lf 3506479))) (node (node (lf 516123) (lf 8855355973274968883224) (lf 516123) (lf 516123)) (node (lf 47834057990151) (lf 1004413776705437704) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 891789696731480076) (lf 16040943823) (lf 16040943823)) (lf 3473761)))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 2214830105) (lf 117658213859356) (lf 2214830105) (lf 2214830105)) (node (lf 13490512009) (lf 122604942622732) (lf 13490512009) (lf 13490512009)) (node (lf 7718199347) (lf 90167738400788) (lf 7718199347) (lf 7718199347))) (node (node (lf 79791760605869319544422404) (lf 878301993364799516) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816082649227) (lf 918844280247222312) (lf 102816082649227) (lf 102816082649227)) (node (lf 14430052505) (lf 105015978426428) (lf 14430052505) (lf 14430052505)) (node (lf 68727329366077) (lf 90165456961572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892722831) (lf 1008913531129298998) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 14966227026) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 11409457194) (lf 3490065) (lf 3490065))) (node (node (lf 10805780617) (lf 810727102059282448) (lf 10805780617) (lf 10805780617)) (node (lf 68723570810909) (lf 1117015860944044096) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803301) (lf 8560136001704948105224) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 1044938474891575356) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 1008892084880932892) (lf 319523) (lf 319523)) (node (lf 8043708269824413548682) (lf 778260) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 1507348) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033271307) (lf 98960543219752) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 112161863598126) (lf 16040452267) (lf 16040452267)) (node (lf 67626072629275) (lf 122608163520572) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105535) (lf 8560054953404329705510) (lf 2105535) (lf 2105535))) (node (node (lf 10805715085) (lf 963882483530252364) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 138555109113976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 846751500763037704) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 11945934898) (lf 3490077) (lf 3490077))) (node (node (lf 14698127515) (lf 8264843990133075312664) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 9150666036628746534988) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 127552476479496) (lf 16040943787) (lf 16040943787)) (node (lf 3424585) (lf 7248429124) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 117660831105059) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 12080021544) (lf 125355399856260) (lf 125355399856260)) (node (lf 12322920488879339913230) (lf 12819136548) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1693419988264583272) (lf 15570108436) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15944059559947) (lf 12483584058) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 12214337590) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16980336845) (lf 557119) (lf 16980336845) (lf 16980336845)) (node (lf 8658034753) (lf 909818389160558630) (lf 8658034753) (lf 8658034753))) (node (node (lf 29138736029701) (lf 1080987068958376032) (lf 29138736029701) (lf 29138736029701)) (node (lf 33539064487963) (lf 900819985864589366) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892455) (lf 6272640657369000624136) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 103366441926716) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 131951596797976) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530505183301) (lf 1004379691844468744) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584211047) (lf 828760197366693900) (lf 7584211047) (lf 7584211047)) (node (lf 3359063) (lf 950354) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 89620398735384) (lf 13356032135) (lf 13356032135)) (node (lf 819750800901554310) (lf 900818886352863272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834326425623) (lf 122606955675690) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 8560054952304818077732) (lf 8255135803) (lf 8255135803))) (node (node (lf 918813498284261508) (lf 16107462768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 13825065024) (lf 29140480991253) (lf 29140480991253)) (node (lf 778327) (lf 14966931530) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 101166478819370) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 810727101253877776) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 9298276008120105762874) (lf 138001260044443) (lf 138001260044443)) (node (lf 9076870068535266164902) (lf 97865662087176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227955) (lf 12348981330) (lf 3227955) (lf 3227955))) (node (node (lf 1319067) (lf 9298167903037351002136) (lf 1319067) (lf 1319067)) (node (lf 127007486189767) (lf 122604673974280) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040714415) (lf 1044912086343778316) (lf 16040714415) (lf 16040714415)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 138548935098396) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 105014769303572) (lf 1663051) (lf 1663051)) (node (lf 68727597867123) (lf 91267250044948) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 110510650499205) (lf 900827138327379996) (lf 110510650499205) (lf 110510650499205)) (node (lf 1053944579064422562) (lf 963882476215304232) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1843353) (lf 122608835559494) (lf 1843353) (lf 1843353)) (node (lf 17249050813) (lf 108862657576996) (lf 17249050813) (lf 17249050813))) (node (node (lf 13892706439) (lf 1135009371618508858) (lf 13892706439) (lf 13892706439)) (node (lf 11437512784544503480342) (lf 138552156323916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892581) (lf 6567671468958578475016) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 846777896961278002) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 9297996761853464100880) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 1135043453861691456) (lf 139100906021045) (lf 139100906021045)) (node (lf 9150666052579048063176) (lf 909801896486141960) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522881) (lf 13288128580) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 8265042150715703230492) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 14966161428) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 103358656905236) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 119857706909736) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 102266661453876) (lf 131403384971431) (lf 131403384971431)) (node (lf 16846119115) (lf 12617244732) (lf 16846119115) (lf 16846119115)) (node (lf 2023663) (lf 801732000385220646) (lf 2023663) (lf 2023663))) (node (node (lf 1543675923) (lf 1117004870861127756) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974297) (lf 819754092523339828) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315726437) (lf 6125057697579801018376) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 97864320057394) (lf 3440927) (lf 3440927))) (node (node (lf 14698111115) (lf 810731499300388888) (lf 14698111115) (lf 14698111115)) (node (lf 1441187619047702560) (lf 9150666047623862812768) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1126030764498567338) (lf 74774575988744) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391821) (lf 7785513028) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764803079) (lf 878285499884830736) (lf 4764803079) (lf 4764803079)) (node (lf 30239724216359) (lf 13422362664) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 122606553301028) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905775456441) (lf 6567788577942053109796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9887797105876965343236) (lf 1597504) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133602945179827) (lf 123157516910646) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843357) (lf 12818464836) (lf 1843357) (lf 1843357)) (node (lf 17249050873) (lf 91267250290726) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182836931262867980292) (lf 1117024662070427760) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 67623924949035) (lf 8855355989767643299894) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 91268592222216) (lf 7047274535) (lf 7047274535)) (node (lf 3457321) (lf 12348702788) (lf 3457321) (lf 3457321))) (node (node (lf 10805813389) (lf 837753097870065688) (lf 10805813389) (lf 10805813389)) (node (lf 11953940559313576148996) (lf 1004396184519131144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960495) (lf 101164465553420) (lf 7449960495) (lf 7449960495)) (node (lf 3359067) (lf 127551134302290) (lf 3359067) (lf 3359067)))) (node (node (node (lf 22541129293831) (lf 963859940656201752) (lf 22541129293831) (lf 22541129293831)) (node (lf 22542605918217) (lf 1080962874132037672) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430036119) (lf 122607895986226) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 801730901410463780) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 16107044928) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827031) (lf 778322) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 101166479147050) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 1116971880478474256) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 1117002666804314176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500755017) (lf 846777894142705672) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359031) (lf 891816085010546748) (lf 3359031) (lf 3359031))) (node (node (lf 1826977) (lf 85766202261532) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 105012755857420) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132323242088) (lf 9395912716) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (node (lf 6509830161) (lf 7379517370382741323804) (lf 6509830161) (lf 6509830161)) (node (lf 50032947060747) (lf 14966784020) (lf 50032947060747) (lf 50032947060747)) (node (lf 112434676557187077582389300) (lf 11408850964) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 900799099506311300) (lf 963877533110681628) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 1008926169741606952) (lf 1433647) (lf 1433647)) (node (lf 16711950537) (lf 1564856) (lf 16711950537) (lf 16711950537)) (node (lf 1007735) (lf 127554355527716) (lf 1007735) (lf 1007735))) (node (node (lf 18143082815497) (lf 138549404860480) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107859607) (lf 131955757547606) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 7453115184498247565320) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 101167016017970) (lf 3408153) (lf 3408153))) (node (node (lf 3959644179) (lf 1134986279256588304) (lf 3959644179) (lf 3959644179)) (node (lf 138551150198964) (lf 9150503904843137646664) (lf 138551150198964) (lf 138551150198964)) (node (lf 1117024664621465800) (lf 74774039003144) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3227973) (lf 13556596804) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 55528894308389) (lf 9150503880653881835548) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928551661581) (lf 860280998322323492) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880247) (lf 103361878130708) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (node (lf 1425552) (lf 113261777895476) (lf 1425552) (lf 1425552)) (node (lf 1126021967331803290) (lf 103361341284412) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445859000902036996286) (lf 1044936279760633894) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570453523) (lf 1008919579315667022) (lf 5570453523) (lf 5570453523)) (node (lf 101717040857240) (lf 8264979113515059462196) (lf 101717040857240) (lf 101717040857240)) (node (lf 7852630117) (lf 6936714436824497684488) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 127555295051826) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 100065759117336) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441222253865320480) (lf 105012756471820) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 110016824881924623630630988) (lf 9395404812) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457359) (lf 13288505414) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 927848735286345744) (lf 9597689991) (lf 9597689991)) (node (lf 56628540203047) (lf 14630469672) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618214931) (lf 1004411579695415334) (lf 50033618214931) (lf 50033618214931)) (node (lf 17249018041) (lf 91270471270436) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321394720907) (lf 13691805772) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273753084066) (lf 12482773050) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2072781) (lf 14966161476) (lf 2072781) (lf 2072781)) (node (lf 17248952545) (lf 11140956198) (lf 17248952545) (lf 17248952545))) (node (node (lf 3691192343) (lf 8264825971336519286800) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 1080966172667019322) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577798375) (lf 7453250292487068925960) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 108864000065606) (lf 3309867) (lf 3309867))) (node (node (lf 270359) (lf 1080947480969347096) (lf 270359) (lf 270359)) (node (lf 56630151028807) (lf 1004406080123928584) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194347) (lf 101164465881100) (lf 16175194347) (lf 16175194347)) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 1008913529116033048) (lf 22541666164741) (lf 22541666164741)) (node (lf 1333088032240467976) (lf 918836583665713192) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1843415) (lf 1004411580500721714) (lf 1843415) (lf 1843415)) (node (lf 16846250171) (lf 101166076493860) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154239499) (lf 1116999921649516590) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740197) (lf 113263120072776) (lf 101716973740197) (lf 101716973740197)) (node (lf 193520556818464) (lf 1564780) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178765) (lf 909820588183814186) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685140) (lf 102264245534736) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738222026781) (lf 1008918473160097856) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642313) (lf 101164197232648) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 103361341325372) (lf 3359035) (lf 3359035))) (node (node (lf 1826971) (lf 1134992876326158364) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 860290892316508172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200706664) (lf 1044912086612508684) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3178861))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 548869) (lf 548869)) (node (lf 1826959) (lf 109961632350236) (lf 1826959) (lf 1826959)) (node (lf 57729259970569) (lf 9396019212) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 909817289648668692) (lf 7852679251) (lf 7852679251))) (node (node (lf 40134926082057) (lf 10940022812) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 131948912050216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16711950551) (lf 122607492759602) (lf 16711950551) (lf 16711950551)) (node (lf 68727732084797) (lf 891802890871013412) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 9731956875) (lf 927848737836482614) (lf 9731956875) (lf 9731956875)) (node (lf 101167217918116) (lf 136352864600136) (lf 101167217918116) (lf 101167217918116)) (node (lf 843877) (lf 1826932) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 891806191956049962) (lf 3375377) (lf 3375377))) (node (node (lf 10268893321) (lf 123154966773776) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977629) (lf 1135020364117164096) (lf 35738221977629) (lf 35738221977629)) (node (lf 108807751456828358694338600) (lf 7305757404690416893960) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244349) (lf 12617351228) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 900805692213428252) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233316286277107722) (lf 122608834625556) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121147507) (lf 97864319909908) (lf 8121147507) (lf 8121147507))) (node (node (lf 1006739467) (lf 1135014318951071772) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 102266258800686) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 12348915775) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 6936741474914936373286) (lf 2105591) (lf 2105591))) (node (node (lf 9731956877) (lf 1080973874818842696) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418967) (lf 138553498501216) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990891) (lf 738665108095533064) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 846774593728774194) (lf 3375389) (lf 3375389))) (node (node (lf 10537361555) (lf 6862891440528599253016) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 8265069198701746569292) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 909801898767892488) (lf 7315742763) (lf 7315742763)) (node (lf 3260743) (lf 15570108484) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 107212852977692) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 9298239962830412316700) (lf 125906229436549) (lf 125906229436549)) (node (lf 43435743043599) (lf 1004406082002976804) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 7785185300) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624500363) (lf 13087703092) (lf 13624500363) (lf 13624500363)) (node (lf 32439284424723) (lf 136351522422836) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794253) (lf 122608834625604) (lf 1794253) (lf 1794253)) (node (lf 8658067521) (lf 8560136018197622521894) (lf 8658067521) (lf 8658067521))) (node (node (lf 29139004465171) (lf 1117010368419266646) (lf 29139004465171) (lf 29139004465171)) (node (lf 136351858458776) (lf 9298059832039456702516) (lf 136351858458776) (lf 136351858458776)) (node (lf 6778560549) (lf 738665111182671880) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 103366441599036) (lf 3326245) (lf 3326245))) (node (node (lf 85835946946058649289785356) (lf 113259898847256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 122608834625599) (lf 680003) (lf 680003)) (node (lf 13429788193594314358860) (lf 747674508521160716) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3277139) (lf 1044946172009840714) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 819754091852234792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12470512453668770955282) (lf 1004406082405629994) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615675) (lf 765702101170208804) (lf 8389615675) (lf 8389615675))) (node (node (lf 112710479126669) (lf 14631329882) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661834789) (lf 138550948364346) (lf 33538661834789) (lf 33538661834789)) (node (lf 1826911) (lf 122608834723910) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 801734196724121642) (lf 3219847) (lf 3219847))) (node (node (lf 10268893319) (lf 8264843985735028801552) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 9298077849736501100602) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 828760197098258440) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 1507436) (lf 3522863) (lf 3522863))) (node (node (lf 188431) (lf 9150503878454858579992) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 12818907144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 909804095509397516) (lf 16040943791) (lf 16040943791)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 2214830097) (lf 123155772080156) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147913) (lf 105012756643852) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880243) (lf 801731996492808212) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122371432583) (lf 837759151358033948) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167055019) (lf 1008916274136809512) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711868569) (lf 122608164470844) (lf 16711868569) (lf 16711868569)) (node (lf 14020102025499227619388) (lf 1044925280483311652) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 11745222795) (lf 1080971125167358006) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 123158993305676) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 12818743404) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 93466273660970) (lf 3522833) (lf 3522833))) (node (node (lf 12416458905) (lf 7527082309176361648144) (lf 12416458905) (lf 12416458905)) (node (lf 11658900734477227950108) (lf 1135030259721961536) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 132506789388489) (lf 846751503984590856) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440961) (lf 1044938475428446268) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 1080949679992602652) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 1826836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986798647) (lf 127555697704980) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885804043) (lf 109962102112296) (lf 2885804043) (lf 2885804043)) (node (lf 11745419407) (lf 123156980039726) (lf 11745419407) (lf 11745419407)) (node (lf 12765696389844703002698) (lf 1004411581171810364) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056439) (lf 765703203366191142) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 1008918473160097827) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 6862999539014284247086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 9126969352) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 97862038356018) (lf 3522845) (lf 3522845))) (node (node (lf 12550627475) (lf 8855139800492854706200) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 9298239989218691383372) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 9127690248) (lf 16846250187) (lf 16846250187)) (node (lf 3457353) (lf 7785300036) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006706695) (lf 119859854393379) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682161262724) (lf 12214255656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 113813078204559) (lf 11006631972) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693423836756623464) (lf 884756) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 42333143965709) (lf 524323) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 109963377180726) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698520733) (lf 1564740) (lf 14698520733) (lf 14698520733)) (node (lf 8657969249) (lf 11140628518) (lf 8657969249) (lf 8657969249))) (node (node (lf 83417800140907063963435012) (lf 1117015863829921888) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 67624059232307) (lf 918834384642506806) (lf 67624059232307) (lf 67624059232307)) (node (lf 7449944167) (lf 828753600028393480) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 103366441992252) (lf 3309863) (lf 3309863))) (node (node (lf 10537361549) (lf 136349643374616) (lf 10537361549) (lf 10537361549)) (node (lf 11953940561512800755778) (lf 105012487421960) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7584211023) (lf 801717704049704972) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 15570141288) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 900827138058944536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 918833285130780712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12618104422856248672278) (lf 122606955888682) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 6936777502612443775012) (lf 16980599027) (lf 16980599027))) (node (node (lf 918820095555379338) (lf 16644333688) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64324987412517) (lf 14362001472) (lf 64324987412517) (lf 64324987412517)) (node (lf 778319) (lf 122609103159370) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 909828291207708714) (lf 3293443) (lf 3293443))) (node (node (lf 12282159239) (lf 918813493921382416) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 918844280247222336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1908841) (lf 801715505965973512) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 127555697737832) (lf 3277107) (lf 3277107))) (node (node (lf 1319063) (lf 9298239960631389061144) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 122604674187272) (lf 113812943986823) (lf 113812943986823)) (node (lf 1974385) (lf 76973062258700) (lf 1974385) (lf 1974385)) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3228021) (lf 1204357) (lf 1204357)) (node (lf 4362346521) (lf 6715425576528734748700) (lf 4362346521) (lf 4362346521)) (node (lf 50033081294923) (lf 122606955347988) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867109) (lf 801734195516096532) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 110511187435657) (lf 918820090991108124) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 1008918473160097832) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2040009) (lf 111063493705802) (lf 2040009) (lf 2040009)) (node (lf 140754468946108) (lf 891802893958037540) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 13892968591) (lf 112163272884288) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 123159127523406) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 828739306377019400) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 101167015690290) (lf 3293461) (lf 3293461))) (node (node (lf 1946378251) (lf 918813493921579024) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021021) (lf 7896125307828606435400) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117024664621465828) (lf 9127362568) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3547567) (lf 108857154650180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 9150485866255372320796) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 12818743316) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130775) (lf 12616957972) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722763) (lf 131952334995496) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 12080119860) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698504347) (lf 14966816828) (lf 14698504347) (lf 14698504347)) (node (lf 2023647) (lf 801732000922091558) (lf 2023647) (lf 2023647))) (node (node (lf 1812111379) (lf 1135019264605519907) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297269) (lf 7527091336166825705524) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852597349) (lf 6272631650169745866760) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 108863597101106) (lf 3473695) (lf 3473695))) (node (node (lf 14698373275) (lf 918817891967893528) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253865320508) (lf 9298276029010826690656) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 62129722712141) (lf 1044909887589253128) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359055) (lf 111063962566726) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 2617368583) (lf 2617368583)) (node (lf 25841275035655) (lf 13690830888) (lf 25841275035655) (lf 25841275035655)) (node (lf 1071978770998018190) (lf 1004400584578973734) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130745) (lf 828753601907441700) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887797112474236461066) (lf 13423108168) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 133603213615283) (lf 131953610063926) (lf 133603213615283) (lf 133603213615283)) (node (lf 16980385997) (lf 14965948484) (lf 16980385997) (lf 16980385997)) (node (lf 17249050865) (lf 108862791794726) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237015) (lf 83572547584016) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 918836583665762362) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449927719) (lf 747672312182259720) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 127555697705028) (lf 3162411) (lf 3162411))) (node (node (lf 12684894365) (lf 9297996766251510611992) (lf 12684894365) (lf 12684894365)) (node (lf 11953940561512599404548) (lf 105015709597704) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927727) (lf 909828289194442764) (lf 7449927727) (lf 7449927727)) (node (lf 3391835) (lf 7785513042) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541666164743) (lf 963877532842246168) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241189) (lf 963870381587218472) (lf 57727112241189) (lf 57727112241189)) (node (lf 16577650839) (lf 860290894866645042) (lf 16577650839) (lf 16577650839)) (node (lf 16846315739) (lf 101166076166180) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973575) (lf 16912449603) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299797) (lf 16643981376) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827023) (lf 1826898) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 846770192997908522) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 1134986279256391696) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 1135017065582231616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500754985) (lf 101164197117960) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 909830483788464188) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 900805692213231644) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 122604941901836) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657386792662171752) (lf 127552744914956) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 6510092321) (lf 7527109337371195686940) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 105015977410580) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724918087124272316468) (lf 101167015542804) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 900803497552822404) (lf 981891931620196380) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 1080987063388209192) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101141145) (lf 1507423) (lf 15101141145) (lf 15101141145)) (node (lf 1007727) (lf 11006738468) (lf 1007727) (lf 1007727))) (node (node (lf 1224988445433233416) (lf 918844288233209928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669479) (lf 138552827412566) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 101167016083506) (lf 3424537) (lf 3424537))) (node (node (lf 6107127827) (lf 7527172381168909221904) (lf 6107127827) (lf 6107127827)) (node (lf 138551150198940) (lf 9298077857433082495048) (lf 138551150198940) (lf 138551150198940)) (node (lf 1117024664621449416) (lf 74774575874056) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3260741) (lf 1044946171204288580) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 10773132748219717271556) (lf 9298077833243826683932) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1495254455082893380) (lf 1004400584444756004) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16577781943) (lf 111055641018388) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476787339) (lf 11677491246) (lf 11476787339) (lf 11476787339)) (node (lf 1966254) (lf 117659824472116) (lf 1966254) (lf 1966254)) (node (lf 1843419) (lf 103361341546556) (lf 1843419) (lf 1843419)) (node (lf 2105473) (lf 101166210711590) (lf 2105473) (lf 2105473))) (node (node (lf 12013723795) (lf 1117005970372755534) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475188) (lf 9297996781644673400884) (lf 136351858475188) (lf 136351858475188)) (node (lf 7315693637) (lf 738665110243147784) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 11946262578) (lf 3195173) (lf 3195173))) (node (node (lf 33537051025429) (lf 102264782405656) (lf 33537051025429) (lf 33537051025429)) (node (lf 1597507) (lf 122606687084582) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 828752500785184780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 1044943972986585158) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10134560903) (lf 963877532305375248) (lf 10134560903) (lf 10134560903)) (node (lf 56628540137479) (lf 15033172008) (lf 56628540137479) (lf 56628540137479)) (node (lf 63227757748243) (lf 12819152934) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712016057) (lf 747687703600218148) (lf 16712016057) (lf 16712016057))) (node (node (lf 112709673787531) (lf 13825761358) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 109963645616186) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1679517) (lf 12818743364) (lf 1679517) (lf 1679517)) (node (lf 1157563659344281824) (lf 11141021734) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 5838675991) (lf 85771570872336) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 1116994970222854202) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257863) (lf 93467615510536) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 13557497930) (lf 3326251) (lf 3326251))) (node (node (lf 270351) (lf 1134990677303099416) (lf 270351) (lf 270351)) (node (lf 43435608825863) (lf 105012487815176) (lf 43435608825863) (lf 43435608825863)) (node (lf 16175194343) (lf 846753700323491852) (lf 16175194343) (lf 16175194343)) (lf 3375457))) (node (node (node (lf 40133852209157) (lf 1080971123154092056) (lf 40133852209157) (lf 40133852209157)) (node (lf 1333122667058085896) (lf 1135009369000722472) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1761481) (lf 12819251250) (lf 1761481) (lf 1761481)) (node (lf 16846119099) (lf 846766894463025188) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301723147) (lf 927840484519739427) (lf 5301723147) (lf 5301723147)) (node (lf 103915996995749) (lf 117661166649416) (lf 103915996995749) (lf 103915996995749)) (node (lf 1585337444088922144) (lf 884831) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3195149) (lf 11409063978) (lf 3195149) (lf 3195149))) (node (node (lf 1261021641035644936) (lf 9664200720) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723839311931) (lf 1080976068271767616) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 1044936277747367944) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 103361878196284) (lf 3391803) (lf 3391803))) (node (node (lf 1237135) (lf 95667980976156) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 1004406080392364044) (lf 1646665) (lf 1646665)) (node (lf 16175194345) (lf 1044912087149379596) (lf 16175194345) (lf 16175194345)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p29705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdde1d7837686e30ebc1b8436f875e0dba139c23504e509be11a826e853308dc14c4fe1846e3f8216dc23905b50b7e11c82de84db08d413643fb87920fea23dc4f508f50cae1d8832a865f0ec419742e384720b8a16ec23905b90b8611c82e0853708dc14d43fd87920ff21fcc3c907f10fd61e483f487ef0f241fb442f879610ba218c3cb086112f627984bc9fbf0f2c7ef50fd879243f285fc237217d408e1d890228b8f08d42e3511782720b3488ad09702a9444e0be91118fc61c7e412871e84e315ac13847338e6607aa887c04107a944360aa90a507a9442e09d8ae48ed31da441688150c3d1d4e41287528eef20943bb424f84da09bc0098515049d442630f83d5220f1e8440d510582722b92881c2ab017e0a5a880c717103543fe2b485610cc10ade35e82b7041143f6036856b07f919be11c86750cde0b8a87dc113021e00b21eac3c107a943e600d851b049943de291802320e113fe27486d309fd43d611985611fea004c13950f384220df40cc81c8a1e306d408382088e5f1e5c39750ef843e4172876c225032543ae33a83708a0713a428150e98ac2166a873c5df0bba14c2872c3b102d20caa871c1a7005943863f18823904a208a86fc5610b2d4376846879895cb0f040208153214a0f5245ccae51425220645c88810102219286dc6d720a24334298505d89d21b4c27f905d077543661e585b30a612b9657b837d15c90dce1d78372a1af07b40fb8192a1ab011c03080988ebf1e243af50d3a19a433a868c01f0131433e0308272a19b15a42b286bc859b08c416650cb8442064a864c67506e52d965c08a3d06fa2d92828c6d720a1431e04686f98ff61f7437c50c5846a158413750c381f20a9a1bac3af06e943061d7867506e942fe2d980c7053142f636086190d1d42ee05585a701a242c485a50b98a72161a85bc5eb0bce14c285ac22f01560a22859c4070a720f52858cffb0df942be01e83d6a15b08bc05a828884a308cc12843d78a7e0f5a371c43d0a7e169c1e0822f015600f437147a18fba1e82855c13b007e0be480d901702a51c5e3ee8716a15318042ff86bc8493012412450a78472059c09f82730a420b7a128c04904a142963d187198f121c62851c51f0a421a027f1c56b1fc51156278810d08a942862e883ad01f20a921dcc6c70771140627486cf0a01427e29e868d0b8942762a085a7045e02ac819828721373fec39e50998a923a4284bd08d0e21425607986d50d79424e1e484f709ea0ff232dc6550cb61af2848c2b90182045c217508f816a0a1a7fec609027218847fe82cea11b20b43b4508b844a42260868130a10f3ae413a8e76a10b42142a285411f694216748853d1d25420e8418fa90a863f4a841c53d0a7e3eaa189c3ab06251bde37b879aa0af0e9c82b5081806e0f4a83fc3c900ce045c1fe507d845e08c47744271846a01b41588270a0c70f2427b906318c141ee18b8fe2a0f302f421650778f161d8641e8760a0eb07cc1028130a0e71f84394c8350e5103ce338866f0a6103be077801501e541c611a8270a0d302f42174fe3846a3f8a6fccdf31f5241a47ce4df39be610e421b8df89be73f0c21e8df2a0df09d474f4da59b2e36bc21b8da4a0db078c090506b833612ca834c43b086e37a2833c5d10bf5401627b81172009419605e8430a0c701b41fe50619b2e36bc21e8d1ea0bf13a410f90570a0241763c987e78fd21f9a82dc54920b301241265057843e0ef282ac66d034a0d5a829c3af0cfa41462ee86bca06b144c81a85c4a09f0bc409c8154a09b14ec121504b8ab2016c1f4504981861494291851f053606bc016504784ea411612090438116410639f86f7905e1bda81fc6750d7940f60ec80f0a0771ffc3a050398f9a20f438d503784f609021e7c3c1079d40d63fe882d0fd940ce115803b048940c6022812b01d940be1e083d6a05b169c2e0502b8d1a170a814c3d30b8a409e3ce87ff903e1ffa812c51d0a2e0a5a3abc68d0c411bb637688190c411b8e14487570dc61e641eb50238c8205c419750218a3a146417f835b05c1407e2a1804107ad407609d8154a037151417c8244a0330f1c303813b08cd405e3a1871590121c523d8c7b1105a1bf280ac15f0c56060432790138e461fa4414501188220282807c3ab02ba18b418a864f0eea20f4410500d8a92092a051c0bb01d1028605180130141402e32986590d7940261e590088b8f158418e806904e5170e2e385090b8540262d980c7085d400e33e8370800700140019002a00f02ec15482969ffb1da441688148e933ff43a450058bda1152801c609059940060b4833503251d4627b84548de71bcc3a847a98fba1ea27f9cff30ead3ffe41687b08f4b1b8c3d24ffd905a1fda734c5a70b4a39a27fdc82d0ead3fe60b582089fef169c2d28efc8f8f1bb43e347f98aa60f9a373c6e70ff11dbe376876e9feb15241264ff3905a1ff23a5c82f0e953fc611982488eb31d2c4178758849b08cc1264fef905a1d22374c7ff0dd2205c3104fed8eda1d6e40f875a9fd708cc1284fe98aaa161a7f3c7e50e17203c3854fe582de05b4016416582ce05940164fe380da09ca418c77d107a20c21ddc3a707753f8605f82ab05353f7e0d481ad08613f767ee8f61087a3d427eec43b08723d62120c22b04813f6e78c8e7905ce3d2a1e8c3c107a1) (ReplayFast.packedGroup 6 0x7e488183748b3b167428a859ea0db083c386872d20d9473e0b1863103d61de418947378e6e04828e6c21d225b44b409151cb808a03a20bdc7310e3e05ea8e4c05304c9471e0418180a38b16c414c51c383c20d628e0c6650d2146fe0b6832aa37b173c8ddc44b23731ef43f2477b82be07aa38ec77b0d45071e38e81c6a2d345a43dd51b78e6a1f028dac1b1041120e60cc86671072072a8d9c0530aaa42ca8d8c03d07a646be06a91ad8e0a1e8a8d5c6ef0eb946a6373879aa2b7456c1de5181875e46028d3c05d013146962d98750a347159c1fd51a18da6210a812cff104960054812519f8f9e1f8a1f7c3ef08ad46766d68d4504ee35523ebc7d70fc1466e1dd919983961cb43c9519781f604828cad16307a9464e3e687df0a05183e3078642a32315242cd516f833245ba8c7c1a7035200b28b7c38522dd46360ae8180a317082419182b88e6f1c2c39b47b98fae1ee28b3d167024543060d590c0a31317148c3c7051009461620b91838bb2112a8c0c67906e645fe30786bc854b1764152517d8b0e1cfe373873ea2f700f406c51798b620a6a8bbc67d06e945d60cc837d039545ce1c583b8a09b0e1482651718d6a0ae2833c7e5101a1c2c3ef876101f21744833883504f2048a8b7c66706b13fe627a8ff8a2db0eec348916b90321e323d7c7af0fc945a63e784708dff1b9c37f51118a0644440c051678e3e1c228b2c24322c71d1c3d1516183fe064a8afc66d082e12ca8aec3bb22b71c8c0c051599fca0cc28abc1050899455633f84bca09b199c0cc83a90d8a084c27487df0fc21df4394881906b20d5c0e481cb0d221a3c82680ab0b4e182409c80cf0b821ff47fd908d0fda0a1c166862f0bae1fc28a9c169065d20e6348872f8e5e20e28a8c1690661453e2b0914d80c241c28a5c5e30c0545262b09070a28f064405051458b9e112a8a1c085024545062b583faa27f07e409851238cca12ca34dc27b1b5d17e689185f88bfb1c943ed45f78bfa1a6c2fb513d84221b441dd513b8e1a1e4a89cc6d3077544de2058602a26b20342fd5133817a03c2839c1cb20e6140a898c5cf07b61132897c6e10f311c76394871ca25b1c2c3f285028e471c8c3c9512b882e0f6c7db512980ba0272893c0f5024544962e785faa247140c890c7e7102142ae8558122a23f1764153511d8e321cea878c7c70f3d12c633284b0a1b70eec3c987e72235434e3d087388ebf1d7c39d50c38a923faa02ec05d00be0822859c6ef0e7141b683681caa15f07ac3fa50ab8e1e204a853c5e108ad424600e8098a11f150c88450818bc2180a835c665101d418e07d8122a0bf011c7f850518d8a140a827c7e70a054136347853d0d21411e11a90da856f0ecc15b5029878240a280dc23521a53ff61188ffca00f0f2c8484845806a411a421c3a720bd210627990f0907f10f4857483d806e42ca41dc67120a120d61d690c2906705a485343b9874e0ee2417c22b21550f5e1e083d6905b13d483148258782420240fc5a9211d203e275906a8ff30f0c3fc47e9807e406a3eec22b20991f66020904e8f2f08dc80342cb84620b2a11fc22b047d0ef61d383bc854b0eb41524285845e0a12144c22f05110a2e117828a850f08bc14343e987860fa218ac3ab06290996116826484c708b41314261845a0982133c22d04cd0a9e1d682a6884b0f14212431187560c42121c22b048509161158244859f08c416743b7874e0eda1dac3a707690f4e1e083d288cb0f1c23243e787860f9a231c3c708c512ce27584b2889713bc22544af89d612ba39ac7970e691e563cb87948ef71e5c3bd47678f2e1d9a392c7970e491c3e3cb870e83d71fa40f5472d8fd21cb23dfc7e90f7d1e263f487d88e1b1fa438647238fd21c8a008c78900211d1e3c487468e0b1e2438246fb8f121bea3b9c7890ee51bbe3ee86ee8e071f7438147c98fba1f22406c80f10191ef640787bc8f5f203c3d74755901e1d523e7c8250f9d1eb641287ac903320d441947d7906a1f5a3dac8350f691dfe41a877e8fe320f43f846f1907a1bc23eac83d0fa91f3641e87cc8f6f20f43db477d907a1df23bac83d0ee9202640488188f67207c3d94787903e1e1a380c81f0e01176e41785da8fdb20b43f646e1905a1b823e1c82d0f851a8e42286a2900f20fc35147f590861a8a3f9c8410d451fc641d86a28bb7201c2ed45138fe2144a3f7c7ef0a251fb63f685128e771fd428947398fe6144a0f5c73903d51cde39b81ea8e6b1cec0f547318e6a07aa378c73103d5004637880108ddf1bbc00846eb8dd60042372c6e500211b86370801086af0ea41ab435987520d62258c4eb096111be276846e88e313b4238444989de1122226c4ef0899109e1e2842688cf0f1c23344fb89d213ea27ec4e909f9440e11b9102a237087c27f50eb875e43aa867c235219d436611b90d8a1930ebc864507b8ad641ea124c2330491446610e8500a0af1b4c82b50ad8b5242b283cc3cb20f141961e59064a03f0f0480f50338a8240ca82ac3a920a94036119900ca0d30f2c834504b8786412a801c3af20053a4e2a48e9285730ecc15c424b8466092a22cc4f708b10a4e11b8292852f08dc14b4295846e0a52219c3cb086510b61e5842c88570f2c215445389ee114a228c4f708a1115e27b8456865b0ec4196433187620cc2199c3b10665)) (q (ReplayFast.packedGroup 6 0x10c25e5c0ad0876035259fc18f0312082227fc0ad0b4a13fa59ec553080a01541f34b3985ee30140e2881b0e2e4072597c31704e529a62aa91c8942f154c20285868dcb1d2c37244ff887610921d2c71902a50d0635786a70d2d097632091ea81fb31340588beb1856151c021830919222fd407e8c89048a1d143a18717101231dc60c825d190240743038d0284bb0ebc55a40fd8a8e010c1e08c5f075e0e941d98341186e330c5e58139048a1cf43a287470e2e05540dd81c3037e285c187825d16722cbc1c5924f167e03f42698735167a1fac27f425d8376285c1a5825d18e10d0662f83af07620ecc1a08c1f247229a460a43418c12151c02183b102722fe412287450e861c5c40481530c3e05d4322834119192fe609c86090a8e010c93b824497eb32442a3804317f22fd45fe8c0f0272091430492778e7a1d143a1908d0e2e49ce404923b859e1f64681c3850c4133662a38c7f80860912615cc4d17d602c46158c9118fe340c09c854700863362648d27318320be46444beb989a02c46118c9117d6337c01f80b118f604e41768cd9848a182491d4c9198f6308c64882ed007e33645f5824499b331ec611813905da00fc3a2871702a605d41d8830906792f7e62f827704ea324466c8bbd17bd466e108919aa4770ebc3a287430e2e20240aa923b0c4149d6411872aa4e70bbc1768c36a49f151c02183c1045a095412d924e966304f43068466859310dc2d285c484bb317c11683af07660b241be8b3104ba096c39d86e10b42029414d527180160b3a937c37f156d2cce3ca882a94d30d2c5978b3304aa29a23b9c2cf0ee61cea936d08d0f0949ae36683bca4430e2c5734cf3845a02bc02b8010966b183409e87fd211a0b3250bc3af07622ccc59a837d142d1bce37987a2816302c46798c4ca43b06ec0784d0b8dc21c42679c3af0762488417e8c9c98133fbc1314c01881e0fea058c0b10a8e2fae2a08cda816302c492d4bcf802e00940764bc5803a03b25ddd02f204e1702075c017004a03c2058cbc501d62eec0218c2b1a0633cc17c82430e7a1f0c09d80b10c0e13b423240b185f202c41214bbd8762064432f83449777317c13a8bbb17ea04ac5e74bbb98be010c1168bbb177a302460782f901621fa25ddcc5f04ea2fac17c8bba97d704ac5f84bbb98be09d4021824502562eec0588bea978b03ac62f8bc518023354611803f1a16496c66f80b1048609d490e40b18c0e04ec1e38c5f045a0e9439e87450e861f0c38b880908ca119c80e81530c3e1884315815f0cca066c10686c10c9e405441480530f1207ac37080b1096548760958bde9a170be466f4ccf8b4e17141c290ac980b181c3ab45fd8b4e16fa075cc2b199e010c1e08c5f0aaa09dc116926b0fba1cf43a287430e2e1e8440480eb203e20f467987c30276181c80e81530fda11942338621041a057c20d8665101e17f40c040eb980a03ac91c8c6a81d7010c62f82770fba342c3a287a10e2e0f0462f8555075e0ec409d8155205e20f40dd8435243a0b8c00b802501d604ac5f3521d8c0a4872935cccf0086317c2aa8277075e0ec41d982e505f20b6c16e80250c0a149c14d8c71048248761e08c5f045a1cf43f685a71a1d40ee81d85c098bf1aec3568c5f243949a604586f90b09499e2a98584a46348c43ae87032465338e121916307a5332e2018ce298d302ac0568c6924a2332a932c03707aa1bdc04547a98f521ce2931c79907a9498637687a68ebf16a43af90aca4bf004c126525d8eee1cc292dc3b3057949662dc87eca4af010c8ca8242a4ab02ac06a5253a32a0902928c3af076616cc063829aa48f491c232473f8e7e1612921c5a70fd9317e9218c5ea49f1b8439e82428ef3413c3bc524d8276181c232524b8a7645f43ee5041a0820902924c4ef020a07aa923c7c90e8949163778744a4870ec41d990c4a483018c1fd523b837648ea91fc38515b948761d9921ca47b1d0c404861ca4771a0c1cf522fa45e0352351c7670d4548e61d783b3245948de14a82930a2e00541265235a0b64872919c0ab01b148c61a590b58b4e42d2917c7010e8148b605d829287d310142a9805507d148ae2af83faa453183409e8464a44b48941215227848a489630f922390121d0a910c2dd05b6146400b8feaa43f182430f521d8c060afa90dc49b067948661d883b3242f018413643a98752199c3f852158eea1e2a909c043079e48468b18240a2ff18448bf520f8cce1a42906ce2d1ed20be473c5183820a460a905c7c70a25482606080b7088546ee10e80fb2376140a046c08d2082090a903c053006e023437b83d0a40b15bc20941a9820e042401641a78352069c901c093011e00b2900d13b077947fe0cc866706ad47f631f8332a32f08748cb51fb843a140a8fcc63102c60c528fbc15f0c5611ba8fac2c3061120e61c28838a3e73f9401682d3065d47c60ae862d062947be2bf8f6ea3db15f454f51d3904206641c2866723a544962bf9124a3d705c423d51e9843206028f3c62b0c952b4e0ae815f15a547960ae91dea3c7147c14c51e18b0210228efc6cb23bb086488851db83560e4c0ed43b987120ee28ecc3af035608221f7c1150bc20fba8ebc1ab06e94636041918ca34b0a5c2f291a4a3ab17b408b8456a1830e5c8605139843e44e28e9c77d06b147460d590c88b3f) (ReplayFast.packedGroup 6 0x4c2e207806318291bde04586f710494c2605280d4a52f11048344ae7a52e193a1c1c38307120dec573438395ba0e0c57c530794a629941bf8a50a60b3a2c21e8dc0a60702ec0765301962a2b841bf8aea9a17342c0aa52ff806e101c959c05325424acc04552fd93e24bee11181daa5f30104304908ea5ef057c8ee52f580c60fe2979d08d059d4bc63048139059d4bbe64483d2a5db00f481f52eb8272424a974ca6513e20e2c52952e7803a0a5a972c0c3052d4b8e28c8515062e2cbc00f82e2811300d4044475f878a1d7a8e7c4ed239d40a629f9028a517010494552bb85ee301259cc53d167140fe21b903ea31b08548c6501ba432406a7fec2f11ff9401e1d99006a0834aec82052b982824ae2970c2130a0515d629d8574a5bf00ec1205249807a4a2a63ec53918f932461d78c9097f300e45fc42c98a7e0b228ffc3ad249146160829184a2bf06948af424f8466093a452c547114940de01a903694d309e45345173870a47fa48ec21122e520fe1e0883e907b0f0441e47e984561fa248ac0471fe9244e08690a6914b010c1e948938aa6155476b488f9126223c48a837d1149223e1bf838b111d224e489891d070a224a96ec239046e4b6e1ce83a303560dda96cc0190036439a951c539254531fe2a38c7ea5af02ac2d38286a5ab156c2ae86bc9857158461543138c5a0c4a969c08723d14b4635a86b10c26439a967c5230a361652966c5ab08654b2e2b183f8a593019c10452c7844604241044d939b264b1c95d84051f4d4b1e8208d969b274b1c8208d92a58f4aec7ca52c5866e09ba961c4011d293ef67de84011fa14b066af8d1f1b5e42746a252bf8aaa098a95ed2bd05da0be47a052bd9ca20bbc71252bb880e100c7dc50419b5a10046d04ca598be09dc652408984ea410404452b983fa07ec95bd17f05c14ad627b810d041121de10b817c90eb21d443b8530a5371794298525381f6173c2265225818a12dc2184c7f808631fa8dac0bb053121061128841240613cc8da52238446039c84451938336084c0e55175842245d28b2c6cb23cd10661e187a50fda106459e510999e24a2463950938c120b3264ac6cb0432464c8fb4c3f85f20bc461f4c7d8802443a63bc13b0272320a62ec13905da2b9262dc04324a5315e3e688208fe701143f943a186b60e8261dc025002e03a240fc22b0fd2426c40f4be389ea13dc63090fd19c92f4e18b833e978f011c1264a71a11a08c43f682cf0b4231da416c045025602723f9c061025619260c880988af30c5c16f801f165d141e61785530aaa4a6c5f1850705ca153417c82f1187615e432480131fe119268498b2f18b915e627a84f718ad141e2838c5a8aeb09ec12145078aa61554283929a8aa3007c1394507985e01042a9855517c6153427a84f70aea30ec28383ff080e0fd45e98c5d0322011c94e4507985e01042ba8c3b0aa615545f185510a9e141c286854d221219242bb8579105a31722bcc04107aa1e7c4048621221215e427a84e709ee43f453887f30eee2efc63e831105fa0c5c5334bbf80820f543cc908d02720b348f88ae494e313dc27a90fd09e619943438a71060232ba2bcc4f509ee2f1c87e8bbe8aeb141c286857522120f542bb91648aeb141c28685750af2489262cd2230485315e63e90fd18ad2f8e2aa855318b12f4e27a84f717c643f45e94c5989ea13dc64a90fd18b14ace7f786f4987713d427b8c3aa56302ec14b4c298df61eaa046c0530119305e6149289182d490e117853524854abe16f8376a55b05f439183baa5570c047f852a98c0e187a422c05310894a9e3d1870524a9340e1c08d02a54b46a41ea45738ae61fb2951c40710494a862aa805304f2098a81bc53b206d4a7e29d82409897101c2008ce524fe2fa261dc5550aa630ec87e8c4aa35b46b41e944618dc211843f651b7a36e112a93fc4f509ee49fa8e6c0fb2399034e04080d298b713d427b85550aa6316c87e8cc6a53b018404f529b89ea13dc63190fd19d143460ba801721a14a6691991ad07ad4a5e41187f2a52b110483c52938432444e36590e18a06438432747c582be086436287b3a226140a213c4370b4a1f143e387b30f3e109c00083d6a523145c14c528f80a61b82946c1d90d2d1bb6376879ea51710e48174c7fa05e458c63f43a5874a1e8a944c4f309ee11ae06385b308651116236846b088e11148574103803a03a207fc0ff02061b82943c8230c9d4a161ad839ca5070d6c1cd521180864844817528182a644068808620854b0414152527f881a45b293ec301074505468528150a4f744d41de5279a24217ea89ad1350f2145ae8b5868ea4ef04ec60552738c1204e41ea87990f461e7c846871924e5493e180824aa3d70be4121516d80c60fda8a0c62b02be1b341de878f0e3e1f3c411818108e21014327513f8cfe06dc1ba49d587160e144ea40038a86205440d908d0f42000c1ea50978d8e19948b6503f8b4a2eee29f8bba9a73192c694d0e10a05349e036914099870e548644c918dae40fa646d097059d32268d48584990307b489f4c7786920a62638c5990b36178432d4c378cbe166a615c2a920e1307e1678fed2169306660c82ef05e2349a60ccd2905f234e260ac55f07f1303e170852705311f263e4877097fb1ad43014bf985ee071480e4bf5852e147c8384beb8b66))) (q (q (ReplayFast.packedGroup 6 0x1540298ed6a7f743bc1da878f0e3e06044e54b6196c22ba28ccca49060d2b7e56f8ae8948b29148cc513d8d9e49e289ac6d1226a44f256fca0706fa2b7a9fcc6cd27ef06648cd53f584224f5a9f9c6b10d520e5434b53c9872a0dd25aacb5513c946669e49198a7e30df457053318d9a4cc41de53ef8c564ce29f6c019004e03c28bac5010afa49e25b4c57d0bf52d865b487930e5a43bc51a917516c12da65228b5b16d14fae10b821113554fa635886b50c254f9e36883bca427151c909407f80fe06022fcc6cf0bf14f8e9f18a0ea7cb1aa435a8660a7c70df457153e181be03947f24b6d83de07fc0984b69948a0ef43688b28948b4f2410b821113592886522837f07162882522cb6906fa2912524cb6705c52896524837f07162892524ca4906fa2db2694c6cb1a5245924cec96113394cc6599864c93272ccc998496192c2258c1c28992906320c48b74b8f8d9a2e3a4b0c37f071625829efc2f31ca14f765b3802ca1b71b4c86d53db8d9618ac87053d987164f5e3169338a227087488953d58b4a40d29e9c21126712e3e3608b8ea66b1aec35c86b5066608245b39334a6cf0dd41704b5596fe28ec5b18b5506fa05749a54b678d761ae409f93668f5f3dbc6ed843d1ead10263d7840890f74d2c877887a96b71b341dd4a2d945a2d6c1c28b8e947f2d9c51f837f143d2d9e3de837d16cd4f467408f2305de3e224f7c7bd13dd4f3e2b183fca70713b49c153cd821a114a9e5c6cb0d9a2e2a99cc6cd267101be084806ea08b00d4822533b8d9a4cea9e4c21f042608644d44f4f804a0b8278fc56307e93c56084816f00dd2d761748f1e945f2e4c517838516b938a67a78e2905e23c528ccc9db041a28b285ec211070e466485e53c78b5610ba9e2c0b9016e0822033c06707f14db631583db26da11c22d6c5ad052d4f0e0618208a78305940c953bf85fe0dda9dec2d1198607dc19753bb8026007407853b983f20dda9dbc6c10a0520c6418920ea76b055c199472f8cca066c39753b38b5a0a527e1c4171f85017e02f8172a5670124051477984324e043f188230d9605743bc92b323c94cce0ae862d266546e61ed85032372455a85ec211070e0eea397c1c90e5e42f2936d26d071d4ec61e4825d11c5280e5018a0106fa2ad29d7c6bb0d621ae435a90e7208e08dc11c93ac94070e1c1bd8a02a6a70cbc196816f20e14b9697283728e634d4c39853ada75a0cca9d3c6c104264e9a9d6c1f706ed4eae11a823906594ea62d692b0a74f0e3430c92d30a054e9635886a907321a5a9d1c2ff0d2d4e862ad8596a53717a494d44ad895a112a9cfc01b005203c29cec38d14094e6e0db839ea71f4e3c9ba539995c60dfc593534da69a2082959d2b301b54e5e43388690a6123c647788f10a6123ae47488eb0a614e56009801d2727073c078539185aa0cba9c7c62b0f9a208432746518afa160c530464d8ca21a6432650db843e0e1c86d52d38fc61f8441188190c961a7485e515f817e0a5a3dcd15f0f724612898c15d25a540e681c91e882c704140b19130a2bb057c8ae513187b618c4898538d84ba12929c5c15f0d8a47729c4c41b0fd94e1e7b28f5b08023d4a9c2c38b141d4e0e333871ca7031b2c281537f85a2408a9becf09080e3bfa9bdc17106654cf604091e4a5674acc3d94c29a57a3a8470482f11ce50fa602a83e91852022a60ccc192679071e0af81c6a6cb347c6fb84071bd11c761d586310e3a47e2961c15d26c945a61688308a26345a422647d3a5863a723e8d03903011ef61c590ee8e4b05741ed863108e21f443e987bd0e4a44c40ef81809f7b3ef47d552c3a5863a2a9bac15f26e94de61688cc326ef07dc199431382ba0c4a0e3c14b038d4dd61ed93738c5611c29b8c2190ef14dbe36784fa838f08340e3817ca1c702e428e851b01c6438a9b6c1e708991de63bc91f0a6d7351474584071d394c3e02a930f24cd4d769ae8daea6d31b4c8ee5367828208227eec10d1fb94d9636791dc9fbb02e405e92b5266e114a6ebcfdd1bba375421b8dd6a6c710dc1eb53618276119281bc035206e101402a9042a6bf05c41984c0998121cf29aecfa908063eea9adcf531af6100c7ad4e158eea0c52707ce0f05de38529acc14126694d5e32f854a9a67197c2ce4c198476306469982ed1ae54d561ad830683071ac4354869682ff060c0ee817ea6a71ddc1895351a68601b42f692caa17342e48d483cea69f11ec252534d8eea47e29a5c6cd22b94d260348272a2bb085c8ae53478602417a9a2c1b706ed4d0e0369070a63f01a498f534180a61bda99fc55525421d263a48584a67b30646a552158d9a085c90a533b842e4ce66dc83baa637351498d8e8a9b732ccc3274da39b4636e42008d9ea66f01ac23a83faa66b0d7417053338e3e1ddc4119332a56700cc9595333862605f4178864aa6631b0430c864aa65f005400e809ea65b18b40ae90aea657018402f8332a6531b2c993c2190a05040e0098102a64b0bc472a5323886e2092990c6650fe14c7e18e8272a63b02e40e680f0a637100c74a5215a3e248541dd47af8f5e140a98cc82110561dd43ca831503ba0eea98bc3610531417610b905ca62b0f6c238531383b203ba988c4dd09c203ba987c6f90115325664a8abea61b014c93240db8c5a193a06bc0db0002035a37bc0370ded) (ReplayFast.packedGroup 6 0x2822436ca9b15064d2c4db4565892e0afc26e86b10d52099c04b83450d2e0de42f585e708223a5c2a58071099210ac4a7812b272a09c40ab886d0a6237e42b2486d923621ec43691df123148c60618367233305040dc51958032008404f516380c64b2a8a0c185041144d63aa8720929f0b549f4491b929e468448d50f78da62a22751cec51d0209dc7c2472383021c8c1da4e7f80c2351a6dbd40b0949338e2a3804319c52a467608e7f04ee3dea3aece8b1d9e09dc7d345659262468448b42719d460d12133c4d304ce1d742ff856504e217842ef85dd16da43b49f286b5269e13742649351085650346db456589a61d742f18a910bfe3a5c19a856521312a463ae85ff04e21d741338b6d1d2e2a4484cd19d1cbd2a462f185df0d6a4d44962934e84e312643ae826704e22db426986b10d6a1aec35c90a91522178c2b2940d1cbd2a4635886b50d761ae485485e30bbe4e449a9833115223b842a5427184e2125c1a242718d62099c3ae86b50d761ae48548b6d04e13a8e35886a90d6a0ccc17d869684e31ac435486b50d2e09c4751506f85fa0cca821c22721113a264db815f152915962b2826e9c2707149184db79bae2a5a6c0c2d121d51d762698db71d2e384c7df82671d124e5415f8ec7053a04646c0875d1af53efe2ad8ef38a921662744cdb71d2e384ca048ea49b6f134c6db8e89272a5042777c5a50b4e3bba744c6b10d521a5c1bc94149b6f36dc74493950cbe4672744c2671d12397a75fcae923422c0a752ca8123422a3a3d7c53b080a0154821475d9d7e00c475292d70eba1c0c92a843d0f5e09e475c4ea59d4a09e47794ebf9b8609e46ed4e139d7e384c15f810b272a099c09882271cbe35eca0984971f7d3afe709826702321ad45b69395057e0cc414e810b0262089c112941107fe125c52f8a4f14c61de44d94d819b023afc7ac85911edd3efe2a493a09dc31ac435493a29d8f0ab415f4ebd9cfa360413a8ebe9d470bec1994e978d621aa418086969d273b748378dae952f2a0c8d08a969c27125c6dbc267272a1ad474981829aaf355c7708ea304ea36da6abce131a9209dc6ab4e1384f6384a749cb6d05f60afc199810b1d0e0d12746d3e315e53a2611382bf021604c2743c22502613a0e10f821313e939ee04381809ccf101c2018fbe9cc3085c8a04e5f94a6396e8d08a5e9caf05948764d6199b2151c02191948ab335841a243998276150c57242678732099c093812d0ab1384e73082791d45156635886b50d761ae485484130bc21aa49d28697072a1562705ccd922c62292703c30b1ac30c5c184426789ba099a69fcd611a7634fc6bf427184e2104a6b0cd611cae09e473d4d6184f609d475e4d4f8a7e14e47514d4b8a7615042a38fb09a8f159483842678732125c1334d439d3e10dc74c426784ce4e849d293bb0732104c15f85ed1ac135062b282b120e134fe13b8d4e9a6b00dc8474267857e17b4096812703060e549d2839904ce416c20985598ab235822c8c27925fd156635d86b9003a007c03593bb041213340dc42678732152c20585910a2e0afc2f69297053a04b49ca812703060e548da85190a660ffc34182e502321264823830d04ce34bc74b8d491a7e351c2ac8d4084cf102c29983ff05ca34d41338d431c16381c9918e049a8714cc1ff803307aa00cc205853321323a4c72d8e891d1a399c7438e69045a014c1e280b50c0e04eca004d3585ca3a0c709803505ca3a0c72f8ecd1d52207c76a45599a6a34dc6a18d4b1cd20f04303813b0ab2016c020822d016a42ca74bc03f1d8e397e1ea87a30e8e09126b7c6070c1235ba133c7990f3e3fbc4048e5f00a63a5c1335047868a466274bc50d0ab2188474b4e5f9cbe34f47314ec79b3e356c40f8d949d0709d4a014d6188fe4f3a6a8ce8f1cb609e469f4d4d9ac209dc6a64d3d8c0e18825b0cb611b1a34f413b8d5096c32d8474182791cb12d8613a827b1d8d29ee2bf93308113014c044439989ba032c35d86b10d721aa435a8b6121520aec2ef913503060de41ca8399277641c482383010cc2503453d504796c21ac435a86bb0d7242a40c18399273e4fb482393e505f6152c968504796c21ac435a86bb0d7242a415d85df226a060c1cc93bb20e2032c1bc8395233a29ea548c6bb0d621ae435a90f7208d29ee5488a8113ee4fe453d513596c2178435886b50d761ae4854818307324eec9658d929d5b0df49fb4b6189a604b409386b10d52172415f85eb0bda138434b83791d5a2d8424d859d1b26295489a90ef15d12d8635486b10d2e0de49cf93ed057e4fcc15880cb0d6a2d84a07866120b65044a0aca5f21de294a5b0c59d1b262d82a09cf6504f23aea85bc18305f642daa08cebb1cf209d46bd540f83060bec32f90b786024fa42a590b6a81b3d9475d82791af5502e1a282fb26f517962f290652799467676d919ca8133d4c6bd84071ec9501e54090ef151d44d65b88ba3174228d42bf9134a72b0ac415f4ead8d761ae499b92cb272a0822736c5830b022eb2729ce6d04f209ec7294e6d9cda09d47564edb9db609e413d8e5c9db73a7413a8edaa6fb4df46af54059b123e142038f78a807014c82142b5856a16b2821c0352086090a9eec23927b950062ac90b2a31300f48c453ff8082423a9fec0392313169c055918901a9421629f90849daf)) (q (ReplayFast.packedGroup 6 0x16620cecffb01660a240ce86e0859b1834166519f8a02467c23853a18d1a14f42df46a3820a1a8a398c137026a04e43985395876218e435e4beb818e2faa9b9c06d26e54e462c685890a61381600c802701d926d670282f905de38824b6c96d010626d29b9c56b07f1426e84d824492b3021c0428958a38b2c2455c8619160d39c61b191c49c0b38141788e70a6db147c28b859aa6bf45fc16e52278a8a489a9a8c9f7010226aa9a1c411228d4cc6180900ca5ff158413952df841a083c4ad499f93c2267c0408a8c8f93182409e90930f92119296cc67506ed450e10d9142a23f041488f51fb8f261f9c8fd46338c6a18cc29852cb877a079c3c7871f1a1d4a361ec8470a2e3086c8b852238c56193a900c33b0b39471e19c91508f632f2c3d884fea2e34804091513782be4dca7efc5ed22e24012687c215238d31361f591d490771a842fd44ab8bb20eb4275878f0f261e2c3e791ff0fe212ac2374671922a04c22fec4e30bc21b5c301810d2446244c41d91370bc21d4427b86d70bde04642af92410bfa19c2619c027086119c61118c3325f61a5c3388fde98671a4c0e886bd08f208222fec9150d0606ec9288c4d18d603f401d80ab01a21c1438188050e8a30cc84285fc986730cc3f48d0ea44704ac41dc10d0bc21d4436b82230262488c071928d10763fd4301483b89ee1784953883aa51b1abc36b928ca26f244c2f086d7226d20ee36b883b0d7a19cc83252bb87620d14652cca518814a9e06580fca5330e2c8cd52978a861f643049100a4df0e4c8eb5245887a4a628e8c3f51e3e46de2b386bc94eb15f453a5183846a0ae28b8d0bf05713cbe8b883328777086c1dd4b698d922da2351c5d923063cbc15344ef89de0eb42ec86a3054d1efe2e786c90afa17ec40588110f9e1efa8c5d2010241405e0b48192848700fc1219017029d1efe3df936ca31315f432748d995722ba41c48b0891af235c46c802ca2eb0a6415c5157956a49bc564513d80c602726dccdb9077943e62d7842aa01f160c80750478d621a943014f6f8b16163c0794f6b8d9245d2421c6cd10853d862c6858901e53cbe3df8764970f491411f45f5882e173c36185bb0cca17d440887890f7e12cc5acc1e308952a2e09d81391e5d27ce1bf89f294f328ac5ac8385170d291e4fa8a8b070a29e2516c37f148d28865108a2c9deb1b3c3628b92974b2e945b8838b14693bbe11281a703b53b8629e92ba967300e459c4d4f8a8e353a5c7c6cb171d375633a93c89a731b249e54c718bb2455a2bac0350ae929262a092de922f19049af48718ad64d0a1cbc39723a111861e38460888b13bc222486d89de46da20cc55308311dce11887728acb1b0469c455b89ee31c2299c3b3231509c62f685e1057d099e2698267025e04a42b282710d6a21b40478d4122a214cc2ad89150bfe37542cc453390da09c4133812b025e1aec09486b9030e082404985650d062924119824d21f2210428a85330a2e060c1ca84dd0232120c9208917018a030c438491782320a6421888719bf221c448b4a4984e2099c094812f0d6a21b4095808f1a82454435d86b9030e082404986b10d521a5c5248379018a3b1e2218e9694931ac43548a4890db099c09585650d621aa4997869706f221b42ff82bf0bda13749e38e979bf242da436c6a90d62159434b839506f24e9413392c5265e04bc094812b04e201c435d86b927ca13742648b530372082402e8157013e3504436804716a9292634b8307072a292429693dc9d1344f42804e2b8b420a626eac51906160c1c1ca8a4896ab3d9475d82771cf1159626e856490e3376477891891ea51596133809510e209340c183950a2e14cc138812b16a6103420883ff0d0604642b285ef0bc2178c9d984c90856245c77785bd10061e841e78dd51dda4ff47154b539ece2d3e6ec843d1ea51596133809510e209340c1839506f24e9428b8271012204ac6a086b51dc20cb42b2809700e20afc2f6849108fe1324522842b1bae2d547448b5313822bdc5a791e516f92d4e8778bab16a615fc9eb4e899d1221b248bcef51eba38c47b98f6b1ede3d647b0822f0786154c80f86070b52434a438c4dd10e2177413882670bc204ac48b86a90d621a5c1bc8dd7092242da5b3d027079d21c61388267012e0254094812f082202440958d41081a159403882bf1d8e13742f385eb0a961aa435883070bda2d9c11c8697072a0de44388917899210aa438c6b51bae21c4823852d005a03240fb847b162627145758ad3269521c69d5832d06620b540ab853110e224d49a5891696ab2d545d64db7a54e0f4a2b2c41127c909c66db826704e20cec35886a90d2e0bec74b85650cbe4a5a962c017003e027a94bd1950d621ad42a5861325a24b64011809e9b6f099c35886a90d2e06442b285e304e2099c73f8db6a16f2c3c8778aea84e3125c133856508223a5c2a585e3012e39fc03884d304e2055c35886a90d2e0bec1bc93a50bbe177435a8a4527f6184c579939723d21c7c3f184fc9b6f1ad42698db68acb0afc13381910aca34cc26982670aca4e5435886a90d2e1ad46db9297013e006400d90b6a52f008c010940e8acb15942f682be96c711048994a7d84fe27e63a9878e9237246c4fc494f96fe2d8c1be8a3a923729f41be8a828acb12442b249198b5610aa43dcaeb27e2) (ReplayFast.packedGroup 6 0x1ad4483808308b2043442c41a18eee1f3c10c82e5079247dc0d0817d02ba242423f8e431c92100c48141a184321b1427483bf0066140c3ef87eb28ce04dc0aa8711211a0684a3281a50346211c42489090dc211fc03c8902908f18b4189942b0c9506861df83cb0cf6132c4488847111a068494791f0a8cf1f5401983cb0962519433d84cb1122512444683a90c9e0c4c79a91f10546153c09c804f04f2098c0aa87170e9d51961e48941121611fc06d8923080a101c7cb546381020602a24c3c90c5618b4a2444ef8c62095427754618716337aa2fc5c908a151761d388d4a8b70f6c63854598b9e1744a2bc93d288a23eaa2ac6cf0b9e1fd43f392e0a42307f435e47698a8618243b482cca15b18e41964fed86960b3c7f690ac884b06ac1b743e58a8e484209ec13d07a21e647ff87c30dc210941f292289c8f0b44196832b0d5e391a8adc2170d9a456a991c53f2645514e29f85c1204e2092a28c3c907964f32090c21d02414e7e1e5939f1bf151061e483cb2881513e296851b0a52148c9cb544d863e09ca7dcc52d0a3614a429188ea92870f240ae815f121a218e12e894290bb218c42d857d10ba008c00d83c91f72364c1ed809b0906217aa25c52d0a3614a429188f0a893223412e889ca88f1c3408f54458bda0f241e5811708b1510e1e483cb0bc21162a20c5e108a143fe31c832d21fe4d4aa1fc5bb0bf14d569aa830a9ceb08848ec4e0d98fe3d4a701c017002a07440dc42e79c060bd41734e039cea38341758e029ceb0ba417b8e74a87b0e1441849f78f7a27daa1dc2d1068d50e62b38641248138563168e14a86f160c2044e918ace18dc9204c5b8bc2458a5b5c15d23d128be2a38c5a945b297c52989f10f7a2992511ca2f145a288c1c58b6a945b0df45164e8f885a37e26a7c4371ebd352e6a58d4f1d2214d474754358766043c0628208991315546444aa5954a37daa19c3fd0a3e10caa18c04107a550be0868107085d50b62a185391ee150ae30482cea85300f49fdc5390aaa4bba9e1c1bf026e0552938c34b24e20a2292bc54724ad142601e80ab01aa1bf43828ffb0f460a1c28483d28fa3057c3e89136a073057c81c9136a6f704349fd51e18ac226023d6c5010fc61eb48f05265843a4e024c0c1692691255e4c0926512d6021c4ab5265810a020c4d9498194aa260404089c2a4bb19049bd43eb87d64fe292cc0151fe9487621e8f2ca38f16bc25a84309e53031c2d982969c7b181c9134e278a7a181c92c8d3c85cf0b9c17682f31e510b9e71e82e71c4d470e31c91c6a27744ec08f51898c5646228d4c15d24ba0c4a8c1c5c51fe642b2849c199070a072a81bc27b206d097e846822d0c1204e43f686e104be424a807d21d0fb120ee29085190b3511568bf82e283bf0abc8384125844e02f422a86bb0bd23f7208fc11f03be04923c8c6c90f1e1e44411880d1076193a79ac3ab02ba1cd2723c1f706e5337e363819b2335336e20b84b28faf18f4198833305aa0d1a259c5030fae12ca66ad1a9107931ee13c864e98d314e42039264989309bc136851f25cd308e14980bf27852f7e8e18314970f09548074acb8a3e149c1709352954f2a9c6fd4ab38afe09fa166c13d05992a9e7d5843d1fa52a967d3843d1f9d2a8e35a8e7f06611656292851d0b2926d611d89b51e6a0bb472348cb8a7e14e42a18fd8917f10f474f46e5825637e2338c51f0a2e165a163c5230a36165a162c2372305096e1d986dd0bc61af212cc2d30655095e8c781da847f1b9413140b18ce231241d88aa7047e095c634803b1846096463d8cdf05f202c4559425998be0ec41768259156608b416382c504aa096c4628b8684b30ec41d98aa3058a2a9212bc67101f908fe33880fd05ca19c4624823f2066336a11fc23f18f6095c09c8c2284af1cf43388c49007631a41d8825911960ecc5528c5f045a1b8412b8a4e84b308fc63d8aa70ce2312462f83b3058e308c07e8cdf007e31a43f4873d04b222fc12a88aa84b3317c11683b30dc2096c12c8a4a847f308c1d882e50162293c3388bdf189102c63388c4917be33541e386711892317c058803b18d204ec11683b3047e1cf4370825b14952a9e5658c5f075e0ecc553825514a12b2e1d783b1159519c635d82050d5a07cc1d982bf0c06416c33882bca84f416c33854258072071406c54238a8240ec52454218aaa16124aec217043625728fdc6cb23f543860b483b10d7a43848a852b982d20ec432089170d7a4386199833506d64ae20b1c5d902c53856365858304aa036c870882103ba3852a0fc5a70b8950768c39232a83708bc05586e0a6131c1498451afa35e2092a0cd249220e34f262cc54518b234f2a0bc60708cd302660482408e6f03e439b45eb876617ac35e5073842641caa09c55f07e906c60da81b0a2ab455422b540f836e19fc1b954038abe49021f8c5e907e2115a0d8c1b1005950061119088986730cc29853fd88a2114c35a915583fe11ea33dc1b722a919de33b867b0a614fee2f08750a7f3043422b50f18a8643c29fbc03d205d18ee2ae863b0a614fce1548870a7e3012407453e983224eca9f1c5e127bb1b6430153cb889e019a9e4c3eb12254f1e05e80eca1e30f548788462a767011c04f44638c0e13ac276846287af13ac276860707ae43c423153a5816e02f43a853a38a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x1edc316933d26e2036c8f291850c9614dc99f41a38046006c1e48119034621bc1f4932882930f2403f825d07ba3ee4007800509920f2c16392cf27fa11bc08c86cb09f61b2c27484c907920f2c3f187df0e3e0fa46c98071089221e4435814910fe21cc1d5857d0b9e3f2c7e084a90fe111262648b6b1216243c483844909ba24121f4c7df0f6e1f8c41186cb10de240c490815d0c5a4dc406d91e5077e31ec019877907d231c2237c6cb09d2008c00d83c90136116c42e8d930fbe087443789271246517448189210f6e057431685cf01f61bc425687f088b74ca49328854877f08643d942c788fe01fe1ee83c9077e01fc25282c7082501fe007800509ba24b4038800f077e25141ee8fb90a52148c28d852d10ea086400284c912820f241e5932923ca1f94385844900fe4f34229912710bd112699487df0f6e105c8a281e723bd0efe1ee8fb90a52148c007851b0a5a21d410c80050992250442686cb077e0f241e5844909ba5104496893b082e140c2708fb71f3a1f7c44e84a508221f544078fc11c9619ac33484598a7231f42a990d288930f747dc85290a46003c28d852d10ea086400284c912821b2c25284e109ba140c44e892d0fc6066c41182190d960f24a208413127615bc66d869d0c9d10fe2028470801f10fc007852d0a3614a4291849511d510fe42188d4801f003ca2744198d964b820f4c15f22b5003e00781e90009069626984a4801f057c3158469079213e43658219094a003c0d2807123d10f7e29b92610ff10f76269800483d314b428d85290a46134c4754005800a23e20d1c09f1b250526296851b0a52148c1e4862b0c5a21d412e886a800b00140d181490a5a146c294852303d2231c43488f111164e9c106814b11d61cbc25f88e683d300140d181490a5a146c2948523118e21a447886c10c324b4c26a88eb03cb08649db41e3807a49120a4c0050292068e46a8389118d052646a849521de3ee20a2c5d923710016002851b0a4605141ff859b079205240c88d9282930f249c34145800a00ac01180290036126446b4005800a3ee40a283c9079605240d181e3092213544518895114215f425f84d1113e22649e685f51135078e24881450346008c00d83c9259e026c26a8d931129068e248944107920f2c26a84d11136225444c84bf08fa227c895889c83430f6c6d04149828a13544534145800a06ec0a2895309a2068449c4145800a068c0f2887d12a224c40f48861028a23eca28893d020a17641ee414583d22184360820d128621441df944511aa24f41c5891d0f1e1e4c3c6871f0e5a1e2440c8877028a052415d894d28b20f740f180ff0dfa0f7c83591c11796072a0f4c943079207a41ee86a111aa0e2c99d934b0ade01c4041841312490f761ee83df898e25221eec6c1041a250ca2e83c909d619940cd81eb265a1fd4486862b10c507a607d80f928ad07960d184d111b9068e0dd81a1886a4e7a0cfc67b09c905f62bf9222800b23e400286c50426140c3f58795123a235203fc3c9120e097449d400590d223e436283c90796086400288a309be132c281893512961f8c3ef86650e3e1ddc3db817d128e097423f8911125201fc49f819f288611644aa85c9287d067e1e4825d122204348c6886480ff44c40ae885304320efc66d9185082e078c0cf81a30892112c1ee83df0d420c5403f823e82fb086436285030fbe1edc3f1871f0cca057c0be86a1034224fc66d841716b10686a28888123d105f627c8469094a1b1428187e30f9e19943ef84e907920f2c237845b02fa24fca2288fd075a517c3f8417d87fe0b9420b83cb1f8a392c9ff8f9c800b0014007c71f0fc64ca2002c8f905ca0f240d0825d0832137c26580050c564ec2002c2190d8a140c3f188230f9e0f2412e83cb0c9e05f4002800f045a08c4427884d1096057c3e2913723d2055438887150f4a1e7c59e883d082e3cac76683171ea105f636282190a061f8c411864b0c2e185432787df0faa1f3c1df81e50d3e153c0f491e902fa00cc21f91f7125a250425884af026e106c88e8154887f00cc2a7813b203a1c443d287c30fda11942e98b3d226d07a61df81e102be056449689410962448c232841b2415079636282190a061f8c411864f0c961f7c3ea87cf0fce13a40f2860b087e06040f4815f08f5182e10c86c50a061f7c274817d0f8a07a423dd321128107968fb89410cca12c40f287f4887f00cc30a87e30f9e1f9c1df83cb0276407438887150f4a1f0c3cf941708ca20f433291370fea015459e8cc908421b8220cc2190d8a13e41e49449113a057c8f48071094a069628187e31046481432741a184321b1427483bf0792140c3f187df104606843ea8b6b03022234424815703c207a40af815909be132c4848905121611ec3329123096218943f8841b0c16192c327854f08ca185c90541a184321b1427482e5077e1ddc0d0860b034a0574316831301b647c40be864b046204e429b82790aaa014c019901d0e223fbc84687ed0a064afc42387df0baa0ea20d2c6c50342182c3e7821905ca0efc446884909be132c281890512161f843da81a5027600cc0aa87110e2a1c5c3e1879f1036119489b91652446154c63e86171c4e106421f460b8c16185432541a584321b1428187df0faa0f241e5817d0f8a055c0f08909224611fc23d84171206) (ReplayFast.packedGroup 6 0xde4013829d0a5e1474295852507260e5412e888711ea239415e88d1041a247436087bd28c212ac9a588eb0196237c03890428033080c00c802704aa08f41bc8239046a216c1f488c910ba2344428832b11de055c5b680712695216e297851d0a561494464885b272d215e11e8355073d214611c8235066e42b22fac2771f9d080e013825511920086010885106aa0e6c11e4021847a0de4101833911a205a447783550d9a17d444383b704221e4c3f384d3270223a200cc02704aa08f41bc829d0a5e08e411a88c924ba2384430801904060ce415f82bd11a205a44778355044a049c2fa93350c56221c33482110ade4ce200cc8c3046a08e4013829d004208cc292801921ca42b49a988670c4a217c04c885701023062430c2350472009c12a88c9053a149442d886710ba42b49a98625057a217e11e88ef06f208cc11a812b1a7e15bc99d88d090bb08d411c802704aa232492e88e110b6219c0af823d06f20cdc46888ef042e4d2c31582792671216e11c8235066a43923b9c1390c121dca428c027053a08e411a8525046e2142101c35504052166133860290ab394c6a68d3684070014013829d047a0afc29782390a3a08d419e834707360e8c31c93af0666080c648485384ce19a2391c2170e452146195935303ee1abc1bb45e78bce110a427cdc304ee376a3f8c1fb242117d611c8235067e17d43f8484d89aa12921ddc6c7077501fe316807e85cf0de4173484b8d924622423c0fb22851fc696e823c85b306bc16c47af843e257212dc4f104b509660b682588f1b1b4c77a477b872a36023afc005053a009c87d471d87564cb22b2c2190ac917962f293f889db13b438e4751845e1d7a397c3ab239d1a7e13d87ae8d1f08349db46358d9a036a2fac6af0665179e267843286ab1a7c26a88e8853f48746e7423d847a138414f4353821a1d42152c3130fc50a7e14f823d09ae4fb4002823d0a5e1474295852509ae130c6198634854344e483b82a6853f0a7c11c8237047a43ac2fa429f91d2221c1098239046e08f487588cd03320a941a98239046e08f487588cd046639bc1aa8027046a396414f82a10bce232446884e9004e0eb411c82350da644e43c9878b03d61e343f845e7908e009a1a9c00511d2221c1098239046e08f487588cd03320a94297851d0a5608d429283530bce13749f688db18663714764843b1d85179e264823c86a7009c1a98239046a497447088d1115244e413b87930ef64fbc4774353908e2322152c239046e08f48758027053a08d446888e911520af415f85e70da63a9c1db872f04aa1e2c6ac88c90ec2497415283531226237a1f4c027053a0af211ec23d0d1e1354443423d87d2009c14e823511a223d445488cd11d21b1c1bf821f22721e3c3c9878b0e3e212c15e823d1d890d4e0108525081a0fea11ec1190ec2009c11c8021046608d4292823704aa232492e823d1cca1cbc15282771ab2237c77d8c01122508f611c8235004e0954464925d11c223a4274852f04661474295852505420ea4312862b06660cb4478815702d21dec19b886706a6230c0c08e6f047a021c422478d8c4a4ed2347c8f507d206ec44782390466234446686c7123a199c3c9878b0f1a1cb43be881922e643cc34782f10612230a3bdc027075a08e411a8255053e232492e91c311c2219c276877a9097009c14e82be87d323d411c823706de06ac1f488869093124427247b5807a48ca1f4c3e9071623421f4c0270f6a0fa4423c25511510fa611a82331cb208e475882371d4e0dbc0d583710cc609741a488d111ca221c1088cdf07d2425c01d82ef0a8a426c85a47b5919208e411a823706e20dbc35793768f67057c3bcc6c522211cbe1198235046e3a9c13a8e64804f009c474869fa3422342335d2d9073519a636b86028c6b37e446d460b81f645c2014c217005117d646885e7910e0df446645d3847208d411b81f703f23cba013c4d1117a009c46d445b9b8636fc13a8d16858b07fc15c402788b60b1401343bb86fe0eea013c52b1c0a009c2b6c42f1bf1116e29582c5004e10bc15d8df927da04ac26284db08b615b447685bb11e915b6119851d046a14946ab8ebd0a5b197c2cb445b8a56009c21788b3116a116c7e142c5822e17b4162425d836e0972294c5e70571148e3669170889b0f6c3db87cd089a1a8498a42d985b20dda28dc6cb01b512be002812b1ddd0c4e3bb91f50625000e30480030c3d12b62e7802888f7488c62b913688df0aa415f445d9a4e50e48a8445b916222dc2dd88ba889318d42b64151808204ec0a883d487d31b1c8b583b687c7001433c867d27210f766b78d730c1a36d21e5cfcd0c1a3d021e4c2130422083c4cd425d847208dc33f8376805705c4320934e80531b4493d4023804636142028f7a8047100c2008d8c8037150c1ea400584ba00a40ba83ff0046006c1ee8005079201c46c9865f0796100c7a94029800a00ac01180290036125c46b43dd813e00141e48d930cbe35ea1e5c3c91eb50b1e0408d7a84bb001424d8868834718e4198414984a6391a04dc21727cd003e1f1845d21650016a2580050906003c471407f8b06444a002c07f08fe146c291859b07ba0f2403f83cb27fa00140a484dd0bde09747dc86cb001e1324011801b0346026c22d8d930fc61f7c437885b1246240c490891f1046)) (q (ReplayFast.packedGroup 6 0x403418082fd0a9222f412881f503fa076c46380d30d661aac27884f509e61a5c2728435040e05d425283ff08864a2430288650036150c3cc87a30f3e1c6440483a118ee055435b8bdd17fe32bc633805528351ade0e28c0d1dc2302a1d0c0d3184230c46028c34840f13cc0fa81fd03b613c435586b30d2e139421a88c709ea081c25283ff08864a241d08604840f13cc0fa81fd03b613c435586b30d2e139435c8207093243a40988443251222c2302ccc50c0a30e21d0c86500361e743ff86b718422fdc1d08c348d6f034c35b4865995a30946018cdd1672335a35bcc77074918166458d111822384c639425187820f0c66340d384a2034c30286b7266233e235bc56f0c0a034c12882e50d72081c35581f50c060b041249347026118166178d0705f23142254c43d2425093e26f83a281a7093c0698c55198a0bcc61c424f81a6093c62382f91841093e06982f505ee304a09ec68d2051034e127813d19160b9480680d3049e12a461780390c0a33e46868c7317e633841e3813b045e02ac44f912f10791816172905e89530b9482f86b303fa034c1ba824f19f2141c12882e51a1a30446398bf319c20f1c024883d10ca34443cc8c631fde490c13c91c90c0a0c3416e40d38d6e093c0fa81fd0952076c4688cf901a630ba0a8c5392515034e254828305ca442460880d320be2fca069c1c5113e00e40568d0d02760f1c6708539087220f420387990f460544370870501a6220a35bccc5049f30bc17b824f17fe12a61728248849f234461782f71976181c1e38cf90a6e141c1278c67045e12a43f68799195a20fc66044a98b4e3302127cc2f05ee32b44688c2f05ee4a2465880ad007233e429b82e52516093c82f8bdc849f227c3cc8251095230bc17b8cbb02760f1c17286e1045a318418b82a9049d12a609e8c7905ee306a1d0c5430d1a10f4164941f182d09466558251191e0bdc6174251995622844688cab114204f463a8ca31956324c65483a119f2141c30383c705ca09445fd883f0f32490c632835b1fd6005400b8c0e87431adc3558661195604f463a83a1114232a4341851719f2141c6518607078e30bc64984e1095210d480f8799248631941ad9021004a0a62254c13b0a6e141c30383c7178213c427384f309ee10ac64c85a5086e407c3cc879d0f861fb43ff94171256225c499892f0b7a12a432394548743145c67c8c2f1952324c1d081d909be2fec6498ca9195633e429b85070d6e1aac33084f31946181c1e384f70856375c64c92490b4a1e8439c89370c3224ca1d0c50709e604f463a8ca31956181c1e382e509e2139421a901f0f32490c1d08c649143310c17c8c1c827b04f417582e9187104f661782f1198a30bc1788cab058622849a38c2f05e22fcc01988d719f20bc4161823105ca13d427984f70492338460888a30782101c21e924f2556145428b8013002a10cc1fe8cf11a1a33a405685a50279235e99882c3114123565f98ce1080633a2468c2e520192336009907091930bc4882406180c243a424d809e918f231c020803717a1231e612803317c1230e2b0859887a301040aa90a507a122f627a84f70816504a45dc6210a1e427a45bc2f1252d22d624b8499068922ce90d833e874b407c02083a491630ae415e487f842e21fa1dcc21f0c560ee2150c1050bb20a82454c01d0139229e24c859c9147321c1788d109143228461c8c1305de306a450cc3f19160bb462a489f80a601545f1489d80262f1244dc33106660cd4170489993aa269c1bf89a8912b005400e80c30132062c8a04891808a469a447c1d301452236304853d0d1a169c31088151ff64234938488b88824c4a443d13f1e5219ea440c3fb1b2521fe0af92ac90fb0064454487980d64b2243bc0e325f521d611081f703b621ce06e80e302c921be438900526e51ea63d483e688cf04ec233486b83fa4ae2434c6730d2d1d9e3b3882a90cf1b3431a862d2631219617e92e31fd5218e10a808321562da22b1c563236d19de3658219010e50da1dcc9930771001600286768c77001431d41b1800a06c212bc00504ad2186002918e90bf00147b04633800a18ca42ec00522b1216e0028f6e90af00149c84851800a395a420c00527c1203e00293c08f63001494d466d800a2102298c00525a114be0029202834f00140d341a9800a06a2295c00523e5147600290e68957001484a40f3800a03ca1f4c0051fc905960028164805b001401643df800a14c21aac15f26d1097611c8233046a097473182ed1d6d097611c8233046a0be49924203847208cc11a8e0f1c01072621d843d1d99006600c83e88043102c2cc40198032080c08c81c9119a008462f823d06f2009c14e82bf11a20d5442b88870dae099c10883b50f1e1e4c3c587770f121d848fc911f11c2237c27a891326f6097433984730d79097620a88e50cda203a0e4c23d06f2009c1c9839504ba221c47a88e511a2084448e9461212e066c3c9878b0e5a1e243b081c920d6447c01c87b0840708f41bc88d106aa0e8c4438211076a1e4c3f384d311d21b4c97040219192008411a823911924974470885b10a223bc10188cd0c56057c1728019047a0de40138239046608d41aa8857110e2344341820d03323984366933b26960edc13d80770f1e1e4c72a8e630f9e47fc30483df226d080e315815f047a) (ReplayFast.packedGroup 6 0x11cc103447988aa0c12035c06b08f1264e11081da92bb3de47c284011f0124e688081548047008c49c8f7492ab40246fc4953817203a222cc60908b1254611e894d8dae252e42d86969293145413949478ad251324a2c0b92725250e36a8696928309cc43083e901a524fe2408d26927b07540e780d2927705cc06949399f06101c6c3493784423fe2483c9071f1124d67c08d8908063de2319c63307c124ce0b28864926314ec66a9266831714e4977418583160614351492f831624b60c280d29257014c2aa9268831b061c0c680d292531a8c076492790c2034a492c12d024e034a491c1f903fe050a490c0051205247e4de89b91386271c0b189c892230314069490f8372034a486c13f02e50a6e28f829a9217151401f91ea92134954a0d86fc920f0be471b490589e20b7a481c5af0865187e92d861e9203169c8c148ff8936028247ec2550d8e23ee53e83bc91bb095446e48f9963e2c2458c8ab102c62b6a47ac3af07c6081a478cac914022adc3de8ac287732c1c5848aff15d20ee458148ef836623b60d7802c88f311e48d148eb818a10c2474c16d0285239e0f8916091cb0ec40b480d291c7088c27347ad8432021c3d648e19226157c99b48df844a042c06948dd84fe27e482b48db866a432a46bc483005520c686c844290331d7c15c473385523ca2348c06900ca034a02cc543007a18241e18139203e0e6417888bd0f321e7c106908f037a423440492eb059e18840ae86670d821a4441888192836016439948d58a6e3fa2468c54718b923262a1910e918f0bc497548bd8fb2429400d48b1822e429a451c6cb01b6404c5b548a1960a2bec2dd8b0890f30be46b0400b801621e244fc00b234d224600588908ac7002c2b148958016225244bc00b26bd220e005943490cb002c73a47f98016402a35ec00b167d1ae60058c2288ab002c22a45eb801617aa35bc00b21c11ace00592b68d47002c9e2465b8016474230fc00b225114ce00593948a0f002c96344f780164b5227ac00b215113ce0058c9089e3002c8bf44e780164762255c00b0a6511b6005918080bb002c02e42b780160ada223c00b21991116005901a8837002c32d43e1801612aa104c00b20a5081e00586bc81a7002c1044061801621e41fc400b8016334c1038c4b19f1002e27b84f50016081c1ff916d19a60f0406984f109e6339461780411a0e150c67b8607027611142528645244e187c62888151036011c2a487c30f4201849979361282e40bc63083e1086a08b43f6842d083633b2222cc2f19ee04ec0058d070c0e334c2a18041040e0ffc1e080d309e613dc0ba849b105e0e940a98c51086a1c4402385490f8601849b6859b282e3184215854d045a4e24676420799a6081c005841119f214e493f8ce5179201c406984e7185e010435b83d51a0e33dc3cc87a30f3e181c09d87a50f861c644048465282e055469e846d033608340c0871b0faa1bc48358059088e1fe2103c4f109ea11142528175040d11163228c2f19a6034c68393ff0c0e33da0fec2550d45002e0058c51194207f46698507088a13c427a83ff080e100c2528cf902ea22f446a8ce7105e309a283c03501a6191432f8cf90a0e09ec203924a8d572adc8778ac283fb2f843558bcd01a607f43d1874720662fba355cbe90d56002c06986b319f2334c62883a1880e0e82359cc5119a622f4359840319c91ade069910b19ed1ace0698d0126461e8c3a38cd88d5733b427984f72529181610c93da89ff14642cb444581a635821d0c27b24ad023601a827501190e662a188c88017002c650420781a630bc6838cf70732334a0a8c2ff2019002e6698207185e33e406986b30d5613c427984f70082002c128869702a210d483c84e503760e840aa87150f3e20f45f7843717c90e8609d8cef086e34220a8c207185e002c683815103ea31da0a8ccf90a7230bc0208251205e1e7c40487a30e321e6484680d302aa05446608d090c0e340c1678c8703eb0bf4124415199ee1e7c4048ee1196d002e1038cf90a7230bc069800b179a49dc6088c0d1816101c41e8ae50f3e05d44048ee117fe0c040fa400b840e30bc02083c119f20e843cc87a30e32002c20a9289088a227c0a88c6f1a1204eca0d4151840e33e41e083a10f32111444f879f10121e8c38c8539185e010427f815118da32ec0e2924489ff034c09d8155283606ec0e28c6722120c0469e84618d060e8a222c50717e62fb45f78bd50c0e490a1d0c83d03fb20fc5f7400b840e30bc67c800b02a204ec180853900820f0428380d309ea13dc0aa8153041a06f40fe8bf317722fbc5f28607107e1694a0c87990fda1a24342822d1202111447f41fd860220f4020813b0782227c3cc941b01a6054c0ba8155037607d46788c73015a1b849418231191507d620380d30c0e0e849ff41518602081c67c8c2f01a634345f6883d0f323fbc846924f255622cc28a8013061a29a49758c61165e320a005c04101a61acc35584f103ea07f427981db0d2e0544272889f080e20f421a87990f461c643828461038a0554005942488c31f0c7ff85390082141c0698bc3198232c46628cbb09fe02b42d286070276506480e941726c211849ff81530d821a1410681bd045a11162228be282a32f745f98bed17ca2fe48528150874319141a3425186020922103d05b0cbe))) (q (q (ReplayFast.packedGroup 6 0x356469b8af30d8a2be2037c87d057601bc1d1839d04460ebc0d58497068e0cfc04b849f02d2239449292b50a0e041c246829508264cc42ff86010b1e162c0258bc317c618f479488311d2d0a5643e840b17de31d4823851505b2092c601406f86020bec656849718da163c2c5840b093218042ff887d05760d141d88d6f025a049c14a8327003a05bc037831f1282305a193c1270762244c30085ff10fa0aec8a48d110d5e272419384769adf0d141d886010bfe21f40258c8116da35bc0378507063e305a6b7cb6d19020d142b7887d0576452454087d70d5e35bc41884df171535be5b68345150218946b78f291bf22714575933b162535be5b6834515021abc6408b8b044623a40984d11825a21f45e18cf1073d336e1a28c8116da500454086af171531b6656849710fa0aec5fe9047082621c4688849910e20d1454081ff16da05bc63692b10176147c8d283fc995b1044656460595e62bbc57b8605138132be4e28b0d02be35ca656c09710fa04bc0948091012a125c1a283b102560aec5fe8cad08863ca48238c5d063a336c0694c5d9502137c62e4cad868a0ec4094812b025e01c443e82bb1ade453418e851f01a612e465788eb195a00b26b7c3010a962ff417d887d1502055c6b786dd0a62180a6b7c3010a960bec43e85311add35ce4e2872315d535be30186bf1ab334dc57991dd138134de8d08d369a9b07fc6788b6c9a6f1c8c4e54d11891a11cca054d0d9ef638e47c783991e49342629b892a9a0f361413c8ec09083094c62f812d124a21045f24d03a0e200744904d01844e04c267cc09f11de063267bc1f701920fa2678c0dd01c6339a677c225091a2fba676c36b19d305041714ce787620fa401680d302820cca672c49309c923ae0d888ea99c3301466fcb6d21d933760ae872297df320483a908917dd336e0628caf005924ee02e893a99af0e8c1cf82d11795050e0a181a899ab1b347564cd3802633140054cc990822db2663d071002633143484c118762004c0b78cc50656141c6084cc5a63a3202660c4df060e0e8a65dc4d1094932de75c8e7704ee3d5a427c84f1b7d32c695d8ce3188132be43081af073d32b6064886103660e7a655c15f26950a8612a82a0995331944724ca39f9e101c7d44ca19932328413c8ec11c223ac497c8eca99433dec7c78f2525f238e264ccd911b0a34b497c8d689927002c5478060992338441cc8eb0991f36446c28d7505fa34b41cc8d688cb7420432d46bb8d5a1aec30147498aaa1d245344c8ba0de0d12643c063081a4eca5fec6a717f9320e198833305fa0d1a63acc8120ea31d40984c7984aa485263bc40d18b531d6005910318e7147c1fe4c71873e0e8c168837698df0cc4a1d83328317010c2aa8277031511661e18f791df23e1471b8f8920fa11647914c6d83ee2e2c06e80e318cd113e17f844e98cf0fa40b28344925709e44954c43a53a310a632c08f034e318e477839e919b092c7f8851511993186972923688b3169c22c4c5d83ee2e2a62bc4b70865315606281b108653146a05834693ab242c727447798a20e7a193c0bd13aa249423b832698a302f407180e7039a41a4492852708ee0fa461949d583ee06bc0db806f005a039483c4327924a0ddc19389d498973b3c21b8ed897ff0e8c1cf82fb17fd311e1fd83f5277611049bd4c43a65e0fa454048e991d206a261fc3b107be18fc278935298732d2c8d08b42966716c41034417a0ae2ccc28d41fd882e07f25fbc0c300592fce320817106620bf492e4b999f223df471d83991e4d279e7be8d8f080e3e321b1c3f507ee145492f4295852a0ec41b1836117ed1ae65cc808713ce278c42189d8852b0ec414a86b90b622fca197c2ff06020cba61ac01322910db61b687f0986715743214c3184d200b24d8c899136130be36b8696984f13c41844c2597462d449fa8a3497332dbc8d08b9898470e7c9df83a29843030c98b4c1d8c4a4a4a16ec35b05ba149c8da4c1b8c7e0cca60bcbc3073d08060f9820103252e2e1d18b8b073d304e06182989283088c0e680e30a0e25025f1d149005a2f8c16c4c1198020e8a607c58911ea0f841cf4c0d8d92193a605cd711e72100c7994c0581ca037c4284bb986ee19e45dc4c03809606a2600c2d1073d050e17d814297870ebc1038209178527263578c008973272435c436586ca12e47014b8b85f60dda3bccb8b148a1de21b1c5b106c530062da863e97ff19fc9a24bfb8d4603c20b9c01d02e52fde0698bf38642081a5f7c00b07f90d8e1b18294889f0ddc1cf406b80d6113c0694bed8a2a4d4a5f4c00b07f52f96348826c97c71abc1af833297c311fc1fe4b6b8d262daa121c53b04852f76357835f065d2f561cf826707352f4600583f69527038c4a04a8f97a2104a540c33106660bec1a3419f833e0e7a4fbca81152627dc5474bd189164f3a5e6c6d50a6525267f8824b002625225e5c33522a52f2618f8206978b08a41a2831d01a52f0e33c83de978301249814bb98cfa0f7a5b5c695040d075e0eb8b598a0a08a259fc1d901452c668ea846a8c7f18fc31e83de95b70a7401383b3051a0d840b280d2956316bc1034a7d851e0f7a4fcc517236905ce012817293ab081c1bb84f10c8527261b080d2938f11dc0b949bd83f207fc0a1875e9373195c32e820693534ac428b9058934f) (ReplayFast.packedGroup 6 0xc1a2dacaf7139e337456c44c3811204ac03582bb098513bea0481248987025c5a98a57079b2ab45758b1315a231e44e2408980d621f415d86d90caa17fc2c6858901120ec42998639187e217c60785af09be088c31c83b110fa0f3466381a3182235321e6c071025645346fc91c3040b245c657408981121374044865510fa217c34185890b2617fc2b7864505ca01ac15d87f903e60814a1384c309420804038812b0799130e4d386830c8a0aec038812b265e0f3426184872482244c2168940879b02c485b81b7154e0f34311881d0e8e33649828c52811319542c485930bfe1b64035887d0576022411384a1090e194c47a839f09b213140ec85b5026241d4a0080f5020e1fe421686631bf2295c5568b1515d62b445858b0d0d8e13ba2dac4d903b217fc15d85ef023249049978913052610b46fc85b4811319542ff86d910fa194c47a839f09be02222dac1bb05ca2454962830708aa03f405880d70e0a1c0c402874519b2314c61e90852059022624086550db217fc43e865311ea0e7c24d86550b26088c36c85ff10fa194c47a858900d60aec2da86e51226132c04446e587f62fbc66980cb246a03f22dac1bb0bfe0aec48a932f258a0c1c149845501fa02c467e81e318d506de5748a5515562c0c46e8ace80bf0aec09781291d224cbc962891300be24ec25c81b7085a16d232ac06b07eb1b649f28602811304348778aa915ba2bb457887b915d501ae1fa84830dca0fd40c8808900d619541cd833f075e19d447c89c90ade4cc427a8625063630a455b8ac727a62802601cae9160e4f4c50349c9892a1b5c30190811e3e364c75f46558dca0fd40c8806b04ce0c0419a88f90caa20ec61989c897c715bc15d82d916432bcc5578a5f15aa2c94433c25510cd27265b589a7a54e41d2223cc5f088d23e624c83f48dcb126c1fac8f9068e120403584dd00d61b5c43e88f9067a02241cd8675068e14cc2ef856d2102125c1fa84d30dc92506038812b125b37e465746e5a16e3afc26489190dca364a47cc06b04ce23e41a283b1011224b43208b6a925b069436b86030ade0d141d8887d10b6124448fca450bb923e603582670dae197c301484d95ee284c36990bc8cab214c03545dd840e18942adc605267208268d08b2482c72b0c8d08ab6824b2ba48778b0281131384035c089092a01aa037c51f0a4e190c104406b8112120c037808900d649f41d1833b066a21f41cf83af0ab606240b1822505763afc2ee88f9024a032c492819502862bcc50786c72335049664081248bbb4dec220908a82c70e7c24182bb02c60ebc112937b1226422c95a8cd307f606dc28f906482c70b645818aaf15aa2c6c0b18b168ab70894094809318ca24b2035c4df00d5050e877814280d7022424a806a87ef0b645818af3155e297c56a8b2504aa160c43342d9a3422b345748af714a6385455441fd839a2492035c1fd011206240c8822500de0b641ce833f075e06ac273806b124a041c2658e8f216d0b6643e830103b2074409241fd893602220a1caef0ab62b32086cb0f155e297c56a8b1703fa2c82044c08909a20432092c1310096050a086c10d074601bc15d81250caa0d12092c4810249067e8d08d371396057456a412590fa04341cf856d05b201bc9f18ebf27ba3c7c6c9410d89be0226086819f068a0d1c17d830105b201bc426812508fa089c43e82bb023212fc2ee80cb277641e41fb88e91b26452498d908326ba022448f89c481133694625832704ea02245318e6114b5247e52b8087195d23a65848ae9140e518458045dd990204c402588e8824b1b741a283b120864dec48985e1024a17748e389a6909b01bc0cf8345068e0aec32ac4a50c82502c438938c8bbb0aec9bd89131e5221c45ff8cdb20ca4eec28f83fa821b067c1a3834505b201bc426864128160aec438884d02e2190411183b1198e15842ef86030dba4d3a035c223076221f415d810d26f6244ca00887119a607340358cf0899f0c9c8d089cb010e297a193c9c1010e294a0cfc87d099e0e7c2b686d90576180c0cf93a917fe33920cfc87d099e0e7c2b686d90c06177c82390810cae08241d782d900de0aec64083271716089c794819e899f0b64037865f099d156e554816315d9133e11186d90576180c84086bb0bba177c663832704a207346498d93233a2952193cc810262324ca178d93064d0b66267834705f60d1416c806f265e04ac15d84431e52137c1cf8bff0caa411c5fe855b06ee317436e81f710e24d3a32ac2bb229e4db492e84332806244a267c6d905b201bc997812b0576197c2218f290ab6133c5ff455b8c06420496642d980de4cbc094812f05760b641d1839f05f60ebc32a83450ab605c492e84b9229e21c473f8bff1226180c21686dd033d156e997812b00e2129465786dd097e37e421691c70862420427b85170ab5195616c83a300de0cdc240839f075e4b14094812f127606dc672456d8db217fc32a88f485b304a4097806f05b20d141d8884d02e212360e880d285b3120416c429581a6055c14a42d98cae197c36c806f265e04ac0388caf08ee244c16c8337073a08242b642d980de1b6432f8477122601c415d833d0726124c47c82d9123e1b1456991dc88ef316c30143279bf22bea16ccaaf162e17645938af3155e297c58d8ad515c61b1c12a9382852b)) (q (ReplayFast.packedGroup 6 0x247a0cfc12b088610440cf408980de01ac43e808903a233840fe82250576405c31141fd844a09245b6819283a3022403581d10252089443e82bb02d213bc0f6caa30cd10226037808909ba093a044c44f00be01bc03582bb011209244668b6d17fa2d4c54083cc8113113c03582bb194a34fc43881ed0dae180c2ef8cc7025a02220f6c2bb00d601bc22781ed1a7e32941d1839d044606ac8238cc70a3e18cc95881fd06460dda319c2bb1a7e21c4044c413011107b669f826d04de188c00e801f0a3e14840f68223052e0b7c266c66b0745113e037806b057604ac82f844f0b6a19a473f84cc8b6b01bc12741d180de417c03582bb03a1133636b90810cd2213c21a8119088632dc266803d0b6a4b3498487a28b6b50b49fb444f80de417c03582bb089e1b5c3018e7f16a9113e035806f025204ac097807105760e8c1ce84e7089e05c440e444fa0be074690b8b5480bf01bc0358655201a017c4e4806f0caa17fc43e81d10bfe21f41ce83e30ff1017e32a806b00de126c02f41d190be1fe202fc5890b2616342ff86d910fa0aec962805f0c7230fc47a8aca80bf017c0e883af073a138c1cd41d18b264b14094812f0bfe21f426e844e80bf32742c992c5025204bc2c4858d0bfe21f4227885f0c660f8431b893b00be07441cd444f8db20e8c1ce81ab11ea18dc49d432d95d22aac4e18afd042e447c83b83b481132d4c9c38afa80df01bc0358089065a15bc5318a530d9a0aec52583b70f1e1e2c41187612446296c06d8a4f122e0fce1298871223e244c52c42599bf2110c52b420594b6245c527406f84b20814044832d00de01ac43e83f319c20ec42ff8cbb0c822dac3c443f3840a1344044832d00de2f8a12cc20501120cb4037936d00d621f415d812f025604a48a7844307e6096448b94031226113c25cc8e5018a14ba227d32f0867131c21943f381120cb403782050256110c0cf8093011e04a443e81b707e6120c0a143f389ae13641cf41b7875e33e20a1c2bb0ade01c40db94031226050c590419f857604bc038936d0c0217fc2b7932f09be113c0cf84d709820e7c21983af12260fcc47092b508e6027c1b287f0833f16d40cf8b21159a228c4e0444f89a2113a102c32d00d60aec102822509721ae480b8803a18a504235cd05b19bd12e6102822501120cb4037936d0ade01ac43e82bb025604a48a7808f012612e44729151034e23ac3128df915d62c4c9e98a0889730aec095856f05af2d4c5568aeb1626219c568420580de0cb4044806b0576081416b83b1097215846638227025a2d4c35c8d7a89730aec0358089065a08144e782d6891b18ac58642d7a18a269c2a49410840b01c4095914f16a6042610283cc80df0cb4035848d00de23e421a858b10fa17fc15d86010b1e30fc2d083ff1006452400981091fea137415d887d199210d461f85270b420ec418682e50bde137c1cf82d117ba0b5c09684b9100a229456cc53f16ce1702452ce771dda3c5c7aa8541166a40b2402cf5918fe39f2401c5ef100a3af4474853f0b82200c3d08825114a34ea47cc06f07621234196858b00d60aec4e78cc7044e23e24e7d411100b416c17f8b6d065501be4e784dd0112273c196848d00d611fc03742d7990220c41bb406f8576162c2c7860110fa102c489806f20b63fd46408443002a3ca4490880480df21f426f839f00de0f7c16b8cc0939f0aec19690c5091a163c044806b0932269a4e4cc5f17ae09d462049a7879a2d4c82c941091d3421c6bb448d88220cb2227c19f0c090cb6246832d10a601ac22784d128122ba45848b030f7a137c503444f891a1344196887d089e214c097812909de01ac04484a50f134dfc26f839e891b0cb42278853011201ac24689c9134e50245748b0715f61b341db87930f122ba44e182171612135450384bf160223a484b843b20d52726429816911b62ff466b49a7a8123afa246c44f10a601ac43e82bb00e204bc095812909de123436e881d122e39fc30144ef812632a2246c129025e0cb422788530762022403584a526fe05c4246839e865b13bc227806b0576104c438832d1a7e1244a0a432d85fe2ff419644ef889e04bc094887d012a024427788530dca0aec03583b101a6269c4e48323198127265fe84df18020cb24d3cbc705fe2ff45f644ef812e04ac038806b08fe2072261cd3f1459113e03580890986113c4d3849509dd269e15d940915d229545558b07159e31e44e146239a7e32941368be500263312277c44f098601ac277444f8932124403582bb0986104c43880890c46214ca0a8d3f09be411c4d380cb1352113c0ca89c9171e273c5938af32532283a4e7d0ef20e628124e4caf721de2c924d3c2bb1902110c794844e8c471244261841305760224a0a83cd10a601ac15d88710986505469f904711f22d4c093862291f304b45a990b68c4704c402489a9198a076422744c38c46130c35d81870126023c094812f10fa034c67c8c65034e2f5433446238986022415d862309a20fda46ecae9159e33744e146238c4601ac038812b08fa20765a98cae8c47022426182bb07ed130e43e8091012a130c42986e5011204a4095812f00d60aec311904708863ca4402c4df089d188e21a83ff012e0b94402847f0c45201665880b08c47024404a86e5012e188a372c86118c5188e49d80d3027e) (q (ReplayFast.packedGroup 6 0xe2c4d241d196062abc4e58b1b162e085c0b741438902050a0d4c761223d039e11180e70261068624084970352050c48991a115d20c9c57781a115d9071e584838b140d050e24b86d90d76050a0d4c2bb00e2071c48991a115d227045548aef15da08640b7c15f020a0604226871a8287411c32d40e587120e1c50a40c9964e0e245614089a08e1a5a02fc3b118be095456a40058112001452980c90ade039453186cd03521e3c411805f0c9e18ac52d90ef0912297a02fc00514a6039453181a90f161d840a1877d0f1e208c36680c90ade017c1a292230762296c32781710c82497434e8c6f058629441ab81950332249497e40e58cbe032600280c900be0394a028a54829b210c52940e5893203240028a5300be26cc10b83b50f161d843be814301ca298c1a286cd029a29540118e6114b6190423a925d18de0b0c528905514ba05bc25f8a5e82df00145298217076a1e4c3f39326829b00144d98a530922417452f40e5800a26cc07281098926297a072c00520ba294a064c089032201c40028a5313660324391815f21de037e52d848714bd03260028a531366085c1da878b0ec2050c3be805f14c60d14366934b22ba055c0f08a5b0c82497463782c314a20d5c3318667185e2992002c0050113017c7a5406f9f0e378421e8f78800b01bc02f82bb029a0014064800500de037c044814d02120cd424a848301ca05a41d886010bfe15bc02f816f0d5e1adc49292fb126a2c1c601862b15fd05be617893502dd03960b483b10c0217fc112855f0b360744320925d10d613d400580e483a3157c5f78be9039e311a0b7c3b9157104260378089000a0aec24a83f681cb089460a937b21164ad49d284bb21c60dac8cc40df800a0534037805f0576037c12988711226008c0fe40df811205d40a6806f00be0aec5b0940505420cfc1248ff1049640940b48c81208e2ff400b851906ea226a044c005029a01bc02f82bb011203261298871122624d40fe408980de0014044936d10760d141d88347029a017c06480df09ea039426984bf22d21a02072cebf099e3622064c347068a21f482d854916da18fc645408980de0d1c1728345000a053402f810916c22fcc17e940515fe022457489c30c56057c36683b726761c8c3c78d070af609e43bb8ecb1c223ac43048bbe800b01bc0b7800509320aec862914900263fd402f8e07068d00160b7814d00de001482d8b6d1902126402f8ff510ee40342b7834519162fcc3128491148a156a002c49905ae053403783451e2a05bc02f81d10b16163c0648347068a017c00280df86360c22002c127025a162c2c7887d09ea33c442d80051092037c0728ce683531b341db40c9868a21f45b687d707be32041a3834500be012c184887d06360b4c27a81a9005a16bc2d880c885af102c0b7c14d08260aec02f814d07fe01bc4388b6102de05d415082490496145467742a196c20bf46868c8f1a0e09e46488eca82df0aec4388345068e2fcc16b82a102de2db41fe851520b10a861a382bb10e20a8216bc345057621c443e85e107de0b5c5b6816d00924e9401642d7868e0a865fe8c8a829b01bc0a6841126da0a844898191068a4e3423e8cbb128212fc21542a1829a01bc208936d10760aec8a78129025e4c2c2af940326f62ef40c8933708e6034c1a2932f258a13d463784bb0d0217f40dc41fd960e2ba45558afd0d9a447c83b83b6829b01bc0c88347029a017c15d81fd178e0bf47c390470a2e3184102c4591f0107f60378191068e0d1402f8ea300be381a0a6c05f057621c4031840d27d23a8a037c05f057601bc19d83390942197c251848f032205344388b610492422c1b141d198be2f6413a8c44829b244c011814c838f1b6423b419f835e14ba037c65f00dd05365748aab159e2c0c1508afc80df191402f82bb00de195c24b810916c202241248ff10496409419e8b6d1902411c00b851926ce0cca084c05f0576094c438891300460cb2044d40505ca2d8417e8ca080df1b6402f82bb00de0cdc82f86031cfe3a8a037c0710db2017c24b88dd0c0631dc4ae406b921a0c2202fc05f00d6294c24a8e5a80d701bc02f8a4d14a601ac2f781191366085c1da878f0f161d840a1808914c61b3499981090409022602f808882870aec1f98a4a82131b3410b83b50f1e208c3e78e6110fe479c89b922322ba053430d930e8113294c2498e5a80bf017c112806b0212405c0a1405f821202242ff856f00be01bc035887d0576067c0a181d103fa032c42080e7032a0e8c1cd84d709e6291431286410d56071c99c884d1649071e57789c1038e28120fec2bb011201ac037805f0212067c0a181d1229221f4664900d1392320428384dd0745074643e8cc9086a40344e486010bfe0aec75e89170fae0cc4195855d26b2249465d845b07fe163c61f88e90b4200f426f84612051067e02f806b00de02248068109139218042ff856f0576050ca088561198e082c113822307460e6c27986750c8217720a1c10900de0224806806b0576200a084c0890ade017c037806b057604bc0958129229e042404b883b033e0b5c26e806b025e04a415d914f012e20ec0cf8093011e21f41d1839d0dca13641d78ff90285067e472935921c9042604482bb229e017c09580710c0217fc2b7806b16a604240cf83b10b6a245c26b869309c6) (ReplayFast.packedGroup 6 0x17c239810780be0434015800505762bcc1128499020e400416c410786f221f4094808f012612bc0db923f1409041657b862b159a192c12a934c81932bdc06d8acc80bf0014064805f234213840d040c9820a17fc2b7810d00560894002837910fa0aec0b7805f020e17f4257900123422abc5928ad501922c5a083d1a102fd04160028195020a46840d04105832a017c0158225000a0aec08291a1076205a4561837b15c643040d584e7204a141c083812917ea46720cac85300bd05fe5818e8d141e2c9427982110d9a160c3128db88193095431a8767223d017e002845b000a017c8d080c880bf00ac112800506f221f415d887523422abc593805f06fe2b8c0d5892523b505be24c802a82b3284c1c58b2c82870df4910410d893600aa082c5fd000a0aec8d0837915860dec57184e3110e043203ec38b140100ae01584d300fa270401581430ade2be42498af70d821354502820d09222ba4193819480fb00ac269802b000a01f4161849105421354015407d892600ae0a1856f000a0de443e82bb020a27045548af3043200ac57c894d15d20c9c0a48af70d962e1c80a8acd15de235c1ec867680ef1ee42718aea8057041457989c1028618042ff800510fa00ac502838515ba01dc574816f0ada0d14153864102e2113a03bc9c10ade164c2c7858b15ee30745e1402b820a01dc574832715e6088c36289c104320aec55481430ade01f457b8159170e40545668aef076205c428392b5182a00aa03ec6c504320aec554817f15da197c03e417f8d8a15bc48983d9081101de111810515e613a40a1800506f221f41ff859300ee0a041a283b102e20f32082c00506f204140bf91a11d1a06a633a8c2e82ff1384082414990be30ba082c00508b6088c08281430ade00141bc887d057605fc16182d7042e0ef43c78753104646845578b0300be2c9c592808701b60e241bf83f704fe2b545618ae3065605220bfc105028618042ff856f000a21f415d82d7042e46845578b03164e021c1bf88fd15c62b541f18532820b050c002837910fa25340bf91a10286162c2c785930c0217fc002887d020a2c9c1a2837f0c822f0c571417f8286164c0fe416f84320aec554800506f21b14828838d070a01f43f18ab715ba2bb438f8913226221c47238acc8287050c0f48ae902fe0fd40e88af680fb08640a2932715de1f7c03e81a8828705bc269814302de07a400282c303da0a860f08217077a1e3c38f81c7010e06040af847d077107b626a816e83a3160c7b2416f83d205fc00282bb02de07440f682a105ae46845928aaf16063a3450786cd170e0e1c56a8ac30c824ef20f6c1d108b600120e8c1e902de05fc15d82a103a20b5c8d08b25155e2c0c3668b87010e160c56a8d7f02e207b20e8c22303d205bc0bf800505ae46845928b03164e021c2c181d1025635fa0b7c48103d20aec9f182d7042e3afc8d084cf155e2c6c0b78b1685af46844e541e9892205fc15d849703d22bdc4e08aa915e608649c082a70fbe4f2403e8761223e2bb2153caef13822bcc10c8af705762aa49c082a70fc62bb43e7891307b244da153c9c115de057c579821915ee4e0430287e30fbe1c7c3b0818104f2447a140c9c115e6086457b86cb05762aa464f83ff00ee4f24576807d223e413c3b2407d84a6095448b8acc80ef2704579821915ee1b2c15d8aa9075a234c46780050bde046457787b30c5601dc03e81e50aca18143f187df0fce185c30a86871a1215dc3e787610fea447c89b85d50f5107a624b817f2342041615d8b25155e272c0f486cd042e4f241de8b170f1617640828761054e094c12a891715a906865618387141d05fe0d0834706d62bdc4e083f315d2021c2c1817f05ae2be436084d5140a08340cad01508fa2bba0bfc1a106d62bdc1f98ae90b062704043834507620d1c57986cb04324054577864102e205fc2438a0482ff2bcc57b8ae9000a0de443e817f02b211ca0bfc22301a604a41ab4159810e08642c186cb202a06540d68af120a24a4c3f187df0c4e1c7c3a988230faa47a40bf82810c9a12c40ac92470fd10fce1b583f309222bca1f9c36b1382068457b8345068e0fcc502847715de19040b8848788e6113e15d8aa913822bdc002868f070a1f7c56e876118de094c438911f089d11de239815f043213a415d8aa9075a001434787c50fc61fac0df87cf0e6a44dc08283d9089f244c57643f386d627040d08347068a0ec41f98aef089e11ce4298af8889f088c10c800506f221f43d9807106ad0dae1b5847d089d11864e8837f137d113e0d08347000a113c429845ba34211669c28b26889f06841a38853044606841a283b1000a0de443e8357044604ac8d083f783a22c9a1f9c34502e20ec4002837910fa088c1e6c357044604a40488095124d0dae0d08347000a0a8416b82c306d613540f08217077a1e3c38f83b902be060404381c6877328341c58b1e86d71244150435786560cb664081da8657037407181cf18ce249216bc6dd10b10b0e36686c716590a860d081fda34207a615d8b25155e272c58d81e90d9a085c31583bd0f1e1e2c3e788230ec244dc63d83d9223e244c58b41e9964a272c0f48b1a8343050c0d0849315e5050e240814283a30e241c5837f1586283c8ed8ae28287050c48981a1092e0aec2498b031396021c0e841e193a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eac7968fa51f5237a477f8a8b0c0e307a14ac2c100d7216424b834500d612141bc8095012204bc0948005081a01c415f829d23aa009c31a90090fea034c18e82b90d62099c48c8b8b098a0a5231ac005057e125c1a2806b05f60254048812f0252137c26e87548bfb17f431a89ea8feb06c40b7448580d60de409587f51bf2209c24290b6904f01c4657431186222a5a3fac12b08851d5614e8027109e0e7c372828d18ce034a064cab30afe1d544138c0c80d70254048812f025208f4064806b068e0cf431c87f510b6034c1f480c700d60cf404a823d025e04a404880c9068e18e43fa882910b707dc19982a920924532414c091019204a40978095047a01ac19e87f505ce0d1c24e812b00e2034c0b884431bf20d52035c12f0252032404a8091047a01ac1a287f5061101ae11e8829005a030c0698337091601aa064c095012204bc09582570192216624b83468193001415f8129092e0d1406482671c0e0ae2064c497012a024411e8129025e20a4016800502560afc1a2885b092221646fc80c890b7110c42cc88306320c22429c51f219e14a2427c29d004e0e7c372837701a61ac418e82b8889311241f047bd8f7a0b02426c005057d21269d6884186320d7406948319da63aa484e8dc6905304fc18442e785ce4f4240fca25146120767bf8e351dee207c7bb4805a146158a401cbeb20091fd618c813f17ee034a3ebd00518e51f1615382b88f7b452c15e47b9842a1f42214c3ed08520f7a3d9ca2d152231fc56c8e848f17401487e47898c2e27145858b13271e2c320e9c2f319b107360e981cd01a51de6020910c870700b409fc13f07051d9e5d68b7f13ca32ac5d4468795862afc564938b1375184630886868ecb132436f476394aa2c1c2bf8b04889309ac22447538a7645f412047318d6e10aa392ca6b234229ca391cac70e4629b42bf8b448e47160c53a46178c2e39b454c857d153516ae2d585af083619c235cce8b117e370235bc5ab15611a7648192cd0a651a462d585af137117ae73c920d1c1917a68b692410bd20d4a15bc5eb263e0ada347cbcd0679192e3258f28839307246e346118b0618445c846878c222a1a0e3c1c715d119de8ea844e8cd7503c5f546679ac23a846b08e731d3a3a547048c7d21ba231a32dc639095d195e28f85170a4e20c232ac51f0a2e1662325d1d520110a9e2d88e71054e0a6231ac9af13de277216bc2d7138118ce5698723159a2bd4576872515dd189e4e28b1115a24b0c58744ad842e12b2311c6c122b913fe29084fe8c3722644ef46198f62115a30bca8d173a15fc5cd45099ef237842848ef88c2b4ecc2528641265518462c0857d15110c462bf83108c070b441b986af18dd17f639187791725177e5d88b81071628f22eeca3b175e0e2c5bf45d996ca253c2bf891a86ab2d0c5a48b4b06aa274a2eac6d911e916d60b4889a8af70bac44644ef887a13ba12bc23d04ad15b602088bc8acb1504a0f425d8766237a101c25d0405156e3088cec8a5f103ca01452b85fe0d6c28c85171e9e0a62223c253088d08fe116823e8a0f00dc8d744ef8b4e514a273c3ab23510676117819c89c70eac39844cf8d924492258c279267d12be9d5852a89474e6c638448fa00a21c2243cb0f23422baa23bc1d5039e2242239c8930b0911861a2845d10fa011c86a8c671905117600a909087730ee4577445996262c3c4c18b0d043a4f6a227c43512a910e66a78f6688673bac7a685a715b102fe05f88948833315c22144098866110a1fbc01511510fce370926287c739e45178f52879b4eac42e43838282034a12ac2551441016656c8ddd194e3dcc7ae8e3100b23c721b5c02503664aba188cbab16ca43bc5c04255947e095216cc31105b10d5e6128b70865708449eb93390c5629da188ca4707160df453f42d993fa27cc4fa42bb81fa309a153c36906110a8629385b11866081a140c1b109c909fe13f8d1d086e348a13fc43d0872369a12acb5714520e145c1412594322d041c58b4680ef2ba403b812483fb07f4581421390be106a0fecae911b243ba03ecac900fa2ada0f6c38322ad07860f089ca83d311844e040e581ca4e7457c41e1938227443de89a483a327044e5846121dd06b650381a196122c0c3de8ae8832b3b1474082751b1105fe22c8af282df031421641458d2241c2086c58f07bd041e3468db0820b2b0c5638c95137503265878aeb162a1ef4504405f83c22702015c3a311c60e72002c02b00be00142698a64800b00ac5298005071613544f8405f9cbe00ae015849500bd01de50383871571017e015800506f20aec02f8af3021a2bdc36580c9156e04140a28077140a0e040d48adc80ef0ec415d8aa9000a0de42fe810715da06b40d58af100ee2b720a2c2bb000a00ac02f810d15e62bdc36580c9020a2adc5548acd04aa05143b187e3223e2bb42fe92e114090516316877710460c44175864a820b2adc1bc8af907060e341d78a0503560414083c169124a264a082caf7156e2be430c8aa9020a120c57740c980be043401580c909320512064c16f0ade017c0838af915e6043457b86cb05762aa456680c904aa20a441087e70ec2106488f8a050bfa2bb20a2c48315e621f4002837902fe2814109833515d22bdc36582bb15520894577814515da400422e891282ff05a425788da82df) (ReplayFast.packedGroup 6 0x91221cc4391ea518d644c89b113be0df44eb443388663d1a18cca25063118ce2c08b28828b111c0a246279ce213da311c10b1a01186e160861583fa17f636e914a85b30b6478c414d94be053453145e984d207f22f3c55f17d10a4614882b8899f2c2c9949121099d177e22b8115229117769aa91b48bb317b42d6c117057116668bb83de8ab70aa40fe4529857207f2284c2a91891131661582a925cd128e0fe82c102160ae2247ce2f1eae3dc41cc8f1a88c30d9c0dc4449817603c21f8c48f21f90ece7b28d7b04f639e21c6c2f51e950e2614781fc86e715543f6431181760bbe15685ac85b33da41778e78857f1ec41a942578abe166212ac10b22bd081609f82e083cf0dc41b9828d11d901ae035905f05fa2f1c28b81fd008e3fd49558071190e47541c48345057e001409581e7040a124499793b3253a10bc9958bf31bf20d0426a862312ba177c2ee86c90f1108160f382bf025e04ac0028389068a01ac64381fd23aa0ecc82f82fd178e145c0238ff5255608cc30a809104ae0954102834105b211fc095800500e213242158df906221d9a102c12f0256024412b8129000a01c4272940f0362034c0ab82050bfa113c188c3111f090956095800503fa475428b825506820b6445c8e8d234211fc52284c9085637e42ec93db16f50b663bd846f26f10956095800509ca503c12a82d91549079e268806b057e04ac2218415086a04bc094800502320e241a28c8703fa47541d9829d20be0bf45e38517008e4aac119861507fe024412b8c5501a60fa406384dd06de079c28442bf871201ac16082bf08c10e260358c87178e145c0238ff520be197419b838909261ef409581fd229647540388497265e189a1c4c06b008e3fd432e87bd025619740358c8703fa0ecc5e38517008e3fd43de91d5025e125c99793b30832017216cc2d91446128c2bf831883c73de477c8f8703c6378218cc81f16be0e145ca41e79446288418c91a126de079c8de8a78840b08147c3431980e228843c691a106310da61c48b77071a289a18cd1dd0c350afe8088bfc80d701ac15ec3b303fb213415e406b83fa0d1c1a2806b01420c642698267094a19045b583450142134c25281710c820d1c1338005057e04a4703836926f20ae43d68365a17e401218cc1fd068a01ac0508005057e04bc094919506320fc4320817108fa314462180d30dbe0ac41b2820687e30de40508005057e04a425284d107e2475480285ed1a4e0ae425f8bea888b208c42543f1814204ac9978071097e10b4496431983fa0d1c1a2806b014200142ce82bf0252465418c864102e211f436f83690cce1eb41038c27200a0fc42d7854b07bd0da623e8355a71a0d1218cc1fd068e0d1403580a1025e04a4962932f094a135425f830905a20c6448741fd86aa07f436a8445066e18e403580a1000a0afc097812906d2138436243698c722daa1aac1fd0daa111431c806b0142001415f932f232a197c240869709ba1ac48e393570bd211220fec445066e01ac0508493000a0afc094812b265e01c40fe83a3005605c418c84df09960cdc32e8355200a1a4421841fd888a0cdc03580a10926001415f81290cba12040fe80630cce1a742f484c50a5214cc5f584df06d20b9c47841fd866e124c03884810cbe07f4343895d1f7a0bd43e9444580d602840978129258a4cbc19e844509c2156c1ca84c90372120449d455b80d64b140508129025e001415f8445067a099c31a8308888b0cf403580a1000a0afc094932f088a3f8c2f3444580e201ac050833d0902111400282bf23aa0de4249863705ae18cc0d6444580d602840978129258a120449d865d067a001415f932f088a156c2f3c6670f65156e03580a1000a0afc8ea833d0cba04bc09492c5090224ec222865f09261f14050849302524cbc2f382ad0f651116222855b06111f16050800500e20b5c0d68ad312ba05fc3c691dc8f671f144dc47ad8cce50e40508005057e04a499792f526e6147c63791748eab110c25a89028d8b1ac415682b10d2e21241cd469d87b20cf400282b920f60c7401582e715722b1452689bb0f5a2b0a333c27122c518fe33a8bcc8c6f0cdc03580a1000a0afc09781290256476c31b8fe31fbe4cbc97a91e30bcd18de03580a1000a0afc99791d50bce39c415689b88bcf0284094812b000a4cbc03888530bce189e2178df90c4d18d636a866f08aa111410382b90c6e0d9c49d4623973e2e744f08b6f172e188c301cb9f16de0e2c51945f596ea15fc5b94563a3da2a821c4c389070e28e2294c80507f50d5634e8df918520d52262c0a100c617a41fd84b50ac5128e16c8a230afe2892242c5f51db901ae035885888ef1b148e6429585ea4f7a12dc9071d0101ae23f841100d507a61688bc30d5e18fc14793b90a5101ae03582bd00d611740f48477239507a614a914b0dae411c5fe825b0bc610348ea8497068a01ac22e83ff03d2121c6fc844f0d722a9421684850996128a242c29d05ca381c15c8d6103f207c441881db04ee28b20f4c497052a411c5fe825b081a452c36b86bf0bc647542f7834505ca01ac22e83ff00e210d4204844309be16842d98485057207e40ff8c710c061ecc74681e925ee0ee2242c443092e0a54206806b08ba475420485b309be0ffc8a586d7068a0c3417283171c0e0e7c1a486671c82)) (q (ReplayFast.packedGroup 6 0x389470e857b1ca10aee06583b110fa0aec18483df06361ada42acf03015637ba18cc6250d5e0dc418c816b82d63be42d38f868c6f355c42a85a7177618dc6a84477a34211da446c2791da905ae7bc816b1f0d221e2bd8d5a910736746ca843b1a3521fe07781d5125121de5db8bb3226e27b23d7cdc11bf60be46de431395e61ebc5798b2505862bcc1de83130f1d0eee5898b1515c22bac4c18b0f23f60eea16dc2db120921d674e8f3d11a23932435c98d23422642426cd89038a347a1dcc17f0fa621341dc486782fe0ee48d08af9109a25fa42eca43135a29043dcc0810f71216e5ff84e490af10cc04081d0909f0f041e18f92909b02049c546358c6a02043e947dd8572248c40c43ed87da18623b9c41310e2016239fc7dd0a761cfa32dc54919451006200877285230cdc32d410f821e0a42007c3c7001d212e1118a9284bf0bc412f4849844633c23d4c3c30f5112e611284b8906308d4681477384f624c22e6c2f10ee5000e2a180028b97172c2e687ec905302ac91990b1050d209e1778206903f39e47058f528f671ecc209480390061762189c9cb06262b52402ca03156d18f6290863d26a51fd65da91a117211f5e7508d611f550e367b4838d1cf1139e07c84e68fa726744b0899506fa25a23e8d07f21fa0ae23e2c29506891ece7f1919c822b401443881148c1f183c01c803f1b81183e704803b1b7914e60e28df6875f14e485c42db875e0b6a2b3c5670c1d1ec695a8bd08f5b02c46658be68f23020481c42eb85d638dc7c482f11e451e3604087d082e705cc441478b838a0f42229c78b0825114660d8344822b114c22881151a8d0bae1748e2505ee3d02174c2e905d63942379c6f314d11dee0fc81f103b519de0ca86768ecf2d0c514838116ad1cde7e88fab080e36c2355c13f08a909d67458ecf04ea365a34ec545247a0912348c3c1078e3e9233fc555181119de7bc8a2f1d01199e3c8809a8c4f3a046b08f788c2b09ec6c445dd875a1cda2ead1d51fc6176214ac33500d5096e12d82951d420bdc704447796f2265c4ec8b83010211da2d7c5af20d117063b385c08b5b368c7338f9b080a3eca03bc017004a4a44126405980ee126c02c458d8bfe1752044c6d70111161689f90090cf514a634e82a0889f014c2aa85848543261c0678a0e80ef01dca0685ef0b5905ae5dd8041006e34b2088c0f30d2d018600580d300c20444016407780b212542ff80590b1a01dc0b5877b0a9207f42cd88e70bba157c22b844f03e72c4c587884315d505ae02c85ff03e6416c03b858d0326435c473820102d6179c22b94110cce14a203bc4df00b216340f982a10326435c100816b0bce3d4c7ad8d7b080601da150c0590b1a07cc2ff8677054218543138442854301642c681f30bfe0a8433bd05b0a923fd42cd801526da239c2af84570811189e79490bf05560c2c0258ada85430a8430ac1fd0bbb239c15c42a18c0217fc91c8193200205ac15085dc8b3311b42cc41f383e640343bd41f38bfe07c40fe82b900b216349b681f30c0218541bc86770cfe15247fa859b002a189a33fd355217e3b1a33bd05b0bb918560f9936d03e207f415c861504421dec2a48ff50b3600542af84f70532115c33a867f0eaa139230ad05b0615163624c8058897b0fec5f4801d0371016625e861500b112f625e849300b113c68348438897b016427884bd09aa124423e800501de4db42ff82bd03fa16346fc9225200e14142f386768b1b2a6c54189b7151a398454a44f180b213542784589810a4182278c4f1097a0164248936d000a17bc0fe94110a923fd42cd80150abe47542178f6712ae1a42278c4bd000a03ba25ec4d100b111e626b80ee836b3fcc81641a3836a12f202cc05903460fd21f0caf923422c9a0d1c0590ca617fc36c887d057a081c0fe83e1215a068c27881f703de07fc42b85b109550f8602c858d10fa16242ff86d90ca60af41f085d508f240341ce88971fb607b4355447980b21e345a986530b1a21f42ff8589057a0f842ea86d908f20e7c26f84868f1b194c2c6887d0bfe162415e83e10baa1b6423c81d9073d11e61858ff5002e11e21b4c5a70c6d04961b481248d2335dc68b92ed1af118ee91c8b33236916b6a048f651ea63aec6bd8539191220f2219c97f2342261a033c5a71775016631d86910c762ff400287bd0dae1dec0fe85e320b2145402c863b000a10cc3c685ad057207fc033934e8f1b137c5e0463b8ef6016431d40c1818210c231dd36d0a9221f441d83df0abe129431d905b16a617fc7fa8015090e1e268aa84088d2317bca048b530d210d5e5d283568ef750440a64767a04e0f4a362c1ff19ed1a76877865c8d2350347b28f531d7650a46ec4687985e21a487c465d940a033c4bf4605818a1062261c2eb05ee387a22dc8cf15ba234c82644598fae46d202cc00508b20164a06445994a6298c52f896b23f6415a219c00509864acc9f8810f05710f8e00287bc863318d45109293063101661f1905b16a6180402c865d09ba0de485b405988fe163c1f1824b1fea005482d840b0ade0ffc219837905fe07f44588b53193e00142f784590812168402c8f52886711fc5a983ff000a17bc0fe88b108b2110c26384df08d6181422d84328ccf2a5c80484388cbb21f44a543e387fe50441f14585a18e161231bc5412076) (ReplayFast.packedGroup 6 0x24c24d8499092a0de4002859d2812043e1d994068187009c0958093000a126c24c802721da0e6c1d18675022e1674a04849506f205d406188331a7e043a061c3790185045e11980491fd6214428c81d08127009c093802702560014241849b093216740138251092a22cc17d809308de467408b409383fa00142ce848302ea0c6408b8d93011f068c43a8fa6804f0d7401381ff025243b2013ce87004e08f40cf814109320d74002849b0b3a024c04781b7060a0c4c2218df90c2e21ec7c2419f828212647438093004e08f404781b706ba0af40c6830b178e0c1428c8ce882833a1c0498ff1000a126c24c859d004e0d740ba838d0549009e135802702520af40c640c38b3a501c0d1848e812f030c0f3402786d6320424d802705fe0d7424180970126093428a9241000a16740ba8f691c5a4e1c7a983991e31030e3b186510c65009e1ae836b1902024c04781fb03f207dc11281fd053a009c0cf866d0dca2f5418381410d2a2dac0618819064a1aaa1b5cc81073607f40cf829d004d0d867e88f091f9e3cf42bd8f8486bb0644135416f896e05ba195cadd0702281218ec0050b390c6669382b90bb23c7a0d9c5430dd906be1cd8361035e06cc1ae8c311e5d0c4e16984b8858b0af406941cd857a073215dc2bd17f5030e0618460854b1c8c140422984b61c920d1c1a3234208a2140cfd11f963a744178e4c822f0de4002811684d7089412ec25d026108a630885f4834708a40d187f48453160c2bf8ba0822f295408b82291a7243da12ec10b03f9045e52a82291d0643bc3088117151108a655089fb150a2a7c2be832a83d346842b141e794c6194452a410f821e294c4f890db14bd074605d836a836309740fe419f8366067a0d1c5811745045e28193db0fc629dc411851a821f29ac8778a728017002c24c88588017002c26f810f0016124424c83ff10fa076427081172686162c2c7905b116a381c184853105a2180415d81a32602065454b41a39b4a215c33b41178016043c35d8499092e1f1420984cb092211fc45a81fd0346045c401831d1279068e44e90fd07fa145482c9098821f002c24884970932137c0d1840b116a18042ff81fd11621384265810f1bf20ee2087c3b10e6210b4215831f021d068e24c84970f8a104c248847f07b2068c4e58a5f130e2c6c3dc8b2483470f648d089c114a625fc57b879115dd002e0e88601001505ae5788af920d62812005c00b036212640e884970f8a104c9f9816b01de0f6436b86a70d7e131c17d837901de032c24c8491148a11040f384990922291424b847f116a0ccc0ab81e9076a1e3c38f87cf10ee08a4a3081a2845327a44d19463153907a65428b8d1712266c3c689da83cf468428187e10fca1ca438581e7200a07f20f3c1e7232628ac8cb896283cf26648cb8b84836305ac17d800b01de12640e884970f8a104c36b86a50d4e11fc5c581f7116a0ccc22083f0834727ec42e896682d711fc0e886a90932125c3e28413001605ac18481a305a222d20d1c00b0206126424b87c5082611fc0d190bf08b248b20d1c49708fe074435484990f8a104c005816b0ab203bc21a8c3b0dae124417285ef03fa20640178637145905ae82c93f1256607f428a93a50fa1002e24c81d1092e1f1420986d70d4a1a9c35f849108fe17bc43e800b098e110c0b5854b03460bec1cf8613085243f423593ad1169068e52282e507fe0c240d182d103c20c4c8d08503159a0a9457b41a38c4e05fc45c87d323424e0457c845b140905ae0058443098e12640e884970f8a104c36b86a50d4e124423f85ef10fa0bf4180861303fa068c123816b06e2079c1f7846a82d710d485f8a2d03c2219c0b541a3849a10a400980152865002e24c81d1092e1f14209849104521b5c35686a50d4e21f40d1830105f60e7c02588b503fa06c41b082ab0ab60a340058ce683630e7c5c593ad00da0a020d1c49903a2125c3e2841309221b5c35686a90d4a11fc0f485150a2e152c12382fd03fa26f4272940f036242fc0d18298836321f43e882b907de06c45e241e98932074424b87c508261b5c35686a9092207a40258559061222d416982d103fa206485f8df9077507a62488497093211fc17e824d116a07f40098015002e07a4a0784e483d307a41fe907f200a42fc2ec8bc5096e06e20f4c51f04d647f414c82c483a3124424c847f07fe21f41f193430b16163c0e881e920b6040c45a831905f613741cf864b0d6a1ac42f193a91a8e4eb218cc0cb01fa10d417285ef10fa044418482d506360b4428e83df0c76168435b81fd053a28b40f0863510ce207474541e983a20f8c2c7858b08164d0c2488497093221f426e84c7088622d429881fd11620c640f4839e863311ac21a831905a20dbc8018604863311ac29883b10ade17bc2ee831b0631177627a86b712421a0400a8ff5184d14c628e82d50a6107461f1858f08164d0c248887d01de22d40e8830105f6012c2ee84868c9707f40f4cbc3063e07a22eec3b11bf214c432581fd10b61f74294c31f16d5074643e83e30b1e162c088849909224d0c077840b03fa22c40e84477a26a06021f0c2150bb90ee654b847713422eac5be89e3174e02045c7860a83a311fc2c281d1090e0f842198a2d01020ee42948d188b0b1614272485790ae4c1a31acd6115b23a1431a8d489123))) (q (q (ReplayFast.packedGroup 6 0x1172195ce2909862d7471943199a5e347c6d88b391b5d09be29f826e86270d2c85d430b810625ba15dce23086e38820cbd1870f6904169199187283d003e4dd82190d9613e432288c5118211a4315815f05762b149948105233e34a497b93db077e1f7c2a985370c0e101402a857f006604ec3db87d506161bd438888150116407469e800f167a1ea43d587a700221f1c0cb84670846448a007c4e91182173c8dd83a9082a2ad433d8ac10842107c007430b827600cc2a987a50f86172c3f68b3d08ce107c07f844a857700144bc89bb0d964bdc0408a4c854f25e455c80851499077628c85150af10676023913c80170014005417d804e0b0203dc07b134a12540be407b80f605f650791a11409048e3048139127101ee2488a07024627fc03d895f010603e410a847d141a057c8b38d0e80f727c403d8493142501ee0028a110b0211f4506807b0d924e3c23d8a0b07b24fe2091c12312be281410b847d141a057c4f88491140e343c38d87210e3e1f34385878f108e0ef45058699251a4752091ca05042e11f4506800514221b444f8809b0f1e1c7c4118123140e12740be8a128247057c73d4121842a020c36692cb22e101ee0908a070246284c0ce8a11000a17844af8a0b03ba269403d8083042a418c38487cf26ea11f450641dd833a28442f189ff0bc2282c002895f0246284c0908a070576283c2448a0d0c560f6ca2d87bb0f821f3c387847103ba0a9c83142bb833a28442f08a0b000a257c0918a130242281c36591cd054f02144f8419d8246284c0908a070b922da440887e7054e257c15d89a5033a1efc50684892232283a15dc2a712be048c50985c90242281c5b488110e1a020c10a886320c603e415d42a78246284c0908a070afa172401389a500522812091c1230926283a152c0fb20c6113438341618b02021c6d6412389f201ec24d89a482430a940908027093e05845074121934a124403dca0f054e284c0918a11024201ec4af4121892e0482091ca0f054e284c00285e1092e048a153ca0f061628442f082a714150c2e10c85c91ed6281c185816182c2257a185c219000a125c5088a1313e215fc23f93db1419067650589a506160674507430b8bc228442e4849f0912281c5068b69088a202a0ceca0b0bda27fc2f08a110d920874932906713e1058693287eb0f2a415c502412392be282c10e8a070106418c38587e509f904864f8800514221b3c2e48a07264e160493c407b84321b3c2e48889110a44642fc87df0fca1fac3b087b70e1620342fd8535061604844ff85ed141647348dd9253232e01ec21d80ad142e1bfc06c41218a6a086427483ad01f220d485081210246014c2aa85a7006202ac04185870fee3fbc370819d2392058439a430b8fca1c2c040906720c60aee4ff85ed14150a9e002895f0d96473404089f0854b125c50941d183a2081a140c281081e14bc00284810b390a26013800516262c444e28a57099e2c3a140c411000a0a04699812b0ade2d4c0fe91d505110a5e73888268513009c0028b0b162227142568aea850300142088655004e4cbc135812b081109fe2d3828884df00f48d6917a84d747540fe426782562d4a114c53d0eda1dbc84687ff0a2620542de82258ae218720b2c23702ca0a6414b875f10c9082617892f0832306440354201802e007c04e41e9863e09ba075c0eb1f6a3e847228f331e060f142d4834b0b99079e04586f9142d07462d882968373088c19641b784122bda0d8ca03065620120d3d23f15f1068e0e28dee833f29a476941939a2a48746b841678346059c752418d9a863a2a07ec27f1105031606280fd0fe1062633a894282cf18440d181e88283169c061412586ca175208bc23500da00b207ec4bb0861023e1588bc8804f023c15e8129004e063443e81a6811f009c135808f046621cc0e781b0811f126c24c802704d60374071822509060014047819310a2059c292859500322204457408f84d6049c065802701fa062449e4027804e04ac04740939f0a1854740408f89360014453809302d20ec4013892503fa174c0138093044a400412484950932405c19c848302ea001408b8bd31a4e364c0478ea4822f045c04981fd02d2009c1d88925024e08948008249092a126424186a3024a364c8ce8ea4824b0fec18c851f23fa0d9c14c4117812607f40b480270762249409382252002092424a8499002609a49dd81af09ba01f4a028b6113ed024e013812b0125043e46580eb81d63ecc29e8fb081d714d429b8fb481cb391417b8fb4818714f42e29027203d01f6072807c8127024c11e8027044a126424a80c3021e301410090d701d60c2c024824d101e0c1428a851901763f741718dd50b09043e061849b092a12642418027000a0624900810f0092093428a85190c86009c0248225000a049c15e89250576137436f81171b2606b208bc1fd0092093428b8363063209c41b691b4821f062411280270196030c07e86a3000a1264900849b092a120c0498175024e07f4492810f1b263a940d18280821f0c641778309054e04fc2b38367040e1d940dc40c3804e092424d84950932024c002859d116643b4a0490d70b3a043c0928adf219220cc69f82288127009c09580c30126009c112800521da435c08b82330092203c05d8141049a14549a484a282831ac41338c22822f) (ReplayFast.packedGroup 6 0x129487484df24ba287451b89ab146a0fec45143ed8cbe05f41f6441b9e6a20ac06d43ed8b3a152486f859709fe19c417e8233068a306c0ff83ed24b210221efc53d0a863df21b7c3df06dd07ee92c81f90a9207ec29085270832115c2f0852c83f715240fd8443096e07e41198619259a1d5420d84190a3e166c00585aa889737a4223c1c51ef11116108926a886f1a3429e88ba81870fac28780c2885b071401c81390c120d2c6468154885315ec1c18fa08847150c09c860924750616818812b030902660008098884318243ab441f82721de220ac2c1081f009c035440d9b2236142b68d68880b06cc00d43fba6a225920f3c40500aa079a1ddc945124a21fa15dc9f920b108967278e5105ca0eec34682bb1c8208941f5c53d0c42441c41f4225844a36f21efd0bf1e52503c58c43bf97d6503c85f42bb9ca20bf41f54225a0b60efc0248e5107761a3429e82fd05ca0f7c1fd8393057608c4304822501762f0482c80f1000a145c0dd91b506920e5c1c78a6511ee2cac3c285b70ae50896304868d0a7a0b942068e3f1c323fdc1a583db0ea21ff440a82252741103621b857b1c350fee1ef83bf1ca20eec34682fd05ca103c20683ef07f5103670b8e1b081a3862207c04905fa41644a28b150a2e330c8da43df89ba0f7a206c6090d1a14f437482c887f70bf471243ef8d1a14f42d3941f0ffa0f6e7fd908d07b50f8e1a5890087bf10d41df83df1c9a39441dd868d05fa0b941f183eb8c1238921f1c53d0b8a200440488f711e640d430e857714c90f7e2d28e4a87b7182493843d980922d8a1dfc44105fa0c041df889107750efe2d9866b23690eee1808e3687734e8c3f643b18c42441c41e43ad9a6235c46dd856d1b3906bea1582cf0c1a3f5209ac1af1c1200cc6a24051815614fc1e085a7038206f401890290512209428386c30f32046c7fd92d70ba217ec40881eb026a0144a0d43a78272182494043939f8210dc7d3438385ee04e43048fec83bf40643e587470fd1019603281de86f70a048084303878a213a15cc23510950a2629f85c084fb08f42cc426d8dae1a1a088c23d0221099e4d9802712d50936013833c82cf059c7b241e18a3e10220d7c035007e34ba0d1c1a30d961b345b841a397461b4c5ba417b8a92230a0b9c045278d05ae2aa873e8297452402c413f978e0162097c2c103fa178c15c412980820554852902e81ab088422091da81a7194c2c640c9804e0d1a063c5430c410006013806b000102560d18e44812300ec92a4001825600046ec405b8c1a3db2000c12b16a6016c0648091012a0a0408c83ff01aa031c00080a5015a02a40538f53285a0f4c3d1870501ae05cc0138095012204a4097812b00b608dc01680c9237e05ac0dd80d3060604fc47790c900fa3d2a09fcb53217e110c1bd8f4881a704fc064805b012a08dc048802d237e009c64f812f025201c412680d3217e3d7a069c37911de330c06981af03c2055c0f58793076a270455b814b02f509360138095012204a4097812b00b608dc01680c9237e05ac0dd812b16a60ffc1d182e5103d05ae09f81bb046e2d4c64f807720be23bc66180d302ae06bc0f0816b0da21b0c57c41e1841a08444e041af87560e9c566416b83d61cd43c987db077a2bac263816a82e7009c140812b01aa08dc06380a5005a2d4c08c8001285a0f4c3d1870501ae46fc05380a9193e00140b98077139a417c56b88ef198608340ae83ab165607ac3c9891d15e905ce73c82d91c1504fe9288c96818f2d4c08c80c681ab2d4c08c80d5018f031c7a940d581563bc202dc40d00b5031ea1691b080b704ac09781290122025402d80c71bae016c064812b012202546ec8f67025204bc063828102323d7c05685a501aa05cc7a58f691ea638b434680c281ab39e45aa803b245e2922063c23924a2031c1c1405b82562d4c09583ff02320a040648f671d763d6c6ec8f651de214d411685550786016c05585a7027e035448486fd0f4a1fb4825845f1ec505ce17f905e827f00f47a940c9800a11bc0d78497004e04ac048812f243204a404a817309220324221813f2046078209fc235027e0c8c488802c83c30cac182800f958e2b0c0078abe819304ac2488497012235041298071000a2d4c1448a5716222c4c1f5848d019105ce248802702560244136812910a6175424b812f16a605cc14441af8922009c097812b035e024413685090baa04a44298173092e0eb20b9c44308fe05cc20441afa43208d409781290122025400281fd08de07840d781f706461334248812b09be09f20f0c005092e078413384dd0922093213ecb53090d099e24886de83c312440f084dd049b099c24341e18922009c0fe800508de04ac048812f1a82486412982350252025403886e501a612ac0ab86c506521adc10383070476093428c84b50d020e4c5228a2d03c211dc13e43ad96a60a220d7c0d310c206ba1c3c49116490b5616a863c801300240268287053a41c20f4c6af0d4e111c0f4437d8d9a36e20a4c23d02910dee3b3837d143e0dec50d437d86fa0e1c59d43818d9602148964025804a0054146881886db1524010436b85fa0c5c4a44367838a01ea1b2c3ff1a650d8e2ce90e900b10d7614a90ce86730a04207913c813f0a049a1409d813a009c04f42578a92095a196c5490abe102c61b4185830a)) (q (ReplayFast.packedGroup 6 0x2a40e180cd075e110475a841307e211a49268f42815310d41ff94310f3e20243d187190f3242342118041203a3d0a003c3011ef201dc00385370152032c00881a30322089417e82e50882104c08d8fa11b3a3ccc1e28033027218247d681411da6111c2aa815501d61144388414187e23f8c234830d0f91046e03b868d015211040038435044a0bf4172811b02823cb4346853707c63bfa0a0cefd07de3caa08dd0590a2e46d41a48f2d1f3a16941e282310c1208a410440078152032c03b81a3086a0644112830105fa0b947bd810f1f623cc4220868d1f3e0f8c780855b1da2111c00340a981520fb411281c51bd1045e936820881530fb4112819104d6068c087807705fa0b940548dcf07f637ba054c0a91f5104568468208815308940c8826b0346043c03b82fd05ca1a3405481231e6103662d280ad213e461ca1240a9844a064403b8b3905fa02a46cc40779f560c047c482e5044a0bf47a0813900ee10d400883ff0f1637ea03bc1a3021e036400883ff086a01dc3cc88251f5501de08a801103460644209810f00ee3ecc2208fa3078a16947d7908d05fa3d0411882e50c1a0b343f6830d0aaa3f8c76a4077a11a00440d181910826012411280d900660bf47a0813904620c0417283c102361b8405281af02823f8c08b830d05960b341a480771f160d2c78741afa11a04540d18011021e089417e8f4107fe10d418082e51f1e11047e385a528621e743ff8139035e1de41c285c482830f0408a81a3021e0bf47a0823108823f1476f83cb0b4a0dca08dd08d01b2014c76f80110346064420982fd1e820b947f1830d059a3f3208ac01103460644209810f01b2089417e8f4107fe10d41728fd91f6a50c43cc87c30882046c0298ee3022a43f47eb84690c1a4d8208dc435027211047e494310f320f0401982310dc202d4789811b03764acc08c86f704f2156c771411b827210d41e840d9832236c2008c01102823eaa008c30102823de411284590066107c18185370282004417e82e50d1a048c79640a9888600cc29b82e50d1a334421a8105199a3cb477f81390c12116c3b8876d211a1c5c38187870ffe20540a780d701b20e3c1c885c30c3a05dc0bc811b01520d3c36885f10c8e42ba22dc209069242fa22cc1410322365a228c0bb14e1107e0a08fa8860705040d18fb10282068c0c883031b350fee346812286070894019853d028200440d1830105fa0b9479881230d1a3dea0a0c2fd044a05040088435203e1e8c38c87d91e7e0c0c1128141086a407c3ce87ff0f3e20241728436860708940a08011086a407c3d187190fb206ce18082fd1e4505060d188cb044a00440c882fd05ca3d0439b841e8023068c0c883010376050400887371f1e13740e3401182820b9417e8301044a06440d183030022032c08784351e7a407c3cf88090f32423409c8609118e082490f83a5018e1b0410680db24ea424a0a0c2e505fa0c041128191060610d40a08d891b6235b46d7868d203e18240d9414185ca0bf418082250322068c1818011021e10d40a08450875f4a8c3d186fb0f323fbc203855504f2014c9508a69075e481c273808a8793101c1e44141844a4a8c3cf88090f3242343d18407019601041e081bb06020bf41728141196a3c8c659813907320824304921f041a05dc1a4819920b2072c28b872b0e4e46d43bb86f11df233cc5df4141844a4a8c3cf88090f461c643cc908d05fa0b942118f3f02823ba4959855b135204641fd8eb288a30c0c21a92a30f3a1ffc3cc8ffb05ca0bf418082250322068c008810f03763e247e984411f8a333c78692b30ab626a408c8edf07f70a742c843c984f24fea008c43508860f24426804107824a8c20387990f46423438283fb1bc23c8c7c4823102720e641048011069242fc92a8ef887f71e7c40487a30e321e6484681c51bf6108c6e843c98a723e121b7c68d0c1218841fd881686073eac17e8f2d07920fb40d182fd088e0c0c7d880951da611044378f990aa6156c075430387da1a3430481a3021e10d417283030a160dba181c3c907da1a341128609088e0c0422581a3021e10d4220845908a20f14181886f1d9911662d28ff70ab63b32228c2312069111e7d482250346043c21a83010d1a111c6f684411f3e0f8c78080bb20b2145c14c83491ff9111e3468609046210d42aa844b08823e741e293d487f71ffc2e143ed86023de21e4c2250602111a1d4c4070ef1033679381c51ba501ce2a783a8802303340398010800f08c445b81230c12001c01986211b3a36546cd88090af616946ad85130aaa156c6a9436f8c42205c3ff909e86af182488b426b80720d5a0d1c32d03450506346857b02823cb20d1c54920b2068a0fdc02716da11420d1c54903220c0417e81fb07da197c0d183ff26da20ec2cd826b09ae1b7422187ad098213dc1b7868084d7152417e865f03460ffc874826b094a49741a2426b832207ec32f81a307fe4db43d686bd241209ac20443578066010468d41a387da13442a482330cbe002c2cd855d107614749b684dd07f600140d184a524b21e220d1c1bb0ade0cd40d183c906ae140c3f18823034611648d080db16e911665a891a116990fee268830103f60fb432f80050ade0fec19a89930016289c4b28a37143a113610d862d06f90fee17e854907da197c002800b0ade) (ReplayFast.packedGroup 6 0x644011800706024164057c0af0b5a104c55381b90c06062443d40af8b5a009c0028413154e06e45ce8a8d17362dbc9f58a7a814f00140c882fd0466152432f867121be416c0fd402386023e241728301044a0044039802307be029c0578f78816b09e446a40af8c1200cc09c843d107e0fac1d281290f321e7c344908d1012231c104921f01e20f04203807901b6506c8e940a786023e1a011c301004632f465f80110c1208940398033027206441728f7d07be0f040538f8d13ce0ec441e856d07324ffc360879902f205dc84680cd0411029e180802320b6378a011c023060232d4039801103220894172832d1ef224d40274023814e06ec29e80110c1201cc003822506020b9401183ff01e2377c7bd8049015e44cc1808007018e169c6ef8049016208940398033002204e41188f77016a3b042b5931f01de04b45fd402380220894039819106020b940118cb5280a013a011c2e5060208940c88007002201cc05381bb004614f43048ddf1ef6031c02491330602169c11280730066004409c82311eee02d44378ec08047008c05740f18066013c8788cb8818f377c0758ef6815f14f43048033027208c465a804f1bbe3dec05780eb0b4e3bda027c53d0c1200cc20288c927fe1a243428799009e1e6a057cddf1eea01241e180550aa61ce437780a501e1029e18080a70b4e0a0c0578f78816b0f1405a91b2815f14f40088609044a01cc118830105fa0b941e087d90ada1c4438b83ff080e1fb440d854d243e19148c88360814f0044304822500e600cc18082e5015e445c1d58cb5014d02be11280730066004409c82e502aa1c44846820906920c046ef82bb1ded029e29e8609006604e411883c1116e1f642b6911702521a2434287110e2a1c5c20385b9211a144c40d82090c5e487c573864f0aae20843ba877d17bd01de02083c10c1204e421e83eb107e0e9409486890d0a1e643cf820d037a423440488c70412487c0ae916f0c5a1e043c1877f0eee07ac4038315014e168c12f4073860201cc0c88d8880e701dc1128011032201cc6d882e50c1214f43468887008222dc2bd80a9018e06ec689881b00921e849b18b631ab901ce03b8225002204e40c882e501fa367c29f80731a4a0714057407383222fc403b800700e60bf415d9059178203ac82d85150a2e00141cb8255114224f499b85ac81fb01dc00882e50c1214f434680fd0237205431040fd80ee001c0088191044a0b9484687c304120d2415d80fd1a362ce46cc40fd8d1a182406383eb102e1ffc1648d1d17d6129c80c8d2080ef001c0088191044a0c046dd8d8f1b3a046c6b180770fb21c4438a908d0f861e7c104901f06920aec07e8beb094e40646d9411b832236ec1128d9d00220c046c782e5069610b41048d230ee2012438b87d903760e0c5b18da680e700440c8822506020ffc0398dbb1b1e046c6b1834b04121dc43d088c91b39046e180819100e6363c1ff8007044a0bf41d68077837607140758d2280e7064418080771b2214f4008860917b60ffc11282fd05ca36142068c9911920e6408287990f461e7c3cd820d0d121f0c38c880900e615bc80a92291b150416020840481d7012422440af887a04a2054c039038a048a03bc3ff00ee064417e83dd044a004409c82e5021e02a43468d9f00820f543bc8799070a4bca054c19105fa0f7411280110272001c17280a91b3e36d402083d50f321e7484687c30ffe0b3c598834b094e35941648beb1b5102a60c882fd07ba004411282e50af618847fe881b06921e844648d991ab62ce415d8d1a80ef064417e83dd07fe089417280a90d1a01da054c225002204e40c882e51b3e14fc3bc81c520b6349203bc53d0c42206c3d088c91b322ce482d8d1a80230644112830105fa0b9403b80eb002235a47a08d6b20b602ba008c2fd002201dc7968403065a3cda008c011044a00cc075807705fa3d0400383011e42416c05481c51b9d004617e8f41044a00cc075853d07aa1e7c40481b31dc20042075c07705fa3d040c8822506023c9c6b88033065a3ccc605854307aa1e8c38c80eb0092374c5fc8f4281d73fd403b40af8d1a34540c980c281531a3429e8dcf053e041406c8ee7077e3caa03bc2fd1e5a089417e819100ee0c04172801101523cfa03bc0771e7902a67a08607008210143468f2280ef101c6b6401185fa3cea003c22505ca10d40d1801107fe01dc00388cb015202bca18879f10121e743ff8436815f0c0417e82e5044a06440d1801107fe01dc00388cb01523c8c21a94310f3e20243d187190f3242343cd8423196a01ce30480c70d0a487c360908d118e18b41cc815d0ada0834104819908460f040278d8d01d606041ac871b00e6490a027c56d0732083484682090332231c3048139046201041e080eb06b2169c3f6804f0836153c38e404f809e02bc37040eb8c5a0eac0ae8139046201041e087810f061dfc3bb882303d6201c5df80db01fe153c2f885a30546176a054c2e505fa0c041128191000e01dc00883ff01523c9c2b683c1008210d40d188cb28621e6465f8cbd1b1e04e48468209173208340bb879f10121824063921f0d8203360cc920f107250f441b941b009e07aa054c43500220ffc0d1800711960894a18879f10121e8c38c87990f86423403b804103220c0417e82e508464f0c7a28d71190a)))) (q (q (q (ReplayFast.packedGroup 6 0x2fe401187110e2601347f787c30e021194068811901ee02e46ce8075023a02a43978a668173011c32440b1815a029c78180731efa001c1a58ab4812b01cc7be8007012902b603980e51ef90256124809500f502a61868317033d029e03c8d9d00223ec42ad8ed304f201cc7be800701ca293203cc00720bd01ce03993471b3a02c40088fb1000e092c7f890251c8a145c7da852b002a0a7461082991e6639c41a482090ed61d2c9508ed3056a0acc4dc86bd068d01ce03993471b3901ce03c8ed300e606ec058800724fa07f44a482b10a5101e61288def0062215403980111f62001c029855504f207f452688ab1c8a0a740a3823e80e739149a380731e6604e41288def0072001c03c824b1fe2145c7da801505320bc41a49115041101e66ce825110aa01cc799813904a237bc01c80111f62001c7da81fd05e2182414e80791da62524186911680f3014c2aa8279115a08fa039c2511bde00e40088fb1000e4d1c1258ff11b3a146429581dd002e3c0c42a8ed305be0b8411780530aaa09e4186834904ca1d3c3a6875b03fa0a7414585110dde04ec7d640239f5a0f1c09d8d0a8023001c806400d933e0214043895a800f008c00380790152003482d8094800f01e4054800d000e0cb47cc4007801a416c0398055078601e405482250066004409c8231000e0c0417e82e51a1637bc42a80ad077e3e8203cc00d014e008c112807300660044003830105ca150c0578365000a02e445b83a7038606fc041808700f225bc4bb80fd0992134c0a48c2f12e225cc4ba8663083a1b2c25940b9801a0b94112801100e600cc01180a7015e0d9400283ff027202e43b8871702a605d44ab40b98046029c006854901520b94112801100e600cc057840307fe150c09c8209070a055438b881b243e19142cd855f1f7502be2a19272815300342a48011014e18240118231044a0b9429e868d015217bc063881510361e8405783c1020a407c1ff85b7077102be0088023044a029c0638815211a08241a688c70756206c38b87a505ca00342a480a90bde01cc019813904620c04057832d0cbe16742cb90df07fe153482d8de908963b5c7ca8ecf0172053c1f383c3061e05e407f886c815f031c40a8011014e0034054853d0c1208c42e583c7065a02ba063c2e50022008c053853d084102be1e18f968153029c011801105ca02a42d383db018d02a61728225002201cc053853d00461a340068609006602a408283a707fe05d432f859d000a255a054c0af001a416c01180a70d1a14f40088609044a01cc01981390462001c172832d015218841b78deb1bca20541e380550f861b84a0b84a7083a2fac6f340af85ca08940088023014e14f405780d71b9502be82d800d8022029c3048023044a01cc019800705ca02bc06d853d0d1a03c406c800d024606ec0758efe801b1a3429e86090696169c10483db0eda1ff440a875b0b7e187413f8571001a1732078c0f10046029c06d868d015e00443048007032208941728105116e15ec0dd80eb26f903c601180a701b61a3429e80110c12089417280f10412423408d40f1815e008c008834906960aec78040db815e01240538011000e089408780db01e2029408a82090ee21c5c8074115815e00440538609004601cc11282e506920d2c15d8f11080e03641c2856c81e3029c112802300e600cc008813904620b9407880fd00a6045484688c704120c341a5811706920aea08bcf071fc63aba08ac0330e221e640a98079119103f61e0813904621b843758711102a1dbc21140f18782015420183f281b708940538011015e03c4104908d004601cc00382e501b503c6011801106920d2c15d8f0281b7012401981390e2205540dd80eb1e062d8c21440af815e0b94112801100e6008c053810f1f52036c0e281390ef204a42038aa481b7182401981391bfa37bc203877907aa03640e187990d1620e408a40af8046029c346810f0022064411282e5015e02a434686091bda4d9408240af8046029c346810f00221824039822505ca02bc06b80d90af6372a06cc4070209035e34680a8817310ec06c40af821e02e405740c78ffa4e8205cc2e5044a029c011868d0022071408b8349116e18240398033027208c4003830105fa0efc2ad9237053a02e4029855504f24afc455874b047e1fbc0528e2a8173072406c8ecc815f008c053810f00220894039800705ca1a3430481390c420ec440a8817211a1ffc4638209069e37ac3e1860904620f1ca0b9229094e2fac6f385a527421fb42f985cb0aaa13b2053cfd3014e089403980110272001c0578aa71f5614fc172898314ae02040428ae4815f029c0118073044a004409c800703220c0417e82e50092416c5e0810f0e6e0af407680ef017202dc0dd84250d7a02bc3bc8f04815f0d2c4be89bf01022942053cfab014e043c11280110272064417280af03761cdc3bc40af818e02bc024800720b204b428a82bd27762fec5b1847507fa09c41a940c78046089406381c51bf5031e1128007002201cc0118119014e064409c80c705ca043c06b83a91bfd035e08c843d01ae1c143d187371049031e0198fb31be207141898f050ab62a9c4468a56815f0c040c880070046029c05780c7048e145405381910b5a0014003830105fa0af420988a103060eec4a2931f21920aec25140c7814e) (ReplayFast.packedGroup 6 0x36c169806103f248c4097401f831e120c2af84e1003e48aa0d9c4d30365070e91280c1025106ce1ff8005228e17fc43e815502a615748c8804b09ba06cc0cc82fb03fa13249b688030fba3f8414c8c21003a04a460a835483670ffc2ff800510fa05540a9855d2322451c19f831b185230e4392858910d506661ca81a8803f007c0cc416b85f205aa0d8cfa71d9e4a846cb41a3836219d403e4183a1d2431436c82d5038614ca0bed06d0f2505be6c98191270d050e0b78df88227364c2079386822321c406b4103956e2b1c4218ac281db040c2698b2b09262ca43608491165205f44e68111041a03b458e8b0514c2025c123411195ea044459491a109262c8a088c07b02221354591411182221384595411182fa27340f287eb0f2a415c57a40ed95ea11f4076410395ea03b68d08b2281d301643b98c351fe90396241895681c3076408840bd85d607d412d407f866a0cec24a80271cbe02f403f80e1130e262420b897a81c34684592844d15a901fe4bf8acd00fe2bda05ece5f0b0606da05bc2e905e238da051c2e7149902260028049014603b405b80bd2606227482d8249000e0fd4044887d01c21b7482c81fd025e145413980e508ba03a40b881a281d3114c25240e1800a416c3de40a383fa416428c8515000a092405180db01120384003905b00922ff482380e900b2156c93781030aa20b8a081c217095d03a6024814301d2088424c81b281d3012404c8113032d028e0ec8089a0b60224024800512a6028c0748c230d4a1ef2074c00520b61b5c3de4089a0b60224024800501d202dc08180a30492001c1189059025e145413982d101fe3d2a063c6d7018d048e3538122828707bc0a140a7887a029a0bbc037079103160c180c4829f164c0bb40dd81ba053a075c27701d5043e16d8325021d0826013834480b7016c4c441e98a8a15047e9410d8b1604320bbc28111fd04761fc848b07f9013e178804e81b304740f440cd8c1200f41e082f102720364464856d04660e643cc81c10d8205dc84680cd041107de57a800512fd03ce36686c915e9033e2af8254813b1bcc41e409981320272034c0431c79016e067807a805f007c97f400fa3c2094403485c703ee158411a825f0bde0014139830d06520c8c12a837b001e15248068ff520b600540178c2b022a2ee406b8b5301e61d5410a83ff1c5a036c1cf81bb047e016c6e68f1d1dca13bc78b405ba22e0d5c02d42158b3600343228d831ace35dc3b48d7c801f158412a806904be09cc19181710b8e00148f0825102ae035c007830712ae26ec4bc8abf15722af410a82a4801f12442b0806904be09cc0b8859323c2171c1288323060e003a12fd1e106f6097c2b0825523c2094403485c7046a099413491d5056209cc07b8323060e26ec52682c712f233245b685af08722aea134c069229109962b0806920e2158412a91d504a2171c3388265086a13c45a94265a6b6207a12fc17b0a92125c86f425588164cda128c5c704a20b948068e7884a308ec2b0806904e60c8c2e382d8801b267c006830b136d091e04390148483045c2cd41cd92b225b2090c0dd07d2073208dca9b136e0484541410f821e0d7c08d41d18d1e0d1a0c9cb531bb23bc47b38f53015609ba0b6d41d2059051e1ad91b501760b7429381d105c24d640c9801702da051c447423f9ace34ac1ee91168043157c01042338c120bc49ff4231860a0922114c957258108960e780e301ba0fa40a34217802600742f483cc8427217c07b415f82be085c318809b0f1e1c7c3e7843f030108461348290840f4f6c57742058176472a0e8c2ab0525048e192856904e6007c09141c390fa14720a2c1c30289013e0e8804e819b0744066405183a2014203bc1d100ed07ee0e883e083d7074485741e983a2138a072c16901c9077e35286d725b50776022833883a3334468281d1189e33d427581df185907460e88c0719fe341467a8c2d00820124275846307ae1f0c2138435102a33ac77080bd207a32d20e8cd0519fe33d4668803d087a0f5a03fc07f15e50726194832100b1070e4a382b6837f086c8c541b3808a073c30f40b1843602c20bcc10f0ce605e20c3c07b0422083c4bf414383ee061c0a141af857a24ba0d5c2bd052d069e15e8840811f0af404741a3857a21fa0cfc2bd0f61066615e84bc832f0af449e4061857a01820a2c2bd0289064e15e820483130af42f34185857a16aa0c1c2bd0d6d05e615e873082ab0af41094153857a2daa0a7c2bd0571052e15e8936828f0af44924143857a227a05fc2bd017d050615e889682530af435e4123857a115208dc2bd0d65045e15e84f6822b0af427a405d857a0172087c2bd040d041686180130295018e031882c81ff01ec07ec143034d03de15e87f881e3178c236858f0b1629f413e40eb8a7619fa072c2bd0442249a061c2f7087a1a3406140db8612001c18240d78bc247542ef40d1857a30ac154801d03d20742063c4f30c7502e615e81848163160c1be40ad880e3f3a054c007049102362a0808c814f14fc0cb902c812b151c02182410e8a1e8441f407585022d52039c6d92295008e04a8023035601cc0538425000e0924125877b25f607740974023800e09246f780a71e0601cc7be80070022025405680b11e662ad41a88fb51f5a181c722813b037608bc7d880ab0072)) (q (ReplayFast.packedGroup 6 0x74203fc6d101e62bda02ec57d0b02298a02bc5351d3d01566d781071b11011683e8e2d1af63d9c7ad8ef11bb23c6401983c300aa04e4057403f8a820912018c69b1f9d00b6784827b1abd00960188e8b00fe3e9c012827b016e365a012c02d04b23ea40188e8b005a37a4524873d1fde009401f8eff1e52011420a8f52808b01fc01f808d1dfd00b601f8eff00623a2c01682e5008a3de40a389b4808b00c474582f31c8100b601f8eff005a00c4745807f1f4e365c2ba873d1fde01142d9805703b2149c28b851f00ba137401f8eff07120e7a02ec1d9007e3bfc03f8fa7046e00c474593132776046415f869f1f2a2f841fc40579f523e742d28f79013e015c2dd80311d1600b46cb80351f5600c47458c591f49015e0188e8b1f5200b403f8fa71b2e15d43a087ff213e3eaa022c07f007e3bfc958879700ad00b601f8eff017601fc7d3823700623a2c0958045040a06ec72081cf03aa0174016813321a2090a04fc02501d9015e14e81b0804b07f40188e8b00fe3e9c0128d9704f600d46a5803f1dfe0a741548ecf0aaa014c604402580fe2ff400285ef007e3bfc01290bf00ae027c1888045018e4c1c59f8f7880af01fc01f8eff00621d747a982a9229a02fc14d402580e201fc002803f1dfe08dc01881fd053a01cc15482ad05560094767875d14c6015c0228205126601ac7a9405780fe3e9c0188e8b0c1e294c4b580eb00ae148a04fcfa91f3a16940188e8b1bd237e4a11408d853a0aa40d8407f9ea6197c7a9809f00623a2c7d585451b2e00d403f851f0a9a157c2b08ed71d9e09d406c829d181101fe0188e8b1b2e3ea47d581010bfe180406881231d9e016402981fd053a390448582f90e7a3fbc130830d067e0d140ba807f0119048e01f855b1dfd034601f8eff006209d40688f52820300fc77f80310b2e145c26282750b3a03e62488e5e81b300fc77f8f292562096201fc03f1f51033600280ec807f390401f85a700623a2c7d587e90e7a3fec142829d03f902de0c88f52807f3d4c7208fab019a02dc7d280311d161fa43a188090e8a1c5c17c803f0a823b8480e92a91ef2335417d8ab6819b00c47458f2d1c8200fc2a082ed048a1d043ff873d211a02dc6f4834b1ef20d247d58609118e0c340ec8f53073e1a0c2b2869d086a191410480ee816f3eac72080311d1615042d3803b01560be484e80b7037a07040188e8b0fd21d0c404873d0f861d1c3a282f9045633343488fa50c0e20bc09d901925521cec3778d3d0cca1b0431485d702b604040f540b780623a2c17c87e900761d1438b901d1f4902be05591ab25ad00c67a980071f5209247208fab1bd200c47bc8b391f4900c60038ff1002a09246f48fab1c8201e46cb8fa9015e07f401882c102163bfc0138b6d005639c417781d0815f3d4c7d580791b2e39040088fa7015e3b3c13c8007000a293417b8123282902be7a98007049614547f880131c823eac03c8d9700223ea40448de90ab62cbc4668eff1e5a17f401880b702c500c6018807103fa004414e81b10eb24b5a018c36b1e5a0bc409c8609183e0d2400381fd12920e74158831f02a5008e0188cfb00463c2c7e78e4f1fa6196c11780ab01b23b741b58f3f05e202bc06640d991921e6c37387991fde0f04018827900a64a8404e88d518d21b8407c80d880ef0bc403b41238022186a01ccf671bb23bc471680390b4e0714414406f9b1234bc1b38d1e80a338dc49a8f791f0e01bc6598d891df2378402881e2821f0c646d540db8816475204cc01d002a026206bc1931bb207147a540c58436087c4c340b1800e0d1a032d2131cf100be2f29078803f007c2b083ff016201940179349130205c40d240b190fa217c2ff80f6805f001427080cf09ba00ba047d149022200743aa402f81620b14105802f0dae0d0434b801f0bfe138406280d7011e05e46fc40c587fe43a42a48253000a15bc7f180c500de381c0d140c593062c4c52b8aeb010a1b3447d402f8bfe00bc0a9408f800a035c4c18b0b1626295c575808501f6148a017c01f09c20ffc87485ff0dae02c4017839b000a07f42a486af024603140478306818b0ffc41d85610c86120c0eb402f8dae19d427981990352156c1bb8325005e043a058c3ff0bfe4db400280c509e6189491280b0818b1b5c00f83ff0bfe4db427080051826031426980da818b044406b90050baa349c32080c481b7050c03d898316162c4c52b8b0f041e03ec1c0401f800a4c4400f40cf89ba03ba030c4db08f1007e43e85ff0426007c02c83ff0bfe0014030936d09ba0fdc0a98625019e066414c81fd200e02c66fc8aeb13062c4c0588a56819f17fc030815309a6007c067854909ba15bc9068625000a2b1c5a9898f22262d2a067c0610dae0ffc349824080c313741ff814926da0d0436b869710d2007c002805907ee0804050843122a237e4337832b01b629bc59b898f158e2d0c025c62d0161007e1ff8005228e13742ff887d02aa4db436b81b310d206a400f89350096070c6fc84e110f5012e0d983ff000a007c1a084dd0bfe21f40aa84e10096055c0ff845704da37e403d800d138a4b7c0c087210e162c2c83189828097134c9a7401f836606a436b8869000a0ffc00f84e116b20ffc2ff887d02aa06cc36b88690352007c270832d019e157c1ff8005228e012c43e8347068a) (ReplayFast.packedGroup 6 0xcc74f403981120032019c025047600ec7b38e9f001a15bc01e8039006500f620381911b5d00ce76e800d0bde062c21a80b91b5e00cc727403b9d3e010c00b856f0bde05bc7dd8f67007612149528472807700342f787f3080236ba01cce9f1ece1fcc4388031009500ce038856f006200cc2f7816b1fa5008e6b08024802f14ec02b400d83fa17bc00d829d003a00348a58025007a00e401d800700f2092c011843d002e0dac2ad81df00cd005e00d801d001a009414e8039007601e4003824b004610f40398347067e05a47f880170a32178c3348bfd0bde0ccc2da8349008a05dc6978db10186002c6c486e3238a03649be4045887a355476f840709de4a8c755879d01b21ffc8158ec48047009484185ef1b5e101c01184b10ab63b7201dcb530072007400680252106006c01e829d008a0ffc1e987991ff6011c2ad803a808f3d9c00e800d00b2417c0129083003600f401c804507fe0f4c3ce87ff0f323fec14e85ef25ae326c7b4902b1e960bfc78c80771c59011601285e30cd217f400285ef008a06b47b381bb014e3bc42ad813f00b2145c02383f7040205940504045804a420c14e80050bde101c0b7819d00b236bc2ad937d036a4b5a01cc01d001a0094039829d0bde006c7e78aa51eca001c125833f1c9a3f44186901f0f321e747fd908d0ffe4b5c463902b1e123cf42958f84801b15bc006401da106183c012801d07fe0a7400d803907aa1e647fd80448073007401c82a90016016201cc03908220072022c00b00773d9c96b8ef0807300ec0c88038807700741ff85ef00363d9c73c803b004a01945a7828916aa169c1548ef0807317f401c83b31cbd00e6005801d8072014400e80450bd500760c8805b010e01ac01c856f000a3afc00e801f067e040c0478c191a8a36c418b82f5049e0652047c0850865021e035804503e501ae01c856f0322125400e834680b729540a68495029a1b7401c801f008a016c974800503220a741a382e5011e01ac1a28087073d023e0028228810f4db41558c21013e0c8428282c480b7001426c8495023625ba01cc039009717f472f40398bc619a42fe8073008a0a7400d8025007a07cc0258b55055200e426f83a305ca021a01cc0391e95012e02280730bfa07cc221804b0e6606448ce404b8096011403985fd1d7e178c3349047000a006c02d8ea3025e07e40f8837503b603fa02dc16f208e15ac83d837100b60d74175810280b70094841803d0bde024c9be936b006203f40b6404b808a01cc2fe81f31d7e05bc2f1866917fa411c14e80050096016c7f1907b25b62f2c17282950451016e02280730bfa07cc75f816f000a012c221812f0bb248240f093ca8097156c1558657233a30840d780a0808b012c0228e5f0036009445f843d006206447b340459bf210d4028936d244a006c0258005008a132c21880c108560fdc8ea906101a2255a022c04500b5012e2fe84350bc600140288df926da12fc2188beb08560fdc80391d520c2039469340458cba210c150401d85ca003400e8045004900762f1800d00a24db40028957011e0cd400e804b016a110c06a8125217e04bc904840881ab00144ab819901aa01ec0748495034103a603d8005030e03a40428a53149e298c97493d681d300142f7898b03ee26249ec897a816b260c57d808514ad012e01284351be6401c91282ab025100769b680251fc60abc97f91d5003a012c21a842f1be5012e002812908322b444c18afb14ae2bac0258b12811f0b94307805905523d9c5a780878bde3d9c73c83691de10146002887d029e07f414e85e301a603dc42f805100b20aa490692c10936255a028c00500a2126c19b81ed073a01ae4ab8d8880a31b642f1805105ca0cec012800512ae0116830804480a300140a081ed073a362417382a6808b31fc6a2400d800a152448a804500d6004408280b500b20d8c04381110ac221c4862914903060b4400e91791062023c6fc849b00a2003408740b5922a0044082854905fe021e02c8363218a1b6487f406780ce387478680c31df101ae0088045122a03a2022c549053a004409f855b00d60ffc05f801100d6102c2a4813f0ab624540a8804480d700442a4813f0ac224542cd849b000a255c6bd401b9bf601ac6e0801b1bea20bc6de408380d6020c0758dd90cbe0402041c06b01060ffc08340838b3a025c6fb406b9bb2001c0798df7003637a403c824b1fe236f46fd8d1f26ca146400b808707320c3416f8dd0803736f403580b50c8a05d46f480831a3e37640038343061a006c6e8836b1b9202748068df6803737a46fd80b50c8a05d468f8dd900d6001c1a1830d00820bc446387710f42006c1ff9365063a0732043cde9119202743cc8dc9211a0dac4638dd0810701ac03c8dd880d737640358d1f016a191408383ff010e4d94041831d12d5041e6fd8dc11bd221e46de406b82ea01aa05ac0eb1bb202d40808dfb0cbe370468f8de91b7a298c0438878820337046f48d1f1bee1ebc1d040b59a3e37ec6ec80f31bee4d946de8de9119208cc3cd8dd10dce02d41b58dc881e700446ec40eb8322376206cc2ff25090346110814b0311031e0128e9f1d023a840c68e69027901960128b5300c902fe06b8e2c817700f46db40ad815a36ba05bc22719022db423e819e815f0de40d18942813f0a340d5408d872a))) (q (q (ReplayFast.packedGroup 6 0xf4c3d18747048a00ee004812d024e009c17280bd257a0cf401cc1a7003e0e6a01ac009025a049c0f48027023200ec67186f726820b9402680bd257a080c19e8317034e0c6c424839a8043002400dc00506c90056066800102c1003e00080ac8013003c73c80151ece00d47b2853507fe00046bd8119108a0022007c01b002a3d9c01a8f650a6a0ffc0008d7b0232003c012930d1d75006e00a803500020ecc007940c802b000400a9409000a16743228f69002a006c73c8025241a01a47b1401b80020014a04825726b50056000800514aa006c007940d0b3a416c7fa85491de63efc32c8b53002a008408b93f90eaa2bea00dc01b1ed100d67b483ff003600948418f6707fe3da464d80050232416c0418b531c5a02ec06180771e96054478c401b804a39e443c8e2c801f00142ad803d0036416c0bd90f5201a003c32983ff065e02fa00dc00128120094002864503fa042c00d86af0c723f8c4a484131ece00d44a18f4b1142039c0e3403580020bfc01c8e2c80370004a04801b08263afc36d8660803700942ad8ef1000235ec002856b00da3f8c438811d053a40141b68f65006a1e647fd803f050e0294055801b00920844124403f8b4e3d9a01ac23525462d4c11283d880133aec01e8645000235ec2b78119076639e481b8035253e14ec8228f5b0ea61cf42b5850b1ff6001423780091de100f600280ed007e00f42bf8af72342011201fc00501da04645318a5304ce0104333403d800a03b408c803d14c6294c3338266807b009c00280ed00fe00fc0db82d70cce00f4579403f804a009c0008005092216747b28dad01620d1c1a28edb006e3f3c74e82e5061a0c5c01f8f3d0e7a42341668fca808b00140768097008215fc1c34041800a03e404b403d95ee27042bf932904323a243f186a1250d00062078041000200f449f8041004e321c03a80270082321c0958005004a020c7b380951cf101060958b53007a0a049f2828102de009c04c812b007a191400093f900822f1c28b840915f501060129083079e1e7c404920d1c161f5c9548e9a807b01c4020803d008a00ea01ec281007a0332022c12b00020a040028b5317362e748f78045114101062688040808b134c020c001050200140b3403d80ba3d9201dc041004a00f46bd8007007500f6020803d14aa0de40138d7b068e1274a0a403d807a01060008a54807b00f46a28249037201ba01ecd891a5e0bcc526403b945e3512001c30d000600f401d8f4b01260c5c051403d807a000c1d9838d149900f611e8027068e00cc111822504b9000e0138003008200f41248b6d06620d040dc807c8083000c02082490ab638b4a0480d68083009c01ec0b1015206e40194003804a0c34a028f89007600f43228f4b062e0bac0018f22807b009c1a38f4a807700947c28d89013a3b1201ccf69281208cc78c4033815e01f200fc0e3024100767508d451c12013c739400d9d3e3f4c74989d480170034065800b003e00148d0897e801700cc00f821d20a21f943858039232e047c042801d003e468427c800b03fa3afc5768593189a081c57b40338066007c8d08af88073294c8d0801e803b07f42fe8e5f003e07f48a586bf001600147e7803b072600e400e843502e636b472680251d3a4c4c7c284fb0fc6208c0e987450f4217f4039808f036e2324326403b803e002c01c81fd003a032c2f186691d3a3f3c2f791a115d600f40128441006a40fc7e0403383fa00e400e84e1000a033a00fc0330dae00e400281fd0f7a007403080cb003e1b5c0028af3130e031458185930b16163c4a88b2501c20de45ad817d00f500ce0fe8039003a00cc57984d5000a13440774033808200e400e80cb000a00cc0228a5f130e2c9c36381bf007603ec0478b1701b63afa022c039003a032c00284d501de01ec0c383b50f261cb483681cb033613044c240338066297c26a92e880670de40208033008a011c593814f00a9011e43e84d501a603fa022c0410066164c00280450942255a019c041000a21f41618033008e011426a807b01fe0e2c33e8679131604340428b08808b0014047804480670b0c1bc8039003a032c002804b09aa2c9c019805503ba4752025c07b02b211141c58793288e262a023c041022a0de401c801d000a01c4025898713160e2c1bf807b12fa011c8eb828f0b3d012e0388039003a032c0df8085010203d40228047038e127c02f4047800a13640cb8495179e22740e489c6808b0de402086010072007443e817f27323afc0e780f0808300e400e80cb00160014823914b0bfa1afc5798a5f130e03140df83bd01f61e4c58b870d200a047c44584411db63e1407782a923ae4e62005c0050bde15bc01c800b03fa178c00e914b0bfa19a406586bf00822bcc52f8987018a0ef413d913a80834684020403d83ee00f457c404194a607dc57c827b007b047c10e8fe720a100ee579898722760eda019caf3130e182c58b400b801a00e4704803b006600e42f780250082002c21a84411d321694144400b800a15bc01e803b208e02e4077889d03aa073c02281450dba002c75f40458ade00e46a2802500820f0401d80cb002e17bc72e919d045a014c495874909625084227817702ba0a740fd87fb031a3ca409b86ef016639aa01ec0391cf100ee2b7803926d600ec1ff8062807715bc0b740338072) (ReplayFast.packedGroup 4 0x2db47f8824b002614540fe825d067a000c085862304460de4015839b0cea0234138811d151e05bca03400f8012009c058400d802a003401e849d1cbd003600a8001001e003411d8009003e1eca00ac001001e003411d800900360054012919d20823f8c00fc3370079005600d8015019a009c4d9803d064e026c3c987e72236042200dca55002a07f4000800f001a08ec00480cd004e467413d82a915d2270c01e8029066e173c2ea8afc802b003c17280230012003c0668001001a36b402e83370b02009c4d98a4f14a605740af936901bd003e004824d002a003c0008019001a000a00cc127046a002401381fd067a007c1a382b1074618fc1cd4015801e08ec0048027024e04b400a80bd18520cf411c8038802b0004006823b233a2932007c025001a00040078015006228ba00ac00f0a8e00140418001001a08ec08c843d095202ec8ce855b0059003e00080050106003401383ff001e044c21e80b705ae00541f2400d8012003443e8025003200ec00d8d60803310d40128009000215bc0668005010637e421e81850bee50bc40888131a0204c43f38795041614049f38af2801b0094021800103d208ec002811900420f4c3d187050e8e00640418091006a0b948198f0b0ab6003201ac0090cbe032200cc025004200d400c81e90086)) (q (ReplayFast.packedGroup 3 0x5e00a80090002467400b8019066e3f8c0068ea1000a11bc012936b1a8a00dc74f8e810d1a2c2406386d510d21104017401980120004013833d0032000a00bc015024e00240068e9f004a00041ff8021233a1ecc209806d20f60cdc2b580dd0066007200ac001002a04d401e80090cbe00540fe829d001a006c00b8e5d003e00049b54017801a000400a8d45007a1914004811900463a7400b81e71d2a3f8c83d83370032028a011c03d0043197c004401f801a00046a2803d0c8a002408c805301161bd47f7826304c21434186824d1d4200941728d348037000412e82271cbd005601e80090002009c05480070022) (q (ReplayFast.packedGroup 2 0x40138009000a02a400380111fe2092c0098515001e07f412e833d0c46088c31c800324fa054c1388a8f07f205bc75f40058012001432f803c800b003400a8025002e1ae400280830002420c08c919d26d611bc05d8e6a802f00f4004865f002a0094000800d26d646740048e9f0032005c1bc82fb0039) (ReplayFast.packedGroup 0 0xb0582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29705 : (runProg 6 (evenMask 217) (s29705,get4 s29705 0) p29705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29705 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R (R Z5074 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1821,(R Z6062 u98 98),Z1821,Z1821⟩,⟨(R u88 Z2903 88),(R Z7037 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z158,Z4116,Z158,Z158⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5258 u84 84) u96 96),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6426 u105 105),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3175,(R (R Z7241 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z317 15),Z4397,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1325,(R (R Z5377 u22 22) u86 86),Z1325,Z1325⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R (R Z6648 u40 40) u104 104) u118 118),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3375,(R Z7450 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4789 u22 22) u86 86),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1506,(R Z5723 u96 96),Z1506,Z1506⟩,⟨Z2666,(R (R Z6827 u28 28) u118 118),Z2666,Z2666⟩,⟨Z3593,(R (R Z7698 u40 40) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),Z5134,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1886,(R Z6128 u74 74),Z1886,Z1886⟩,⟨(R Z2990 u42 42),(R (R Z7097 u74 74) u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z192 u84 84),Z4180,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1142,(R Z5308 u84 84),Z1142,Z1142⟩,⟨(R u108 Z2287 108),(R (R (R Z6468 u28 28) u40 40) u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3241 63),(R (R (R Z7277 u40 40) u104 104) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4560,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1377,(R (R Z5408 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u113 Z2531 113),(R Z6725 u105 105),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3436,(R Z7578 u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z632 15),Z4872,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1551 u86 86),Z5783,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2700,(R (R Z6849 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3639,(R (R Z7746 u98 98) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u22 22),Z5179,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u110 Z1959 110),(R Z6186 u28 28),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7130 u40 40) u74 74) u98 98) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4257 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5335 u22 22) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u110 Z2376 110),(R Z6528 u118 118),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u63 Z3265 63),(R Z7343 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4676,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1443 u96 96),(R Z5532 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2548 49),Z6755,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R (R (R Z7617 u40 40) u104 104) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z682,(R (R (R Z4941 u22 22) u86 86) u96 96),Z682,Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5906 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2776 u22 22),(R (R Z6910 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3688,(R (R Z7800 u40 40) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z938,(R (R (R Z5205 u22 22) u84 84) u86 86),Z938,Z938⟩,⟨Z2102,(R (R Z6268 u40 40) u104 104),Z2102,Z2102⟩,⟨(R Z3119 u122 122),(R Z7186 u118 118),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z282,(R (R Z4290 u22 22) u86 86),Z282,Z282⟩,⟨Z1286,(R (R Z5354 u22 22) u86 86),Z1286,Z1286⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R Z6568 u98 98) u122 122),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3317,(R Z7395 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z524 15),Z4756,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1481,Z5668,Z1481,Z1481⟩,⟨(R u113 Z2624 113),Z6790,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,(R (R Z7665 u28 28) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),Z5012,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1773,(R Z5992 u98 98),Z1773,Z1773⟩,⟨(R u127 Z2840 127),(R (R Z6985 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R Z5079 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6078 u105 105),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2921 49),(R (R (R Z7046 u40 40) u74 74) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z162,(R (R Z4127 u22 22) u86 86),Z162,Z162⟩,⟨(R Z1048 u22 22),(R (R Z5266 u84 84) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2275 108),(R Z6446 u122 122),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3188,(R Z7249 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z331 79),Z4448,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5381 u22 22) u86 86),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u49 Z2510 49),(R (R Z6668 u105 105) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3394,(R (R Z7471 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4797 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1513,(R Z5739 u96 96),Z1513,Z1513⟩,⟨Z2678,(R (R Z6832 u40 40) u104 104),Z2678,Z2678⟩,⟨Z3613,(R (R (R Z7717 u40 40) u104 104) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z810 u96 96),(R Z5139 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1900,(R Z6140 u74 74),Z1900,Z1900⟩,⟨(R u63 Z3023 63),(R (R Z7107 u28 28) u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2312,(R (R Z6488 u28 28) u118 118),Z2312,Z2312⟩,⟨(R u127 Z3250 127),(R Z7297 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4584,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1387,(R (R Z5415 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u113 Z2535 113),(R Z6735 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z7587 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z646 79),(R Z4910 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5804,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6862 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R (R (R (R Z7752 u40 40) u98 98) u104 104) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3922,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z5192,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1999 u40 40),(R Z6194 u98 98),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3082,(R (R Z7139 u74 74) u105 105),Z3082,Z3082⟩⟩,⟨⟨Z244,(R (R Z4262 u22 22) u86 86),Z244,Z244⟩,⟨Z1248,(R (R Z5339 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6537 u98 98),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3269 63),(R Z7351 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z470,Z4696,Z470,Z470⟩,⟨Z1447,Z5553,Z1447,Z1447⟩,⟨(R u113 Z2571 113),(R Z6762 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3498,(R Z7635 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4946 u22 22) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5926 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R (R Z6925 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3704,(R (R Z7817 u118 118) u122 122),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4060 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R Z5223 u84 84),Z960,Z960⟩,⟨Z2189,(R Z6310 u98 98),Z2189,Z2189⟩,⟨(R u63 Z3136 63),Z7194,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4298 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1294,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6600 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3322,(R (R Z7416 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z544 79),Z4767,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1491,Z5704,Z1491,Z1491⟩,⟨(R u113 Z2635 113),Z6807,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R (R (R Z7672 u28 28) u40 40) u104 104) u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z736 15),Z5047,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1789,(R (R Z6004 u40 40) u104 104),Z1789,Z1789⟩,⟨(R u127 Z2849 127),(R (R (R Z6994 u40 40) u98 98) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R (R Z5085 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 Z1864 108),(R Z6100 u122 122),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2956 113),(R Z7057 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z174,Z4144,Z174,Z174⟩,⟨Z1065,(R Z5275 u84 84),Z1065,Z1065⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6454 u28 28) u98 98),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3201 u46 46),(R (R Z7255 u98 98) u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z341 79),Z4464,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1363 u28 28),(R (R Z5387 u22 22) u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2519 49),(R (R Z6712 u118 118) u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3412,(R Z7486 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u108 Z611 108),Z4822,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1526 u22 22),(R Z5750 u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2687,(R Z6838 u122 122),Z2687,Z2687⟩,⟨Z3617,(R (R Z7732 u118 118) u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5146 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1922,(R (R Z6148 u74 74) u105 105),Z1922,Z1922⟩,⟨(R u63 Z3037 63),(R (R (R Z7116 u28 28) u74 74) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4218 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1162 88),(R (R Z5326 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2318 u46 46),Z6504,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3254 127),Z7321,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4608,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1392,(R Z5420 u96 96),Z1392,Z1392⟩,⟨(R u113 Z2540 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R Z7594 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z657 79),Z4920,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5816,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2744 113),(R (R (R Z6868 u40 40) u104 104) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,(R (R Z7766 u98 98) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3958,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z915 u86 86),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2024 u104 104),(R (R Z6208 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R (R (R Z7157 u40 40) u74 74) u104 104) u122 122),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1262,(R (R Z5343 u22 22) u86 86),Z1262,Z1262⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u63 Z3273 63),(R Z7359 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4716,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1455,Z5613,Z1455,Z1455⟩,⟨(R u49 Z2596 49),Z6768,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3506,(R (R Z7644 u28 28) u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4951 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1734 u42 42),(R Z5960 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u63 Z2815 63),(R (R Z6964 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3721,(R (R (R Z7831 u40 40) u104 104) u122 122),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,⟨(R Z966 u84 84),(R Z5230 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2214 u44 44),(R Z6346 u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R Z7217 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4308 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1298,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6628 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R (R (R Z7427 u28 28) u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z557 79),(R Z4779 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,(R Z5713 u96 96),Z1495,Z1495⟩,⟨Z2652,(R Z6816 u118 118),Z2652,Z2652⟩,⟨Z3560,(R (R Z7686 u28 28) u122 122),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z6026 u122 122),Z1808,Z1808⟩,⟨Z2860,(R (R Z7000 u98 98) u122 122),Z2860,Z2860⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),Z5105,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1874,(R Z6118 u74 74),Z1874,Z1874⟩,⟨Z2978,(R (R Z7072 u74 74) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R Z188 u84 84),Z4156,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1074 u86 86),(R Z5282 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6464 u28 28),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3233 63),(R (R Z7265 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z353,(R Z4538 u96 96),Z353,Z353⟩,⟨Z1370,(R (R Z5396 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u113 Z2527 113),Z6720,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R (R (R Z7571 u28 28) u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),(R Z4854 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1545,Z5757,Z1545,Z1545⟩,⟨(R Z2696 u84 84),(R (R Z6842 u98 98) u105 105),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3632,(R (R Z7739 u98 98) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5156,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,(R (R Z6168 u74 74) u122 122),Z1931,Z1931⟩,⟨(R u127 Z3051 127),(R Z7125 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4248 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,(R (R Z5330 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u110 Z2331 110),(R Z6511 u105 105),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3260 127),(R (R Z7333 u28 28) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4620,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R Z5521 u96 96),Z1430,Z1430⟩,⟨(R u49 Z2544 49),Z6751,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z7603 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z669,(R (R Z4937 u22 22) u86 86),Z669,Z669⟩,⟨(R Z1629 u28 28),Z5874,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2761,(R Z6882 u122 122),Z2761,Z2761⟩,⟨Z3682,(R (R Z7779 u40 40) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4000,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z925,(R (R (R Z5200 u22 22) u84 84) u86 86),Z925,Z925⟩,⟨Z2029,(R Z6248 u28 28),Z2029,Z2029⟩,⟨(R u108 Z3114 108),Z7177,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4276 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1273,(R (R Z5350 u22 22) u86 86),Z1273,Z1273⟩,⟨(R u110 Z2389 110),(R Z6558 u98 98),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3295 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4737,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1471,(R Z5655 u96 96),Z1471,Z1471⟩,⟨(R u49 Z2610 49),Z6782,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,(R (R (R Z7650 u28 28) u98 98) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u110 Z717 110),(R Z5003 u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R (R (R Z6975 u28 28) u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3739,(R (R Z7852 u118 118) u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z150,Z4104,Z150,Z150⟩,⟨Z980,(R (R Z5247 u84 84) u96 96),Z980,Z980⟩,⟨Z2235,Z6408,Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R (R (R Z7231 u28 28) u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4312 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1308,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1308,Z1308⟩,⟨Z2454,(R (R Z6644 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3357,(R (R Z7437 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z576,(R (R Z4785 u22 22) u86 86),Z576,Z576⟩,⟨Z1500,(R Z5717 u96 96),Z1500,Z1500⟩,⟨Z2657,(R Z6821 u28 28),Z2657,Z2657⟩,⟨Z3578,(R (R (R Z7690 u40 40) u98 98) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z748 79),(R Z5064 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,Z6050,Z1814,Z1814⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7020 u40 40) u104 104) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R (R Z5076 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1822,(R Z6064 u98 98),Z1822,Z1822⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7040 u74 74),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z159,(R Z4121 u84 84),Z159,Z159⟩,⟨Z1023,(R (R Z5259 u84 84) u96 96),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6428 u105 105),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3177,Z7245,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z318 15),Z4432,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1335 u74 74),(R (R Z5378 u22 22) u86 86),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z6650 u40 40) u104 104) u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3378,(R (R Z7451 u98 98) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4790 u22 22) u86 86),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1507,(R Z5724 u96 96),Z1507,Z1507⟩,⟨Z2667,(R (R Z6828 u28 28) u122 122),Z2667,Z2667⟩,⟨Z3595,Z7702,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),Z5135,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1891,(R (R Z6130 u74 74) u98 98),Z1891,Z1891⟩,⟨(R Z2991 u42 42),(R Z7099 u74 74),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z193 u84 84),Z4184,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1148,(R (R Z5313 u22 22) u86 86),Z1148,Z1148⟩,⟨(R u108 Z2288 108),(R (R Z6472 u28 28) u105 105),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3247 63),(R Z7290 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4572,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5412 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u113 Z2532 113),(R Z6729 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R (R Z7581 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z633 15),Z4894,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5784,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2701 49),(R Z6855 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3641,(R (R Z7747 u98 98) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z888,Z5188,Z888,Z888⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z6188 u28 28),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z3068,(R (R (R Z7131 u74 74) u98 98) u105 105),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4258 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R (R Z5336 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u110 Z2377 110),(R Z6530 u122 122),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3266 63),Z7345,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4680,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R Z1444 u84 84),(R Z5533 u96 96),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2549 49),Z6756,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R (R Z7621 u105 105) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z683,(R (R Z4942 u22 22) u86 86),Z683,Z683⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5910,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2777 u22 22),(R Z6920 u28 28),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3697,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z940,(R (R (R Z5206 u22 22) u84 84) u86 86),Z940,Z940⟩,⟨(R Z2104 u42 42),(R Z6292 u122 122),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,(R Z7187 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z284,(R (R Z4292 u22 22) u86 86),Z284,Z284⟩,⟨Z1287,(R (R Z5359 u22 22) u86 86),Z1287,Z1287⟩,⟨(R u110 Z2394 110),(R (R Z6574 u40 40) u104 104),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3318,(R (R Z7397 u118 118) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z531 15),(R Z4757 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,Z5677,Z1482,Z1482⟩,⟨(R u113 Z2632 113),(R Z6791 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R (R (R (R Z7667 u28 28) u40 40) u104 104) u105 105),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z732 15),Z5025,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1782,Z5996,Z1782,Z1782⟩,⟨(R u127 Z2841 127),(R Z6990 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R (R Z5080 u22 22) u86 86),Z758,Z758⟩,⟨(R u108 Z1852 108),(R Z6080 u105 105),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2926 49),(R (R Z7051 u74 74) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z164,(R (R Z4128 u22 22) u86 86),Z164,Z164⟩,⟨Z1049,(R (R Z5267 u84 84) u96 96),Z1049,Z1049⟩,⟨(R u108 Z2276 108),(R Z6448 u122 122),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3190,(R (R (R Z7250 u40 40) u98 98) u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z334 79),Z4452,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5382 u22 22) u86 86),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u49 Z2514 49),(R (R Z6670 u105 105) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R (R (R Z7472 u40 40) u104 104) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z608,(R (R Z4798 u22 22) u86 86),Z608,Z608⟩,⟨Z1516,(R Z5747 u96 96),Z1516,Z1516⟩,⟨Z2679,(R Z6833 u105 105),Z2679,Z2679⟩,⟨Z3614,(R (R Z7722 u105 105) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5140 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1918,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1918,Z1918⟩,⟨(R u63 Z3024 63),(R (R (R Z7108 u28 28) u74 74) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R (R Z5317 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2314,(R (R Z6492 u28 28) u122 122),Z2314,Z2314⟩,⟨(R u127 Z3251 127),(R (R Z7300 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4589,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1388,(R (R Z5416 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u113 Z2536 113),(R (R Z6736 u28 28) u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,(R Z7589 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z647 79),Z4911,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5812,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R (R (R Z6863 u40 40) u104 104) u105 105),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3938,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z5193 u22 22) u84 84) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z2001 u40 40),Z6200,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R (R Z7145 u40 40) u74 74) u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z247,(R (R Z4263 u22 22) u86 86),Z247,Z247⟩,⟨Z1256,(R (R Z5340 u22 22) u86 86),Z1256,Z1256⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6538 u98 98),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u63 Z3270 63),(R Z7352 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z471,Z4704,Z471,Z471⟩,⟨Z1452,Z5555,Z1452,Z1452⟩,⟨(R (R (R Z2593 u98 98) u118 118) u122 122),(R Z6763 u122 122),(R (R (R Z2593 u98 98) u118 118) u122 122),(R (R (R Z2593 u98 98) u118 118) u122 122)⟩,⟨Z3500,(R (R (R Z7636 u28 28) u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4948 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5951 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2808 63),(R Z6936 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3706,(R (R (R Z7820 u40 40) u104 104) u105 105),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,(R (R Z5224 u84 84) u96 96),Z961,Z961⟩,⟨Z2203,(R (R Z6322 u40 40) u104 104),Z2203,Z2203⟩,⟨(R u63 Z3138 63),(R (R Z7195 u40 40) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z295,(R (R Z4300 u22 22) u86 86),Z295,Z295⟩,⟨Z1295,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6603 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,(R Z7423 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1492,Z5706,Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R Z6808 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,(R (R (R Z7676 u28 28) u105 105) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z741 15),Z5051,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1796,(R Z6006 u105 105),Z1796,Z1796⟩,⟨(R u127 Z2850 127),(R (R Z6995 u98 98) u105 105),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R Z5086 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6104 u74 74),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2961 u105 105) u122 122),(R (R (R Z7061 u40 40) u74 74) u104 104),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩⟩,⟨⟨Z178,(R Z4146 u96 96),Z178,Z178⟩,⟨(R Z1070 u86 86),(R Z5276 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6456 u28 28) u98 98),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u110 Z3213 110),(R (R Z7256 u98 98) u122 122),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4470 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1364 u28 28),(R (R Z5388 u22 22) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2524 49),Z6716,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3415,(R (R Z7488 u118 118) u122 122),Z3415,Z3415⟩⟩,⟨⟨(R Z612 u74 74),(R Z4838 u96 96),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1532,(R Z5751 u96 96),Z1532,Z1532⟩,⟨Z2690,(R Z6839 u98 98),Z2690,Z2690⟩,⟨Z3618,(R Z7733 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5148,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,(R (R Z6162 u74 74) u118 118),Z1923,Z1923⟩,⟨(R u127 Z3045 127),(R (R (R Z7117 u28 28) u74 74) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4222 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1167,(R (R Z5327 u22 22) u86 86),Z1167,Z1167⟩,⟨(R Z2319 u46 46),(R (R Z6505 u40 40) u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3255 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z406,Z4613,Z406,Z406⟩,⟨Z1393,Z5509,Z1393,Z1393⟩,⟨Z2541,(R (R Z6747 u74 74) u122 122),Z2541,Z2541⟩,⟨Z3462,(R (R Z7595 u98 98) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5859,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2745 113),(R (R Z6872 u105 105) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3665,(R (R Z7767 u98 98) u122 122),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3966,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z917,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z917,Z917⟩,⟨(R Z2025 u104 104),(R Z6226 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u108 Z3105 108),Z7173,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z269,(R (R (R Z4271 u22 22) u86 86) u96 96),Z269,Z269⟩,⟨Z1264,(R (R Z5346 u22 22) u86 86),Z1264,Z1264⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R (R Z6544 u40 40) u98 98) u104 104),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u63 Z3274 63),(R (R Z7360 u98 98) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4720,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1464,Z5621,Z1464,Z1464⟩,⟨(R u49 Z2597 49),(R Z6769 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3510,(R (R (R (R Z7645 u28 28) u40 40) u98 98) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z711,Z4970,Z711,Z711⟩,⟨Z1735,Z5968,Z1735,Z1735⟩,⟨(R u63 Z2820 63),(R Z6969 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3724,(R (R (R (R Z7832 u40 40) u104 104) u118 118) u122 122),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z146,Z4092,Z146,Z146⟩,⟨(R Z967 u84 84),(R Z5231 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z2223 108),(R Z6348 u122 122),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3153 127),(R (R Z7220 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4309 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1305,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1305,Z1305⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6630 u40 40) u104 104) u105 105),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R Z7431 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z562,(R Z4780 u84 84),Z562,Z562⟩,⟨Z1496,(R Z5714 u96 96),Z1496,Z1496⟩,⟨Z2654,(R Z6817 u122 122),Z2654,Z2654⟩,⟨Z3561,(R (R (R Z7687 u28 28) u118 118) u122 122),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z745 79),(R Z5061 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R Z6028 u122 122),Z1809,Z1809⟩,⟨Z2870,(R (R Z7009 u40 40) u104 104),Z2870,Z2870⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z5106,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1879,(R Z6120 u74 74),Z1879,Z1879⟩,⟨Z2980,(R Z7074 u74 74),Z2980,Z2980⟩⟩,⟨⟨Z189,Z4160,Z189,Z189⟩,⟨Z1075,(R Z5283 u84 84),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R (R Z6465 u28 28) u40 40) u104 104),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3234 63),(R (R (R Z7272 u40 40) u104 104) u105 105),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z354,(R Z4546 u96 96),Z354,Z354⟩,⟨Z1371,(R (R Z5404 u22 22) u86 86),Z1371,Z1371⟩,⟨(R u113 Z2528 113),(R Z6721 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R Z7575 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R Z4855 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5758,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2697 u84 84),(R Z6845 u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3633,(R (R Z7740 u98 98) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,Z5162,Z864,Z864⟩,⟨Z1934,Z6172,Z1934,Z1934⟩,⟨(R u127 Z3056 127),(R (R Z7126 u74 74) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4250 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R (R Z5331 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2341,(R Z6512 u105 105),Z2341,Z2341⟩,⟨(R u127 Z3261 127),(R (R (R Z7336 u28 28) u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4628,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1436,Z5523,Z1436,Z1436⟩,⟨(R u49 Z2545 49),(R Z6752 u28 28),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,(R (R (R Z7612 u40 40) u104 104) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z671,(R (R Z4938 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1630 u24 24),Z5875,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2767,(R (R Z6883 u118 118) u122 122),Z2767,Z2767⟩,⟨Z3683,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,(R (R (R Z5202 u22 22) u84 84) u86 86),Z934,Z934⟩,⟨Z2095,(R Z6256 u98 98),Z2095,Z2095⟩,⟨Z3115,(R Z7178 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4278 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1282,(R (R Z5351 u22 22) u86 86),Z1282,Z1282⟩,⟨(R u110 Z2390 110),(R (R Z6562 u98 98) u118 118),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3296 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4742,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1478,(R Z5659 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2621 113),(R Z6783 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,(R (R (R Z7653 u28 28) u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z718 u74 74),(R Z5008 u96 96),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1770,Z5987,Z1770,Z1770⟩,⟨Z2829,(R Z6979 u28 28),Z2829,Z2829⟩,Z3741⟩⟩,⟨⟨⟨Z152,Z4106,Z152,Z152⟩,⟨Z986,(R Z5248 u84 84),Z986,Z986⟩,⟨(R Z2241 u105 105),(R Z6410 u98 98),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u127 Z3164 127),(R Z7235 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4356,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1315,(R (R Z5373 u22 22) u86 86),Z1315,Z1315⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z6645 u40 40) u104 104) u118 118),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3359,Z7441,Z3359,Z3359⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4786 u22 22) u86 86),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1501,(R Z5719 u96 96),Z1501,Z1501⟩,⟨Z2662,(R (R (R Z6822 u28 28) u40 40) u104 104),Z2662,Z2662⟩,⟨Z3579,(R Z7694 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z749 79),(R Z5069 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R Z6056 u28 28),Z1815,Z1815⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7021 u40 40) u104 104) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,(R (R Z6074 u40 40) u104 104),Z1828,Z1828⟩,⟨Z2912,(R (R Z7043 u74 74) u98 98),Z2912,Z2912⟩⟩,⟨⟨Z160,(R (R Z4125 u22 22) u86 86),Z160,Z160⟩,⟨(R Z1045 u22 22),(R (R Z5264 u84 84) u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2273 108),(R Z6443 u118 118),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3182,(R Z7246 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z320 15),Z4436,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5379 u22 22) u86 86),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u110 (R u108 Z2493 108) 110),(R (R (R Z6651 u40 40) u104 104) u122 122),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨Z3380,(R (R Z7452 u98 98) u122 122),Z3380,Z3380⟩⟩,⟨⟨Z599,(R (R Z4794 u22 22) u86 86),Z599,Z599⟩,⟨Z1510,(R Z5727 u96 96),Z1510,Z1510⟩,⟨Z2670,(R Z6829 u98 98),Z2670,Z2670⟩,⟨Z3598,(R (R Z7715 u40 40) u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),Z5136,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1894,(R (R Z6132 u74 74) u98 98),Z1894,Z1894⟩,⟨Z3018,(R (R (R Z7100 u40 40) u74 74) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z194,Z4186,Z194,Z194⟩,⟨(R Z1153 u24 24),(R (R Z5314 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2293 108),(R Z6482 u28 28),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3248 127),(R Z7295 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4576,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R (R Z5413 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u113 Z2533 113),(R Z6730 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3439,Z7585,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4905 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1553,Z5785,Z1553,Z1553⟩,⟨(R u49 Z2706 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R (R (R (R Z7748 u40 40) u98 98) u104 104) u105 105),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z889 u22 22),Z5189,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1989,Z6190,Z1989,Z1989⟩,⟨Z3071,(R (R (R Z7135 u74 74) u98 98) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4259 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1236,(R (R Z5337 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u110 Z2378 110),(R Z6532 u122 122),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3267 63),(R (R Z7346 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z460,Z4684,Z460,Z460⟩,⟨(R (R Z1445 u84 84) u96 96),Z5548,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2550 49),(R (R Z6757 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z7630 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z688,(R (R Z4943 u22 22) u86 86),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5915 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2778 u22 22),Z6921,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3701,(R (R (R Z7802 u40 40) u104 104) u122 122),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,(R (R (R Z5207 u22 22) u84 84) u86 86),Z941,Z941⟩,⟨(R Z2107 u42 42),(R Z6304 u28 28),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3127 63),Z7191,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z286,(R (R Z4294 u22 22) u86 86),Z286,Z286⟩,⟨Z1288,(R (R Z5361 u22 22) u86 86),Z1288,Z1288⟩,⟨(R u110 Z2398 110),(R (R Z6576 u40 40) u104 104),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3319,(R Z7411 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z539 79),Z4758,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1483,Z5678,Z1483,Z1483⟩,⟨(R u113 Z2633 113),(R Z6792 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R (R (R Z7670 u28 28) u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z733 15),Z5026,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1783,Z6000,Z1783,Z1783⟩,⟨(R u127 Z2846 127),(R Z6992 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u15 Z759 15),(R (R Z5082 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z1853 108),(R Z6096 u118 118),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2932 49),(R (R Z7052 u74 74) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z165,Z4140,Z165,Z165⟩,⟨Z1063,(R Z5268 u84 84),Z1063,Z1063⟩,⟨(R u108 Z2277 108),(R Z6450 u28 28),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3195,(R (R Z7251 u98 98) u105 105),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z335 79),Z4456,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R (R Z5384 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u49 Z2515 49),(R (R Z6672 u105 105) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R (R (R Z7473 u40 40) u104 104) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u108 Z609 108),(R Z4815 u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1519,(R Z5748 u96 96),Z1519,Z1519⟩,⟨Z2684,Z6836,Z2684,Z2684⟩,⟨Z3615,(R Z7730 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5144 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1919,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1919,Z1919⟩,⟨(R u63 Z3025 63),(R (R (R (R Z7111 u28 28) u40 40) u74 74) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4199 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R (R Z5318 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2315,(R Z6496 u98 98),Z2315,Z2315⟩,⟨(R u127 Z3252 127),Z7304,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4600,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1389,(R (R Z5417 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u113 Z2537 113),(R Z6737 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R (R (R Z7590 u40 40) u98 98) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z648 79),Z4917,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5814,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3654,(R (R (R Z7757 u98 98) u105 105) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5194 u22 22) u84 84) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2002 u40 40),(R (R Z6206 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R (R Z7155 u40 40) u74 74) u104 104),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z249,(R (R Z4266 u22 22) u86 86),Z249,Z249⟩,⟨Z1259,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1259,Z1259⟩,⟨(R u110 Z2382 110),(R (R (R Z6541 u40 40) u98 98) u104 104),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3271 63),(R Z7354 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z473,Z4712,Z473,Z473⟩,⟨Z1453,(R Z5598 u96 96),Z1453,Z1453⟩,⟨Z2594,Z6764,Z2594,Z2594⟩,⟨Z3501,(R (R Z7641 u28 28) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z705,(R (R Z4949 u22 22) u86 86),Z705,Z705⟩,⟨Z1724,Z5956,Z1724,Z1724⟩,⟨(R u63 Z2811 63),(R Z6959 u28 28),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3716,(R (R (R (R Z7822 u40 40) u104 104) u105 105) u122 122),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z964 u84 84),(R Z5225 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2204,(R Z6328 u105 105),Z2204,Z2204⟩,⟨(R u63 Z3140 63),Z7199,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4302 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1296,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6604 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R (R Z7424 u28 28) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),(R Z4770 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,Z5707,Z1493,Z1493⟩,⟨Z2645,(R (R Z6811 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3557,(R (R (R Z7677 u28 28) u105 105) u122 122),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z742 79),Z5053,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1797,(R Z6008 u105 105),Z1797,Z1797⟩,⟨(R u127 Z2852 127),(R Z6998 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z5087 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R Z6110 u74 74),Z1871,Z1871⟩,⟨Z2966,(R (R Z7067 u74 74) u122 122),Z2966,Z2966⟩⟩,⟨⟨Z180,Z4152,Z180,Z180⟩,⟨(R Z1071 u86 86),(R Z5279 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6460 u28 28),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u110 Z3219 110),(R (R Z7258 u40 40) u104 104),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z344 79),Z4510,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1366 u28 28),(R (R Z5389 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2525 113),Z6718,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z7567 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z618,Z4848,Z618,Z618⟩,⟨Z1533,(R Z5752 u96 96),Z1533,Z1533⟩,⟨Z2694,(R Z6840 u98 98),Z2694,Z2694⟩,⟨Z3619,(R (R (R Z7734 u40 40) u98 98) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5153,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1924,(R (R Z6164 u74 74) u118 118),Z1924,Z1924⟩,⟨(R u127 Z3049 127),(R (R Z7118 u74 74) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4234 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,(R (R Z5328 u22 22) u86 86),Z1168,Z1168⟩,⟨(R u110 Z2329 110),(R (R Z6507 u40 40) u104 104),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3257 127),(R Z7330 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4616,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1423,(R Z5510 u96 96),Z1423,Z1423⟩,⟨(R u49 Z2542 49),Z6748,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,(R (R Z7596 u98 98) u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z659 79),(R Z4923 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5869,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2750 u118 118),(R (R Z6873 u105 105) u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3672,(R (R (R Z7768 u98 98) u118 118) u122 122),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3976,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,(R (R (R Z5198 u22 22) u84 84) u86 86),Z922,Z922⟩,⟨(R Z2027 u104 104),(R Z6232 u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3106,Z7175,Z3106,Z3106⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1265,(R (R Z5348 u22 22) u86 86),Z1265,Z1265⟩,⟨(R u110 (R u106 Z2387 106) 110),(R (R Z6546 u98 98) u105 105),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3291 127),(R (R Z7361 u98 98) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4724,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1465,Z5622,Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3512,(R (R (R Z7646 u28 28) u98 98) u105 105),Z3512,Z3512⟩⟩,⟨⟨(R u110 Z712 110),(R Z4991 u96 96),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1736 u42 42),Z5972,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z2821 63),(R (R Z6972 u28 28) u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3733,(R (R Z7841 u105 105) u122 122),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z147,Z4098,Z147,Z147⟩,⟨Z973,(R Z5232 u84 84),Z973,Z973⟩,⟨(R u108 Z2224 108),(R Z6404 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3154 127),(R Z7226 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z300,(R (R Z4310 u22 22) u86 86),Z300,Z300⟩,⟨Z1306,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1306,Z1306⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6631 u40 40) u104 104) u105 105),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R (R Z7432 u28 28) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z565,(R Z4782 u84 84),Z565,Z565⟩,⟨Z1497,(R Z5715 u96 96),Z1497,Z1497⟩,⟨Z2655,(R Z6818 u28 28),Z2655,Z2655⟩,⟨Z3572,(R Z7688 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5062 u84 84) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R Z6030 u74 74),Z1812,Z1812⟩,⟨(R Z2880 u40 40),(R (R (R Z7016 u40 40) u104 104) u105 105),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z5117,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1880,(R (R Z6124 u28 28) u74 74),Z1880,Z1880⟩,⟨Z2987,(R (R (R Z7075 u40 40) u74 74) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R Z190 u84 84),Z4168,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R Z5303 u84 84),Z1129,Z1129⟩,⟨(R u108 Z2285 108),(R (R (R Z6466 u28 28) u40 40) u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3237 63),(R (R Z7275 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z364,(R Z4550 u96 96),Z364,Z364⟩,⟨Z1375,(R (R Z5405 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u113 Z2529 113),Z6723,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3433,(R (R Z7576 u28 28) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z630 15),(R Z4858 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5759,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2698 u84 84),(R (R Z6846 u98 98) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3635,(R (R (R Z7741 u40 40) u98 98) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z879,Z5163,Z879,Z879⟩,⟨Z1943,Z6174,Z1943,Z1943⟩,⟨(R u127 Z3057 127),(R (R Z7127 u74 74) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4254 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5332 u22 22) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2347 u105 105),(R Z6525 u118 118),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u127 Z3263 127),(R Z7340 u28 28),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4636,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5528,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2546 49),Z6753,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,(R (R Z7615 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z676,(R (R Z4939 u22 22) u86 86),Z676,Z676⟩,⟨(R (R Z1631 u24 24) u28 28),Z5879,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2774,(R (R (R Z6894 u40 40) u74 74) u104 104),Z2774,Z2774⟩,⟨Z3684,(R (R (R Z7781 u40 40) u104 104) u122 122),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z935,(R (R (R Z5203 u22 22) u84 84) u86 86),Z935,Z935⟩,⟨Z2096,Z6260,Z2096,Z2096⟩,⟨(R u108 Z3116 108),(R (R Z7181 u40 40) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z275,(R (R Z4280 u22 22) u86 86),Z275,Z275⟩,⟨Z1283,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1283,Z1283⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R Z6564 u98 98) u118 118),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3298 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4747,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,(R Z5660 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2622 113),Z6785,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,(R (R Z7658 u28 28) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z727 15),(R Z5009 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1771,Z5988,Z1771,Z1771⟩,⟨(R u127 Z2834 127),(R (R Z6980 u28 28) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩⟩,⟨⟨⟨Z155,Z4108,Z155,Z155⟩,⟨(R (R Z991 u24 24) u28 28),(R Z5249 u84 84),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6416,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3165 127),(R (R Z7236 u28 28) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4364,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1316,(R (R Z5374 u22 22) u86 86),Z1316,Z1316⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z6646 u40 40) u104 104) u118 118),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3372,(R Z7445 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4787 u22 22) u86 86),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1503,(R Z5721 u96 96),Z1503,Z1503⟩,⟨Z2664,(R (R Z6823 u28 28) u105 105),Z2664,Z2664⟩,⟨Z3589,(R (R Z7695 u98 98) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z750 79),(R Z5072 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z6058,Z1817,Z1817⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7034 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z755 79),(R (R Z5078 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1834,(R (R Z6075 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u49 Z2920 49),(R Z7045 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z161,(R (R Z4126 u22 22) u86 86),Z161,Z161⟩,⟨(R Z1046 u22 22),(R (R Z5265 u84 84) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2274 108),(R Z6444 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3184,(R Z7248 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z328 79),Z4440,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5380 u22 22) u86 86),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u49 Z2509 49),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R Z7459 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4795 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1512,(R Z5731 u96 96),Z1512,Z1512⟩,⟨Z2671,Z6830,Z2671,Z2671⟩,⟨Z3601,(R (R (R Z7716 u40 40) u104 104) u118 118),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R Z5138 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1896,(R Z6136 u74 74),Z1896,Z1896⟩,⟨(R u63 Z3019 63),(R (R Z7106 u74 74) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z195 1),Z4188,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R (R Z5315 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,(R (R Z6485 u28 28) u118 118),Z2295,Z2295⟩,⟨(R u127 Z3249 127),Z7296,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4580,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1383,(R (R Z5414 u22 22) u86 86),Z1383,Z1383⟩,⟨(R u113 Z2534 113),(R Z6731 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z7586 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z645 79),Z4909,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5792,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6861 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3647,(R (R (R Z7751 u40 40) u98 98) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,Z5191,Z910,Z910⟩,⟨Z1990,Z6192,Z1990,Z1990⟩,⟨Z3073,(R (R (R Z7136 u74 74) u98 98) u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4260 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1247,(R (R Z5338 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z6536 u98 98),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u63 Z3268 63),Z7350,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z465,Z4688,Z465,Z465⟩,⟨(R (R Z1446 u84 84) u96 96),Z5550,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2551 49),(R Z6758 u105 105),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R (R Z7633 u28 28) u98 98),Z3496,Z3496⟩⟩,⟨⟨Z692,(R (R Z4944 u22 22) u86 86),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5918,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2779 u22 22),(R Z6922 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3703,(R Z7816 u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4058 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z943,(R Z5222 u84 84),Z943,Z943⟩,⟨(R Z2108 u42 42),Z6308,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3128 63),(R Z7192 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z288,(R (R Z4296 u22 22) u86 86),Z288,Z288⟩,⟨Z1293,(R (R Z5362 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2401,(R Z6580 u105 105),Z2401,Z2401⟩,⟨Z3320,(R Z7413 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z543 79),Z4764,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1490,Z5679,Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R Z6806 u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,(R (R (R (R Z7671 u28 28) u40 40) u104 104) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z735 15),Z5027,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,(R (R Z6002 u40 40) u104 104),Z1788,Z1788⟩,⟨(R u127 Z2847 127),(R Z6993 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z760 15),(R (R Z5084 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1854,(R Z6098 u122 122),Z1854,Z1854⟩,⟨(R u113 Z2953 113),(R Z7055 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z172,Z4142,Z172,Z172⟩,⟨Z1064,(R Z5273 u84 84),Z1064,Z1064⟩,⟨(R u108 Z2278 108),(R Z6452 u28 28),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3200 u46 46),(R Z7254 u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z340 79),Z4460,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,(R (R Z5386 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u49 Z2518 49),(R (R Z6710 u118 118) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R (R Z7478 u105 105) u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u108 Z610 108),Z4817,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1525 u22 22),(R Z5749 u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2685,(R Z6837 u118 118),Z2685,Z2685⟩,⟨Z3616,(R Z7731 u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5145 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1920,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1920,Z1920⟩,⟨(R u63 Z3036 63),(R (R Z7115 u28 28) u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4214 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),(R (R Z5323 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2316 u46 46),Z6500,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3253 127),(R Z7305 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4605,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1390,Z5419,Z1390,Z1390⟩,⟨(R u113 Z2538 113),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R (R Z7591 u98 98) u105 105),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z656 79),Z4918,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5815,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3656,(R (R (R Z7758 u98 98) u105 105) u122 122),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3954,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z914 u84 84),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2016,(R (R Z6207 u40 40) u104 104),Z2016,Z2016⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z262,(R (R (R Z4269 u22 22) u86 86) u96 96),Z262,Z262⟩,⟨Z1260,(R (R Z5342 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u110 Z2383 110),(R (R (R Z6542 u40 40) u98 98) u104 104),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3272 63),(R (R (R Z7355 u40 40) u98 98) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z480,Z4714,Z480,Z480⟩,⟨Z1454,(R Z5599 u96 96),Z1454,Z1454⟩,⟨(R u49 Z2595 49),(R Z6767 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3505,(R (R Z7642 u28 28) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4950 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1733 u42 42),(R Z5958 u74 74),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u63 Z2814 63),(R Z6961 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,Z4084,Z139,Z139⟩,⟨(R Z965 u84 84),(R Z5226 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2212 u44 44),(R Z6344 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z7216,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4306 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1297,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6608 u105 105),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R Z7426 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z555 79),(R Z4775 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z5708 u96 96),Z1494,Z1494⟩,⟨Z2647,(R Z6812 u105 105),Z2647,Z2647⟩,⟨Z3559,(R (R Z7685 u28 28) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z743 79),Z5055,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,(R Z6024 u118 118),Z1798,Z1798⟩,⟨Z2859,(R (R Z6999 u98 98) u118 118),Z2859,Z2859⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3845,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z5102,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1873,(R Z6112 u74 74),Z1873,Z1873⟩,⟨Z2976,(R Z7069 u74 74),Z2976,Z2976⟩⟩,⟨⟨Z185,Z4153,Z185,Z185⟩,⟨(R Z1072 u86 86),(R Z5281 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6462 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7264 u122 122),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4520 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R (R Z5393 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u113 Z2526 113),(R Z6719 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R (R Z7568 u28 28) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z620 15),(R Z4850 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1536,Z5755,Z1536,Z1536⟩,⟨(R Z2695 u84 84),(R (R (R Z6841 u40 40) u98 98) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3620,(R (R Z7735 u98 98) u105 105),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5155,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,(R (R Z6166 u74 74) u122 122),Z1930,Z1930⟩,⟨(R u127 Z3050 127),(R (R (R Z7121 u40 40) u74 74) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4242 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1174,Z1174⟩,⟨(R u110 Z2330 110),(R (R Z6508 u40 40) u104 104),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3258 127),(R Z7331 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4617,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1424,Z5512,Z1424,Z1424⟩,⟨(R u49 Z2543 49),Z6749,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,(R (R Z7598 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z660 79),(R Z4928 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5871,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2756,(R Z6881 u118 118),Z2756,Z2756⟩,⟨Z3680,(R (R Z7769 u40 40) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3986 u22 22) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z923,(R (R (R Z5199 u22 22) u84 84) u86 86),Z923,Z923⟩,⟨(R Z2028 u104 104),Z6244,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u108 Z3107 108),(R Z7176 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4274 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1268,(R (R Z5349 u22 22) u86 86),Z1268,Z1268⟩,⟨(R u110 Z2388 110),(R (R Z6548 u98 98) u105 105),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3292 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z512,(R (R Z4735 u22 22) u86 86),Z512,Z512⟩,⟨Z1470,(R Z5654 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2607 49),(R Z6777 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,(R (R Z7649 u28 28) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u110 Z713 110),Z5001,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1737 u42 42),(R Z5982 u28 28),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2824 63),(R Z6974 u28 28),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3735,(R (R (R Z7842 u105 105) u118 118) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z149,Z4100,Z149,Z149⟩,⟨Z974,(R Z5241 u84 84),Z974,Z974⟩,⟨(R u108 Z2225 108),Z6406,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3162 127),(R (R Z7228 u28 28) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4311 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1307,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6632 u40 40) u104 104) u105 105),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R Z7434 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z567,(R Z4783 u84 84),Z567,Z567⟩,⟨Z1499,(R Z5716 u96 96),Z1499,Z1499⟩,⟨Z2656,(R (R Z6819 u28 28) u98 98),Z2656,Z2656⟩,⟨Z3575,(R Z7689 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),(R Z5063 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R Z6032 u74 74),Z1813,Z1813⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7019 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z5129,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,(R Z6126 u74 74),Z1885,Z1885⟩,⟨(R Z2989 u42 42),(R (R Z7095 u28 28) u74 74),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z191 u84 84),Z4172,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1141,(R Z5307 u84 84),Z1141,Z1141⟩,⟨(R u108 Z2286 108),(R (R (R Z6467 u28 28) u40 40) u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3238 63),(R (R (R Z7276 u40 40) u104 104) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4556,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1376,(R (R Z5407 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,(R (R Z7577 u28 28) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z631 15),Z4859,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5760,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2699 u84 84),(R (R Z6847 u98 98) u122 122),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3637,(R Z7745 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u22 22),Z5164,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6184,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u127 Z3062 127),(R (R Z7129 u74 74) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4255 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5334 u22 22) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6527 u118 118),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3264,(R (R Z7341 u28 28) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z446 65),Z4644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5531,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2547 49),(R Z6754 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z677,(R (R Z4940 u22 22) u86 86),Z677,Z677⟩,⟨Z1659,Z5890,Z1659,Z1659⟩,⟨(R Z2775 u22 22),(R Z6905 u28 28),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3686,(R Z7795 u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z937,(R (R (R Z5204 u22 22) u84 84) u86 86),Z937,Z937⟩,⟨Z2099,(R (R Z6266 u40 40) u104 104),Z2099,Z2099⟩,⟨(R u108 Z3117 108),(R Z7182 u105 105),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z277,(R (R Z4282 u22 22) u86 86),Z277,Z277⟩,⟨Z1285,(R (R Z5353 u22 22) u86 86),Z1285,Z1285⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R Z6566 u98 98) u122 122),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R Z3316 u96 96),(R (R (R Z7382 u40 40) u104 104) u122 122),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4752 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,(R Z5661 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2623 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,(R (R (R Z7660 u28 28) u40 40) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z728 15),(R Z5011 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1772,(R Z5990 u98 98),Z1772,Z1772⟩,⟨(R u127 Z2837 127),(R Z6982 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩⟩,⟨⟨⟨Z156,Z4112,Z156,Z156⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5257 u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6422 u40 40) u104 104),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7238 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4389,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1319,(R (R Z5376 u22 22) u86 86),Z1319,Z1319⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R (R Z6647 u40 40) u104 104) u118 118),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3373,(R (R (R Z7446 u40 40) u98 98) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R (R Z4788 u22 22) u86 86) u96 96),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1504,(R Z5722 u96 96),Z1504,Z1504⟩,⟨Z2665,(R Z6826 u28 28),Z2665,Z2665⟩,⟨Z3591,(R (R Z7696 u98 98) u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5073 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨(R u88 Z2892 88),(R Z7035 u122 122),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29705 ok29705)
