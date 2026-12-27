import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s26849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568939094056) (lf 1099005860212703320) (lf 57349)) (node (lf 96218744414351) (lf 102258474123304) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 14094426194) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775554745) (lf 8707709969688055742500) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570207763) (lf 878307492667850806) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 1116987273910353964) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832803997) (lf 666609716570521612) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 114361155321906) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 954848888546885648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 8855392018564662329398) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 8707754992490189996044) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 134155183489116) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120685952352403462) (lf 1116978477548240924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315529797) (lf 860277698176778252) (lf 7315529797) (lf 7315529797)) (node (lf 141303419347153) (lf 7305793440084505690132) (lf 141303419347153) (lf 141303419347153)) (node (lf 3539321) (lf 9002920938456868274236) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630683653) (lf 837764099630121004) (lf 4630683653) (lf 4630683653)) (node (lf 837769598262853778) (lf 954868679756480552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 1062947375842844722) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315739) (lf 8707800041680603316260) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 107214866972730) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648939) (lf 8855419035764380090414) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 91268860657676) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 107764756545596) (lf 3326229) (lf 3326229))) (node (node (lf 990895282651873420) (lf 954858784151683088) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 1080966173472718906) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 8707854071681992327180) (lf 16040960235) (lf 16040960235)) (node (lf 3490125) (lf 7305793456577180106802) (lf 3490125) (lf 3490125))) (node (node (lf 32438747488267) (lf 819740897712701468) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967755) (lf 76972190007308) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880275) (lf 7748569341049868779540) (lf 16577880275) (lf 16577880275)) (node (lf 89620666875920) (lf 909834882774548548) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 13624500363) (lf 864786796906020910) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286613) (lf 136347764326440) (lf 33538930286613) (lf 33538930286613)) (node (lf 189121973370964) (lf 990900776048754758) (lf 189121973370964) (lf 189121973370964)) (node (lf 1056887) (lf 11140792358) (lf 1056887) (lf 1056887))) (node (node (lf 1761431) (lf 981897979403911246) (lf 1761431) (lf 1761431)) (node (lf 35738222026805) (lf 954868679756480564) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 9395961868) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 127556503011396) (lf 3309863) (lf 3309863))) (node (node (lf 1564815) (lf 963875879145439248) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 981890280205271104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873069) (lf 747678907909849108) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473755) (lf 9002947954557074407474) (lf 3473755) (lf 3473755))) (node (node (lf 1417261) (lf 837755300919853084) (lf 1417261) (lf 1417261)) (node (lf 1974481) (lf 936830092729516052) (lf 1974481) (lf 1974481)) (node (lf 136905641320661) (lf 6936723459416915230756) (lf 136905641320661) (lf 136905641320661)) (node (lf 116561319460880) (lf 8707908145663846449220) (lf 116561319460880) (lf 116561319460880)))) (node (node (node (lf 3154255887) (lf 105564055535668) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 837764097012875308) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020317460381850) (lf 1062964968028889170) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023615) (lf 103365502009386) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 117660831416406) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810925) (lf 981902372551442484) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547813) (lf 7748479264659274694668) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 115462680232016) (lf 3408183) (lf 3408183))) (node (node (lf 24741763391493) (lf 981902372551442448) (lf 24741763391493) (lf 24741763391493)) (node (lf 99740291233317385788735498) (lf 1117005965608026190) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 6936777493816350752788) (lf 16040943823) (lf 16040943823)) (node (lf 3375473) (lf 9003002001051137835064) (lf 3375473) (lf 3375473))) (node (node (lf 130303739125901) (lf 783720896249823272) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043744303020015894674) (lf 882798991828877354) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 120957285662756) (lf 16577880279) (lf 16577880279)) (node (lf 819744752848519196) (lf 1062960569982320714) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 286739) (lf 105564055535656) (lf 286739) (lf 286739)) (node (lf 1071961176664260774) (lf 119852807651368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045637) (lf 15839256684) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238713) (lf 882795692824231972) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094675) (lf 1080963977066709046) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 1116988373152989230) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 6272631652368769122316) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 129754318340146) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 105557411561488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040680) (lf 909804096448970764) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195205) (lf 6936804531906789441586) (lf 3195205) (lf 3195205))) (node (node (lf 126456052375714) (lf 7084324429206577840156) (lf 126456052375714) (lf 126456052375714)) (node (lf 7315529741) (lf 9396019212) (lf 7315529741) (lf 7315529741)) (node (lf 1153054011597586640) (lf 8117450179329202356244) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3391869) (lf 1044938474623008828) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 954857689941966892) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 954876376337989672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653250196) (lf 1044940129527726140) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1130536563082215610) (lf 8707908128071660404772) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 83418980840616371454885892) (lf 963877535526600768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001394393259) (lf 837769590141796404) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 6936741460621285212172) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 115461338054716) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 105557411659792) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 8855365002464456196160) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 90169885884436) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 8707746006181656166450) (lf 3490127) (lf 3490127))) (node (node (lf 102816082665643) (lf 954848888547082268) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071971074416656582) (lf 1062954524816015372) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16309182643) (lf 8560235087493820203028) (lf 16309182643) (lf 16309182643)) (node (lf 107213926793232) (lf 9002920942854914785348) (lf 107213926793232) (lf 107213926793232)))) (node (node (node (lf 15944059559941) (lf 963865988708352046) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864341) (lf 864785690750517292) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 111057050468426) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 134151559610406) (lf 1007727) (lf 1007727))) (node (node (lf 1237141) (lf 113260637421646) (lf 1237141) (lf 1237141)) (node (lf 33539064504365) (lf 1116998268757737524) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315693605) (lf 134149814779916) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 114362497499206) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 105561438289936) (lf 4362346513) (lf 4362346513)) (node (lf 14027382981) (lf 8043735292514105196622) (lf 14027382981) (lf 14027382981)) (node (lf 1080994218402152620) (lf 103364025614356) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342685) (lf 846777890921480248) (lf 3342685) (lf 3342685))) (node (node (lf 33538124898317) (lf 8855301932278463594524) (lf 33538124898317) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 81370236518420) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136355885498580) (lf 6936741473815424745508) (lf 136355885498580) (lf 136355885498580)) (node (lf 131952334995472) (lf 909835982286176326) (lf 131952334995472) (lf 131952334995472)))) (node (node (node (lf 13892706443) (lf 117660831105076) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 864785694777147436) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 129749620613208) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 127554758180906) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 119857707188314) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187741) (lf 1117012562409111604) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449944167) (lf 9002857861673805905932) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 129756331606096) (lf 3522871) (lf 3522871))) (node (node (lf 88255274414894044026257412) (lf 119855089664016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053962173196812426) (lf 9150666041026793046100) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 7674647256766074994708) (lf 16040714415) (lf 16040714415)) (node (lf 3506545) (lf 7453367414664683094076) (lf 3506545) (lf 3506545))) (node (node (lf 130304812884109) (lf 864785690750451752) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 12819251250) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 6789203550022498926628) (lf 16577650871) (lf 16577650871)) (node (lf 878307490923020316) (lf 1062963868517204048) (lf 878307490923020316) (lf 878307490923020316))))) (node (node (node (node (lf 1597579) (lf 131952334995496) (lf 1597579) (lf 1597579)) (node (lf 32439284441139) (lf 1080963973643681832) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206611) (lf 860290894866645042) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410315284664) (lf 9002893903664964468772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 878307492936286266) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 7822284274044454305838) (lf 16711688377) (lf 16711688377)) (node (lf 17181671632) (lf 7305649320498383061004) (lf 17181671632) (lf 17181671632)) (node (lf 3408145) (lf 108863999754296) (lf 3408145) (lf 3408145))) (node (node (lf 121508719730843) (lf 136347495235600) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601568) (lf 864793391358541882) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016103) (lf 936825694213242892) (lf 16712016103) (lf 16712016103)) (node (lf 3162439) (lf 7748461271151486107698) (lf 3162439) (lf 3162439))) (node (node (lf 57728185999399) (lf 8043555121041219354652) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628045) (lf 860290892316508172) (lf 7315628045) (lf 7315628045)) (node (lf 7852679219) (lf 7453376399873705295892) (lf 7852679219) (lf 7852679219)) (node (lf 3539325) (lf 9003056046445689634876) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9597722763) (lf 1080958479508570156) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 1117009263874179112) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 936856481008582724) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329366077) (lf 7231889380094826070054) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108525670547) (lf 1080969471201927232) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109979) (lf 864793387331960884) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 97865930522636) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 129754989428796) (lf 3490079) (lf 3490079))) (node (node (lf 188431) (lf 119852807651344) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 8855392024062220468288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 7231862348601457147924) (lf 15772246187) (lf 15772246187)) (node (lf 3227987) (lf 9002902918560800620594) (lf 3227987) (lf 3227987))) (node (node (lf 129205167038635) (lf 1116978477548339228) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071970524325265550) (lf 12819005460) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727597867061) (lf 1044916484390453268) (lf 68727597867061) (lf 68727597867061)) (node (lf 100066497314832) (lf 8117513256112264724548) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 3020136461) (lf 1116988376039227438) (lf 3020136461) (lf 3020136461)) (node (lf 64324987297813) (lf 1080958476085526572) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 945870277333106768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 8707709970787567370278) (lf 2105595) (lf 2105595))) (node (node (lf 12349259924) (lf 981901280086278228) (lf 12349259924) (lf 12349259924)) (node (lf 68723570860061) (lf 981897974504865844) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 7305712370893166362636) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 134153707094086) (lf 3359023) (lf 3359023))) (node (node (lf 352291) (lf 1080977167783411728) (lf 352291) (lf 352291)) (node (lf 1908935) (lf 8043744299713359953998) (lf 1908935) (lf 1908935)) (node (lf 1957999) (lf 114359142055956) (lf 1957999) (lf 1957999)) (node (lf 3195235) (lf 7748515317645549535288) (lf 3195235) (lf 3195235))) (node (node (lf 59927477723173) (lf 7896134290838605381660) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410953392339) (lf 1062954525352886292) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 101166076067876) (lf 2023543) (lf 2023543)) (node (lf 10939760656) (lf 8707854103567829532742) (lf 10939760656) (lf 10939760656)))) (node (node (node (lf 1224996691971784716) (lf 131954482479156) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 954857687324721196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 1062977062656868447) (lf 8389369941) (lf 8389369941)) (node (lf 8658034753) (lf 7305793452179133595690) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 131954482577520) (lf 14698373275) (lf 14698373275)) (node (lf 105565801365676) (lf 136347764326452) (lf 105565801365676) (lf 105565801365676)) (node (lf 7986798631) (lf 7748515293456293724172) (lf 7986798631) (lf 7986798631)) (node (lf 3473723) (lf 129756465823826) (lf 3473723) (lf 3473723))) (node (node (lf 1368103) (lf 774704900767809564) (lf 1368103) (lf 1368103)) (node (lf 5436432397) (lf 981902374833176662) (lf 5436432397) (lf 5436432397)) (node (lf 70926084186217) (lf 9002812830075578630164) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277173) (lf 8560172059089269456956) (lf 3277173) (lf 3277173))) (node (node (lf 1062952877763674252) (lf 1116987273641295912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972369429) (lf 13154115652) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305946681) (lf 7674647265562168016932) (lf 66528305946681) (lf 66528305946681)) (node (lf 963877533110681628) (lf 1062964968028831826) (lf 963877533110681628) (lf 963877533110681628))))) (node (node (node (node (lf 1409392645) (lf 783720904101576748) (lf 1409392645) (lf 1409392645)) (node (lf 102816619585683) (lf 1080966172666970152) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319253) (lf 945860937054306354) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056315) (lf 8117477209723059650596) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 981891933633462330) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 7896161322331974303790) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 738667310608580620) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 12348751928) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730829) (lf 927836086473162768) (lf 121508719730829) (lf 121508719730829)) (node (lf 140750441922748) (lf 954865383906115642) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925227) (lf 8707809035685718540300) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 7748479285549995622450) (lf 3342663) (lf 3342663))) (node (node (lf 1400875) (lf 783712100559470620) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 909804096918732812) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 8117477200926966628372) (lf 16577896691) (lf 16577896691)) (node (lf 3506559) (lf 8707755023276515573828) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11476787339) (lf 95668450787374) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 1117012562409111592) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254360244374) (lf 1044942872669577284) (lf 135254360244374) (lf 135254360244374)) (node (lf 114852675792889672121417788) (lf 107763280150566) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175943) (lf 107215269625920) (lf 3691175943) (lf 3691175943)) (node (lf 9224227824150620029082) (lf 1080966172666970164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 108861046964236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 114362363281476) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 100063880069136) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 8855401031261475225664) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389533805) (lf 9002749779680795328532) (lf 8389533805) (lf 8389533805)) (node (lf 3211609) (lf 7748569357542543196210) (lf 3211609) (lf 3211609))) (node (node (lf 8633913991695816810658) (lf 7084387479601361141788) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843434513) (lf 860290892853379092) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582258228) (lf 8707908119275567382548) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 105564055535632) (lf 1062957271447437380) (lf 105564055535632) (lf 105564055535632)))) (node (node (node (lf 11543879818) (lf 100066497314868) (lf 11543879818) (lf 11543879818)) (node (lf 31339772796967) (lf 8855256905078282829868) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820241098) (lf 1062963868517261392) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056439) (lf 9002893904764476096550) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 116561319788628) (lf 6107144219) (lf 6107144219)) (node (lf 35738221912093) (lf 981901273039798324) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 7231970430594467725324) (lf 16443613413) (lf 16443613413)) (node (lf 3326259) (lf 120959835799626) (lf 3326259) (lf 3326259))) (node (node (lf 1400995) (lf 981901273039798288) (lf 1400995) (lf 1400995)) (node (lf 1908945) (lf 9150566958536455831630) (lf 1908945) (lf 1908945)) (node (lf 7449927727) (lf 127553281785876) (lf 7449927727) (lf 7449927727)) (node (lf 3211625) (lf 7748542339243313807416) (lf 3211625) (lf 3211625))) (node (node (lf 103915460059301) (lf 8855392004271011168284) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410819158163) (lf 882795693293994020) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 111061680865316) (lf 16712130803) (lf 16712130803)) (node (lf 774708756574732316) (lf 945866978328461386) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 1225023081257508878) (lf 13087244340) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 35737953558581) (lf 8855419034664868462636) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492372788973043740) (lf 7231790286609372577804) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249018049) (lf 909820589123387434) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537050976269) (lf 774704900767711248) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 8855301946572114755638) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 8707745985290935238668) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 15838576728) (lf 3375425) (lf 3375425))) (node (node (lf 30239724199943) (lf 927827290380107804) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315628107) (lf 1117012562677792858) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242064) (lf 7231970434992514236436) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3408249) (lf 7748542341442337062972) (lf 3408249) (lf 3408249))) (node (node (lf 25841409253391) (lf 1080959575597105192) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 13556768842) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643491687329514818043960) (lf 9002812838871671652388) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 1080971123422527516) (lf 9003074072938827055186) (lf 1080971123422527516) (lf 1080971123422527516)))))) (node (node (node (node (node (lf 155653) (lf 10939170856) (lf 1099008059235991640) (lf 155653)) (node (lf 131403384971431) (lf 105557411659816) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 1564760) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775456441) (lf 9002857874867945439268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422740499) (lf 963877534855512118) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136297) (lf 837765192095268910) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510666338460) (lf 8559955859918876213260) (lf 121510666338460) (lf 121510666338460)) (node (lf 3187075) (lf 115460666966066) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 85770228695056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 981884782647132214) (lf 1564859) (lf 1564859)) (node (lf 66527500738601) (lf 9002902897670079692812) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522881) (lf 129757942218856) (lf 3522881) (lf 3522881))) (node (node (lf 127005875364007) (lf 85770228793372) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436383245) (lf 738667311078342668) (lf 5436383245) (lf 5436383245)) (node (lf 1153054011731837160) (lf 7453367392674450538516) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3187075) (lf 8707800054874742849596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 864785697394393132) (lf 4630814725) (lf 4630814725)) (node (lf 1089973376620322978) (lf 1080969471201902632) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269653364932) (lf 1098983324385181746) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315707) (lf 9002947946860493013028) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046450943836164) (lf 927847087293972544) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 9150666020136072118318) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 7231871351402665394188) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 108864268189756) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651824268) (lf 1080959575597105168) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 614467) (lf 1116994970491748410) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 9003056020057410568204) (lf 16846266603) (lf 16846266603)) (node (lf 3359055) (lf 7453367409167124955186) (lf 3359055) (lf 3359055))) (node (node (lf 58827831894059) (lf 837755296490618908) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858300559) (lf 990896930777956364) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 936830092259754004) (lf 16577880243) (lf 16577880243)) (node (lf 107212852920336) (lf 8117477227315245695044) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 7453250302387237781643) (lf 878307492130979886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 783720896652492844) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248486510676) (lf 1062958370959122502) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1056879) (lf 120957419880486) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 1080977171206242382) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 963875879145439284) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258149) (lf 120955675049996) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 129755526299716) (lf 3326247) (lf 3326247))) (node (node (lf 104463940632718) (lf 981890277923356688) (lf 104463940632718) (lf 104463940632718)) (node (lf 14430101703) (lf 9150666030031676768320) (lf 14430101703) (lf 14430101703)) (node (lf 132507057823917) (lf 93468420816916) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490139) (lf 9002956961756329164850) (lf 3490139) (lf 3490139))) (node (node (lf 33538124898341) (lf 7600923335263932383260) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 945860935041040404) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 7231871364596804927524) (lf 136905641205973) (lf 136905641205973)) (node (lf 117660831105040) (lf 9003056050843736145988) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 5301739535) (lf 113262784528436) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 7822284272944942678060) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 1098993770618060882) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 107763548586026) (lf 1958079) (lf 1958079))) (node (node (lf 10537361547) (lf 1080983768276009050) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 1080981565829988404) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369543845) (lf 846753701665669132) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 13959364688) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414894044227608610) (lf 1080981565829988368) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1053962173398212802) (lf 8855401042256591503444) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 7231925398996240449556) (lf 16040943791) (lf 16040943791)) (node (lf 3408241) (lf 8707908139066776682552) (lf 3408241) (lf 3408241))) (node (node (lf 103915460010125) (lf 94561490010152) (lf 103915460010125) (lf 103915460010125)) (node (lf 8929188018558074372242) (lf 105014769680426) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 127554355527716) (lf 16577880247) (lf 16577880247)) (node (lf 878301993364799516) (lf 1098989367538155594) (lf 878301993364799516) (lf 878301993364799516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107215269134376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 131948911951912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 15838576735) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185273) (lf 8117450188125295378468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 1116999922186387510) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 95665833541678) (lf 66524816023593) (lf 66524816023593)) (node (lf 17248788689) (lf 90169349013516) (lf 17248788689) (lf 17248788689)) (node (lf 3350935) (lf 134152364916786) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 113254932480016) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 8043645209526441345082) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004648) (lf 8117477196528920117260) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260741) (lf 7231952437086679138354) (lf 3260741) (lf 3260741))) (node (node (lf 1035927981531652258) (lf 7600833263271384809500) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628101) (lf 860285394758287372) (lf 7315628101) (lf 7315628101)) (node (lf 1990771) (lf 8560172037099036901396) (lf 1990771) (lf 1990771)) (node (lf 3416479) (lf 1062952873400926268) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2885787659) (lf 954870334929666092) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286643) (lf 1117005965339246632) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 1098983325056270396) (lf 1761367) (lf 1761367)) (node (lf 68727732084829) (lf 9003056033251550101540) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10182981059645553156100) (lf 981890282822516800) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001394393243) (lf 864791188308672564) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892547) (lf 7305676342096147333132) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 12617187388) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 113254932578320) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 9150512907644345892928) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 6567779561946705330196) (lf 16040943787) (lf 16040943787)) (node (lf 3539279) (lf 9002893911361545863218) (lf 3539279) (lf 3539279))) (node (node (lf 96218878664843) (lf 963856087936040988) (lf 96218878664843) (lf 96218878664843)) (node (lf 936862535504150670) (lf 1062926485121916940) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007157) (lf 8707809040083765051412) (lf 2007157) (lf 2007157)) (node (lf 95668450738192) (lf 936856480538820676) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 24740957921293) (lf 963877534318641198) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661720085) (lf 927836086473228332) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 1062960569982206015) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007679) (lf 6936777503711955402790) (lf 1007679) (lf 1007679))) (node (node (lf 12416376981) (lf 113262784905294) (lf 12416376981) (lf 12416376981)) (node (lf 33539064504349) (lf 105561438289972) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 6789203536828359393292) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 115462009143366) (lf 3326251) (lf 3326251))) (node (node (lf 1335331) (lf 954876376337989648) (lf 1335331) (lf 1335331)) (node (lf 1630405) (lf 8855392031758801862734) (lf 1630405) (lf 1630405)) (node (lf 131957302050988) (lf 107762072190996) (lf 131957302050988) (lf 131957302050988)) (node (lf 3318163) (lf 8560136028093227171896) (lf 3318163) (lf 3318163))) (node (node (lf 59927477723179) (lf 9150449837458353291292) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 990896931314827284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498644) (lf 765702102512386084) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 131954482479120) (lf 8707773038774536716358) (lf 131954482479120) (lf 131954482479120)))) (node (node (node (lf 13892968591) (lf 119857706909748) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 8855364991469339918380) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 134153237332056) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 129753781469226) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 119859854671962) (lf 14698111123) (lf 14698111123)) (node (lf 103916399599773) (lf 119855089664052) (lf 103916399599773) (lf 103916399599773)) (node (lf 7986815079) (lf 7305793435686459179020) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 134154378182736) (lf 3359035) (lf 3359035))) (node (node (lf 11544076450) (lf 1117024657037197328) (lf 11544076450) (lf 11544076450)) (node (lf 8634058124478159274122) (lf 1080980467123880020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 7748434233061047418900) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539313) (lf 7674728343549600366652) (lf 3539313) (lf 3539313))) (node (node (lf 846771849111306380) (lf 927836086473162792) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51133264076883) (lf 12819300408) (lf 51133264076883) (lf 51133264076883)) (node (lf 2039929) (lf 6936777502612443775012) (lf 2039929) (lf 2039929)) (node (lf 927831143905607708) (lf 8707854109065387671632) (lf 927831143905607708) (lf 927831143905607708))))) (node (node (node (node (lf 1335443) (lf 131954482479144) (lf 1335443) (lf 1335443)) (node (lf 63225878470707) (lf 1116992771199516712) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330785941) (lf 882810542271004722) (lf 121510330785941) (lf 121510330785941)) (node (lf 1121531563521933496) (lf 7748524313849688014884) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013756563) (lf 927848738104918074) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 864786794288775214) (lf 136352328261814) (lf 136352328261814)) (node (lf 2097360) (lf 7453223273088327909388) (lf 2097360) (lf 2097360)) (node (lf 3457297) (lf 111063023042616) (lf 3457297) (lf 3457297))) (node (node (lf 103914386137229) (lf 8321826832) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705568800) (lf 927843786141843514) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016101) (lf 8707800028486463782924) (lf 16712016101) (lf 16712016101)) (node (lf 3211591) (lf 9002839868166017318962) (lf 3211591) (lf 3211591))) (node (node (lf 57728185999397) (lf 8855211860285916020764) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285802479628) (lf 882810539720867852) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8255332403) (lf 7674755343157132083220) (lf 8255332403) (lf 8255332403)) (node (lf 3359103) (lf 7453376426261984362564) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10403029131) (lf 1080971124496269356) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 116556554731560) (lf 33538661834789) (lf 33538661834789)) (node (lf 135254360342726) (lf 945863680263340100) (lf 135254360342726) (lf 135254360342726)) (node (lf 114852675792889672658419804) (lf 97867675353126) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14295474325) (lf 1080971125838446656) (lf 14295474325) (lf 14295474325)) (node (lf 138001260044443) (lf 927843783054671924) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 101164465455116) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 134153036005436) (lf 3522847) (lf 3522847))) (node (node (lf 778263) (lf 131948911951888) (lf 778263) (lf 778263)) (node (lf 15369674949) (lf 9150539929242110165056) (lf 15369674949) (lf 15369674949)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613)) (node (lf 3277139) (lf 7674755359649806499890) (lf 3277139) (lf 3277139))) (node (node (lf 129205167055019) (lf 85770228891676) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 9932890132) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 1062930883168370708) (lf 66528305913909) (lf 66528305913909)) (node (lf 107214597963792) (lf 8707809066472044118084) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 95118293049483) (lf 1116999921649516590) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337380) (lf 1116987273641361452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733439179) (lf 114355585351760) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 9002857875967457067046) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 1080977167783411764) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443580645) (lf 7748434228663000907788) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 114362765934666) (lf 3457327) (lf 3457327))) (node (node (lf 417827) (lf 1117005965339246608) (lf 417827) (lf 417827)) (node (lf 15638077637) (lf 8855401038958056620110) (lf 15638077637) (lf 15638077637)) (node (lf 7584211023) (lf 115458653700116) (lf 7584211023) (lf 7584211023)) (node (lf 3309923) (lf 9002893914660080746552) (lf 3309923) (lf 3309923))) (node (node (lf 59926403915789) (lf 8043708243428550230044) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605092925651) (lf 1098983322371915796) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 103365099356196) (lf 8121147479) (lf 8121147479)) (node (lf 13087244304) (lf 936859779073704010) (lf 13087244304) (lf 13087244304)))) (node (node (node (lf 10035389081661512728588) (lf 136350381572148) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651826838) (lf 8855401020266358947884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 6051198665889813790732) (lf 6241820701) (lf 6241820701)) (node (lf 8657969217) (lf 882798991359115306) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 136350381604984) (lf 1286173) (lf 1286173)) (node (lf 105565801365660) (lf 7822257256844736544822) (lf 105565801365660) (lf 105565801365660)) (node (lf 6912794663) (lf 882782498684698636) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 134154512400466) (lf 3506491) (lf 3506491))) (node (node (lf 30239724216359) (lf 85765396955164) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738821) (lf 9150666042126304673878) (lf 6241738821) (lf 6241738821)) (node (lf 62129722695761) (lf 6936804515414115024916) (lf 62129722695761) (lf 62129722695761)) (node (lf 3309941) (lf 8707746011679214305340) (lf 3309941) (lf 3309941))) (node (node (lf 8707709974640019669132) (lf 94566321848360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995625029) (lf 13289119814) (lf 51132995625029) (lf 51132995625029)) (node (lf 66527500640313) (lf 7748434241857140441124) (lf 66527500640313) (lf 66527500640313)) (node (lf 981874339434151964) (lf 1098993765584666706) (lf 981874339434151964) (lf 981874339434151964))))) (node (node (node (node (lf 2483134469) (lf 94568939159596) (lf 2483134469) (lf 2483134469)) (node (lf 133603213631667) (lf 1116994970222805032) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206597) (lf 105015306551346) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 8560199067492894195748) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 1080966176089964602) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 8855392014166615818286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 8560027917512914272268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 127555697705016) (lf 3195157) (lf 3195157))) (node (node (lf 846763051944411276) (lf 963864884028997648) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922744) (lf 8855419042361449857082) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315742795) (lf 9002956940865608237068) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 846774592386596914) (lf 3162443) (lf 3162443))) (node (node (lf 32438747504683) (lf 8855220867485170778140) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465414) (lf 945860934504169484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846332147) (lf 8560199058696801173524) (lf 16846332147) (lf 16846332147)) (node (lf 3539327) (lf 9002902928456405270596) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13624270987) (lf 107214061076526) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 119855089664040) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108003719927611542) (lf 1062957271447494724) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852565098911132447113276) (lf 108862791794726) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 954876381639639118) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 1116994970222805044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 111060070252556) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 115461874925636) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 102262903357456) (lf 1564827) (lf 1564827)) (node (lf 12027664488512300269574) (lf 963875881695756352) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930605) (lf 91269397528596) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277145) (lf 936846584934170674) (lf 3277145) (lf 3277145))) (node (node (lf 8633859947400709554314) (lf 7822257242551085383708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965201) (lf 882786897200971796) (lf 7583965201) (lf 7583965201)) (node (lf 112434528969722038816768052) (lf 9003056024455457079316) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 107215269134352) (lf 1098986069003272260) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 94568470126730) (lf 107214597963828) (lf 94568470126730) (lf 94568470126730)) (node (lf 65424633159703) (lf 7084387488397454164012) (lf 65424633159703) (lf 65424633159703)) (node (lf 990912328639266970) (lf 115461539430482) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056431) (lf 7674737338654227218470) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 981902379597906006) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311917) (lf 1080980466318344244) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 7305757406889440149516) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 127556905664586) (lf 3375413) (lf 3375413))) (node (node (lf 1466531) (lf 1080980466318344208) (lf 1466531) (lf 1466531)) (node (lf 127557309087940) (lf 981897976786665550) (lf 127557309087940) (lf 127557309087940)) (node (lf 7449731119) (lf 129752305074196) (lf 7449731119) (lf 7449731119)) (node (lf 3260777) (lf 8707800052675719594040) (lf 3260777) (lf 3260777))) (node (node (lf 95119232770189) (lf 954848891231698972) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410953375891) (lf 12819152934) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 114360215797796) (lf 16712130791) (lf 16712130791)) (node (lf 783715955829489692) (lf 8707809069770579001418) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 1225023081257508876) (lf 837769597188259894) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 31339772813353) (lf 9150566939844758159404) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853205) (lf 7305577262904345001996) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 101167015591986) (lf 2105585) (lf 2105585))) (node (node (lf 51129237020685) (lf 85765396856848) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 9150449851752004452406) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 16375513176) (lf 3408193) (lf 3408193))) (node (node (lf 56628540203047) (lf 954848888546983964) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738765) (lf 1117024657305698416) (lf 6241738765) (lf 6241738765)) (node (lf 13577380161132323209296) (lf 7748479269057321205780) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3424633) (lf 909830484728037436) (lf 3424633) (lf 3424633))) (node (node (lf 61026049810471) (lf 1116988373152940072) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 13959299135) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445145505848) (lf 6936804524210208047140) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 1116999920441557020) (lf 1062970465587003480) (lf 1116999920441557020) (lf 1116999920441557020)))))) (node (node (node (node (node (lf 155655) (lf 100066497314856) (lf 9003074078436385194076) (lf 155655)) (node (lf 131403384971407) (lf 113254932578344) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 778328) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956283625) (lf 7453367401470543560740) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570453523) (lf 981884785264377910) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 864786790262145070) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 8707529812508821061644) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 11946098738) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 94560953106448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1080963974449463350) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 7674755338759085572108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 134155988795496) (lf 3547567) (lf 3547567))) (node (node (lf 100067236438178) (lf 774704901304713244) (lf 100067236438178) (lf 100067236438178)) (node (lf 7315628113) (lf 860280996711710732) (lf 7315628113) (lf 7315628113)) (node (lf 1085498367919587536) (lf 7748515297854340235284) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3219847) (lf 9002956967253887303740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 927836092177694764) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177395601554) (lf 1116998268757737512) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990909030104334484) (lf 1098983324787834936) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250171) (lf 1098968476817227812) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981059645553156114) (lf 927848738507571264) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 138001394393267) (lf 1080959576402952238) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 9002758782482003574796) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 111063291478076) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 1116988373152940048) (lf 270363) (lf 270363)) (node (lf 680003) (lf 7822347334334842257472) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 9003074034455920082956) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 7748515314347014651954) (lf 3408207) (lf 3408207))) (node (node (lf 90068884478223274941366282) (lf 864776894657495068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967695) (lf 990868890211549196) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315731) (lf 9002947938064399990804) (lf 16846315731) (lf 16846315731)) (node (lf 10939072528) (lf 8560199085085080240196) (lf 10939072528) (lf 10939072528)))) (node (node (node (lf 1155085) (lf 954858789453594670) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 7822203208151649861676) (lf 31339638464533) (lf 31339638464533)) (node (lf 189124053770326) (lf 936859779543466058) (lf 189124053770326) (lf 189124053770326)) (node (lf 1056863) (lf 127554489745446) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 1080977173353726030) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 981890277923356724) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 127552744914956) (lf 7852630117) (lf 7852630117)) (node (lf 3424553) (lf 134153572876356) (lf 3424553) (lf 3424553))) (node (node (lf 2214830097) (lf 1080969471201902608) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 1080969472007602240) (lf 15503909063) (lf 15503909063)) (node (lf 131957302051044) (lf 97866467393556) (lf 131957302051044) (lf 131957302051044)) (node (lf 3539291) (lf 1098976173398622258) (lf 3539291) (lf 3539291))) (node (node (lf 24741897609229) (lf 7822284264148849655836) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618231379) (lf 945837291984273428) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498644) (lf 9002758795676143108132) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 119857706909712) (lf 9003074065242245660740) (lf 119857706909712) (lf 119857706909712)))) (node (node (node (lf 5301985295) (lf 116561319460916) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 7896071249239915102252) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869909) (lf 120952655151192) (lf 6241869909) (lf 6241869909)) (node (lf 1153058960071049406) (lf 114360618450986) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12550643867) (lf 1080983770423492698) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 117656066375732) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074085041038983332) (lf 8560136003903971360780) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473719) (lf 120960238452816) (lf 3473719) (lf 3473719))) (node (node (lf 88255274378863047984037892) (lf 1117010363385823248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 8855419056655101018196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 7305712375291212873748) (lf 16040911055) (lf 16040911055)) (node (lf 3457393) (lf 9003074058645175894072) (lf 3457393) (lf 3457393))) (node (node (lf 130304812884133) (lf 819749693805658152) (lf 130304812884133) (lf 130304812884133)) (node (lf 8929206032956583854226) (lf 93464864423978) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 129753378816036) (lf 16577781975) (lf 16577781975)) (node (lf 878304192388087836) (lf 8707854105766852788298) (lf 878304192388087836) (lf 878304192388087836))))) (node (node (node (node (lf 1204363) (lf 116561319460904) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 8321925160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 16376127604) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284712) (lf 8560172045895129923620) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161191059) (lf 100066497888310) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 7822239238048180518958) (lf 12953526455) (lf 12953526455)) (node (lf 1802448) (lf 6936714439023520940044) (lf 1802448) (lf 1802448)) (node (lf 3457287) (lf 103366441533496) (lf 3457287) (lf 3457287))) (node (node (lf 103914386186381) (lf 116553870016528) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705601592) (lf 8855301948771138011194) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044840) (lf 8707773006888699510796) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293509) (lf 7305739413381651562546) (lf 3293509) (lf 3293509))) (node (node (lf 31338833174565) (lf 7822194192156302082076) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241689613) (lf 860288693293219852) (lf 6241689613) (lf 6241689613)) (node (lf 7986913395) (lf 8707745989688981749780) (lf 7986913395) (lf 7986913395)) (node (lf 3441021) (lf 1098981670956761148) (lf 3441021) (lf 3441021)))) (node (node (node (lf 5033271307) (lf 963864889196724268) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579237) (lf 113258019799080) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 891820484734795844) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926889558109) (lf 93469628776486) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537312403) (lf 981891934036115520) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 954863182198259764) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 7748398199865981878284) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 120958896275516) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 116553870114832) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 927847084676726848) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 6789140490831622602772) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 7453376416366379712562) (lf 3162451) (lf 3162451))) (node (node (lf 129204361732267) (lf 981870486713958428) (lf 129204361732267) (lf 129204361732267)) (node (lf 1071971074416656526) (lf 1098983321835044876) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727597867109) (lf 9002956945263654748180) (lf 68727597867109) (lf 68727597867109)) (node (lf 10939170832) (lf 8707800059272789360708) (lf 10939170832) (lf 10939170832)))) (node (node (node (lf 1946296333) (lf 981880387217866798) (lf 1946296333) (lf 1946296333)) (node (lf 64325524299813) (lf 954857684640104492) (lf 64325524299813) (lf 64325524299813)) (node (lf 104575551798932480008470554) (lf 1062960575552520266) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 974959) (lf 6936804525309719674918) (lf 974959) (lf 974959))) (node (node (lf 1515671) (lf 963886881576763476) (lf 1515671) (lf 1515671)) (node (lf 68723570860085) (lf 954876376337989684) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564517) (lf 6936777489418304241676) (lf 7852564517) (lf 7852564517)) (node (lf 3506477) (lf 127556637229126) (lf 3506477) (lf 3506477))) (node (node (lf 303139) (lf 963883575726948368) (lf 303139) (lf 303139)) (node (lf 15638077639) (lf 9150539936938691559502) (lf 15638077639) (lf 15638077639)) (node (lf 130307833233580) (lf 108861583835156) (lf 130307833233580) (lf 130307833233580)) (node (lf 3514795) (lf 9002857885863061717048) (lf 3514795) (lf 3514795))) (node (node (lf 59926403964941) (lf 864776898684125212) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 990873288258060308) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 134706416615636) (lf 8707628904894762926116) (lf 134706416615636) (lf 134706416615636)) (node (lf 136350381572112) (lf 9002920943954426413126) (lf 136350381572112) (lf 136350381572112)))) (node (node (node (lf 113261375774858) (lf 119859854393396) (lf 113261375774858) (lf 113261375774858)) (node (lf 7010591510958326464662) (lf 8855392013067104190508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 1044956066809110620) (lf 6241869853) (lf 6241869853)) (node (lf 8658067521) (lf 134151828045866) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627467) (lf 1117024662070427760) (lf 12550627467) (lf 12550627467)) (node (lf 106115557073053) (lf 1117024657037197364) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047274567) (lf 7453367388276404027404) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 14093582418) (lf 3391803) (lf 3391803))) (node (node (lf 15302172834) (lf 131949717749776) (lf 15302172834) (lf 15302172834)) (node (lf 5436432453) (lf 1117009264142909524) (lf 5436432453) (lf 5436432453)) (node (lf 1974385) (lf 801722103438393364) (lf 1974385) (lf 1974385)) (node (lf 3539315) (lf 7748515319844572790844) (lf 3539315) (lf 3539315))) (node (node (lf 1062952877763674276) (lf 981879282806915112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972369477) (lf 12819333180) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077785) (lf 7231925407792333471780) (lf 66528306077785) (lf 66528306077785)) (node (lf 927848736091652124) (lf 9003074071839315427408) (lf 927848736091652124) (lf 927848736091652124))))) (node (node (node (node (lf 1597587) (lf 10939760680) (lf 1597587) (lf 1597587)) (node (lf 92487031301390908245950482) (lf 100063880069160) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 882803389875388466) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315186360) (lf 7748542328248197529636) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 954870335869190202) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 7822347324439237607470) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 7674584201973245181964) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 114361557975096) (lf 3490065) (lf 3490065))) (node (node (lf 121506572181645) (lf 783720896249823248) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 8855392020763685584954) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712081641) (lf 9002947933666353479692) (lf 16712081641) (lf 16712081641)) (node (lf 3227975) (lf 7231970451485188653106) (lf 3227975) (lf 3227975))) (node (node (lf 1333122668064743462) (lf 9150359765465805717532) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 12249124504285802430476) (lf 882782499154460684) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7718199347) (lf 7748542319452104507412) (lf 7718199347) (lf 7718199347)) (node (lf 3383707) (lf 7748524331441874059332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11476770955) (lf 94568939749420) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834773) (lf 1080981565829988392) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211594469526) (lf 107758515585092) (lf 118211594469526) (lf 118211594469526)) (node (lf 114852675792889672658419772) (lf 101166210285606) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 116558702747794) (lf 1116999922857476160) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010609527555859234970) (lf 954865381221548084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 103363488743436) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 108864805060676) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 136347495333904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125358554259650) (lf 954868682440998976) (lf 125358554259650) (lf 125358554259650)) (node (lf 68727060930667) (lf 738671708655091732) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342675) (lf 7748542335944778924082) (lf 3342675) (lf 3342675))) (node (node (lf 129205167022219) (lf 7084369465202851627036) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583965263) (lf 860285395295158292) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 1098959680724205588) (lf 68727329169461) (lf 68727329169461)) (node (lf 102265520603152) (lf 9002956971651933814852) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 94568470126730) (lf 95668451377198) (lf 94568470126730) (lf 94568470126730)) (node (lf 93091568025198314593337364) (lf 94566321913900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139083) (lf 990906273606893648) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 882796792335859750) (lf 2105583) (lf 2105583))) (node (node (lf 1946378259) (lf 1117009268907638868) (lf 1946378259) (lf 1946378259)) (node (lf 35738221977629) (lf 1117005965339246644) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241477) (lf 7305739392490930634764) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 115462277578826) (lf 3162419) (lf 3162419))) (node (node (lf 1351843) (lf 113258019799056) (lf 1351843) (lf 1351843)) (node (lf 1712325) (lf 963883578277150798) (lf 1712325) (lf 1712325)) (node (lf 7584210991) (lf 9932832788) (lf 7584210991) (lf 7584210991)) (node (lf 3342691) (lf 7453376419664914595896) (lf 3342691) (lf 3342691))) (node (node (lf 59927477723149) (lf 8855364982673246896156) (lf 59927477723149) (lf 59927477723149)) (node (lf 118211795902611) (lf 12819136548) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 107763145932836) (lf 8121147447) (lf 8121147447)) (node (lf 89620666974236) (lf 8707800062571324244042) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 1225023080250851340) (lf 136352529055796) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653868811560468630) (lf 9150548925446248644652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 6124985642184786214924) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 8560172049193664806954) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944730714125) (lf 136352529088632) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332482716) (lf 7600923349557583544374) (lf 103916332482716) (lf 103916332482716)) (node (lf 15638257831) (lf 8117450174931155845132) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 14764703832) (lf 3522875) (lf 3522875))) (node (node (lf 30239321546759) (lf 837755296490520604) (lf 30239321546759) (lf 30239321546759)) (node (lf 7315480645) (lf 1080981566635507798) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991999184976) (lf 828743701202665492) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3252619) (lf 9002893916859104002108) (lf 3252619) (lf 3252619))) (node (node (lf 1062952877763625100) (lf 927837185984806952) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327672045651) (lf 13288333382) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 801730899531415588) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 981891931620196380) (lf 9003002015344788996178) (lf 981891931620196380) (lf 981891931620196380))))) (node (node (node (node (lf 4630618117) (lf 107213926858796) (lf 4630618117) (lf 4630618117)) (node (lf 133602945163411) (lf 102262903357480) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330671253) (lf 990896933328093234) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 8707773020082839044132) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004465171) (lf 1080971125435793466) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558541550665754) (lf 9150539919346505515054) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 8707601870102859120652) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 129754720993336) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 1080958476085461008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 9150566947541339553850) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 1062926485121859596) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 8707709977384637136946) (lf 3244363) (lf 3244363))) (node (node (lf 32438613270539) (lf 9150368772665060474908) (lf 32438613270539) (lf 32438613270539)) (node (lf 100949364644900102929465358) (lf 945832893937762316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 8707773011286746021908) (lf 16443662547) (lf 16443662547)) (node (lf 10939293748) (lf 7674755369545411149892) (lf 10939293748) (lf 10939293748)))) (node (node (node (lf 11476885643) (lf 819750800632234030) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 1117024657037197352) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882133) (lf 1098986074036666436) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792886373586534460) (lf 114360350015526) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237139) (lf 954876383787122766) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 102262903357492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 114358605185036) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 13154058308) (lf 3326245) (lf 3326245))) (node (node (lf 1237135) (lf 927847081589604368) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 8855419045659984740416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584194605) (lf 6936723450620822208532) (lf 7584194605) (lf 7584194605)) (node (lf 3359067) (lf 8117504239017405317170) (lf 3359067) (lf 3359067))) (node (node (lf 8633913990596238000266) (lf 8855274910680699322396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712335) (lf 891794096455729172) (lf 1712335) (lf 1712335)) (node (lf 112434676543674628493180980) (lf 9003074038853966594068) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 113260637044752) (lf 8707854102468317904964) (lf 113260637044752) (lf 113260637044752)))) (node (node (node (lf 11544002701) (lf 102265520603188) (lf 11544002701) (lf 11544002701)) (node (lf 93696104730989123407855638) (lf 7822257251347178405932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820241050) (lf 115455096979538) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056383) (lf 909818390100131878) (lf 2056383) (lf 2056383))) (node (node (lf 3959644171) (lf 1080981571400237142) (lf 3959644171) (lf 3959644171)) (node (lf 68723839311901) (lf 1117009263874179124) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676901) (lf 7453331359479384997900) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 129755928952906) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 1117009263874179088) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9150666037728258162766) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 134150351650836) (lf 16175194319) (lf 16175194319)) (node (lf 3309929) (lf 9002956965054864048184) (lf 3309929) (lf 3309929))) (node (node (lf 103915460059277) (lf 8043744272225569259548) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605092909203) (lf 11140849702) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 115459727441956) (lf 16712130775) (lf 16712130775)) (node (lf 89620667072540) (lf 9002956974950468698186) (lf 89620667072540) (lf 89620667072540)))) (node (node (node (lf 1204243) (lf 878304194132918326) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 9150666019036560490540) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 7453151215494289850380) (lf 14832853149) (lf 14832853149)) (node (lf 17248952513) (lf 103366038880306) (lf 17248952513) (lf 17248952513))) (node (node (lf 51131384569877) (lf 864776894657298448) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 864791192335286326) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 7453376395475658784780) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 127558113624156) (lf 3440961) (lf 3440961))) (node (node (lf 88859811084653856798556166) (lf 981870486713860124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480589) (lf 860268902083624972) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132188991568) (lf 846758099712180244) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3449251) (lf 8560199080687033729084) (lf 3449251) (lf 3449251))) (node (node (lf 11142328850567594852366) (lf 95665833492520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076869) (lf 13960208464) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955257345633878072) (lf 9002839860469435924516) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 89620667662364) (lf 1098999263142838360) (lf 89620667662364) (lf 89620667662364)))))) (node (node (node (node (node (lf 155659) (lf 102265520603176) (lf 9003074085033454960744) (lf 155659)) (node (lf 855780147877691534) (lf 116553870114856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 15570821224) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956283577) (lf 7748515306650433257508) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10134659219) (lf 981891933365026870) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 954858784151732270) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 9002677717688710758412) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 127555295051826) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 3489988624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 7600923351756606799930) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 7748542315054057996300) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178821) (lf 134156257230956) (lf 3178821) (lf 3178821))) (node (node (lf 126455515504802) (lf 6715389547731715719196) (lf 126455515504802) (lf 126455515504802)) (node (lf 6241787917) (lf 12818939916) (lf 6241787917) (lf 6241787917)) (node (lf 1153054011731837136) (lf 882786896731209748) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3375485) (lf 990895278289256508) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9666409167489918418951) (lf 927848737165393964) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 1089973376418857106) (lf 105561438289960) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098995421161226388) (lf 882808887433527356) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846119099) (lf 8707854084876131860516) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645083369476) (lf 954870336271843392) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399583387) (lf 1116988373421981742) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 93467883945996) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 114361826410556) (lf 3473693) (lf 3473693))) (node (node (lf 270359) (lf 95665833492496) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 8043708263219759530048) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 6125057704176870785044) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 8117450195821876772914) (lf 3457359) (lf 3457359))) (node (node (lf 90068884532266470469812234) (lf 927827290380206108) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 1044912086343999500) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 945837291514511380) (lf 16846315699) (lf 16846315699)) (node (lf 94568939094032) (lf 8707773037675025088580) (lf 94568939094032) (lf 94568939094032)))) (node (node (node (lf 15944059559947) (lf 954870335063883822) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864357) (lf 837764092583641132) (lf 64325255864357) (lf 64325255864357)) (node (lf 189124053770324) (lf 945866978798223434) (lf 189124053770324) (lf 189124053770324)) (node (lf 1007735) (lf 129753513033766) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 1117005970372755534) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 1080969471201902644) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 129751768203276) (lf 7315693637) (lf 7315693637)) (node (lf 3522857) (lf 111063962566726) (lf 3522857) (lf 3522857))) (node (node (lf 4362346525) (lf 1116998268757737488) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 1116998269026631744) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1080994218402152620) (lf 101165002326036) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3178845) (lf 9003056040948131495986) (lf 3178845) (lf 3178845))) (node (node (lf 59926403964965) (lf 8043645193033766928412) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 105013293285396) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136355885498596) (lf 93469494558756) (lf 136355885498596) (lf 136355885498596)) (node (lf 119859854393360) (lf 7674755370644922777670) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 11745222795) (lf 117658683621428) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 8855301941074556616748) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 127550328922200) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 11409227818) (lf 2105473) (lf 2105473))) (node (node (lf 14698127515) (lf 1117012567442522202) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187757) (lf 1080983764853276724) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 8707709956493916209164) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 127557308317776) (lf 3506487) (lf 3506487))) (node (node (lf 88255274414891845003001860) (lf 117656066375696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053955576127045770) (lf 9150566961834990714964) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 7453286327881157722132) (lf 16040911023) (lf 16040911023)) (node (lf 3482023) (lf 7305793462074738245692) (lf 3482023) (lf 3482023))) (node (node (lf 130303739076749) (lf 837764092583575592) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929206034056095482002) (lf 1098983323848310826) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 134151425392676) (lf 16577781943) (lf 16577781943)) (node (lf 864780749122306076) (lf 9003074068540780544074) (lf 864780749122306076) (lf 864780749122306076))))) (node (node (node (node (lf 1335435) (lf 119857706909736) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 864791188308672552) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 16375513183) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812360888) (lf 8707745998485074772004) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013723795) (lf 107214598537270) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 7822257252446690033710) (lf 16711622839) (lf 16711622839)) (node (lf 2097372) (lf 7231862344203410636812) (lf 2097372) (lf 2097372)) (node (lf 3375377) (lf 107764488110136) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230797) (lf 131948911853584) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 9150449853951027707962) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028456) (lf 9002920912068589207564) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342661) (lf 7453313365971596410930) (lf 3342661) (lf 3342661))) (node (node (lf 57727112241189) (lf 7895981168451274506268) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315431437) (lf 828739303625916428) (lf 7315431437) (lf 7315431437)) (node (lf 7852679251) (lf 9002893894868871446548) (lf 7852679251) (lf 7852679251)) (node (lf 3506557) (lf 9003002003250161090620) (lf 3506557) (lf 3506557)))) (node (node (node (lf 5033517067) (lf 981879287706239020) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 1080980466318344232) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 909834883244310596) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329366109) (lf 6936741474914936373286) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295408787) (lf 1080969474624847936) (lf 14295408787) (lf 14295408787)) (node (lf 138001260109995) (lf 100063880069172) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 8707628891700623392780) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 127555966140476) (lf 3408159) (lf 3408159))) (node (node (lf 778267) (lf 117653515960336) (lf 778267) (lf 778267)) (node (lf 1613893) (lf 8043735284817523802176) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 6936714443421567451156) (lf 16846250155) (lf 16846250155)) (node (lf 3195219) (lf 7674737345251296985138) (lf 3195219) (lf 3195219))) (node (node (lf 102815948431499) (lf 1080949679992504348) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071971074416623758) (lf 860280997248581652) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727597867093) (lf 990873288056700948) (lf 68727597867093) (lf 68727597867093)) (node (lf 13086654480) (lf 945863679793578052) (lf 13086654480) (lf 13086654480)))) (node (node (node (lf 3020038157) (lf 1080959579020197934) (lf 3020038157) (lf 3020038157)) (node (lf 64325524299797) (lf 981879282806980652) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 1062960569982378058) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 7453331373773036159014) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1515669) (lf 981901277938794580) (lf 1515669) (lf 1515669)) (node (lf 68723570860077) (lf 963883575726948404) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778560549) (lf 7231925394598193938444) (lf 6778560549) (lf 6778560549)) (node (lf 3522861) (lf 129755660517446) (lf 3522861) (lf 3522861))) (node (node (lf 319523) (lf 981897974504865808) (lf 319523) (lf 319523)) (node (lf 1712327) (lf 954876379022393422) (lf 1712327) (lf 1712327)) (node (lf 131957302001836) (lf 111060607123476) (lf 131957302001836) (lf 131957302001836)) (node (lf 3162467) (lf 7305793459875714990136) (lf 3162467) (lf 3162467))) (node (node (lf 33538124849165) (lf 7822347314543632957468) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 1044940126843371540) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136355885383892) (lf 97867541135396) (lf 136355885383892) (lf 136355885383892)) (node (lf 136352529055760) (lf 8560226107782356140102) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 44531361898509) (lf 131952334995508) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 9150539918246993887276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1062970465587028060) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 8707709972986590625834) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 131952335093872) (lf 14698111115) (lf 14698111115)) (node (lf 864795044787617948) (lf 131949717749812) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047274535) (lf 7674728317161321299980) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 127557442535506) (lf 3440955) (lf 3440955))) (node (node (lf 125355869642914) (lf 136347764326416) (lf 125355869642914) (lf 125355869642914)) (node (lf 7315529803) (lf 8855419057754612645974) (lf 7315529803) (lf 7315529803)) (node (lf 62129856946281) (lf 8560090972305744085012) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178869) (lf 882808886963765308) (lf 3178869) (lf 3178869))) (node (node (lf 1062944631225090188) (lf 1080958476085461032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610195) (lf 13154902084) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077753) (lf 7305712384087305895972) (lf 66528306077753) (lf 66528306077753)) (node (lf 954870333855924252) (lf 990907372917162066) (lf 954870333855924252) (lf 954870333855924252))))) (node (node (node (node (lf 106663500726410) (lf 13087244328) (lf 106663500726410) (lf 106663500726410)) (node (lf 92487031319405306755432466) (lf 954865381221548072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 117112149942421) (lf 909832140035276850) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410180968632) (lf 909817290588504100) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161436819) (lf 963877535123947578) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 927837189072076846) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 7748371178268217606156) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 115461069619256) (lf 3522833) (lf 3522833))) (node (node (lf 121508719730837) (lf 94561490010128) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151800) (lf 9150539925943575281722) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1117024664621465828) (lf 945832893468000268) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260743) (lf 7453331380370105925682) (lf 3260743) (lf 3260743))) (node (node (lf 1333122668064743460) (lf 774704906136551452) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 1695823) (lf 909832137485139980) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 909808494495481876) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3473791) (lf 891820484265033796) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13624254603) (lf 107213927448620) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299827) (lf 1080983764853276712) (lf 64325524299827) (lf 64325524299827)) (node (lf 135254360342678) (lf 990899676537126980) (lf 135254360342678) (lf 135254360342678)) (node (lf 114852675792889672658288700) (lf 103365233573926) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 105564056027200) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 981886979388424244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 107761535320076) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 111063828348996) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 8321925136) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 8043744292016778559552) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 8560027921910960783380) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178841) (lf 8560199075189475590194) (lf 3178841) (lf 3178841))) (node (node (lf 6862972516324592599178) (lf 819740902410338332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465169) (lf 860288693830090772) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389332) (lf 8707854076080038838292) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 107214866432016) (lf 990899676335767620) (lf 107214866432016) (lf 107214866432016)))) (node (node (node (lf 10470137994) (lf 107214061666350) (lf 10470137994) (lf 10470137994)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1044949469739343952) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 8560172046994641551398) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 116559172304980) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311925) (lf 113258019799092) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241445) (lf 7748461250260765179916) (lf 15638241445) (lf 15638241445)) (node (lf 3309875) (lf 13556711498) (lf 3309875) (lf 3309875))) (node (node (lf 1368227) (lf 963886874261880848) (lf 1368227) (lf 1368227)) (node (lf 1908933) (lf 8855419053356566134862) (lf 1908933) (lf 1908933)) (node (lf 7449927759) (lf 120956211920916) (lf 7449927759) (lf 7449927759)) (node (lf 3178857) (lf 8707755016679445807160) (lf 3178857) (lf 3178857))) (node (node (lf 11068532865973856010252) (lf 927827293467426844) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 133605361361107) (lf 860290893927120932) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 108862657576996) (lf 7986667575) (lf 7986667575)) (node (lf 107212853018652) (lf 9002947967751213940810) (lf 107212853018652) (lf 107212853018652)))) (node (node (node (lf 10035389081661512728588) (lf 10939760692) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 963864886579478572) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 81373255860236) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 7674737340853250474026) (lf 2105593) (lf 2105593))) (node (node (lf 18143888187405) (lf 85764591550480) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565801250972) (lf 8043645207327418089526) (lf 105565801250972) (lf 105565801250972)) (node (lf 16040911047) (lf 8560172032700990390284) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 15570108504) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 864776894657396764) (lf 56628540153895) (lf 56628540153895)) (node (lf 5033730061) (lf 1080983765658763354) (lf 5033730061) (lf 5033730061)) (node (lf 13577312605488510992464) (lf 9002839851673342902292) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375481) (lf 7453376421863937851452) (lf 3375481) (lf 3375481))) (node (node (lf 1433647) (lf 954858784151683112) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 13557555274) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 8560090981101837107236) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 1080953531236483100) (lf 9003056058540317540434) (lf 1080953531236483100) (lf 1080953531236483100))))) (node (node (node (node (lf 2483200005) (lf 819749701120606252) (lf 2483200005) (lf 2483200005)) (node (lf 133603213598867) (lf 927847081589604392) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 1062954527366152242) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255135803) (lf 9002920925262728740900) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 1116999922454822970) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 954858786836348974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 9002749775282748817420) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 134152767569976) (lf 3293461) (lf 3293461))) (node (node (lf 990895282651873428) (lf 94566321848336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 981886981670387770) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1098955282677694476) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 9002857882564526833714) (lf 3391821) (lf 3391821))) (node (node (lf 58827831877675) (lf 783712105391308828) (lf 58827831877675) (lf 58827831877675)) (node (lf 100949364644900102929432590) (lf 105012756414476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 9002920916466635718676) (lf 16443662515) (lf 16443662515)) (node (lf 131952334995523) (lf 7748542345840383574084) (lf 131952334995523) (lf 131952334995523)))) (node (node (node (lf 13624369291) (lf 837765199141748782) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286629) (lf 131949717749800) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549304248486510676) (lf 945864779774967878) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1056891) (lf 115459861659686) (lf 1056891) (lf 1056891))) (node (node (lf 1499287) (lf 963883583041880142) (lf 1499287) (lf 1499287)) (node (lf 1548349) (lf 927847081589604404) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 115458116829196) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 120959433146436) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 954868679756480528) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 9150566950839874437184) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389500973) (lf 7453232284685629177876) (lf 8389500973) (lf 8389500973)) (node (lf 3391835) (lf 8560226096787239862322) (lf 3391835) (lf 3391835))) (node (node (lf 8633913991695749628042) (lf 9150422815860589019164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174948559) (lf 909832138022010900) (lf 16174948559) (lf 16174948559)) (node (lf 112434676557187076642734132) (lf 91270471270436) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 113262784528400) (lf 9003002007648207601732) (lf 113262784528400) (lf 113262784528400)))) (node (node (node (lf 1171471) (lf 107214866432052) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 8855274919476792344620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020867820175514) (lf 1044950569250971730) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2023663) (lf 101166478721066) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 1117010368419266646) (lf 6107389979) (lf 6107389979)) (node (lf 33538661785629) (lf 116556554731572) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443547845) (lf 7674692288364302270476) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 134153975529546) (lf 3359031) (lf 3359031))) (node (node (lf 29140078370853) (lf 116556554731536) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107553867) (lf 1080977168588996686) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 6789203541226405904404) (lf 16175194287) (lf 16175194287)) (node (lf 3285391) (lf 990893079266000952) (lf 3285391) (lf 3285391))) (node (node (lf 130304812884139) (lf 1116978477817331740) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929206034056162730178) (lf 12819185706) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 11006574628) (lf 16712130743) (lf 16712130743)) (node (lf 107212853116956) (lf 990902974870650954) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 3422724115) (lf 864791194952532022) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 1080958476891324460) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733455517) (lf 7748299120674179547148) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105537) (lf 107764085456946) (lf 2105537) (lf 2105537))) (node (node (lf 85835946946058649289785356) (lf 927827290380009488) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 927841587118587958) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 7748524300655548481548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 129757136912476) (lf 3473729) (lf 3473729))) (node (node (lf 88859811120682653817520134) (lf 1080949679992406044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787973) (lf 666609717040283660) (lf 6241787973) (lf 6241787973)) (node (lf 132507057856721) (lf 9002857866071852417044) (lf 132507057856721) (lf 132507057856721)) (node (lf 3473785) (lf 8707773033276978577468) (lf 3473785) (lf 3473785))) (node (node (lf 11142328850567594819598) (lf 100059182432296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672078421) (lf 13959422032) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554793) (lf 7674692301558441803812) (lf 136905775554793) (lf 136905775554793)) (node (lf 107212853706780) (lf 1062977062656868440) (lf 107212853706780) (lf 107212853706780)))))))
set_option maxRecDepth 524288 in
private def p26849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7a1e6c325079943f619390fca1b70cb486d511989fa421a85cc51f2171420e1959082a10b0cac842508d8b524232310c32b0c411a76264869ca0a7056c829507385f641ca7eac32b1fa941a61909068a0770c0c81d4209860e08220b5c15502d506de0ac81b6837705640dd41b982b206e288bc32706690dae195836a86cb0cac1b2436386560d8a2e7c15b0b9d09be182826e84e70c141394275860a09d21efc32d07bd0af618182bc856f0c0c15b42b586060ad20c5c157031506f60ac81bc8443056c110422582b608921f3c32d07cd0f8619683e0830b055c0c2426d860a09b2138c30504e1284e1818a128453056c114422382b6088a113c15b044d06fe0ac81be868f0ca41a3436786560d9a1b4c32b06d10f9619683e4862f0c0418b50fb865243ea87ac28f21e941be270903282db05540b6505982b641ba105c30520b106260c2818909f2082a88ac0210661444e85783308d3f1d2c34f80a6a22312a42e346c58efa1b12887c0c121c51b8e3be86e2a21b157c2c1510b83520ad2884c0e50235441e2dd910586621c343b9510380fe43aa880d0b30ee543fe87c8186a1fb136c19a50fb89fa0d1a87cc067002d0cc618f8330a1ef128c81250f5860a177c05f8270a02f03b480b4da79b4e0fbc20384031b09369e6d383fb07ee361a6d3cda7081a3eba1f1c32d07c5439606090e4a1e7035c08146ab8e0a1aaa878c305017e09b23bdc77d0ef543be27a85169a1f0dd41c78d0ea1db363c7dd83f11f6943ae18f8021014e42bc19843e38b520f8a874c32d064e109a873c0e300a6046a872c5e5068a10e2871d0ad031243862f284389de73b146ae83f91de50f8e04b83e285730c0c15c50df87ca0f7c0628438a1bb1474015849b034a1d54365c6f70d95436e04683e4a1b313ec27c866494f706a415b421582a6085253aca75078a29ea86bc1d519154356196808d07c5434e19683e2a1a302fc13950cf80c207fa15dc303057543360728120a19719a42d88636841b0c1c106416f82aa13840b750c98982142a863c209218b159c2b184b8888710b422150c382a200ac0d350c1878242fe33d8492863719fc18d4d0b95da2ba48518af099eb342c85f8cf506ea348285fcd0b217e0dcc67c50bf86f2342e6868d0b071633b285ec6590ca2185285dc0c1086d3ef61bd83771f7942e60a8802f034d42de0aa81e302dd1c363a5870c82db138c0b650b58102007c12883fb2086413a859c74b0d3d42c626c85c6a15f1c3c350c6f70d4142b627e8faca157027c08150a9860219fc18b50a78cfe0c62852c55505fe01840fe50a38cd6186c29c846b0c7242862bc909f8f121e2c3b1509d8aaa14ec2bc509b8cda0c3a84cccb703c63a8284bc6c90d6942562c8840700fe029c10a90938daa1a62848c67f0925423e01781a48dab1e0c36a508d812e0f9a12ec2fd04b9422e26b9024a1130ca40358346a10f09847d65085806e0d92841c0e701c60d92368c7950da11a963c586a4a10315ec38dc71b0e45061e0ab81869fab00dc1b34fad82ae06227cecee906ea3b4a677cfd51f5a33bc7ce4fd59faa0ddc1ba8d129fab3f541c78d04a0ff0c0418d507d825a01da83dc0d908a133be1be837519dd41e62aa817303fd40de03590368c4300dc1b443d78c420f5c22e507789a214942a4507585fa05cc2aa81ff0262097a839c61f01be0a72838c481091d41be2d48097044941b611e840d00fe02a2835c4c302cd41a62798025067d419e2af85868c2f09340e881688c27185c3298612a0cb1a0c383506387d2029a34ec14d0036074c0b446878e161a1c34e80a2a0c3044c02a505f854e050a82ec6310b79416e08a8056a0b317a40638270a0af020405350558192050a829c5a70c4e089a828c3fb010202a2827c4cd04a205a2826c5e9018e10da825c3250b1e02041e650498152411e35c90458ebe1a72821c6b90d0e1a7405346af826a1cfc3c586aea08317fc3028664a07f00d402a503d865640f22c4c0cb028516162c286550b1140f6298804106cd40ee31282b6810f02240438142a0731b543c1876ea06f15a41d65035860e082a809c56907611b0e0ad90128d171a2c361471b8f2a1d82388c7830e351a0e3418710a06705540b65027864e409a364c7830d9140c61bc8ebea05f03040a147338d0e1cca3acc50b0d0b1a143ac502d8a1612642db47138d0a1c4a815c5ed199140a627190248e631c743ba8730a04f137c2108334840f0c1c10346bf8f061afa812c15502dd408e277850a8d271d9c349454f818a005a2a5c54f093e152a061c0c3002d408605e801686330c0418c4afb80c201e21c9c53f009e0e4a509c2e906310c4617c83108b9f022c11245c98b9e12842e44a0f941e0a1c13c82851425283e5078afb04f62892507c27d0512283a80fcca703a639aa80ecc8b1bca07346e3501b83a6332280cc2c91611404e045859f044940461c78f6882cb05340b24f09a022404c7844ccd999a323411d8ce8a027404c701822d1e3d405e32b8651035e0aea808d011048608ac11f8df8a01f403c121823f1bcd405632b865101ca0ae2809c231048e37aa7c7c32b064e3dd47c083731f1d3c267849011a02208dc1268de8a02337f41198f12a01f37441268e9e9e1337ec784823b1e99403675885731d5d402e74485731d0d40260e581d11b8d) (q (ReplayFast.packedGroup 6 0x13743128544936326c48d38ac90726342c8c48ea6a30b461418c51618cb645828d3cd0b214d469610c8016a303035c8c051a181c2038c00b518d818210e28c0c2d123011ab639f87248d271d842bc40b181c202c408f4393926a464434986ad14a6463433d83bf15aa013c03180770d221c7c247846308fa2ba4578835f072546363568aed14a6342c8538ac915e2152c29e82db1d611ab61e086aca27b03943c491832342047a890ccc3196e0dcc65d511d86be1c8c1ce46ad8d2624d468590a715922bb48c8911d0d5a2bc433991911a16463429c913d23062aec16391631d62018c0f09120a27b017c035913d21ad4636685887510e632d48d1918c8d5b24d48c8911d15da342c8538ac90d2621d4439804523462aec57886731a1614e430e82c722f2118c23586aca34703943c491830236468604590f8a33f0ddc761519d8bc219928cdc35f2333156c1ce51978b4619928cac50b23271a1435b518381ca460a8c8cd0b0292429c564511d95124474578518fa31e0e341bd8eb6a31f3afc1bb8ed8a23b2bb468590a7159219cc2aa893500c214e488e518d858e2aea356c6ad0241462e34086b502d14276030855521ad1a4e4d88935213a2bb41df8ad5126a018c68590a7159226c4026814500ee1a4c37f8af1229b0b748a6509d809a462c84e847715e1462e68590a723122b2284ecd0b214e2b24339814522c63ab4096848b2139462616e8af08cfb19f418c518780c201da8c2c1a90ca2195415d813922c1460e0d491610cb60aea8c0c61d053d45fe33d8490a2fb149c0dc517b8cda45e6188863922ef1d7c37d51758292013c8b15173815a005a3a8c7290ea1457e339915ea2e3081c1068563037945be0969162a2db1af4387516b8da21a3a30fc61f06be114289cc065073d427689c87010d52051c026909ca2d3189c23040d581aa040a8b3c0bf04e144c62a99130a2cb01848b1c311226a01da8b0c1a92069457e89c915da24e15e28adc5390cd611dc06c861b06be18e489f8450a2b31aac3c85157820a45563538076a2a7037c2285141833207ba83ed07d0209427684e81049a17450433d8d0aa2a313d40c3514fa26a0c428a6c66d0621452e1d99090a293039c22f51478aa60e728a2c0d908de450e30d8450a283342c3338aed057e19fc5788ac90a7224d40a483bb06221bec37f875f0eca15e432485530c722b5423183bd091944fe37b878ea27b154c56a513b8166047288ed11d0af1448e30e878b0aaa066c3b086d10dd6448c0fe464381e2189c22f457d8cbe10e22bbc57d0c8615da89cc14721bb19cc1884d0b857e342c86e51378c7219242bc51358d2a1c02899c0bf01a144c6031839ca25f1d942bd512d9d7e0e0c661512b806e016a894c381196d449e381876aa24b014429e81d6a24704b414f5121a06a15a456a511f8aa615ea34bc6970e8944768688078a21f15a481a510b8ab607fa779cda71de51b1e363876aa20f078c0b550ff80f243442bd46a78d261a9a877c7330e1543b684f863886370c0418d46cb8d961ac2871c4d72065437657890dd1361437e74e8e8f071e32ca356c0e715d1002e00586ac9a17124c24783bd21820ecc23e8d0aa1bb124c1de90c107662b54576893500c6154c02685390cd6051486bc0770af2434634b876aa19f132c88350c789a243ba85ac34308714276231848ea137186c3a6509580c601e2847cdd50996379a83dc067040d41b62af82089a172b5457685531a1541ae04b85a9044d413e31b84c50c7140b60a890dc9f7b0cb486f4afb897e40b20c4c157031129ee0ab910e8f370c148684799860e431a0a9c15321291e5e0ab90fe8f2b055c87147939b4e43b23c5c66b21391e26181910a8f0b0df47de433586560cd23c1c1d121ad1df617f90ce8eeb0c1c53d477185f2426a3b6c14d21691d9e28f908e8e9b121483d474b803e413a3a1c14d20d51c16010906c86270be418941fd85fe07f20d3c151034d06960a881a486c30c8c1b043cb82922bea19cc32106710cfe190833e84bf0bf412f417f829e05fa0bec14f02f906060a7818083ff0bfc0ff429b85f60a6a0b3c14d02cd058e0a6816282d305340b4421782a6085a187c2f9061d0c3617c830c86170be41854325864a0f2a19dc32106750cf6190833c86830c841a043c7864a0f1a1e7c325079d0f2619283c8889b12142264451890a11421cec48907391a36382868c8e071c1438146f58e0a1bd2374c7050dd11b3e38286ce8d8f1c1436346978e0a1a5a09ac74d02691aa63a686a88e431d3439047298e9a1ca237bc74d0e851a563a686948d7b1bdc35e46d98dee1b62005c74b0015009e3b380268ecb1d9c3b247278ece1c9a369c7670da51b763be86dc8ebf1e2c3c4473f8f161cfa38fc78b0e3d1bb63c586ec8e9f1e543a746898f2a1a2239ec7950e791c8e3ca87228dd71e5437546df8f2a1b7a3aac75f0ee11cee3af873a8e3b1dd438e47398f0a1ce2359c7830d651a063c186808e5b1e0c396464f8f2e193a3a9c79b0c9d1d463cc864e8e9f1e4c32745978eda165a24dc75109351ace3a7849a8d631d5424d46ad8ea6126a09ac6b102691a3635981348d131ab409a40278d1a009a005c68900151a06340800a8c2f05342628616a237107488b429d85f60a7214fc2fb053d113e242844e873712241cd439f8912) (ReplayFast.packedGroup 6 0xb14542817b82f605e435886810a3200a40df52a993524a3e2028b9ea4cf0c0c1808a4714920b144c252638382070c0e88b8522fa2ea25d7cbd518262ebc5f74007800e085a60dc4d90a4a15325f1c1690382070c9168bde975f0c0c5f18c1b176a08cc55a8297175d306e267802306060c041258ab515820b0c16281690d7642cc0554be397c62ed42028c1a97c74aa45d7840d080a2f8a918c2c7149131ae26c923097c72f8c933849f095e17346354baf975e498c9478bbf06ea2f42954c233052e0c0c1828aa917b64a9e1838a8302e62802952c7030f011b6636c86b0a54319c4189529b8a6607b2948c44b15b14a0635080a6a47b0c0c182830115522aac16289a0a43b07a41784c13982648745ea522383da0162631c1db2459304e1078c63099e13346094c6397de4a7c5c38bb118c617ac948924304a210340118bdb029e488c0e092a10e95488e02e8c0101e6163c91e905098c7490c91183f9081a497c631522380464a9c94d922304a2059c35d90b3250203cc055528186060c149498220a4474a6c011928124460c0c182824525494a6e94d8bdaa54f0c14180829298b710141fc8c5aa50301f494052a5a4763092951c00d04414a46181830525214a8660083fb0102410a82ec3fb0b1e417294fc303060a468a94ec17b03461aca94dc18d17d5499e181830724cd4a6629c90d6a52f17bc2dd5295895e088a949c00d00ad4a46111859f18194a3e18183070a4e499a946c1d302c94a2e5c29263172d4a262768508a50f1674869528586060c1c93e50778afe41da941c4af037d4a060408303060a490c114859f18c549fe1238166a4fb07d40f58527037d49ee253854ca4f3129c2a2527789b217142578544a4eb0c0c182808b045149ce26c85c4a207103488152718bde0e4a937c4af0b8d49b62ce808d0832434a935c3050602484a934c037187b046402b487590ea059a609c303060a30f491d8c12a4cf00d40df5265823207b2931c303060e48462988041037d2f6e9088bdaa4c31a0435a8166a4bf0c0c182923aa4b712fc11e925aa32b130c8ca8742a4bb12240328134a45701fc11c922aa4b71644925525989fa062a92bc5150c1949562928620a4a7135488d525190ea05a2927c4ed067149362298620a49717b420385baa493137c92252478b3a1712922c41b222d490e1818305012e16a411452418a4a15128a0c045228148b61818307245945f6181830722f91b5e2c8807f0dae0a0c91fc0a7247b44042dd523b8b3e088a91cc2c5157948de01b8056a46b134c2e55233822a02d2918c59d0b99268e4d289a3058e26ca917c5ed072548b601a81b6a457029c8238742a453007c91152278cae198430a52258b2a02141925223a086059a910c1690b761d5435c521f81e60bca36bc2150d3e1b5a90ec303060a088c90dc4a12065484e9098292a433137c88b52178b2216ea90ac59d21b5484e32b86610c19484618283070309483e2aa8578a41b0efc85f520b85ae1dc2904c2fb0c3a1d3a903c67322c705248b1516da2da0592902c15902ae08228cbc5a7232d480e30e8638a40301340a28104a33301948cc51ff8ca6197c2c151fd81e2189c22e51fb8cee18428fcc48123ef19dc24751f5a26a0c4a8f9c0d70c3a0a728f8c5e704e947be176831884bf175c05d825ea3db133c19851eb9bca064c78151e9998a074c6f151e79966074c6e84f659eca3d8c2f890069ecb17b42f98f64a23f141488f51e59bbe3be40e98cc0a3c7031c21d51e18ba617da8efc0e102353e8e67a87851f460e3c7f24095812a02440a151dd9fc234741bb8fb8a3b714f429c8a809637187430d8b1aa3b3120424651d78cda186c2359178a3ab0c0c0728142a3a7039415d51d18ad201ac1d751cf838a2f528e6cdd3196a0714730510f8176443a8e5d1a31e11472637686faa38f00d48e2c527037542960a490a50ce61b4437c8312a387012c645446981b211a485551c1828a19ac026909c8d271d3c349507d828a1a54354907ca37f06a415d51bd8176175c09a86e704b946ee0578016a3730f4421b51a5a34a03ac11051b7806e01628dac3bd1dd146ce0ef854aa27b15a489e51b1827a09d28d2d059234a088a8d7c67f091d46b629781bca35702cc08f51a98cfe41c28d3c61b0c7146962d3845ca0a719648298270a0e7084483951a3811608828c8c0c70871462687c820ca30b0cb4195845aa307084473e513d80d60832887c5d704b93e76346872a9a1703ac0a14b1d8c3a186c58e4af1a2b20412576c0c121692ba6173918481ab01ac887409d813a035249ac6850e110e4e49a8393077643045764add9f1a35f42068f6e8243039c23e812095ab3e7475c4ac9835e469255dc28d21512a2624f862094a70c4408286a90e011c7e031807687270e4c38f8a53234e2b246858ea705b62bc24d8c03500b121d68b6833090e73ba40e88dda8e3f469c49a89b115920e4c685887510e63a9c8c48af1058e2aec38f8a89227a460c23e806b15d22b54842835f1da51c7e1c98af10cda01146858ea72322461c348871f213a2bb433d849108c604542408d5115ba17247758631081a0e5284ec5392139462656483931a163a9c43a887315e219b41638abb01ca468c8668a89090217247758631217e0e4c7748d0b15da15542bc87610da242940cc81eb0576))) (q (q (ReplayFast.packedGroup 6 0x46462f49190a58b175412e52c3806a00c481a4f47826e04726d2cda51ada08cc69a4da5849608d46fa416780fe059a6b7cd6f047209447a04d6f9b4a08ec6b44b9397263d1c1288d6e972708ec11c8dba82f705ec5c952c1a32e089a95fc21104a915862b084b8a57b14ec3358578873f018c1dc8553073d115e01f845706d14aee01a81bc97cf19e45f352b98b22085295bc1e100b148962169224a56b24d486452b380fe08e4875464b889e192c34452b1851a0342957c59d07cd41262cf85c682cf007c8248166a55b09140b3400180020cc2955c14d0e96425c3b352a9811602d2953c01f049605a2938c24924e14a7604083f1014d4a461fd85baa51f007c0534875804621d2945c225057914d629a8506a50b16cc5b55281801a02d293dc4e3222d430e1cc90c2a45b48b4384526389860592930c527037949462cf841f24cd3e767ce839ca4971ca41ce522d8d0a141a85cc297217148762cf91ed8116089a1aec4cf06b92e7e2cf8b9ea1870094279833ca0a3163c8619050a3c7078c0b7518f893a49ea8bcc4db223545be2cf8226a25f1d7c31a5121814e430e88085bca127110439c8708a11b19cc2a981490772417682e8312a0c719cc186505da25e1bfa82bd1770c6d410e3aa875a989b0cb48464c2389ba40ca60fc52506c5294e23b83bb009a051433582dd22de294a60ec62701e20aea60cc4950661305e336861b22f130468c791208b2731dc6a783771a95085e2c9861d042d2f9e148907e97c719d430a4bd380fe164411e80a72126085a5e8c4c1179f17cc0c8850a979712fc925417d804a05f2376c6ed05392f1e2f6843e978712a47d64bbf8a4a0d9a5dcc5b7176f14e42834bb583762ebe2538186975314c41b44ba3a32605925cfc2a1044d2e6e127905d01f21dcc8599050972f14740e690c2972309841124b8da5021cd2579d0430d391466060843488bf17a48f1435d804605a20cdc1af01da0ad20bcc0850466085c0bc816882f72e2c0bd822d019e2e320bdc4cf00462f6c0cd84191736165404280cf171a09640c6817a833714645c88af317460d74945819b07fa2e7a1aecba30cba04ec1ae845f242a2e6c1f9929095e70c0c180811705e51466267802324c605a435a86c90daa14645798b9725162e7c1f68b9b0b3a499c1ba8ba8972f0a5c85c8b97173e0ff41f68ba3173616745bec45321b52bce01184cf24c64942549c6bb0e1a2a0e01191ec8a33106420f8b9b174616540428373042e0a5c945417797aa304c0bb83e917de008c2678a830a322bcc5c58b7d1722498c11c807f02d21ad435d86bd0daa42cc05480fd15262e8c10b84110b2a2e6a579caf3175e08cc11c8bb8975f2fb457984cf00460fa45f186bb21662ec403f80a695e7133c0118bb51822092c5f186bb21660fa45d780fd183a104482b8c188a33133c01183e906060c141808af3177e14646088be30d7642cc5db8aa915560b1c5574bb7976e30441808bc305a20b145654bc3975e2ed25dbcbdb06064a9a28cc4cf00460c7c1f4830306022edc5e98c2b00fe2f8c35a86bb0d7a42cc054851915620b7455e451981e648f414b851917cd2ede5d88bed00fe16442678023176e2f8a5dfcaf3099e008c5c58b7d1722498c5d6807f02d216445dbc6b50d761ae436a90b30eaa085c38282d10b792ebe1f480aa95072e1c5ea8bef02ee304c5e18a82970b19c418792a50bed2bce5db8bb504a2308a541d29d15062bcc5e88239183d2bce579823925512a0e267802315061aec8598af320c601fc9548c1e95e72f2c1c58bd095070c0c1808bbf02d105de0bb8bee8343003402c419f899a16440bdc167042a05e636a86b482ef2a0c5ea8c1302ee2df49478c13171605e45c2807f0472133c011831f17b60c0c1828307155a2ad4543821302e6059c35a86bd02f505e603f8239251e2f6c1818305060e2ab455a8179150d05de0bb81a10816067a0d0c1770342101460141a1a53a2f2a0cfc3fd178d06760a38a5282ef05dc5ef81dd245905de5f48baf17622edc0bb8baf181905de03f84cf00460c7c5ed814f06060c1c2c881a10e96059c0e08af302ea05dc0b98a8f033a067c00541a180fe410a0bcc1a102f12ede11d823917a52ebe5d78bb7253a0dcc5e54bbf83820bc20cdcbcf06060c1c55a8a87033629325dbc02f17b60c1c1ba8bb7047201fc5e78af3150e05e62678023063e053c0b9817924c12bce1818305060e2bcc546819b14ad2ede1818301243a307a5d7cbb7099e008c18f8c17177e08e45e18c4d038e2eba5e1c303060248725dbcbb7178630225e7c4cf00460c7c0e08bae978707a460d4bb7838e4aac5da8bb70d6a1cb41c58bcb0232120c2248453178602149424bb7899e008c5ed8305060205a40b2822d031e2edc1498609179d4aae0e384cf00460c7c94e92a904722ebe0b48baf0d694aa61c58c1ca53b0c0c180811905e54a162ca83cc95072a0c5f6526789b217325d7cbdb029e0c0c1828307155a2ad4543821325392a0e5ea8c1302762ebc5c98b8b16fa046c01184cf0466498c0b486b50d7a2a0a549c297170a01fc18f8305060e0c0416882c515fa2a4c109817b97b6053c181830702f52a0e03f831f247a499c9548a83052e14645c24a83863e2f6c0a78303060e2a0c0bc868100524a1228ccbdb029e0c0c18383010426) (ReplayFast.packedGroup 6 0x4ef61c4836f1a114eee86e9127a24e4e5a9dcc3f108023fd2005c02500152a4e549835c9c57132c71553b781020fe487553b5899a3c1a714c4c7098238a29d9c4c30992133c7e044f989f2061a9d8c4ef275f063c8ca508fa11e13342678ec4a75b163c86753ab8b2216f29d4cefb081a35529d3cec51d7a101c6a553a58b1e16f29d1cee9038e39922fcc5050bf14e867348eaf0386378a97fd2ff14793fe67fc8fb91f8a0fbc7d94ff9a7420fb42018ff8a743400c1fb8ff0a73f008420690cea6e716a49b94e6f9bb6074c65e4e6b9cd639ba9cec36f07023ada804ce63038e3752735d0091cd6070c6f24e6f9cc23ac40e38dd29c03339c73781c51c0117e633885f906254e6e04a83e080b7003c02d53998ce60c4a9cbc6730af14e5674c8ef70bde3bea9c9c097084d44fe0d480e505d60aea591c46b227d277e30d80d908de113a4dfc9df058e0b744df49df93be0b14591539189b241229c7c6dd257d4e3609b813d008640829c5c52907420d8a376c6ed25894d56331852b037e4d5401c8142a7130bec2ea827d04221d4c37486f51f474b1467ac12b05391e1667a8fa30f0a0e441c68fa6a70f4c2406f538588fa123a89fc66d058e037c89f9202a497492c38045f9a54a17e29c1c04d076e337a9c0c15902aa07aa9bfc94905c624a29bac2d726e91bb637686e0a6fb0b2c16689cca29311f48a4537b85c64cc29bcc5b10cd20524143920b23c34a948f053778a4215129bac2cd16194dce04b83e4a6e316c42d9895ea6df4dbc16b82dd11f54dbe48182d5126d4db60088056a6d70ef42494fab9f563fa41ba8fd2a6d3003c02b5193a326058a9b3c4d90a894c3e047930ea6cb06bc0215311a2de4c429aac03d26a94d8e011801f1b0d4d86338830e9ef7338c7bd83771edd4d7e29c9004a6bb13dc1a3535b86ee36329acc59f044926f64de8ac7161a0b2c4e4535781da010a9aac52b037d4d4e006822693830b0416a82d713814d062cf9340951705640aa81ee9333266416e8a8a937b26f44d782c5157126f616a82c113794d4616a82d7133d4d3e15e82f2a69b14e4692534b8a520d9a9a4c0330062050a8b8c663040608148b8533d8cc64cf4994905ea68f08448875345807a050a9a1c425085216742e3534194c2109a99fc0b704e94cc630d846f01b24cc299ec52b037137de0288df6a67717248015339868e0d6a99bc7290e014cd60a382dd0ee24a942fb5333895212bc2b55331820645668ac90caa64711d4991477f8cde16c429c877f0be94cbe06b82cb215509be0ab815b04dd159629085488ac315942b04fe793260b7453f45f78cd216bc2fb4f7f9efe3f9c7b94dab9b560fb46c64df585c62622219c32d065210ca530c15b065a16a425c4697847a37d2320ca610e0d17f61a7918c87a70f4c85d40738d2e01ca2fcc5fd0c8217e2996c06d02854cae2d985b114654c6621c931908654ca601c81baa64f037c356861ea64b186c06c93238c6e456408153218b6a0e4a98fc5b51b794c762d885af140d4c6e23885b50c79388e3af8e22a62341ac2134e238cd216bc9884df785be19a42d8853f08ee041c8ac863c9adf00340364d37818e09d25c9cb931a6e37dc7154d339ade388c699823d1be137de11e82511bed4c6606283e4a62f04dc13a47798ebe1de269bcb931a6d45c68b88142a62b13b48ca53138cc6197c13a82ad02854c46238863ca61f024c0a14e5582fa3952986c3b714d509ce063827280571b24015417d89e605f2151c09305454c2e0a382dd0ee14c2639f86faa60f02541f251a781b22bc48d3410997ce2652083c107024a0422982c01f02c94c0e2099232a60343ec8448206a5ff288c1408a10a5fb284413c8a0aa5f703340a152f988f646ba97bd06b04e94bd607180ed05e938767078c9d06ee3872713c0f1057938167028e1d1c1e0dcc71352e780ce4b9a942c5b1250945c609c9171040d0a8e1518226a5e7084496252f18caa197c30a52ef8cd216c42fb52bb85424aea976c411217545c6153803d22e14bae15381bca5d314e452a52e7806a081a96bc3a1207a4b5a530c6c90ecd1dfe530877ea5cb17bc80152e3949a29c42d88a6ea5c3046402e4e19812a0f9a705c6550cbe1832702ce191c160de47024e1986ea0e2c70c52df8a7227ca96eca670a7229a296dc2e314a129863b2857494b7296c16b82c114c1296e52d82cd14d14b6666e837519b1324e6498e0506fa323a649c38f06ea324a7f3c37719cd2a062da85b3150134967e28fe706ee349296bc56b20f60d9a96ac08f04494b4e4f7853f147d4b461d08fd4a20708f488152cf80fe4ae2966c0e1013141461fd905082f316540bc4af380362bca36bc2490dad46f624391bca05b07348165297897e4a5a0bdcc1302f54b2e2608874833f08ec0cf4b9b898a2e6a915c01f24554ab68f48f02a3830eec8e05123859e448a8b2c14922c9054e11e8152a51b006c946525d803e4ab288ac4c122292f462778bd0a3370bfc92e461f80ca466a06fc0df0c3d41e617f9078805707340155215882231aa8f9c2d123e545360a3914c8ecf05443b3474b829a1d2a83ac2830baa41d28e3c1e1238d396e20c92149b8b13b42778e5a9b87056c0ac82f105ee039415e4d279b8a349c2068dc2805700ac28e81a4a593114c1b452c7822e02d2043c0870169)) (q (ReplayFast.packedGroup 6 0x1a6434d8739088222c435986810b2e10b401348b1a35e43044584133803e059435d90b3014501e62d8861d0cd2084413e8fa30f0e18d431b84630baa1ddc2fa825d024a1dc434786e3258a04c409993890ade46bc246848f076619ec03c8944824b09f410881249f471b7c3758fa292af08448f9809f271e1bba4a7c0e708fa047a322c5c30b8212e2077c0ef0c8a137c922944881df0ecc4a7864509121214243944516a25124249915d2182194c976864524ee255c4a78363210a1494a26942f187503ae07780eaa8a312bc2e6544f80760d9aa26c38907022e52a25c0e7023950f6341833895e32bc431b494fa88a253c1d98965287951161d99445091951261d9848ca88b11eca225447a2ee0c42a22d43d0c8a510e33b85c8a883194c85d543f81e2189c15c543185220c5aa17c38317554a9695285f4a16b167485d4b7386561364a174957a16a313c1b68c3a8c8b0ecc24983b30c8a50ec4ab867b09122dcc5a583bb12952dce2448c0f0cee255c33d943107762dcaa18cb5f0b5e2d7285ac36f070230ba5b9c9550b5e254a4abc9570766259632a86532169255e2438957287a19dc33d8b73077625924abc3b30926303c4ab84870cf650c24abc6450766255ca1dc47b0919255e1d98487092619ec4ab54318bd616bca1d83bb16e94fce39c8440a7d719541d440eb81d6005a5acd43118692b46329849293a74fac25c46458c8a253e4a78487090a19ec5b783bb12c1253e243848509124dac5a846458766303c244848516b20d0c3228b4916b616d456846458766303c5ac8343091212145ad84890766303c5ac8343090a47644e99091164e0b744a7812f0c8a013423b819c96b34244244848516b2476486084930ca6195421c813d075e2c9c4e9894f16ae294c5ad4b59a2ba124c329865508724fcc5ac543d8766124a8b4c04d03392d66244848516b22d225b1c0f122d1255e4ab83bb16c52d66244848516b150ee4b385af12c950e601f8368a86f14e461d4b5996b216bc5ad543588a64b2425783dea867103c19a543187fe30daa17c52509710d862448485005e147c1b0529784924a5a9fac67727e950b639d875aa85711f4246527f832649faa14c115246d509e201840918c950962098b7ca84700fc01d9054a8431214243858f078d507e00f8b8ca83b00dc00b541b890e0fc4220941728331cb439b4445888a1cec38b524f8912121c927525d83264972a0bc485090e02041e45415811a005aa09c5dd21755046819849d030d1b2e0a886caa81f0c142ef8664975301045d4540d801e0162698cd3104a208ec6b14917a81a245c02888faa81b01340278984a35b425c0b44ded855246b2698cd31047a37b2a05d197044548862669220a813502446c88f50b6621e2a04d32111aa16c44324db79b6e36341b98d9ca64316bc99045a5a07a501c1b345a18b4a1684332443b8bc219942d2843aa80f019c81a45998b361664332540586ee3322a01cf0728030e3c76251e1829219c48f08312a7ff0514172804b0209442e27085cc8bb7019488545d98bb6176425c53fd8aa60ee42bc53f182924fc29fdc2bf214d4fe605f85df21ea0a3c068921d23f5031e2f480c6a7ef0a3c3cd53f58bba183285ac343216a4fce09e83aea7e347d403c53ef8bba17f484853ed8c9a15ea9f5c00f06d14fa620a9116a7cf177421c4f019df63c041fe8ec49b9337249dfd3bf032606446df53e58aa602aa9f1c67f23dd4cae99593e281c702b418390f90286038c8b953e3872628c42da8a40a7c305249dd52af88524abc21253c9859a0b5c58453a982920c42233c467078a3fd23bcc7790c69028682380a0a29f05248a78070a03316741ef4a6394c6406452682c114b9406616982c31569298e531901915814e9e9e493a9274d4f7e1dc92069b933a6c6e48dd0a463291c9188a54a7bb0514172804b234d33d629683628ddb148c2a34125824e0494376425d8dfa1be437186eb19ea097297bc65b0ca2160a063c0c7232241349e692f6a7b7194432c860ca01b403475353d9817e09d28aec677092502ae339915d06190296055800301494f5e56d8ac1125a4234566445186be154c335853908d6186c2ba87690dee1ca4228839d825a0e729eac4db0a8913de19484f68407080c27c53d3881a2a4a9e8ccc5038a39a29e7cec1198a0ddc76d4b9b80322e6a714c4cf1c5144e62ad9138a51b132494643d38bc20f4a139c5e904e54f3627e8186a5a314a49684f9d89123e7234fc0810d3d42761dd909ca77f39140c68de29b93063c71a44f789ee12e2677ccef19db37241c0838906de33b2654c569065632a49a5501fa72a17c42f98f049c033224700501da03a4efc80f81c5198d4f2e0c78e46a7934e9c882c403080a3572646c8dd11ca0f144694c89991232327d3c52906c537266e4837107063e9a6e4ccf906da3432654c00f218932260ea81cb03a23222646cdc9191a071c6544dc983a637226d6c5ed2209348e6ed8a931d711e4e3c98da7080a0fb46d64cf79bbe3bdc0c78e40994b04dc22e4ca3994a327c0c78d22991f328c647818f19ed44162658021081a44142df53c7998a063c65053c5a7823aba1c3c387071a3ae29e1cddb1dce063c71e53c19ba6063c71b46cb8a3e1b2c3b35127a24e4e629dfd01d038e407a6e4c1cd03aa3722579c07f15e5) (ReplayFast.packedGroup 6 0x1ebc05a85cd013e4c7a3d9d0a7057e0c6c13b90c10f9619fc03587bf23de2ba43d187b70f5e1f4c8aa87c10b6a255c14687b2a2ab11ec8ad87c69a0b46bc17d48b58096057c645474d86be21b2356d1470d5a1d32454c32b0782341217dd0c105f522068aa880b809a4afa327c09f0b6a4c8a17dc2fb1015185623e91848baf1da434a80748af30b4490142fb8f7622e4459806b114a154c1dc848906520cac196866b0c2a22b45b1889105f618742bc85d70c9e22d42e885d3231a22a22bcc66b0af11856459806b114a19ac2a983b90c3618542eb85798eca14e42bc4615916622d428284508baf19ac03588a50aa61224196867728261854454828f11020bf42eb864e80d715a403546158cd60cb4a0988a9090e0cac2a9915d06b24bc485e86150a72503c2e893fd11021d843b282fd2412193c448861b16c622b2035c329065601ac1d8545d864e0cb47f7545b8bba10ca7f7cfef1f6e0fdc7fe53df86520cb428c518581ce4612608c47108ca23aa423c32706561fbc4238c10a2c70a747c7c32706561e12423cf8f008a039444a81390f82429c45393df076647dc46a8671108e0b1c46c4847908e458a9efc84706520cac8bf83ab11b2234c45e82c727bd211e194832b00c2018c4235013a02a0c627c7cf8f10c9211e45e9013108d3e3e25a84a30b9a23648c288d11f1e0b5c453867d08d60a7446986790a7250248024f8f896a128c2e691f728123e3aa2cc0cf1e1148e614791329c3b42b489e4c93992638726fcc2dd134527064d189c1247134ae695824d1ae134ae6fc8d39046e34aa6fcc235049e37e27bec3771ef9515e33d848ea8ab0a348785453a0aa04729b2c0ed26c9514616392029b1f14bc15481be9a6334c46c7544d8a42148c3325449a6924cb293cc49d24f15116267916ca8630eec1da890a9adb36d469a823b1ad950be329907ea61b4c3448e53eda27a4d2c9f6526f893e49ba9fbc5e9012e41329f6d03d04114ef61438a0aa76709142028874a71f16741f24e0fa76638a470784bd1c1945b6011916d06614b969728ffe81c7038c0684add95ba4e3c6bc84031afd4e3e20284071ee94e2689e903ca68b0c1c033920f807e050a88dc2e316213d4e7a883ef1ea5444e0ec816a9b7b444c6d984031b79444e202840d2005347668e83ed1a31345e3bb8d1707ee347a81fc119207d3d062ef82749cb317b472c4f3f88a6109a0dcc52703713cf60ef91c49ad312bc6b4434586520d14062843707ba12e234fc1f5006a07b20d3c3f10d3d001e14b8007034d06e693081b90072083243ac4cf10e93cee7758ee308063ae2228c3b508a10a0e1418aaa9e730eec9074f33817e3eb2095c591046204aa69bd11301491e0e3c18de5039e331a2f4c5e91a6d3cbe74582391ab9363e6c78e109e3f189415e4d69835a1e625e7c4ef179d1a761c7869d1cfd34ce2088f1e975f0da45dc8bae88ab14b422a836897732ea406a836496fb00ec1d183648d3b34cc34e838906fa0e441aa8f3d1ad23ccc88d841d204e494c25d84a11e823cfc5be8f391e76002621684ed064217b41f7858f17720024002833f0e2e1a0c38987550eae126c29a85b69a670d541c48d328d3b0d541c4869d1a670d2c797469d8d3a0fa41c48d33081e4d149c4938f06aa3ce29c7c08117720d5479d4bb98b1e13b4262842d0bda0c94397872d0d0a1dbc5dc538986ae0d5479f53458d3a34cc20d8e8a9a670e441c48d329be342cc0524d3386aa3cf25dbc4df0b991a7604d838907224d1493d838907220d5c1aa834b1e7a37c479f8f3b1e5e492426484ed1a663d0434e85ed0d721adc3aa8685176e16fa9a2c3551e7a3cec92484071e813c7e2ce845307c9358611d824d04a235826b8cd710472092c78f4d719afe08cc6b852ef8bbe4fda89ad13500e94bb617185b10c794afe06b82d10209469e23791a68cf319e4a185277893e5142922c41b0b9126e6924811e9347268c4e0937d1371396e2298e5a98c7318c0bb523f84620e4a8edc66b253141862508544a0630ee49dd412988524b24213407b8b1e020491f407580ea04a403d50078cde1bf437f877b0eca4fb42fd45378b5a14dc31950018cda0364237819c9fe3018c9ef4fe986ea40c27f0c2e7214d3f4e11e8de683af014429f81d69f47127425485cc804f0b3401341b7836e3cae01c93449c6b177c30a4e2ba63a28325c0c52506d105ee0bd8b80995f12cc252854c993b32740e18cae9b570f345454d8f82ba34c479582391b1d131e26384c10996401a688c4c11c5522c688b834b09424c623bbc3ed0806346a377c4d10b2e1512372c4c10996400236dc6db277a3f4c1be8d108db73fa468e83711fc11a068ed8a7d0a7e2dea2cbc4a7093e145a2b7c4ab0946145a284c4ad094a145a1e6c4b3094a151214ec4b10946151214dd191279a09ca12ec28705ae16c412a4253a342046a10ac4ef0a1104ce0998db31f720fe47f841339b5610141f88fb2825f09fc0b98e34825713bc12c81910a161d5c35f86d502fe001410a400b829e002a092c03520c103762c783cc80f3136c920402784fa08442ea861d0cd216c412e8fa3024a1b6c3bb87870ee24afc12992ef0bea18dc31a801f029a100425e846300f21bbc8f9829d053604b4095812f01b6037428e81c7258a4e2437286e90ade13a4099818f0146)))) (q (q (ReplayFast.packedGroup 6 0x31fc6c283771b292206193832b065a2204448842d1fba346c449c3771f692246193832906563f3468183771f35220619383290656220444582471eaa33541bb8f4e91170ca46eb4881864e0cac196842d1076091c436ce071c2a0ddc64b483b864e0cac1968f5919ae0ddc7a8481788620ca4196886d10761cf420f8871048e205a438c329065a3d0c2168f3090db10c446f90f511060c9c1958be7092209e442fcf0b19960ddc787483b86520cb4325873d048a205e786842d1e211cf6194832d1be610b46f7464b86520cb46b5842d1ac910c63d4846310e2217c08b843127be21a2218c2bf096a0054195832d11021f7c1138b6310da1cf406c848701360c9c194832d0f5e051440b81030d4610c4344842f0c963e5239ec2f905fe034c41d464b86520cb467f888b1c2510c639e8487085a10c43254881819e22041948891085a37bc7868f31004617c49d64891865a3a0a445c04b152522061938329065a3c942168f2090bf21c43d4885e90e312d400a84a31066171c438887da4720892438c4b509460c9c195832d0b8e516c4348871085a3c9466983771e6921c6193832906563cb4790837719a11ea61f48015064e0cb43d492c70f251ea61f487a890bf43a44324833883e1f2a3ebc61307251f1e07282b4886710cc2ebc4a320650f3e1bb8e16829b121c24283ce805b053400d802d231512ae328848e88670044193832b1bbe21f442f84ab0bae10cc7db8fdf06ea3fec02c81e90fae3e1a219d18508661f1c23587d28867175c8c28c11235e123c41384910ca619dc419843311aa23649bc88cc90c702cc21245d7a30a21b42eb846b10f1175e25a84a3064e3edc54983e90b9a5172255c85f10fa045425584810bae219240bc063102e218c035883a8957217c43e81151bbe12d4193832b1102092c4388d871b2e133c1ba8db324ce0fa4255916c9103217c43e81150232377c25a8015094635f4128824504723e347a48f1b0fd2171a2ebc4b509460fa42e685d690fb004402b885f864e0cac42f87b290e309341258db490bf128c25890c10a89216e33c8490908737e44e047b3a3ba1ecc7d0837d19e520de8fb85c690670c9c196882b8902108a413c4b5094620762e691f90b8d12ae125823f094612ac6d290e91aea412484386091a82063c6d8481780c21eba3f4c28f04491f5e11f824b1ebe033c6d747cb802a4b1a3d9c3750f651eee06981ba8f6f385c1bb8c988f670e3c68447a9896a128c2e64787899e05923a6cebd06ea3b5a379d0650661175e193832d1b4e3eec6da83f91fe5155e0278074892322e486085570fd2124424088b3053a14e445384b509460c9c19685cd1ff11246248945711660a7429c8f8f008a0ecc2ab87e90c2a22b423580d310860cac7f2835f114a157445987bb0cd6175c79c44918aae1fa430a88ad08d60ca4195849122fe1954459829d075214e47e888a51fd60e647f245578f760cb41958557053a157445286f316c62244069884300ca11dc0a2804d076e2202379c8ad08ee034c421835f21361d04393861f076e1eea2abc0f300220c9c195855711661bcc02b8cee8de7034c421855d114a019423b80f300220cac19683b30f76015c0a2804d11520d7c4568b63110222422aec329065615741df83a88aaf034c42191c10f750bee40688d30a0a2352069c06b05f634143d480d32182155c379886310e20ee43a6876927c621c44318553103a4af443c474d8772018c394914708fa1d323a9c2e920251bce3d4806b096a128c008847d09024f8c2e6829d00b21bcc3a988d911a614ec02787b28ea71bcc14e832706561d4c47885b50a7e34923a9c53d064e0cb47fc46f3853a0c9c1968837106620ac373c5391ff11a366b08d708a37146c0054557a1822f9c2ab4579819e2e4a2abc7ff0fae1fe43ef84b509461fec2b785c70a0a16c4782431d8cde018c1dc85530a0a43fa134c2691f59034e17d8d050f6e2ba43d4806b063a018c465889317ce034c4318027118d0c763db8ae90f52118c18e80d3828a118c25a801517ce089c06984351116223c42d887d0cd216c430e82d1009a2bc221ac28d017e50bc13840d3802a0cac19680d301b2035c44c887d08c20a3405f9052863b01ac21a8ae909560cac196825705fa0c7406980d901ae2264450889308c22f9c30c86510cb6217c44f831905c619a42ea90cb04fa16c47d6878d0f0e08243bd874f03be17d42a98501221a227221ac329065a121c2448519117d0c7657481450d1a2f9c21a84b50946171c17e8689026a1a8c37386f3063a228442f82e32156040c44a809b21d10c7618e887911ea09f4979431d8f220bf403581f7063a187416892bf230247cc108821310c60e4c33485d50af2413c3a9855720591a3617e8ae9028a1a3421ac0b7017610d43e548138cbe082221acbe7086a21a444b802711bd1f2e9ef88e0886b0ca419684348f6f1ea43db804d00d6209c0318837028a430441987bf8772154c8ed47b7a1821ea4079801100aa43dc25184b10a8e012c3db8c8b198e14ec40b815f10f11ede40988b510e11ece1938cf9065634341968d1d11a20d7c45e47a98cfe430403587bf0946004425890a70f661ea43db87a3142604642a687ca8f6f1edc3e947cb837a409480e47b781e61ea485382bf0f9612d400a84a3096214ec8aa85470f82) (q (ReplayFast.packedGroup 6 0x1ae8608615078a4f7c3c6806b096a128c008832706520cac196805701e6045424085c5053a1e4c46988d90a7219f41af842f0ab918561e293df0f1a01ac008805709021854473843d11a10f160358011078a120402b43c5a7be1e3403580450022015c0798119022a18548ae83b3077a0f1446988d90f8215742a980630cf212440a491da878b0a74193832d02661c941e288eb0a7223921e2c32b065a0f141af86e7080a36523c6c06b064e0cb49b681150902209c3c988cc8eef3d4c20183ed1eb91d4608d873f826e03422ebc443085a02142ca9419064901ae2eb806a8e7b19b49f846df83ea07bc17381be84bb19cc2bd406b80d6430414e832706520cb436f825d0dce0df439e8cf08dbf0ca419686df0cfa0ddc68c842d1a011cf62168cea8e4b232c29c88c48dcf0c9c194832b065a1cfa12ec38f06ea097236fc32706520cb47d9842d1f31157645e84810fd90976194832b065a33f42168d0680d74f7c03588cd04ba1fc486088e1064e0cb446e829d0f450976194832b218223743e1825d117e10be9b583bd27d509761dc8145009a154c03191db11c1034e1af914680d7034c47082bf08c6120423d87f111b601ac06c88bf06be426c3a286ab24021f0a069c8e104ba12043f880d3041e237c25a84a3064e0cac43485c705c616c46668f75061f0ddc7c0425d89021fc406984630cf21244470820f10d2097487a888284bb19b416e832b065a084413c889726162d8c38086fb11b61aa43af861b0dc208f431b40d3896a128c12e93df01a610bc3f8855d061e1574193832d1056238420f85ab10d211fc46d86792472124444182d70f1915762ae864b11c219e424882d710d1192e46688e1096a128c193832d0b8a430446e829d0dcd157646688e1096a128c193832d0aba237c2e285af1f0a0fb47ba455d8cf21244466864b11c2118c30a88db0c360d7c45f855d0f8623740a4853922f5192e193832b065a3de41f68f68885f034c9ef825d085d0c3e059830e885f10bc193832b065a192c3ff88d90c2a10f447588f5078a430433b829d26d6232c1af8f9f1a0e0e3c33e464b885e0c9c195864b087a1fbc30a90c111a20a746778751077a1dda325c42f096a128c32588d50b8a1b7c39293210e79192e325842f06560cb43d484830cf22d8c24882c70fc91ea68ae8615064e0cb486083bd053a1d443bb88d111ca1e8e29c88271ff11dde193832d06be22f446283c50a7234641bb8fb28ea30c9c195832d0cfa14e46468d07071e3e7a33ec32906560cb433e442f890211ec21787f48cfb3f6c2168fca885f1ffc30d864b090e0c9c195842f0ff6174c33490c10ff20a7429c8cef19da0ef43d187ed00c6154c1af914718961d42217c67909220b5c3ef40d38eee0974325867d0eee10f42f5825d01a61ea402687ae81a703cc16a82e301a61244854909107660ef421784b5002a128c05a85cb051a0894695442f88c611ec42b87d3119623ac0a280d9085d1dde9ef825d11c21f0c3bb88dd2382294c069884a8eef1eec2ae88bf07824e0a33ed3df04ba0cac33e88df0eee233423d88e111b61eec03588bf06be337402687c280d701ac2ae884b0f86470446e47bb85c621a23bbc0f30f761ddc42d47bb87d2005419387bb0f9602d46bc477785aa21a239ec32706560cb44498fdc8e4b0c9c19483ed07de10b47cd46df864e0cb43bb8cf107de33ea33ec72504ba1b7c06984910e7a19e4429867d11da47043e7473d8cf223d2392c25d0c97192c39283770e791e3613c878c8f97005419683e90f760fb405a8d7a8f770c9c19683f1080a3db23d4c01109620c9c19687a9085a325c6788a9303820b640e180d3037632b23d4c01109620c9c1948ceb19222a4c0e181c105b21eec655473f9f3e10b47c9473d864e0ca41968f6d085a3d9a392c329065a336c2168ce08dbf0b7416a88788c970ca4195832d1eee10b47bc456f885a0e6a217c35f05fe187c2ad80650e4a3e7439f842f089910c61af909a84bb4f7c21887a9096a0054251825d0f9623342b788d50b9a21f4325873d04a221c22b7c7a904ba23342f594092182128c25a85cb065a15bc17d8891085a3fda12ec4b509461b7c2f5825d061f171c874425d8dbe10c4193832b083e045c12e90c10ffe0a743fc85b126990976218841f0dbe097418780cf096a0054112832706561f8c2f8885e8fc712d400a82251e2621c413e8882861f005404d82bf096a0cac196828d086a089c41988e116c6236c99881450f85097604d82bf08c612441438671028e0c3c37e87010dba1aa412e86e1107623aa36fc817019e1b7a370c14701b2040a36fc81704ee12d425190e90b8e1fa487a86e10522124441d88db11d6221c88786df0df24c2c24087f48dc3205c87485ab096a128c2e387e921ea09dc15f829109221f8c3c688e10dc2443a3c6c46310da1e343c886e30e06443c98584810fe11f8e231888f10da1e44240870326161f8a370c4630dc21b7c3af86f910da12043ff8147061521b630d866d0c6d20ee195832d16c611fc17947e9a1d212d425185c7002a1fa240bc431096a005440b82251066237c2ef9239083e47ea419c329110220cc41d888b10da22541bb8cd5048a31ea44ac329065636441228f5490db0c9c1948f4f048a360241dc32706560cb4216883b10da0c9c195832d048a) (ReplayFast.packedGroup 6 0xb049be47c381aa4c023c8c65904e9186625b84a50c12171a256d3a31bb50ca6794869d199d070e65381c3191509ee1d9915c8207040c0e0815502b232bc73541f98cda4ea48a687a0826b223409a87e10f221c0c8a641358fc221ec3e9855d1109040e08190c104f5040e08190a700b6056c0ab8823106a2004410866d058e1f0c0b9881f0bd220b424387a702924ea438086f900b60bfc0ad815702b238dc7308e7d02e607ec0fc8299103e482409a85d1267d0ade07391aa84f705540ac832883e71c0439491988207040c40a87fb111a056c0ac82b501ca1ff402d8173214e22dc0ab8e3705aa21da081c15b02b20ad407290a7020607cc3f382d70fb907ce853815b02b20ad4072810302aa0b743e588228207429c02d81f304f605cc081880083e7056c0ac82b501ca0adc30c87fb0aba055443f881f110a1f840a3846f03e509ee0ab81551b82056c72581591c5e0ad407282b70c32157414a90a70ffe040c256827b047239340678d3c8207056c0ac82b501ca1574404880f0faa19b40a3810283e740040f9917a895b056c0ac82b501ca1f74008815702b2056c15a8139056e196c30c855d214e12dc25284b3095a20347288477102e22ac2a289d31c9e0d7c45183bf0759205e0a3917a901b055c0aa90a7052a15740ad8159056e186415a80e51c5e392c6e0929b0fff208c400882f0fb209fc2378147200219f460b801b047613348d68b968ff7056c0ab8159056e0ad432c93168c9f035c32741f38a6601140f947f982b6055ca2a40ff808a03fa3fac5050af51fce06093e68fe345d440047ef8a8e40723f6c06327e11fae145850509211fa625b84a510391f9615f84b3001e0d9c25b8013094a445c1f285cd0f0a045c77988cf1176235c2a990a28957452423e84aa8fc71874235835f22a51f6e3ed87eb0ffa1f9c29c842f829210ba3edc04d028a1f6c2a980631fe2476c45b47db9192294c45147c1857e1f8c3e0804d028a1f6c46488c12002228a3f1c7bd0fa21f148ad87a08fb7154c0318ff100ee22ac88e868e8f831fac3f987e70aa6018c1af8149249643723d5c2c7275115261da83bb0f790f361a7843880b705640ab805b040e481402f855120da44f425b8155094a32a42a49369079a36ac80e88310fb21e9c41a804d028a1dc61dd91da8d5b0d7c35645498caa12948389117091e196c8a4815502b20f342a4901d1b562094417835f094515260aa815924ca5032227c4b3094a15240aa8159281a407202dc05b281a113c02d8cae889f016c40c83c382aa056480e410382aa05640f681eb0a6601148d340ff8a662a2a02dd0c10fc6016c42088550f561f6c0a382dd10721dc438086f90d521bac081884d0aba20fc17991f301fe026c11e87c08207016c42081470ee21bec3af87010dee1aa437e86e30fca0b740ab80d908de186c3e990cb0206113c428823d07864bbca09883d221e212207fc05b10820b740a380d701fe01149c047ab8f5620e43f2c05b1082055c143827910a24bbc41e47ab90aa213c41c805b10821f943d5920a8fcb14e43e7883f0c3a016c42082c70ce61bec3af86350b6216d442891f910891eae0a487aa8fc721542d5805b108212dc25288390b8e173416b867723f21f6c0a387710df61d7c3e9884d0fbf11ec24747d388de21b23b8c05b10820b5c0ad81570ee209dc13c90f110791f3e0ad815905d61f1a3e5d36903d51f0e0ab8e3680b7056c0ab805b28aa20f202dcbe700b51eee2848dc880b7214402d883f1072009c42a4329879a07b202dc15b02b20ca43ed84b7094a20e402d82b710aa194417183170f76033c3e082910b8d1f060ad81551ae2380a3ddc8390b620a44428405b82b6056419482e7103205540ac805b0f5f32bc80e455d81e2157231fc67127e118f6240811c8c7718f431f863a8f53086415e47a38ad24d2a3c9c4f51f591b5e01084cb0dad1e3620d90fc8e4b377c1f88ddc8d6713bc261818f0a1514d626784c11bc5053e0a784ef0a6a1aca343c0210d0d1b9e128874b003e0282360c02101021a1e34383308cfb19b482b830c801713cc005464b8476488230ac40307de3ec22fcc3ff07fa0fac7da45cb877e45722e2c2d1159515760ad81590c4e0af225ac147028a1ee2258c4b105ae0b544ed44b195be0b744d444a399763adc1c78edc892319cc82e443389a21512195c4cb06610c9e1ac915c802b19d492b4011802a10cc0e084a3002212c4193832b00b215343d94467879645ac3be44598b660a1c8f043c59dfe3fa476c439d851617e2196cd251a1e3ea41be8cfa86530ba43e342fb8e521bdc1da835f073a450a14ec2d121e501ae85986c0802b4f7c03591f70652005421e829d065a219214ec015065a0ca421e806b101a1f048608289235e123446982fb09220ef484688bc802b0a7400a832d11aa02d41e2432986522334196c32d00d60c9c21184b5094620da194c29d0fe201ac25a84a306560cb41f491af091e12448fb86670ca2051c46f845911c2171446d82dd08ea16bc9dc9324853b01ac8fb829d01e601ac3258329078a211c3e091af091a430415f88d909220ef44698149117a14e4217c55320610f1625a84a3064e0cb42e2879286530a740359185096a128c19685cb065210f447388f52812119a194c0f3108e43040899162853b01ac193832d10c5))) (q (q (ReplayFast.packedGroup 6 0x21dc30e82e902060afc0aa81591b8e0a7c0c680db1cbe04d40678e6d0dce350a041c15702b621642f48867090e1b4443b879d00b6018417f84b7094a052c0ac8e2d1c661df40d182990ab21a2405b808310960e4c2e38e490b224ae42d686d880cb15743e7886b00ca1f72188c0470f590ba60238802839b0e447614047808e4834007409d84a2357a024c66b0a723ce2023c049013a1f2402387cd05d21e9428481cc85d30274023815502ae1eec3d24047813a012402d815b21ea1ec402381730f490276007815b02ae027405f82750ca64daa0e6c15b02aa14142bc409d85d2012404e81cc85d3003c33f936a83e7322c658823b199107361498a0f03e502760248be7008e056c87a827b00b6018408182bf062205cc43f888902920ba42aa809d214a449c90381cd103d0c4602d806102060afc404881102920ba42aa809d214a449c90381cd1001011e0ad815502ae011a174c28504f220120fcc67327e107ce0ad81551d3e374411d8e7a809301245f381f303f2085e10b8515009107e60fc87a5101216ac08182bf102a19b49d486fb0ebe0ba429986350c361874407855d100d0ba602d8103057e4594022806115161fc20f9c7e9094a12dc2e3810317ce07ca12dd13b01661cfa0ffc539224d07e61d984b7094a45742e341f3a6d236ac17b4049896e12942e340479c6636fc11d8e48801f0124023800f21820edc46140ff828a11dc405406588de040c15f884101fe305a024c04721821f22023c549001f07e402d806500c2011c024855502060afc00787e70ffa4f8490385330a76011454587d8801f07e40238065001e016c030855502060afc46488b70ce64f8490393a906fa07ca007c4b3008e003c1b3810303fe07e402d80650aaa0afc04e90a3095622aa0ffc1f9008e01941bd856d089d07e602380490ada003c08184a5096619fc0fc82ed0a8e0d9ca06907109561f920fcc56d03f24da46d541f98ada0554252800f0966056402a87ef0fb1019602480470f421f44032810300b60bb4174888f0f4d01963dc866b00b615543d680650dfe1d9429c939680cb040c15f815b02ae0c3413b827921e21ec2024c05b008e155402481f90f7a1ed403287d10cd607fc02d87ad0ff21ec410891f30de21b4c83c87a483ff035c02d80650912040c15f815b02ae12d43dc83110e021be48cd86d1241202dc0ff85d104b609d43d8409d80b601842aa8103057e02720fcc05b008e07e41e191c111910f0e0a283c317ce205418e88f289e335746a2823b1a510f0e8e0805a83f3011c0798103057e1f6a04ed3e101fe481a024c0f3008e040c2ae8049013a20d404e87d1028a016c2ae804b230e1a3c39188c90c3e23a204ec0470aba016c04e91c10cd6040c15f805b0f8a1e9c30d846f0a7643b43c5409d808e1574079810300930b9c3e040478786430446188ef0f921fdc0238049113601340a2805b00c201dc34886a508ee4afa024c1450206016c2ae82e711c620c406c846f00964ffc3539186808f21bc47787c90fee051402d855b09121e7c08182bf05fe0bcc457855d0cda07e447191650e021be437d861b08de011c02486a90dee1ca4368875f0e9e18dc31c809d209e451489c85db09e2163428d43c3a18212cc007810307860bb41b382eb0f92230c44d88ef115e1eac38086f709561f8c47147af848e0e4a1e1c15502b250343d784b3001e0d9c1e187a706f72094411883500b6040c15f866d22ca4ea438086fb0e521d7c30f9199105e0df41bd855d108e20821e1d40d094a19fc65787e9078620d440d88292352445a414c32d20e216d4414488fa2461ed2289c4d30b99144628985110971223623793dc9117013483e48878cd616c4143863522ee418a442c8650239220e020853103752206701823d1bd521f614093608c9f0af40a18201030d143e30e864e856f11fc15b450d806a4ada155c2ab05e50bee235855305f5038e28784950a19004600880e290f700448c44879802235a2438c01128291916008864490d30044a0e40eb802203aa129c01104a5219600891a08bb300442ec486380224e3242fc01115911586008856090b700448b94857802246ea42ac01121891e5e00887968f3300443cc40c38022030a429c0112041153e008854e802f004400b44b9802212e2319c46b0c6521461de896526d518ce2a985390cd6186c17d878f0c65213e81e8bb91f4e501a30ccfd31b9d085e0aa81571b9204d625284b70b8e18642e683e904ee16ac02d828f17ce033c10b81730fd204d210bc103057e056c0aa815702b238b47198dbf1c8a34ec03f801f098608e4053886110ee1a64822866d0daa1ae4186821702d21bec0e3912e826b21fc08182bf05e60a5409a464b8b22192a426c505200d20f609d86648f23056c0ab82930f2220f2425c15b02ae3d023fdc4a10ff52126335909c8f5719b43d5461587fe1852218c46b0861211e336945084bb155412e48438612210a422c2bf1a55210616e9000907f130c93f47d5a2e21f5241ecdc302051ea607487a88f0f008c3c3483b899e344241cc4c324b920de0a4939881df03bc5e0483381de2ffa416c0ef186120ae0778c56904f03bc62a481d81de316240cc0ef1889205e0778c50901b03bc62947ff802207dc02d90f88ff712a49a047e184ee407a3eac52b26791f4e17e91bc8f97) (ReplayFast.packedGroup 6 0x366a45ad22d066122ce300944d0c890ba612482e8800f08dc003450f859a143a22cc43d08b11b061fc86c084a7040c129482f8a7a4ba23fcc7f9105d22be0ee903e896b008425a46d7881a1b5a43dd20510f521e624f887883af0b940eb47fb895e1fea3ccc00f0f3106360c68bea854b169c15248ad877244c21f2c453081e127c1b4800d09420f92455c00f002d053e25e814e80f70fec03d48a98cde447a29bc66f0a6d217e33492ec8d970c8c36547f182b6217a07fc4ef01fd16a66608ee306e23b5a105c7f10b523b4c1bb8cbc8307082c0c18a60914f092c1268d76914b375476181d3196d228e6948d5b03a631da0d8c0e903611b6687386d891433aac77c8e851df6001c733489f9c8e3b3c0d18ef0913b352c6ea82391cfd226e01c803d20a9226675e8d551bbe12ac77d48979d8a37541288d4a912b3be475e838f198121662cf885884df09c413780c2912707bc44481be9123486c8f6488f911e331c8948cbc911f223c75c838f1dd1223e1c483831d8522260f782a103e9220659a82e3138921fe0ec934e8363040c0d882ba90ef20440a1418d97b606345ea486f981221ae1c78b8690cf0034076928a8f9738dc0c88eae843f19a42d885f4836306c410f82b88b8b1714558454f8f96446a1a2c54f086d004e009834490c34d540f745e58bca1992418ca551062292242eca5b2461186604d8618905f20bc6fa8a6890b3167404c42a5854a088a01fc03f06c9212e694818f1a75211e15292c0906b0a14145839290630b744c2482f85ae0b544cb48299f06337c1c78f6a904b0e041c48cd8904705c40c58bdb21b1208653a8a6e8f9f420c3e7481f8ff2269416d89b290370f8c779417b82f605da40ac3050186005c0a1809304e920460759438887710ec87084b8901f4f1c645480b9bb638f40c68e9490130c0c0a14283941e0a0a0e4ce01193a07240e78dcc900f344c71081cf1f05201664a81d119bd0c86123887480170c84005449b89364b62401cb871812074c5ea449b86fa4042141c49b07260a2c1414801a0123b0a3fecd4904a23aca3fcc2d305be0b844e641c3a39a070c0e781c91b8d1fde0e0917d0fed1e0e3c18dd3196a074c75847f797be473c5c347f18b520e0c1b68cba8fdf130425e8ec28fd3008469447e789924ed23f2ccb10d3a3a223f1c13d01a1189684581768c4700f497541b383660a842f382748a23189431185108bf719bc2fd44d789ae42da3eec623057906de82f81b68bb3176430646278c4e389a270c4e10c2500562ec80148fb7136493785468fb3196415282708fa337f46f4823d1a591f3e08887848f9b43647d645e5a33a179425c46979e5208e46c645cb9ada172c34b8e248f9312bc0de47c5881a347a3e0cf6525c91ef69ad8d9c8f7731e4642837518f9179e2f385e309711ee66de8fb88f6b180430386648f63149c25c47ada6e224b2177c2a705dd1eae01c806c8f4f1e9c3d58f910be23e223d5c5ef0be63e323d3cf4d1e9617b47a4412b8bde12fc09547a5a07a33ba134c4fb04d11e8608781428f3f1014343479d9e9a09446b9421f843e12e23c8c0cd2691020e01c80828f170924701474fa692016239fcbe30c2613642ec470590ca050a378c08b002d1a2606c861b15e1186634486188dd709141248de68dcf09146ed46d990a6034236acde720363c1a369ce6f1dd11abe075845c8d4f01fc74146a39d56330477d8ef917363bb2346c1ef054e07d2344c2511e5d18de15d8222887f1cec21f41c5997a376c0e28e6482a709640a9461f856606fa2edd06b0c8631322e8c24b049a35722e5cd6d04a208e47a2402d8642009401645bd81da03a400b4559819215622d6c4d1248116a665b8eb906e23ada2c6cad5273a3b741b68ec28af30c1405f81428abb1a344408d2e8ab70a848354559801e4d2442d80568a930304068451b812e16a45c8451588224062284c4bf2045133e26792b2896f137c9f444b5881a1c14857832a8967107c91944ab84a24f4a24dca0f13fe0e4c1408a02889f035c30e8af08787168470c4397897e16ec821850a86f717c48674009897e002219ec6b70d0a4a22188c4a10a2d0bfe265910285d3164412c92cf20724a5a14fc1db02d5052e26c814a85330fb4a22421784ae088a109c00d037907ee0108d36834710b4834414b8a4e077c2a34135899a08ec9d5412f80c6154c29d90d681ff007c9d740db97b630a40c78bd68173036424280630d5e10c205bc3b527c9020e01e92fa800f164426286310a3a16f43b786c90daa001a032c06910ad011e26986092091003e0ac8157096612940aa805b008e0ba4007881b00ca21640b98e2d1b7e071c2a68e4680cb003c0ad815721ea1fe487880bf0f21003e0238065001e1fe442c400f808e0c44081806505da1f74173885d10ee003c35180fe801f011c081806505ce21740ad82e902ae016c18881731c66084c0ac8e2d03462f7417687dd01ae051443b879d00c2003c1cb82ff02961b4434490790efa02ec05c886f0ab2219c10b8be71c920e4c2d6849b0e260d0c19e8e3a80cb0704023887705d2016c1888061001e040c15f815710c2052433693a90df21b4403282f310ba03cc0418257025e41e414985cb10dd020e375804710ee016c188815b02ae21642f48867090e020c05b81fb241217449ec40b7808e)) (q (ReplayFast.packedGroup 6 0x32d475083771d490c3e1878f7499db10242e745d98cee1762372cea11d662e8c2018eaa8c831b94010864099d733a43208e091f7639cc9558fa08c8351141988e170c82372a674cd35288a361a5a4d03d20f52cbe46d8ba2934708d45dc8dce902722fc93c89a3141d179e2f38cda89f313e41d4438784ce4cb21bfc37f225a3b921bfc387196e0dfc65e4275902609d24accb4912b22cbc2178b6499c31ffc81a4cdfa17619842f242b180762efa13ac799040e04f413a87fe84c7098c13282b1107a050a4d1c57d216125d618083030a9d210e17189748b8b21dc708454f8b8a268c421854e8b8b210c2e289a292eb0b344ba406980d2005a66dd3d9052527d62aa855313e9320622b8c809297345c1f6840306ee3f72187c30f19d1042e08581428b9f24b456d83bb0b9d02de49f895b016e252a5ebcbef288a2f5a162cc1d0589327e2f693b090ef21dc64f4ab59cb2395a2e7c92d15822a1c56d814919b5169e8d185cf0b4e474a46ecadf15822ad416388dc8563050c1588c90941328242d88b3316d225742178b4c963320ec26684c31f85282659a8b6b169e10bc4af4a05872628345058a0514124c7431948dd95822b6c05b8acc8c2b0884a058223261e0e9499945f988e611c44c143f587ea1852204d3c9166a0b0458c43f58bf2237420483f491bb17e446e8fba99bb504c82682928bcb030421b86530bc918567f786151f7e0fb47fa4cdb8aaa449a2bbc5050aed179632c865f0bc9273e8ae8292938b013403a4901938a276448088e1139d326648683bb145d21de1bb8e1e811f023c11243cf99320f3c70443f587ea3eba3e2c7c506ee365c2068fe2874714941d1887699b34d140214cd7935e2bbc1688ab899ab4cac7158392955b25dc026890885030e4c56082811559334e0a18039002d33461418bea999f05248eb4c818746050a3e2c7c5190133369b7937f11f9332e01d83689977474c60e8cf4937f093c4df4cafa692015a3a6c74d1df126fe3189050910326fc4404b1d963a19f2656d2df13dd32ae1b98edc8787109c45e8d6f078532a62bf90be994f045402e4c9da61e089264dc3c10a95236646c8a30887703042f2843b0cbe42d427b4c95818246448708fac991b403c6468c951d6516fe028804f11ed10fe38585ed087d16e62df84970b71325e03e868685370a6c0c242bb81260aea3cec79d1bf532561238dd299234c3c1134c8da01e3a32644c53d25a52c3e1d483ab0cbe46c2584c5610751272e1c18f729103272c58782d1168d12c625888811581234e20387ba908b181c2cc88448a8f12bc2a342c5858a234c59a82d116110b1646982dd058a2c62642cc851fee0fc46dd4c8587de101c6d44c7f98fe3832219d44d086503ae075803e900f4d9400b4805893a3eb20eac807100a074c0ea8dfe839332240e440ff8bda03fa422c6290f691576422855c98ff3f0c7d28e752556362a4e5c9bf139531f62b4935c889b03642264c7b8222050a230c0eb08c131e62b98d5a86bb092c1ae4a8b9dc62a2c77b4c598dd6315e467839298ab12748884c539a923acc11e8e7c949329246944c518cee38d2307c6610cae183a3dec8f30c891eee3dd87bd06fa0e3c6c1496583de25940fa4c4b8546089c15681f090134d642cf808f8126023c40482228dd71bac6e88d4704a23a7a622c8b90bda4f3a618cd471d3e08f473d4bb984962ee2614cdbf1bae30460128be297ff375c6ee92251b9d2f8e2778180839b2f8c65b81cd1d7d2f8e5f1838b071a331a5f1ceff071e330a5eed03d09452f0680e82a10f052ee611c8e7c91c319cc3f644a391c2128a5d1cdd3288a3a825c9c40507da354a2e6c59f0b99138687184e120652d8e2028d4695e33cfc2144275843a09d256acd4d1da2093c75148cb91962b26010801d18ed2a2e2b98ef894eb49bc9b34a6994d20eec1da892a94d324cc1db8ad28dd71bac6948a61848e3572524c24f1bcd285e35984c317451b9e3738d50916722cc6f14a0fa4ee4d9a4e9ceb91bb63bac2558d509383063c72449bba81e1f324b2c1a905e5192e3258e328ffb1fc49a9927c85cb1ff46e942d985ca0b64565495781164e4a47ac889044d23ce297852b0f6923c60c78d3b047238ca477c251245d22ce6ac82511e09186618285df289915f630388b289e31864278443b8afa10ea475c8ef11e223ac66348f187120dbc65d48ef997a3b4c1be8ee891db32cc1c48e9c91d70dc476e48e98c9245ea470c8e1233e331a470c37511c1239e70e91d091cb120c626842691c30df465b46d791c23b047828d590dae3a1a471c2ad250608a2463c023118d23860c88e331c7234ec36b8e4891bf4f2c6f247938f2642b41ad431189520c4246ec3f31fe5236e50b8a21058e28ca46ccf0111b23af42048ef491b3100c1ff8ebe91af1c9469448d59a760fc471f48d39376276c16389c491a3390c77e818f1bc1151e2508546918b231476048cf8fc24e5474d85ed1d3d23363298318919732dc00c8d4a919333146f181cf1d5d231e00e8c8a918b38e40c78dd4896b12d46e748c3828a0c72460d3670a4e07aa45fc4af20c122f6214842708f60f9a3e1d3cd09fa1f0a40dc3e9103522ee6ac8de304723a1a45bc8b706ee326a3dbca930f6d22e676294051dbd22de7d28e1b116e2a4a45ac4c1116922de70d8f370472) (ReplayFast.packedGroup 6 0x3c240cd86a08dcb02d4241808b287e3c24350c54f0f4e0e4a2f3c86301a116a67468e9f046e39ea2c9c5891aba09047594589848609246a4456b9d1a3a7c1278d468ad34c3c110437180ae00cc0188588856f18cc55f42758bce15ac4e6426791161c0203cc0790c7e457210ec54524f23eb443c4079819e003c01684db043a07940f4835706aa0d2c88b829300f249e445f82671612061c2d4827501fd0876016816d043909d613a86368133003404c83d906d109d62c985ed06e1087601684db222e03341a5835506ae15a40078293061e1a840f58275195e4d2415b8865002e4954a248b0f043a2c22350c02d09b6149c2a2464181f233222b4c0cf005a15a4149835524f2099c0c3463f86aa00b227cd037279a13e21d6c0690ac20eb231bc63707760edc5ae463792d60ed44a946158c2a0eec1db8b528c2b258c1da894c84cf136c2a2852724f24ddc104903504c2099c09c87970132103c24645e788da11dc5a045cb81fe3b8a2e2cd3b04a236fa1b8cedf06e2332207fcd511dd6376c7738e3d04a203fa2d2c1eb00ae4a4c80b82268b273b6c1b88cc48afb3abc75985ed1d5515ae23589c68ad343f40164567a05633121e7c20103090e8e75785ed1d65068e5ed8bf303463002016c02d064e1bbc01643438bce0a4a187c3052425082e213895720b2464445e4163a78a2e8a06dd3a7015222646788d01152615f2054cb191076384425f8e0c805b036c290936701b6195405486630416070401680cf05220c64146835b18460b9c30a836c805b036c32a80a90416159c067829106320a3461181e903be3eb4679807d15d207042b481f7117e4ddc1a18223097600b467b93a71a0d00b60b183a309e200b41c9416382c6172c6438d3082c7058c18740b7801e005c0418cf2815302a406d8655091d02a606d852126ce382c06d937709ba14849b3927904160704067835b077a15ac05485a525ad02a610580db0cbe4634067937709ba14849b3927903821694054842708f6313466d40a98382036c93c88bf0a424d9c9bb84dd019e082c32f85a50976196c32a80a903c207a49738cf300ae01f4079913f270a3ef47798b2f278a23142048687152634a2054c1c101b649e4290936726ee137406780cd0416003c2d28569097614cc13b83cf19e6081c0f5807d00be0afc2e2880f118a4e9c4658331016e1c3c45c8593009a1a8450480a88b8b0d6c1d98277274e2884518863f016d0f3e33181df0356081412980171a16120a1e1d13d06850e8e6758ce926c61904704402d8f6e2ad463f85ed0b8a3ea467d802d1f35058e6438c7f02c60e8c6c184071f51058e35a875702c6349c2e285ed0a110e8e36486bf0ece39c40be8e30861f0f3c9b1816319d61ad43e286bf1caa3e5a155c0251bad05060a0897505562fb206dc30f0bd622fc93c820b03820d6c06780db03ca07a40ef83a301e60bac1e1828f1f5a088c84793a71132232c2788d0519e234049d8857d83f634a21d1c8bf24f2003c0668291051e0bcc7d683030412204c9ed8867002e03a40a183bd00d9036e067830f117e49e400781c101b60f0c9ed8c23051e094c4328fad03c218dc1d143c3917e47e493340db819e0c3c45f9279001e082c0e08c230fe60a441478fad0786499c2be83e912ea036c5eb43c38746416440d842709624f1437243a38aba4e9c44c8cf11a022a4c6948dcf05fe379a187cc23117e0704067830f21620e8c180828d062a0b9ca05836c874722fc93c80cf019a0c3c0ef90b104160d6c0e0827705260c148c885a504124e9c44c8d07054615e41e181c1117e42c49d388991a0e423c18281e9057e0ecc00785331a06225c1d1821905d601a44808cf9016e28240268ca28747003c179822701e601f4006868700da0e8c2c945a5a10e0db2187d0a7117e42c406680cf041649e40e0853304ee0a4c8c8836d210e206c18785a5084e41ac62687f1183916968478305001e340c3fe88972692015c00b80f300fa086434384091a910c3e45f90b10382226489e820910f60c3c81e81e10fe2025c45b436da74e0db21e1c429077a122c23d83c2861f22fc8588429001e44f4104887b10f206a42d2848103c2255c2a7855d1ef60c3c1c9420b84160d3c2e7c65509250db6683889886872d243d1420b869e457453a834f2122070406793a7069e308c44c8d072232033413b8293060a07049d38c231132341c4e9800f24f222fc246836d1932173c8ec847b12ae239400b83432692307c10545cf860a003c29985cf112e0e0c40781e926924f1400b821919d9326643d93f710ed0db60e089d3274e0db464c4d0789e234141c985ed1d8a2a4c6f34d059d82356478282ff1d0d0db60e089d307d2003c682889709e251141c1836d12ae322c4348dd89a0b22644e983e919e229a468091d906862a4c1c188bd2526322a3fec1eb0ffa1572681d3a70b9d34067608ec51baa03fc6a542ab85e60c0c1554cff94521fb45104cfd869e4572155c1430556199267cc9f7145e25ec4868a210aaa0eec0a29126990f100c2028d9f06ee321a67ad389242133ce3ff820699af141466b4cf19b7e2a4c71c4ce587be3bca622c981009a244245bcc45116e33c42048392861f0c3c2f68ce51efa3dc24a5c0871ade02d245bc94b11720fbc75d4877a11208323dbc7b7152621dc2f688b699e3))))) (q (q (q (ReplayFast.packedGroup 6 0xb6474648b7917e23e43b58989029243044c9848f132e11ec29c88b6917f09dc45f8677132922fe4cb88f90ed626240a490c113264e6437f8765077614e42bb8970917b1dac4c4828513091dae0848997218225c44c988f9077614e42bb867f25f21da49b5899105f6262a1cec997131a09dc4c9866b11f225c41ce936b131614e42a993fd0ed61c0c41b8989051a0a444c38995130a1754282877e873b23e433b867f132a26242d78505029242341ce898b087a21444c748b986be22b245bc99105b2475a363c66b0a724ff20ffc553076a07fa0cac6c70329229e1dd88f891370afc31d85b113090886016854a842740745e08213044122660f7869f035e0bca31cc66d0c71025604a8d3284cb1994132940a8123434c86a809101a1221e00d816490ff416c2474101828a0134080483d8a7e20f243ccc891959001e0038eae90c71cb41e44855a8023322423c3db0905210e4208a78907b14f45a24473932611cc536483b9fce299a418cea91d563ac47518eaf00123aca412c4c5097a3c1240fc87f05ed187e56d853915bd14be188923486530cb43dd840d06510c3e180906f061d00f601e883d0a5e187a003ce691e0a3a1c7608f031ab210340034813a6422a0452a4811971a412a3e4c53b13050ab601e82ad0f923242401cba903dd131e26388031f8613147e04803897a12fc7e247fd855a15a216cc7f905b113ee6a48dd31d42133c73e42d985b220c2136c26d04e213ec0c347e7a3d63a723ecc65319b51f3e01681ee8f8b126c196824d1925126e24d8f7e8d3b084434e46f1897e1bc23e1c7e71bca12f46f147a991124a5444946f18bda16da377c143261e1bc231fc77321664a3a30ccec310ea37922f3c90f0a72244a2f2cec51cc639fc0038ec2865308f41944541904a15022d2cbdd2039151e0668cae8a83272c673452387160dd46cc45218a8e499a076ceb901da3b8a25cc5351baa130c76043d5a7a2378a1a2c00d07aa0d12119c2331a8904fe278813e85b30b6440f44b598ee332411e8cb0856335245dc8dd282cf292c5218a4f264e291a09fc13f1baa352c0b38e7e827f21d409f8de6843b43040c141e194ae29bc5388a4d004e29720d8c0111935060e008854a82c727844f389eb264e27b209fc875096a34a2076c4051aa101e679d8d22802b13b43e7401180220d648ae801121821bba008c0790022184c86084d9002a07a40ef800f2482283c8fb841f0bcd0046008801509261954329848d00f204fc86081df03ca49e453a816318ae082407681170dd504fe0088015218201e40ef81e5001e06346e484930ca619540b1849d094e4f5409f4163830e3eb47998ce122ce022c068413f86b61e4c9e687c30306179209dcee71bb6064c74a4011802a430403c81e506aa004453a8c5702761bac46780b3022e236209dc01500f2430409d8a7518ae0ef4008835503d2077c0f2800f05e603b409f81630c4e120c60f848f0bce194405a80890579058e95486ea827f0c0c09f852505620d8c408905515e104fe2f380af10ae1ffc9ab40ed919e29044888a3d130247044fd401182760054860807903d2077c0f2800f1b9249e47d68f33030e004417987d90f52005c3ff80ed19b104ee18d8079802a07a4007813f05da43040168079204e283c20d88130276047209fd0c1005a136c0b1800f26ee29d440982910c02181c09f4163a18218fc84880788283376c753824b1aa100560a087fd218200540d88a0f0166058a0d8c0150a8205043fe90c1001e1b640b1c4d9001e22fc93c854514ea08743e286190b4a43d20a0d0c1002a283c00a90c114ea050420d91f68283005486085410ffa42a453a85c107d213640078803008a078493c84b9030e148429192ef036240ec0b180b30192156433086570281058e85481c10db205dc2a7904102c5200e3fe90c1118200523fed06f002904fe09f81408a83430400a802d141e106c53a8607091d01c60a491f500e1066e467828107250056860819b001e00542a045439136215a2a0d15d06b2184c33c8078802b150c2a080148fef280450682c714051f3e26191930a1504be335812e8f97472c120456b832215aa3c5d03d19751bc601e88e2839719443c540078396001a164c2c914b5164e3fb88028a5714ac2c9415b82b61bc23e2c1590f61193e181864e8f8305148ab410d821a1f3a0d9c15903651a2623786888f6f1014875412f877204ba05cc14501711e8e16b88868f3b1f2c7464183830609ca3c5c65b108d0b8613b87c085930b4c16482e116210aee11282bb0445066e0cd854a8dcb379c75981cf199117162e28e488d434c4c6484593840a4ca22b5c5ef0a11108e3ff826f90aa40d20cdc19b04de00b403c867f20e243f2137cc23191a0e4c37788ce8483108c13782410f1634ba120c243048234e2211c79d114e37f41278d2c87eb477c00b42cb9086287416589828503164c2b5426f848a08fc1238d7e836308940d882228337066c854863f2121066e37788bf0a66003c03c87a30ca6308c350848d077a0d541a7918d0dca195c329800f04de215c211901720d6066a137c0b521aa252c006808b01120fd43c4826f1e120a0446e47a380f21bbc45f848f18461a8600786a10dcb034409e813f017e214c64e819a8d43003c3728857015e066c112822724ea1fc42ac81ea8337) (q (ReplayFast.packedGroup 6 0x38e2055c1b5023e070419385eb20de02ac5ed8bd5170e201c60340ab801e06d4442813720de033408f80ab0022046c30382bd05861ed443082c9840a07ba161c59b090249dc9c28628857b003c0668c7b11090ade11c8cb0838f3bdc1f88eee836b02ac08c91f68313062420584051de906266aa83fd1aad02ae08f8011247204dc303829104ee0384055818881bf003c1fa40ab88c6046c91d85ab22ba47e423e936b076649dc1b181b5056e037c33e8649163614e405540df856e037c58f8b5b12d22c0c5bb842f0d3a3fc206fc1c701be2d7c4aa8aff106e472483940df81be0d7c3a28f170e0608448318b04838f2c8449d8b13038e418a15bc2d705822c8449d8b13163e20dc0e3c35f0e021ca445641b5838e0adc9ba82cd03690ade4a48b11168a2d0459680df06be1d0439388ac838f071c5888afd16820adc59641c79316071c5868b29167a0ade108835f1e2d071e29c8f1d042206d65838633161506260708463026e181c2d5829104ee046c0e3847d26d6062456381b5159506260c48aef157a2bac56b938720c5062633e861d0311071e0708463026e181c14882770236071c5658aef126e2af441b87010dee11f49b58aeb01be2b5a0e3c0e1026e181c2d58291023611f49b58189058e2b1c0dac2b7158906265598ab90c662ada08fc11b247204dc91d829102de047c1f482f101c2106c27d813f859204fc0da411f826e05bc148811b247248ec08f8a630312486427d4189826e0a440b1c11b05e1047e09b816f0522046c91c811f05e248ec16482b0823f04dc148811b02c606d40c440e1801e047c091803301c2005a0dacacb14aa0b0c55e4189823604dc148816302de09dc19382f10a422b2c52a8aef126e3ac47578dd303a615cc471416385e204fc6a48eab080a0fc475084b71d5104fe42e82cf05b62ac209bd15d01a20d540078853064e184c09b801100a641bc09f81ee826f0c9c309811b24724bc4913800f01a2214c8ae834f026e2f9c178413782de0ecc06880bd027a04dc007811f0ea2118c2a58869006a4b0c1d881891cd6372423e8162834339fc6a5823d1d89046e19385a30072034491c8613217a04f408d81c725e2068433a800f10a606d439f8582838f003c17590e710a506862d1803901a248e430990bd027a046c4d88f470ea2052c0078853249204fe02084a2823703944044039838e00e407281a127b60af406691d50236168c91c83cf02d603cc28a87c322ba0d5427893a7027e341446281fb1095145607282bd23660ae208dc6750c1a08748ff4039838e06842d180cd23aa0394181800f0c02181c2b0811b023a00e415e87dd1e3e159428a869b0c8a463c97b469ba4ce4bda2b2c41b176d00e601c88a68a2b03940d082bd0cb6071c18185a3247203348ea85650ac2189c08e86010a2a172e01d84a28a2b003c00b88d90a2a1e54576820900d915860e380cd23aa0c0c4b841c78342168c06691d501ca0bac8738789202a4dac03641a1801e068425784a10b3e17620d0c5a324720894148905919ba068417582a102d609ec2b08355043a383c1a7807d019a475402f827701e6430408485cb038e34a446b86871ba9172e7768d530f3e3aea0e3c1c71d7a20042168a7712361cf453241c78d8235546a18d5b085a0e3c0e38a731236238c532410982123ad22b0c07d0b4603cc2f58ee31dce35447708ddb003e0fc426180a30d0e1a6c75c87390696110c76443a7874e158426f835a8343168c91c80cd23aa0394181811b03424f6c8e983cf053e09ec08d80f30b960b941aa80db03821d3a0d0c5a301ca046c91c8225034203942d189b920de48e4112821d001a03348ea898903d9262e57a8af70c662be24c4c303055e06a43da806d074e0e941ad45a3819e47dc08b85a3015a039400792ef0af21ffc03487ab22a242f48e945a3815a045c2d180e5001e0ae428890bc8b471b0c11285a323f514ae1d4852b0755202640482bc84c7465c13148298476327a403c01b031e285a120c241072509ae0ab930f04d6201c648426b82ae4c3c135920f002d15062a08828930f47dc2e493211ff91c6e1af88ad0e3622a23bad1610ee926162c7929092eb42f497889ba92e304f43a7496b86020c1466849638c2649c23edc4d5222d1bb620080fd0149159626c86ed0aca1ed43ed4953852a487a19ec4c3067a4c12480c0cf22cd23e6202835d208e02922e8c5d105c60b7450145d192e60b5c4bb445f8526117c83585e885cb0b942e88a4891c744d441b48dd86960ea246cc0ad2599230600881f4917f4c6467248bd80da1e82291cdb70a4636241bc8d82916f359c1ba8d62914f37b42958664807f421401f811c80df04b403781049137184c62b476b8c263162131c263011d0e7624e9086863b41648fe91a4821335343608eca80eb01d4860899280eb04244ca856d0ed6263403a898b10a2263c4cb854b087a14e477c40758212265403a898911f2052418e89708213042429c8996821319dc03a89890ce623e41ce93fd02110e7633b88f900ea26240a488a70ed21a5484a810880eb19fc03a855302134dac4c5407580ea042218bd0a10c7501d645b866f0ed615b433f88a711f215ec3b487630d2a1ca43af807526d6123c4c58463115a0df44cb839d11360c5a45bc50512e11dae3b588bd12e11dae3b588b705ee) (ReplayFast.packedGroup 6 0x2fac871830e803705dc606802d0cae006c2f5817ba48a123a00dc01b17622f5406e8beb02ee303492f8be9047205ec304839282f7006c5d88bd502ee303492f8be90472007c5ed93b1180d05de601817b17aa006c5d88251003e2f6c0c787430d72069c3aa8c0124b6490c5f4401b803607ac606401b97aa06340f4859303222e1c00d8177180e498c35a8683005a137c2db8c030696068a0f5cbd503d205dc6038b8700364a7c5f48bdb1052300a0c8cbdb02ee301c0f48b870bd6201a06ec0dd02f7301c0bbc35700590376181830501ba2fa491d80dd17d24a7c5d8924318022f6c0c884ef181a17bc124858f07f60e5a06ec0dd17b609640c8830520de2f5411689fe81bb140413b8c0d0c1e17bc91f402d97b60c0c1828bef02f600b45f5819102ee304c5c380dd17d207a439a825917622f7c11786c5181a478c5f68297155105de0bb81eb20de30320f5cbef003a00b45f5817b09822f6c095856b17d21d74921929f0e1a0ec4198417797de0074022817b17b600b45f5819117aa164c93186b70d0a1b2a016cbef02f6140418781770b2607ac2b6802d0a9621ba0bbc0450d6100b60e081770e7e00b42b681eb97b605ec5f784c10a020c3c5ea818f0f0e1adc342821482ef05ec280804503d20c3c0bb417b980e1c9c1c184d717de0c0c1838b8706ee2fdc908817b03d50e0e3a08c0707062e1c0f4862487072fbc1bb838317ee41dc5fe47418e7e01140f4817b02ed1cfe4378bee8e6b01140f48c628e4f01140f490e302ed135e3938c0709ae2fbc022838310de2ff42bf873489af2e1c26b81768e4f301c0f48b870e4e3024654873597de0ddc2d68bf68e4f2fbc0f4886a82f7438c60340dd82ee07a40bd8bd501ba091c5d646cb97a2300a06ecbdb09de2fbc609817b17aa05dc011874303d21ad45d68b8b0d7e096406e46c5881a0ba20bdc17b0d6307a40bb469d8462485a345c069075516de20a92468b1318c46d645638102204228fc8c316490b0e4708b4c832f19c428f86fd0d8a065c280850506b6256c1618b4a8a3f051c950450ba44a10b426ed3f30e5d136e7eb8fed06fa3452252c5e51d41067e03e801682ff3acc73e82ff1d41058633787f482a30ecc8ae839281bb067c002817e8027355406e8d4b093e100c00984dd1ab605443b9870d06560dd4465838b0702353c6ab8d51249a0d3c0b08d5282a3004c26e8d5b01ba352c0a8801309ba356c6aa80dd1a96100c2f684a509b618bc6ab81e3023244ac1ba8d4e89b7004c06e8d4b1aaa100c25d84dd1ab617b424f85b70b1e354c1c78c7707160dd46ab924d1a9d129625d84dd1ab616ac2528bb11a9218c42dc85b7046e0a042c78d451aa641ac82c809702d6005c3f883238f2207c2009cd550bda03746a584031a522a0c38486850d66004c69d40dd9aaa127427184df1a5235742f680dd0326063c6a38d3b073a3eb427890f5072503766aa84df1aba136c6ad80dd06aa354206ec5ed094a127c1c2857307120dbc6ab80e318ee353c3ab924d006e18843968d53002e11241f7807d01b905860048d4c80cf13b4285401380260cbc2d593a700cd004e009903302d6308c24e8d5b1f5a0c8c290828f1a8a0e4c11b81611a910c8e6ad80130a02351c2d58613072616240b0c1e302a30e3c63b4067802634a4541870b0e76111c6aa40138bda3552005cd3b1a86081c033813d0026058425d8d4b0016357426c802f86ea356a005c00b0b22163c6a280971aa5002e6a5851f005e13cc03e830703ee1b2c00581c10e9e2b22009c209040e1e6409e813910b2004c6a68d3b1aba01f42c58d4300ce07dc6a584cb02a205869f68d4e8027158c32f801318f9054628f802f06460544279800b0d621b2c34581c102fa05848128d288d3733141c4834b06aa3f3a1f2c3e52865191626487350e5a1af43b7864502d119d608a92930965198e76d83751d82198676d836f06aa3b9a192c42d0649191629f93a4864b101c12884c90102163c0d383250e961cb429f876f0c89197603f8591224119161f793a4834f1aec00f8251034d18360f4874e839719740e544a9865e1632137cfad0952055c24e826f03090e1e18283868b53056466940938126312a211c00f0845168e15f89a28b3711ec8fb4587835e22aa2c1cf2b037515860608cae81af035c3e045598ba2289c50682d5130514861ce903289f7493422984af16fa4c1a1fad1d928562a2488b43cf845a3a2a1d8cc5b176109c609e82711f590dc61c58caa860339f475982311d19090e21b88cd19b908ae2d4822b04863a2a167c1e90ab10b361b881e986022fbc0f48bd507ea50a41668ca707e90b360f383b083d307a40ae80450602304c1e782cf0606195c18286611806123c08a805d10fe1a7c01687cb09f647ec1c985f117d507a61668657091e0c045f781e928520ec228ac08d260513ee6158e8b17b6309412c923c86030c040b6818d819e06321fac657091d0c0632b848f06021074949923286030b3c1808c0d06060c140898bed23461fdc11b8be8879f0f3c167926b0cae0c1433083010c1a33421e7c6630cae32a41ac858687632fdc1ba8c08859f0b3c0678bea859f0b3c182830104ee489c14142cf864e25ac18286c317b605c4330830119b50b36180811305ed0b0e03183b327e106d60529101242d047e7238ca1071e))) (q (q (ReplayFast.packedGroup 6 0x1ffa07ac01b0faa08340db40a38036002c6e48083019a181c30088f301460a5c3ea88a70419028e00d800b1b920a4405192fb054e0bcc08891f68147006c0058dc90106181c051806d1b1e1ed41d284928147006c30388f3052206a410285990f6a18a49c282f28057009407a800b101e01ac00c8dc919ee033c01590c1029603dc08488bb11e2237c6e784bd00fe047c46880fb0d0e028c6ea86990696137c39685b717fd047e0059245071e2312084c0f7001601ac2e4810911a2491420888c509724edc35390ea8213118c8d740f787d21722015c02501ea002c6e48cdb0cbe21ec01280f50016372466d865f052617a406691f110ee178c12b880f00d600640fb8cf7019e01f401581b30976137c4628405066243ac38388bb11e21afc61440f5801637242cf82a10446089c147828d005701f4035800b0b8e0bcc2e484bb09be03cc1f48687118900960058dc9019e02dc03e8025054213c40158355015203da012c01b0016372405b807d0106033406780250faa06e46f687c301ea13c406f80f780d6002c6e480cf118a4e9c87540f58036099418a82f0804b006c0058dc9016e01ac06781c1002200941648e0b261e0db406fc355005501ae0058dc9019e212c6ac4025802244f4012834b069e1e92012c00b101e006400887c3041a017c6e480b700fa44f40fb80cf004a01ac46293a7066243ac38388b30b8a1afc5f1818f055501ae1aa903d11d500ae848849322ba1f62012c00b00221f0c03e8dc904ae00941aa9091139d009600c800b1b92033c9df88c5274e0cc487586870e0e22cc2e284f101ea03dc341818f09de05d41078dd70fa60cfa005c0df03ee44f40c6816b016e002c104829f0352444c067906f2066004c03e84a1093a05b41fd8c23019a05fc04b8243068e085c012400ba0de382c005401380263562012c8cb274e1a8c01280a701462b5401583310e0e1afc035824f0c8101ae7578c111c6d00ae65b80f91d41009634c90450d061c2c44f8331196e3b1475d8b9b1d41002e0c680df016e01f40b59033094205b483783fb1846033c9d381f70caa002c1468ae90632088c88391131a0a232c0098323014e43ac34c8ec3196e00ac731400b81be157c32f818d016e0034819849d02da41bc1fd8c23019e4e9c13b913d02ba003c1498cdb04ae4fdc40a821920d6255c9ae9339040a0ecc0f581ab220e002c0cb8b310a3e24fa005c8cb00fa07dc08f8109004a13cc005818100d6028a0d5c0df0abe44f40c68277016e05b4837865f19b6255c06793a72066127414993f726720ecc0f5800d001e2054102935d043241ac32d816b184607c4968846110621024566892d15b61c6c56c418d81be05b4611906f02d61384467839303ca08240ec81ab0502056c0c641e58636197c3cd828307863a3c74e83751d25037e0b6816b20de037c29581e303ca082c30982a321e2437c18d82828547006c81984a103ca078c151808b20aa172c455420b8b060ecc295906f01be0c3c81984a10c26233c9d3820b12ba2a740308587044e02f4068458785ce2ccc5b688350e79082e1a7820a8b0714ac0f281e3111d14ae83780df0b06037c3ce906f0a5642a430988cf11020da444885928a57037c8378613119e14ac2c38593831a0e4a2c3c08b1846161c0f8452ba0de037c2954583859e14ae140889a896b006c0078369059e032442d8f2b03e10da600786d8861f1b5c74f8e8f1a8e0bfc73d40dfa182006c067800f061e037c0bf910706d24bec15e85bd05e50c8e25a9403047a1f920bfc0cf20de40cc0b68d05002612ec9d3816b1846003c0bf8323002e01f42958ec51d86179473f824f0c620a7c465865c86d340cc0b6849f1846033488385cb00da15fc0e640df80360c3c81984a102da308c06f910705464bec2e5801b2066128415192fb220e127c0b68c23019a003c00b806d0afe033c08e83688aff006c2518c81111d0da6179821923ee0a4a06fc01b02d6308c0078323002e037c98743238036020c19140df861e05b4837806d02d640cc24f8c23019e037c007801702da40cc24f8c2325260ef4a1583690b19135e10c80390525037e007801712ae4e9c06f88cb03e206fc3f882930bd612c47578e371d4213bc45a83bd20190c3e81984a102d60a341878fe104450c3e00d9033093e308c0b680cd09ae441c0e684a3061e223a26bc0cf20de40cc0b68d05002605ac5f3849f09764e9c611800f02fe160c2bf85bd09ad160e8738753002e06fc03e852b0bc915fe067906f2066004c5f3831902fe194415c84d7a0de135c66b83928027004c6ae452ba1d6135e12782351d1505fe0b6906f019e05fc6a440b7803602da259cc81177d0fee25d903301510ec61c18cae872f006c3a7438381e61a1a187c4571902513c97d430787da21d2182d259209a43ea181c08b09650c0600d88450b910b0e8e888830a550ad62bf85ac852f006c2c1425984b20a5c55582dd155d0a5e17182d515f909664da89a105ae26da082c46f0c3603640a387010df61aa437b875f020a450c1be8638845f25fc02589ee84572cd429c8b30842b257c29c895a83d725745b482c3166507a67b7838f1f15069e23686ac834706a415a81390ee9064634f805703e90636115830082ef3b9c2768ec881bb13242618f02805b006c429848f26d622f200dc01b01ba) (ReplayFast.packedGroup 6 0x47e00d902e8213006c82a40fb8036199207cc01b028503de8dc83d1194903a673589e913ce278c4f282c12305037e0b182f681bb43d414785df0cee47dc9fc92390c22314410d841f0a2502de7588cb5071e3a82058c235046e3572054c01b0a8d029618a8359092501b624090e70162005a035c01b0e0901061a28847086d00f633d87de807300e476d86631e060d5476093cf06e6004400d8efd00320174087850d12e215e4137403980720d54760403980723c0c00891b718363314782838d1dfa01046ac88b30079010600d85250192508c259403d9bc6008c206803d00820f54255403d8a4a2e0496484490ac63bba01cc53500320e3c1c58cc51dfa00dca148baf1ab2114c777803700ae03cc36040198036002c6e48025043a3c0c01c93c306aa23141c7838b101e23443c88c3d003100e6012821d1e06198c0058389070a203c4689237023200aa00cc00b19ee01ac0128de300324f149d0824b11f203cc07c8057101d00960058dc9004a203c01c88c5007a4304110403d871e237a01cc21d06aa002c01288df101e0e249e1402580d6002c67b8025080e101420080dd118a49244684025804a00ae00d800b1b921e44015801100b100ae00d800b1b921e4400c9222804b006c0058dc9019a32bc01281190145009600d800b1b921e44035800f118a12e401280f3033e1a1a012c01b0016151c6e4401980160064012802b278207744d8402b803600ac06e800b1b9233dc01285ed003201ac203803d019a143446f86310b721dcc85980f70149009600c800b00724f14012850d1e0500e600d800b003237240418038804b01ac0058de3003e006467b802b01ba101c01e86170d7642cc38680a500da03cc91b86608033006c005880f1b9200ac04180b7015200640128f3c8033002c6e48cf700d600ac06e8407007a1f0c00c8de31e062bcc74340198032101c46f85ed07260a4406f8dcf036a254c5e940df831e074c32540dd8016379c4e08f04815302a405b800b01be3722054c00b101e01ac9e280f9007a00ac6e480cf118a02a49d381fa816f002c407803d005601ac6e48cf701d24f1407d80dd016d03ee00d808301eb003c04b801681bb03e400c80cf01ea44240088075039e232437284bf01b903d600d808300224982074c01b00163724041855b054202dc0ef9260816f01ac005880f003200f40158cf70f86037405b8f051dde4ab43b640b7831e392405b8e3e81bb378c6f38ddd016f17b403d403d803600ac0058dc90106033c45982e50b8a13c40c782a10072203c0128f3d2422237c1be8dd88073077402c402b8036002c6e4808300d6003c01593c5016e00e401e85a301ba03d48e380e9002e231403e8e290036002c6e48cf700d6101406683b081ef03cc65740f5a72207d206ec01b010603da01ec06b01ba007c01e40dd8036002c6e480391bc60374041800b00d633dc007801700fa03a43db88c481d3492405140dd8a060e4a01ec01b007a02dc005802b278a3724041818f01ea03a425c80dd06aa1e3424640f5838207448e28f0281d300f40c7800b00564f140358cf702d21ad435d868321661c3437688d100da0d2c26f841b066a0d547668edb21864f0a036c06b001633dc4628405150500f600d8039016e002c01593c51b92020c0358cf71b7e391400f84c3049601b40b486bb21661bb401e88d1010238fc20885c880db07040e891c51c8d00f6035800b1b7e092c00f8cf70dda029c4688405249238e201cc01b016e002c01593c51b92020c0358cf7019a4bbc14888f3052e06fc0e08295007200f403680f50b4603a46df8e451c66007c261816900fe05e435d8e3f216612dc0538405118903d600d800f0b3e0abc3da83a5074d03a62d1825902e603f201ec01b0016372404180b711e606fc01c92ef0c02181c01593c5019a4bec377803d056603a4078801b001601ac2d18dc905224bbc30385eb19ee003c12c80f507d2170c2e084f708760f9c07e817301f503f64cc8a8481f738ec71985d71c7d03d6035800b1b9233dc06784b1271e1c940e3818f11a902de00d800b00564f146e480cf016e4bbc14880f50abe081497d87fd015603ea07ac01b0016372405b86010c0e00ac00787b50b3203d43de8cfd09fd03ee2a781a305b103d60058dc905224f140358cf7019e47dc2b29267118a4bdc20280ab096102de005802b278a01ac6e48cf7016e491446284b9080a03d426c80fb0b460e4c8538cdb0cb2197c8ff820d027243ac0fd82b900fe03cc4de85051d0d03ee07a84a10016372467b806b005602dc92288c5080a12e49e280cd01f60a34112822300fa06a41cb868701f2203a07dc0cd052603ec10680fd04321ffa07ed16f0a9e01f41c140fb8036081435040f5a092002c0158dc9001e429c9378342816f028c015800b1b9233dc03588d108024f1407e88c50972325c05b40a386aa1232015c0a301ea0774015801b001603d40ee81df1b92028c04180cd01f6491493781bf0d1a4bec2bf806c81f7006c00580f503ba203c0ef8dc90146020c00788d124de1b7c449834309be0e3446240f58036028c0058dc9010603d407bd26f037503d6051926f0036028c0058dc9010606f415080f50ca60c5466d40f58036002c6e480cd0faa020c2cc80f5014603dc03585c70976137c46280fb00aa00aa07dc0f3192e)) (q (ReplayFast.packedGroup 6 0x2f42e482ed2182060c990898700d640147b082430a720a141438a3c807f12341de83b3091e199c8fb802b00160bac17682bf2182060c13b803f07d201141c98a05014211c403540a195d62bbc56b871b126d01ae1c983e90b924c844c39005087a14e4571404587d21724035804507d217244c38ffd0b6609645b0896f11c22dea035c46508e22d044b48b7108b22de201fc02b001647dc24683bd038243040c180f3001e0284059803f06aa2214291842526864abc0f18097097601f4702868700d608e434b8f2706f23c8a050c277091a0ef41d991f70056002c17582ed057e43040c185c904ca02840639005045608540368539163619f2063c225018e2ccc58b8b6716da03265a6853916450286015800b057e4304176826523ee172413b848d077a0ecc0c180a1018e2d9c2358b6c818f16c49b8806d16690286050803f06aa0dc476240a1822633241c88f0680db2dac4708b4e808b096c18687010df61ca43af8045087a01b44b38b7516aa22e45b8406d88e24c6c8658539163501160369321008901b64b78b7b16f222e45b0404588e22c72016c837266e0e7a005c02d214e002a016c02b2182060c06784b4801700b401580f3001e439c129806d06d2005c022927b21c641bc819807d07f64e9c0bf80130a42135c343800b11b64262035c01f014205a2016c06b059e00ac8608183005a07b2055c0ab0b91028e06d8636805b00ac0358053001e0da413b885301c206dc240894f2182060c9f1802d0352081410081ad227a0a6c051801901920d548ae80c681b710f430a40c9803213942ec80c785ca2812051c94f0a020d641a8835722ba124c1888653117e0b949eb402d805601ac4a78ba900a6003c070810f0902214c0e080f3030200b41de865528860b9427c88dd07520d4406d406b918200ae86081830056028c30680c900d646bc866813f196a3ac41c88eac80d700ac05680a302161ffc86080c902ce003c034816b0c1a048403580b30306031c3c5811589460d5447540c78f062aec06e8463018e04fc08a83e11d523aac92983a31041059e01580ad0146042c3ff800f00d2118c0b5860d0192048403590c10306033c3d58c8d0b4e1f1c0e48a6902cd045608a9091027e150208ac3b316fa1f140b340c98056045c86080ad014612343068183001e005c1aa81e50f09028e064802a80d700ac05990c10306409c2e4944324ee47dc08d936b270a045408b83630cf204fc24d402b82d6430401580a303ba120423e806b02362f9c09f82f104d501ae0ee8481014600ac0b590c1030601ac33f907f0632284c146936b023216949d381e080d7077423e8481014600ac0b590c103064e9c035888f023209ac1728235158101ae86081dd08fa028c015816b0306003c0ff8293017e01ac1cb826283ff0d643b541dd814600ac0b590c1235e12348fb80e108520ef417893a701ca047402281dd044215e414986ea8147430405581ff0b9246bc07080bd05e20a4c07280bf072e0472015d0c1005602ac0ff80a28057028c0b590c103061204015811b17ce04fc1788d491d663aac75882e5080e187a015c2a300560aaa074c47d09020d5456888b080571354250849d02d643040c1810f03ba04644d88579011e3eb4853802b0f8e03a2155c2a309aa127c23e816b2182060c00782a70ed60a4c05f835500d6332c47542a786aa4242151c481222d088656f8ac104420b6c52642a1990a10f42f68acf15c62b843198ae4853749dc180426b95ba0b94132cac115be2b64496861f199d098e5be84a2848702f42e4848f0ca61234a2b81b10bfa096c1ac824284b7096421e8b3b15862ce42d8847126bd09661c98b47168611c42da935e84872ccc1158f64817b003c24091d920e202cc2a4825b0ca2034405e886922920d5495741ff890217220c5c1450d11016e12183b321822a6c0ff8be71522096414789f7151a2a1c02d8a9921ca1fcc0c580fb869a006202dc921029219cc13b83130dfa1b8c0ff805b268e097c547817100321404301860b0a2212442a880fa84b327dc8608a9b03fe2f9c548867304ca00640b893cd0536098c54c892103fe2f9c548814906263a4474c86fd085a1b8c74b825f07c60962132c3590485098e1428a8684b343d45464243a2ba07fa11dc823003107fe8608a9d04b22a4411d8a9b04b22a4449088370e021a540ff83bb048507fe49082591522052454d8a9d153e098c54a823b03fd098e54f8a9b0a7224841dd80112369096654d8a9d0cfe4dac54a831b0aa624841dd8277051a2a3454389f70baa14143bf8a9e84af079443842439242155c522423b850e2a1a012c501004908de00b83db0d5d08d611a82d305b62b7a11aca7105ae2932112cadb250a2da204ec7d11e5e08ec04e4221925a2b6c5608ff11599063e63a8c73031e320a00dc01b0ac1086600d84fa842f006c97d420d80360af2105c01b04d507ae00d879083cb006ca1141df80363caa0eec01b12e1074600d8974839f006c1314095803602520e3c01b055906fe00d8568837b006c2a1410b8036042a0ddc01b129506e600d8c80836f006c3d041b5803616a20d9c01b086506ae00d930e8347006c63d419f80361f320cbc01b0f69020e00d8082831b006ca054181803651220bcc01b28a505d600d939a82c7006c2d0414380361662043c01b010d) (ReplayFast.packedGroup 6 0x1c4c385833906761254000409180a201b404883f907e62f2433a8c6481230254a0b809100a102563978713249e20341ac8c6680a32e24028883301ee044408b810f012a04345e483f9013a319c1c782b518d1043604a8117021e2e24028801d0912121424383ed021a0f241e3811d800a125c379833a821b014408b810f012a0fb45c4801d0912121c39787330e261c2c60c8338812b045c087806d10660444086809501ee01445e28c5d080a02741ac8c5e822f0d3c419409588a62df404a410f80a204444198b8900da0f04087838f1885043608b806d10660434088411387d2120a042c731010903de07b811190660f040288b8906ee0e3c0c18c4e81ef03dc088811681c31f7c32980e0822303dc419806d021b149424784d90b02151207bc83300da04441df80f7021e01b441981110742122c0a18e5b083e04342898112822304340368e5b023a1464088411d906601445c481b1069a0e3c089cb8900a200746308c2118d231c404283ed21de02f2088c83317121224242848716a211f4089410d80da20cc361921d0222043208bc05117120e3c1c68c6e822301b42448485090e107c20c91fd209a0ef45a8410da43a4aa408d85c88217106463540f797120e3c02840e18ca203da028cb8901c220cc085810d00a212242428851078206c461d811116ae14e45ad405190a20f04244805111fe27540278075002230ec29c89d680a31224028804d12322544008943712a904364198b89021a044e2448487077a2744026894c821b20cc2448485090e04341de847d16a10436085883301c2048c1e083bd0306043408e411188fa512a087c4d92481042e1aa883281d3506c61f40e197e2409c03640c7892a50f439b40858b2a02140a640bd89820cc2050c4c121260cc204ec09d222901b64198355001e01b405e821d181e12140508b95187630dc31780c706f230bc8db9237038203cc074847917761d2435e874b17b2078c07040e9890a03cc23c87470e221cb4059942110e230ca063c0a100da03a2050c06d181e509c085806d018e02841678bcc814301b44198c0f00420d3c62080a106b231b2063c21d021e00841c580c718d1043e08582cf1765042e03680bd043a2eac1c58ba481d32d6460740b3806e00d4059406d80da2fc2055c489090e110439b873b0d061c2c055406d80da039c5fc821d06ea302a073c00b246d02461678bc880db02f46078b9500da2dfc010840d174202445d380c986b220ca036c0bd01922e0c5d080bd181e100c0738b9d043a2eac26280cf171e17c412380e90e161d541ba85bb00da2e62074cc0f08062a0a073c023017a08745d58c0f07ee50843228247019e2e3a064c0bd01922e7405e8c0f21c62e9c5d083f728421cbc39c8487178d032605e80e701922e62073c83308a650949c5848b02c5032605e821d06ea2eaa05ec0bd043a20740648391104d032605e8c0f043a2074064838f10590326064881707ca0df440c40c9901a0fbca10872f0e72036a063cc0f0806121c849832a817b0874064835518760074634821d181e02f406340c986aa0d6406440db890e1102064c0c9071e30e2064c38f181e121c1a78c2d186a493c2f68444818f0d6463840bd88060242059cbe106c230ba056c5270a9902ae000833a8123121c04840a389960cac867870909321d62050c32b013b41949274091887e0caa036c58b284901ae1678548808b002c02e403f8f0626c4735402b905e294429f8aee801700fc9c286512292011401d800b015a22aa005d0c1007e4e1433b8651229250ac1de804500760d9c2cb802b001649bc24f82eb01ce11f422e906b038240cc1aa836c808b00fc073847d270a194422e914928560ef433b802b00160bb42bc811f052602f404884af1faa05e201fc00b007e030402281a3091e123432983cc808b00fc428806b008a00ec1b2406b807e003c250806b095e337a035c139007e0304250802b001643040c183dd00d6044c81981b503dd01ae01f859d07a64dcc06085e10872128401581c120660d4445893f506d9011601f80c10056002c17582ed2182060c0358549008a123408c80e919dd01ae01f800b0166045c86d9441091d01161e6834f04d2177422f403f801643040c1803f0902045c08c80ab008a01ac036915d0926195404e9117093e12841ef8ccb0db6237405184db080e0fbc6d0409d99de3bcc01d943480db0d545be832d11a61eca035c045218200fc240802b0016045c055811105d60bb42bc81bf02ea3bcc93d806b026e0a0c1aa835706963a6404e8493072619541d782a080d700fc005811702320832022c045001600fc08b90c1026e457408c818300d60832022c03f090200ac00582bf21820bb41328117015604641758183008a0834035888f11d649ec401406b86aa098a022c0d1027a02fc0df8283186100fe015800b05da0afc860848d23ee0ecc1de803f017a0114132806d00d611ac5b2853912b101b659a8b6d12be0a1c036406b817a00ac00582bf21820bb4132848d077a47dc175806b16662c5c5b380c916d101ae015800b23ee02f42e482ed0b623ff47b082870485011601f80bd091a0ef41d9848f0cce47dc015800b05d60bb415f90c103060114238806a808b1724063804501422812022c04505120a1c51340c7872609645208835008901ae015800b23ee)))) (q (q (q (ReplayFast.packedGroup 6 0x3b8482c8875101613d48a880dd0242145a023c07b1bb601e40118eeb000a03b475c8d51099e011a071c70b150501ee871807980463bac837800501da3ae46a88ddb00f2133c7404079800a068c6ed8eb901da35440108ee7017a1c24342870f0d7a008c775859f00f238f400c86b30e8651142f58141038242c425686d324de4aea03cc2610f25008e03c8eb90046376c26680051aa2094477184070b56274c0fd81c101e6017410e888e80f3008c6ed84cd000a3544128801f1dc6101c2d5807906ae3b9c2f6807b01fe3b8428d8e8100fe18fc92d4079804600142d583570ed5008e0b680051aa23b8c2038eb90042438c77385ed017a045c3848e810d0a06d42908e3d00321422002c00520de00140678e9500f2008c7738eeb04623a040b681d680f33b8c0118ee71dd617b413b87d68047438c002c079000a376c0678ee31dce3bac2f68e950c261eba002d02700f2067c07b8ddb1d7251140e0800510e612b436981251d4d001608f8ee51d7203dc6ed807915061c24342870b0eaa008c0cf8ee71dc62fec29980051dd606b42f684e909d62bec071862d0c560002002c0cf09b203dc6ed8eb900f2067c43a8a830e121a140118ee709863b8c74a81830be60014116823f021638f407184e702ee3a0475381570ada022c2cf814b16e605e208fc0f71d72376c03c819f10ea2a0c38786bd00463b9c08f80cf1d2a20fc1168eeb24a23a020cfc0cf0275047e75c80f71bb6511443984ad0da622bc75340f79dc603dc75c8f3b07fa0fb47728ee103c203dc79d8ee31d720fb477083fd242a3b9207bc3e91dc603dc77283ff24323baa07bc11f01ee3b8208fcee307de409c77540f787ca45e428a88ea80f33b8c03c8ee101ee0fb41f5811f1d7103de03c8ee11bb63b8c07b8ee5019e3a540e2819f1dd6163c26685f10b761dcc1ab870d15063ae20cfcddb00f23b8477181dd1d020d5c75c819f06a23b220eec0f71dca409c9288303111d0716123822d1dd63a04269841f0b99047e9298ee481ef0d5c23181dc80f301e477280f71dd20e2c08f8eb881ef033c07b811f882e1f6a07bcca900f23b947718eb907fa03dc3c980dd218d042e190810b1dd503de6ed880b1d2a0c8443a8eeb045a106407b8e8080f3047c0f280cf1dd6376c74a8247001e45e475c80231e761344771801106420dec03c8ca71016162c0e284f50f6107960f283571d71079619784a92852223a08fc11f204e078475c411f8b3a104c9398ca9023d078672d84a883bf167488541dd859e0dfa0d1c13b034635420ebce950b563ae426081b51aa2022c79d82cf197a007419887090d0a15ac71e941102d640cc611889102b61ffc25080930352079402141b59d2a16ac2808962836717bc05141ad8b563ae47718f3b017a17b495a4047808e3a020d1ce951bb63ae49d98ee2833f48948778a8283072f3c49a80bc8303079442b417f817e4b520bcc3ad08460c120bac04d009e01d20b4c5c9264235720b3c47703ae222c36641638cc636e20a6cea51d420dd475840e188f603820a1c389198904fe12383ce826f017402b80110d3d048e0ef8ce0824319ec654835920cd047e30285ff036501ce031807308610476152819e822f164411e939e822319249dd410f841e50fa086cec31fd23ada07bc3e304e64162077c0bf256103a6473818481b7438c8198805003103261378018818f002c05440b38312352c2008ebc81570bcc44482f681430914530409d9f5e0dd47ec40959d12379411c8d5a80030004349409181221fa46ea40918046007c6a540858562168c1198d28805f352c0178d4e80db0354427405189e2098437540038b7e013403a4001980a03240008003105500061a780008007000c02884050042121c050400180022fd2028c003000201b40288c2d24321054074405197e2000c03684df0692506c9f4881680070004001805101de2eec1a48bbc80a3000c007808510b6000c0288057010b01440368031006e00cc2bc811f0d8649b40058091249202cc6198085182902462448485090e116c4ee8b5112c248348d78b6f166e294c5b8400380a201b4001859d1766106486a8095001e21c2001c485090e03dc5e283ed0122110400188630e6d024624383ed0882121424387370e761cb438583c7092e0cc2000c00101ee2eca002c5f303264322000c00501b6000402880ab18ba2034633924f013a1c541f4840b0e3a02441ba836118d214345f240ab800a122424384050882031c055400581b60014000805100da30cc4168c39249e1c6438a86bd0e3a02cc086841120b608645dd8c2f06c22f8402c8c3d0a1a0a7c0e08c2717b2383c953410d800a30dc00280db1872493c38a871d00a202cc0008c33001e04344388bba821b001461a80db1872493c38b873b090e100422040db81b60d6440e8ca9030503de167805081b70014000805101b630cc1ba80e7188d036e002805100da16741ac882d06ea206491b91d900da457491a4095806200cc08f409180a2319410c8c48800b01b40008355096e205a000c00500020d544064001800a000461a400580020144036800507d20fac1f88091204e19d461b4005890e13742448485090e0f241e3800509320d0438b873b01b502460369219177500062448485090e02441f6800107920f1c001811c80031224243872f0e66) (ReplayFast.packedGroup 6 0x20ec133914c8173043c05c8a6714fe002c03a891d076612340ba847b1085043e48e8a7f02ae29f4334800b017220ec53393a90e0201d405dc477111502e60ab8a7d123a002c03a8a7f00fe29cc33f92f914f2043c0778a5905fa02ec05c936b14d5055e48e800b00ea29fc8fb847b14f205d44208be714cd01fe48e800b00ea01fc53680e114fe29e40ab8a6702ea21020abc07f14da038453c8a7f001601d484893ef14fa043c0778a7b06b200644f7410f923a051404d937b14a101fe03f93ef001601d4528809f00fe01741f4891d14fa16cc18d828d13de043c6ae8a7b0a5e05bc0ba818e821f01fc067831a80ff002c48e8a6700fe29f48fb915d01ba0ecc52c8a5108c601d40a2811f04f20c2c380817520f901fe533891d001601d40a28a7f107611d48a685af0dfa01fc36e8a7902ae294417b809f050e043c12a415780ea29fc533866d028e297c2878a5082230a2c28287eb06261934952403d8016055c2318111130611ac01e897c8223055c23b846d022228ea0abc5f912f611dc519411188c6055c4c1803da35e23dc4bb814923ee00f4246803312fe0ecc29c897712e6174408887a282af118c23b8913141a46bc51391f7007a12340198a3f050e042c1de8a2c82970a3418d41418302034209ed14d2612451209dc00b059904be9ba812e8273006409bc8cf006504ce1278d44816302c4629412f958e0b1c55c412583d2338a091cf6505c23a62090cec11a963b1471c82e91cfd047e16a82d300e9042e1da88e081c704e40e340a78832077a047c20b011d02860e0821280df0514037404f817e09b201ac159037900ce01a80332182152c4888a3d077627c40278a410a7603cc0a2805d025e344c1de8a2a80672904019800b218224444c08a3d028a19ac1c982e3014228c42878fe114350286335800b130224440a280330cfe1f7c51c8539188a469a04ec53908e201ae47493ba806700cc01ac00b130100ce5128a4108ee03cc62282dd0cda24440ce812d229d00a62b38cc0800b017402b9237015200c4008802906ae0d541a583ab00d600140198e93069607040ae80351eb63d5c3f39431067900d61b78e94806719847b1400580ba48dc0548057006200cc008802906ae0d541a58005013a064c0ae86610fcd0016035805d246e02a402b8035006200cc008802906ae0d54002834b03823b9c122801f1072064c2f986b5262a46543648e771f8e139c6e2876703ee061a002c34b02ba3a64002809d032619847ff409d875642fc8ae90910af250c497f406b8052015c1aa805d002200c40198109246e01ac6d98d9706de368a035c0a900ae00c401981091a8e00a41aa806b01424924246406b80ae00a402e80a9006600c4084801106ae0d546a3923722ba0e4c2f981628053017402b8011006200cc08481c101524a4c014809d014e2a4c1f480e3026601ac943410396c63a62053c05d00520044761409d8022040a014c0a9023e017402b8011006200cc08480350052070491b92930242198c053809d048a00ba04ec1930f0e1adc34286b50d061b24a2283e907020dd4264810b1b2e3eac73c93b709560d3c28e81a5013a3f8c7e481f7250e10ac8c8818520d23972085c3e903264ecc1839105179e364c69f8d95069e325494340a780ba004491b80a7069e1632053d2370cc6064c02e8057002200c4019810901524a4c0ae810b01221d340538eb482430d642c6411fa46e3a4c1ba8e8e821708b40508245116e44cc9ac41039ab6091474e40ff8982060a07bc5550776018442480770d2a1da412e857b0cde2d1a076c147029223ea011c1cd111e008c25140e984de081a071c7b91b7a36342038fc48133003c3454081801e215c057812280ff19b4a23886c80f7002465c40698c3a456414e40658a7219ac2d880690efe15d4323806480d316c432686490ef2087a032d09f0c69011e40992e2804740f429881b8800705b40018357043a011c1aa8585201a00148ec813703221e0c98640038006011c199903280070d541a580030b9e0eba001c103008e008c034813d027201941aa834b23a20d5c0018019030e13e407484a704c20262001c21d06ae0d548068585008e243c8ec81370322000c65a4065808e0d2c1aa8103015e06043454047a1fa011c167835700ca445c26f86130f4e138c1a5835500f607040e481d5058642fc31b407b86ae019488b84df0c261e9c2718355201a16140fa8a7c808f49ec03283572432011a032c06500f30d548ae406582da0d5c06785c905ca15f41c940478f4e184c120402380ca1f8a006c04702da001603f807900463bac02384df000a00340a086e71d2a4124303807b0032098408e407b80463bac02384df00fe41242f5807b082a3b841f480791dce376c2618ee306963b24221942d00cd00360028d5100463bac023807b082a3b8404083e900f23b9c6ed84c32452008c775804700f6106c77284151dc201fc2cf80791dc604ec00c834b04c22e4464a90871d9203a418e800d094e10b41b58ae108963b4a053c5f3262901ee03d807f9d0201fc0118eeb2432011a03fc0051aa2376c11c807f008e008c7758ee307d21054770834b1d92507c912407b808e008c77584df0b9901e61ab8047800a35440768eb9004201ec0238e950dce01e40118eeb09a6376c0719045014e01fc7408ee3253a)) (q (ReplayFast.packedGroup 6 0x133c7449119210e3b3c24e820b1e0e146c77884430bd64122105c021080a02f4385873b0bda111a0cfc10d1d3a3c0c3f3906f0c26067a103c10d0fcd08161ab8f031ab60d540b68ef91bca01e410288ef1e0d0816922848c83ff0434781411388060fb47838e5b1de103ae07582171ade044c4554103820607920fdc19724dd07a600580051ba1079674781e186aa00340f081e5043a23b20f2c0e706de3a4a0f0c21d1d39077e6f8877281cb0bdc07282f0837319442968493091e03e622b81b9289e03e2089c03b042d03ee33b81dd21824dac8ae80dd03be0c9c07d811301ba0fa40f08fa31f5a00620f0d1f700f2087430980cf0152206c77984530651044e08991f683bf242450f8aad00d225dc0318553028a1dc451340fb8fe643947d680fa83bb2b2c494800b134a05140ef90c1158e01340ee41dfa1822b1c49483bb02ae2afa0d3c063034d077603187be82df05140b7416987d205a20ebc00b003507561a78492820b0b7408240c585a2113a020c0c50081072611e865c838f13144df41bf83821a020d3c3b5034d06ee1fa923683070ee438d412783de049c0c1418d8c26233c2c9415f85ce307206fcbe701bd05060a08d5882973324783838f06aa3b120a3c3b5127904c65e18222824f06fc102818c81a725bc06990c112da19bc33f81270f021cac3a28939038e175449b89130a0a17ec2fa9371212246bc97c83b308c625a4098896714f60d6400c41318016240c9b589550aa60d7c2b7844c81a7252449c800b024e0bcc17b8937057e25bc0058903028e21f438086a90dfa1b740e385d501a6257c2e49371013e11a45c28d5d04aa25a421e820f0296259c42881ba81a743044b682bf0016240c0a3887d0dfa1b8c395815f258a443c098896710a203844aa8969076a034a0afd0c112da0afc0058903028e21f437e86e30baa1be436887010d521cac3a2815f12ce097c0b881c9227a249c83a8912839343044b6800b1206051c4aa83b50aa61fac489415f87d2051c42880e112aa25a41da855308da0d7c370844d073608f42858b84824f24e40e3896f057e1c0c093894926c2051c0058902824f24e400589030cfe1bd437486ab038e25bc15f893702be0b9c49d821120e64b144b481270fbe46bc4af8463265d057e860896d1226002c48186cf123e057c89241c792de09f449b414198f20032007c00f028106060078180838b003c2de41bd801e095a0d9c00f046d0106007804081d7003c0754153801e2192095c00f10ad030e00780c28243233c0908d471d1e39ec08b8e9e82434e9c0908153004204ac6ae4153803206cc6ac8e451dee3c140a98e86836706f407f81b31c9106f66aa8e411d0a0ba477d4137a0de04da0dac419020f023408341ad850a0a1c01941a99d8618c476241a5a29a02ec380413d88de051c420813d05ba0df460b40e581ca18f2095cd3b1ab204ac6a241a3a36e03420cfcd5b24e23c1a0cec119000906560e0816b0f0506461479058831f137c824416f809a05ba0c1c7a903de06bc95140fda6a203f20bcc539168d05de0ca857a82e7259417b416f876e1c7a0b3cc31049208c46a2414b8352189a09cc613027101be03185532102451a013c02717ce01ba013cadb00d201bc00589d912b6009c03f914b02be05bc0b38b6a804f2da40378adb16d608942e4817315d22c54013814b160105ce56d806f00d20a240b9828d1d3d05ce02d800b13b22b6c171806f00d22c040138173162a0b9c0c28e5280df256c00589d916622b6c16a8069050a2dac3368177028a0c2c38086950d5201344e2806f00e105de005847713b105be16f8ada82c7002c17b415984fe042a0abc3bd001902ce0c480b31d7d048e819828f1009034606883c4821b04341ac821d06ae002c91b858c821b0d6410e8357111d041e00580b481a30dc4086406980d2002c4bf4069824628d408380330ba60344517843d121e051450585b300d2288c16a82871709041e0348a23020e037497e4107a3ee282c0348a2305aa0344517809f08c6243c02681070d4a28fc37d930a8247048c0aac5dd0bfa4572091c069144600cc9de8123121e01a45118a3f01a228bc23a82dd26161c04354804d020d048e0688a2f013e282a068c03d001625fc0348123146e11ec51f80d102aa243c0268cc28247243c5118a3f05ba0364091415581e64a4c505890f009a01a451182dd0cda05148fb848f091a00cc32a83b30b62459422789f9143206a467040d180d2288c48781450a9621e40aa8efe80d303cc487806900fe08bc5f3803301a228fc334805d0a9621e401e888d1a4211ec51b40d1945e2f9c019806900fe28fc505809f1bed01a6853867f121e051415f82e7147e282c50c8be70066009c508828d017e123c0688463013601a20aac47b147e28dc16e813d10820df48eb4123944619b401e916881ef051402680f6821f002c954405583d6015201fc1c1007d013e0278184802f05ac0aa810f059e078c0ed8d5d206605b485483190976128414681eb0ca20aec00b8e8b00fa3b149d380b121d5043e783816d10a902e60918613006501fe05c8a6d021e0ecc8ae8a7d00fe29cc21e800b123a05d402e8cc0821f043c0058074821f29fc96d891d017203cc239810f0cfe05d40a28a6d26d629ac03180770d221a94083809f14a1043e53f80f314ce) (ReplayFast.packedGroup 6 0x322c6608cc9198a01e44774029998233242038029198a026c65b88cb063e02f4383870b0e12045c3aa8685196200e465f851b198a00642848ca0803f41bc645801f245632c40048cb7017a1c3c35e878720de08740e081951782002c17a40399982026c2d5858f0bda496c94b86f1179632c4659821d011a0074645814f0a423282004c0b10a66025408680c300720344072809719920d5447583e5197e00241a58cb881cb025c04a810d1982030e92480c2807303440b6803881a3492404a4039821a33146f18143001a00e494686b50e5a025477b869b0cc60f947778f05064a0fbc6ac9225083a043c7434095812a0d54006838506de039c76c4095812e330c1c280948187031c00a408d84a2014a00ac355001a0d2c03d88cf0c26087400e81e1011a02941b781bb1dbe3b6c763824703260052053c38918ed01ee1aa800d0696087400e838911d60e146648cc307ca01ea04cc573003902360b68355001a029c10e801d0ae637446f385ef104a184c6ef834b1bae13b4283875b0eaa02341c28de0811b43046eb8de7001a030c20e802707de37741f2808d1bb202641cc8b5c818743046f386eb1a5226142038ddd081e009a053c16d1bc5029686081be80f7330465f807b1989028e0fa90c1043a028c00e80a5107a0b4c053868123f2017417b8783205202da053c0a72182028c10e801d014a20f416980c3018e039406840c3a182028c10e801d014a20f4169813b018603463c18eab21160e8a061c163014b0874051801d0a7e430410e80a3003a14f44b690c1212246bc10e80a3003a0c6c5f381bf018e19fc061835301a1028e05290c1043a007403f8539123e002c02282f702ea028a052d0c1043a007418d8be70cfe031c34080a5123e030c8488353235e034624081750051030e10e84a3039a120423d8175111e2df49c58029039e422c0f940a5a182087400e831b17ce1a04853807f0b620294782850510f102e686092dc814f043446740a3999232d4126816b1915014e05380a3043a014c42a801c8163087400e40a78dd6028c762821d003a0e3c0638cc8814705b4375821d003a031c6648097871202561aa800c804322240104053800e05aa016d0c10fc2233c2f593a7004e19bc016835b0766014c503890d00a240cc290849d011e3eb488980ef01aa33fa028c05109e20b941498315023900b686093a7004e233c10e801d09fa42b4843802d0ae63412016c8cf0fc20cdc9d3800d051a4304486802714420ef40168a2880a700c400680530032335410e80c70295014e860803104ee4e9c013805b0aaa05c4029890d030a5044028846701de0772029d0c102e2009c02d855500a61df436886f90ec220dc0b08b3301de0612029d0c1004e2574337850502ed00c613b93a700b600c4147818480634e9c00c890d00c243049d3801917ce009c48681f9144100861308130803707b4003d06f0062078c167800700360a040b681eb12ae22aa00dc16d000e079c00e803103b6078c167801b1a9600bc1c583810042355a00dd06f000e079c00e803103b6078c04b801b1d8a0dd41c08edf0043028c006401b800e079c00e906f012a18c405880210062029c0298097059e11ec00d40a780ae03cc05340b1a1c6148400c8a0c814f0fa474780a703be16e2053c5f11d7900868378031012e11ec0f181db0062001c0f3906f012a025c00e8381001a028c1ba8021059e029c029801b80362392053c05701e6071c07a8ed4814700dc22a923723a611fc5be8621035606dc25780c30451025e1678428812b078c04a90e31d5d02560b6850103c63aac1d18eb3059e352401883e91d42008405180190a42258c746400783ce0074837803107d2076c0f182cf038205b481990e3094a127c003808f084e10a400988a1249a008405e87070d92025475983a3022e39f204ac5891cda3a2c85c8ede811f314c05881331d1500c683782cf0062078c00581db03ce023c93d923701a1023e853927b246e120c162814c806349ec9d3401d803a379402a8ef900623b0c1ab8f03011e3c1c2f680cf00f21ebc74e408f9df200c404b8ec2806301540478f0700620fb40da8ef0806304340538e9d011e3c1c00e8de500aa3c0c3f392cb288a08fc11681c11d623a240ad809500624bd408440a7819e0152047c403003a379402a80cf1d3a081c190401d80aa033c1678e9d198e05b4761801d017203fc83787931df23c1c05384cb0be20cac38587550d3a3a24045816b1122086ca0887ff011d03fe77c8e4702da01541678cc71d8600740678e9d014e03fc0ff40a782da3b0c02a83ed08063bc40538f06817301541678cc702da3b0c00e80cf1d3a0d6477c8f030172391c07f84a30226073205cc16d06b23c0c3f78055019e3a7477c85f3069e3b3c1678cc71d86007464a906f1e0e100c195870b0eaa1cec34e84431d123bc40878413037a176a04bd02700a902565e0921c80ab3be40868d5b040a3b0c202819f00423c0c3f780bd0e1e1af405c8de50c3220e4a22824b012a3a740e08eb1012e3bc436080f300aa2f0417a4097812e41ac45581eb178102e60cf82051d86356c8378021080a3c0c05e87090d0a3c1c05c85ed05fe40cc2848e89073a391a0cfc2051d86356c0cf810d0032082c6f2906f0a423c1c17f8e8884173b0c0108ef9080a3c0c05e870b0e76))) (q (q (ReplayFast.packedGroup 6 0x401880e50226050c428914d02761c0434a816e806300042f58031001600b429c8a5300ba26ac42889a6806300b4572803110a2042c56b40018bd600b4027805300760004018810b02ae2b5a000c04f00a600ec10e85d30ce2002c016814905f20c2402580590a7201744d383bd26d61234328846308f601ac4d682bf0a9e186c000855501fa07148df405d8076002c01681490612154c21787eb0ab10166027805314a600b2029c00b005a03940a182dd229a1c0405d813d076650ec04b404f8ba617ac005804f01ca009c0a1843d266a20d4034404f801600b402788370dfa1dec029805914a626a202cc5d3087a17da029c02d009e20dc01d8adf087a2134506404f8bd6014c027803080a720d4503404f8bd61724990843d043a14e4801404b85b20bdc015891700ba339a021c0e5005a17ac0058151008606940a1402d809624b40278be7001633340ee802d023a00ec04e89368097013c5f3800b11f6077449b859b0095013e49b804f001611dc47d404f8726241c08e850500b2013c33f805280b34fec0274053823a24dc335803b26d624ac29c84510aa624c42ba87df0ec6388c496404f83ba0e4c49b800b01da013c496932103ba047449b866b00760444483404f8016077466688fb0726013c41a8906809f087408e89370cd600ec98586fb0dfe04143af8765126211ec24683bd125614e42a9863b1ff617b42ba40438612039416e812f0236050a01dc151077600ec49789370766087429c909103ba002c24688fb008624b423d804b827a24c2021c5eb07d24c8421e933a807721440a74035a1220772018c835141900b600580ec805310146474023821205e405840178e161cec22340138046005c0098007043a079400f8a830e1e1af46a3835d1d1a2a4c18d82391cf6002c0f480aa8047001c6e84017859e0794197821d21bd004e0f2832f1d320fa40818013020e1dda009c10303ca3a641f681b51d2d001e837816b006a004c0b690e3000e005c27081231c16082413d8030802f005c0038035002605b410e8023274e438c0148019140e4cac0294029803a009c13b816d2822148406a8d05013215c40168b3312ba1fb45a64023806a438c00b9033093a44cc1498fad0271005e10e80350026005c5f380ef0051001e0ec8035000e05b410e803b019a008a01dd0e309c2066a01ac013021e033c01a81d921c6063201ac0cf0016004c0878007043a07c487180b52066021c2708089093a00d440f865904e204e201ac435002e00a606d8cd4802700a401a802903b200ec871818d0026020c45540138052076401d90e3206605b410e84c707d2001c03e88cb011e004c8758ea11d8a39fc0d481c8807705b43fd8957005222ac0d782268053001c0b6821d009600ec4ab90e3008640cc06785210396128498888ab0032219c147801d002600cc0148059071e3b02021c03b02da001c10e804f0ff6024c0b690e312ae1f8c455813900865044578806c809f00ec871816d12ae001c0958181206622449b2849d0f2e04e201dc07b0076438c309813921c6013c05781370ffe338404080c880f700ec050804f0fc601ea050c0a102da043409040a182ce014a040c65f120101ee81a80e90cbe459a01dc00702da087481990e3019e00ec00980291a0a016600e88950bda500201dc04b02da033c819849f21c6001c10e8059003a004c014803b00f60bcc0e2881e80f7438c067816d27b60e4c1c781a080770874106803b094501665f3843501b600ca025c007043a07c201dc03b025100fe09983b70261006e2298037249a48dc92a853100b2046400d401f8012007c10e804b0376087401f404b83824b840d1401f8382012c10e80df003a02940dd80ad01a601ec45288c7003e1b548f28403203a007402581c10be2479c146814b01420cac0db870b05fe1d54451800b01961f5414b80810f5a009c29d81352386276a069c1bb003e1b548f2801d23d217b4052407b803e0d5c03d40ad809607040b1404b837608743c1401f8376070400f878303861364056401f8382037c0dd81c1043a06f408680cf114600748f4901d0b9249bc1f486230096074c00f80cd042e00641008296809740740e0926f0c46172462a801d1916012c069913b248a0e3c45240d3821a070417b828d1f5a00643e480688097315408681c101e6012c17b828d1f5a034c00c853b00d106f60e0831b02c500b6282802c837707040b5413583a604d465841b79b9e074c65841ab8012223a0c2c18500d2457406e83bd144e244c5168a15021609e4506419f8a7200720c2c00b00d245741de818512f2242c5298a1e830b457400583b300d2154c0ca85d10a7206120cac0690aa619ac484897700c605140269298830b01a49f0915f11ed01b65d4806c804f43040134069a18201a20bbd0c10d0104be860812e80ff430403f402ba18200aa0bad0c1045505c686087ce82c3430443c415ba182179a0a7d0c114d105368608310829743042cb4143a18226ba09dd0c115a504ce8608b28826343044a2411da18224ca08bd0c11391044e8608ae2821343045a140ffa1822c3207cd0c1167903d68608aa281cf430449140e5a1822bba068d0c11335030e8608b38817b43045a2409ba1822a9204bd0c115cd02568608aa08073087444784a3039a033407c85290a5a07ea014c02902da) (ReplayFast.packedGroup 6 0x7c0028887212e2e5a010c21d003a007c0028021288a0e3c00d80b3080a067463b40218052031c0ae8001043a0074264801f000a02440b286bb0e1a00ac014810d1d821adc34286b50d7e32dc1c4800d069e3ad403385eb2092009c1ce81f7004100a610e801d003e0004002801300520914a22838f016631dc934802e8057024444b93a7066100a600081e5048a352a012c23f0085008675a817d1c71006e6aa83f9043a1d3444a818900363bb2002c0210052001410e8013032600740868030804300f4002815d006600ac0128001019a080c0678021001600d2010c21d004100d610e81f509e20bcc34682a90c9e065c62a40338056020c067802502ba2ed400580010402085c17780e3010900ae012800f005200140ae81710002002c08f82f7043a02da012c15d006600ac0124033821a2f9c000815d00320c6c067828d116631547d6402b80560c6a014c2a7001e0d5c0ae80330032061c000835700320a1400980cf00f200a2019c15d000a0874019800b02e500ce10e800502ba000c00582a7001e07d408f80008057033c5f3828d00023eb4014cc5500a100160058004804f00a40138023005600b4008801d001e01a4003801302a6085c02f815b0ce642948a08070805700a40088027003a01a4011802b02b600d44c1805d0066003c03483bd145a042c2f980f6806b14e4034402b804e15640148011003a056c0348023004e003c33993a90e021a54014801100560ecc1e5402b80d204345454029843a00a2013c0270cfe2f9c011800b0926123c9b583b308c601a401989f5000200ac47b898312f2018402485390b621d843b186330da21d7c4be81fd0c76066415f8c1d059500ae0348be7006619bc000802b1226056c2d882e3062d00ae000806900c205148e0804d145a01dc34786910da21c8c35281fd1172066451d92f914664cbc0af8a1c804f007c011807f001601d44f991c11209008e01a803f006e00ac07a8925001626740118026806f00ac01f8aa68057000401585b1008e00dc33f85eb0016012c07380d105c601340c5809525f2016c2e4809f02d24a0443f8cc8809708740cf802b806e19fc04d892700160eec4cf802b26d62a5a023c66f0cd2026a01fcbe7006f087400e800b008e00fc0078035077614e4006899f077a2a5c015810b154e09dc01b4047801e00fc00f807f01360044005801d001203448a682dd009a11dc380907d07664e7491b81aa80830a14000403f803e039c48a8011003a14e449340378cee043462890bd047500d610e89fd033e01a2018cec1071e3312016c00f035a0002014c1610039009e33583bb0a7211dc01a402385c60002007c00b0046003c0168275006e00fc0148027168e2cfc4a3804f1655009e01880270a7215dc3b487630d521a5437b87210ebe217c020804d0056051403b8395164e04b430d89df020214dc9db4041927a10c44a1403f806204c408b80bd026603e4026814500e500de10e83bd03560ef410e8057006e00242c64023804619dc01680c7021a074400c403d821a0062018c053007d008e10e8023077a06aa014c8fd022e27344e18031138d008e10e800f001600f410e8115043a0d941b1849f20662262007c02d001e0554011804701c202c40ba81d701822144005821d000e043406780410cc614140988117026601341db800d079a0d5413487b300521eea023c01305120002020c0c1037221440759345115606cc1ed80410a32194c0ea400f801e008c023800b016203ec0ba400f808e003c005821d00960ef402c805d8776003202cc02d0a0a17ac4a48941127e14e421e85af1ffe400c0a692348097012c029c3bb028d012e025819f1399012e016801d0a72009a023c00f00160874016847b091e166c246866700460ecc1de850500a6190c81e8c1d057e011c025800080a700b428283b3043a011c000854f00970a240328026808f23f44e1806f003a00247f44027929200ac596400f801608740168131022e02f40a2804d08ee009c23d848f0b3612343338023077a003c07f804b0189003e321903d0c4e47f41ec80f107ae190c00f807f02fe0c740078261018e006487188f4804f02f4005811702620134061802d004e011c011843d0b5e00042e482891a3e02a474c4047801603ea01ec01f01720072016c00b007a289c0348047121225dc1dd802d0001013e30d81a6809716c4000403180621b1a023c0330016457451383b3077a065450f4043848a352201dc1770a0a058201ac0bb0ed21e3c89b403185f61da2016c2e3111614e43c7885e805705bc86888a8800300ec0188001077a04ea000c03b0056009c01a800103ba19fc0169071235e050c231847b012e10c406c87450d564fec900403b843a067c01aca0d00562b7c0728031000207745f38393005a46bc1de847b15ae060c575402b806206c401a801d0a7200040ee867f091e118c85380310362007401582e7057e0ef401d83b3005a26cc56b8abd009a018c06b403b800207745f383e90b92007c9f1821d008e00ac78340358002077401a801f27c601fa01ac14301ca00040ee8be726420fa42e4802d0636031c0268cc8806300d4000c02d00020e4c33b8031007603749b58aaf15ae042c13f8a0c807700c400083930cee03749b5800b005a294c4d089a702b225ca018c00100860e4a000c00b005a)) (q (ReplayFast.packedGroup 4 0x661de80a905260044460802311320bcc012868d00420062012c1f7004d008e4b28022804307dc1c340038006324a00ec0031bc5006e0018dd4802b000c6ef400d800634a2002cdd3000700741678015001a007c00080050036007406781b5043a004c11f822d0006049478c82991e29007600a800d00020574042401b802a0034000815d28b2157200ac00d003e000400280150036043c06783e90842004ca22823f1d41006e00d800d06ae0004001824b043a00a200dc015000200340128013003e001400e944507d2006c2e481911725007600680011a96092c7504015802a043c167821d001a00040ae80a2802b0034000815d05c90036000800500420cbc1ab821d003a00541aa800d019e0794116900b00d10056087842106ae033c00a401d8056031c010802f00660d5410e8001003a00341c482b718ed00ce03c818e805f00ac01080c706aa0874000801d011a029c006402b8042000419781e5048a08741ab8029800a0d540a08068804300a4067802900420004009822d027e06d400f80051cfe3a1414c8e82805300a4010801f000200140ae84f1113a5114059819d0071008600f8001000a008408783e9288a00ac7628247019e004a015c005003e008408783e9288a022c10e801d243a2e7c14a8e6300560b3c65b402b8992) (ReplayFast.packedGroup 3 0x10d001202c40008013006100060008005000602c2000cbe70001001600f80108003001c0058001001a003c0024003800600ea009c00300890046001807e801f000c3fc400d85ee000e086800d019e000c006c31b0019000e00380c7002207bc00681f5062a0b9c0078001051a0a4409384f118aa3eb467a8002801f031c000800d002207d418a82e7051a0a44093817b09e1003600c800d0026003c0208184801b033c0038019002201542f5801d001a005425e80790122006c20280170661006601680070026002c00080c70032124c32a8653052602fc00881ef118202ac66d80cf0069))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26849 : (runProg 6 (evenMask 217) (s26849,get4 s26849 0) p26849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h72 h76 h88 h90 h100 h102 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u100 (R u76 (R u68 Z176 68) 76) 100)
  have u66 := (R u100 (R u76 (R u68 Z182 68) 76) 100)
  have u84 := (R u100 (R u76 (R u68 Z187 68) 76) 100)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4190 u84 84),(R Z7847 u108 108),(R u1 Z3 1)⟩,⟨Z1167,(R (R Z5223 u84 84) u90 90),Z1167,Z1167⟩,⟨Z2149,(R (R Z6378 u24 24) u88 88),Z2149,Z2149⟩,⟨Z3101,Z7246,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),Z4428,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R Z5417 u126 126),Z1401,Z1401⟩,⟨(R u112 Z2387 112),(R Z6896 u108 108),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3317,(R (R Z7494 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z693,(R Z4761 u72 72),Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5635,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z7007,Z2647,Z2647⟩,⟨Z3618,(R (R Z7563 u24 24) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z943,(R Z5071 u84 84),Z943,Z943⟩,⟨(R u38 Z1936 38),Z6034,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2899,Z7128,Z2899,Z2899⟩,⟨Z3864,Z7711,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4266,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1282 u90 90),(R Z5261 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2182,Z6443,Z2182,Z2182⟩,⟨(R u127 Z3162 127),Z7276,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4512 u126 126),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1478,Z5500,Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R (R Z7512 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R Z721 u80 80),(R Z4806 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5706 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z7032,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3677,Z7588,Z3677,Z3677⟩⟩,⟨⟨Z1037,(R Z5102 u90 90),Z1037,Z1037⟩,⟨Z2006,(R Z6083 u108 108),Z2006,Z2006⟩,⟨(R u113 Z2952 113),Z7152,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z3978 u72 72),(R Z7743 u108 108),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4326,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1300,(R (R Z5312 u84 84) u126 126),Z1300,Z1300⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6587,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3233 63),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4630,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1501,(R Z5535 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2544 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R (R Z7528 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z754 79),(R Z4853 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R Z5746 u126 126),Z1791,Z1791⟩,⟨Z2783,(R Z7063 u108 108),Z2783,Z2783⟩,⟨Z3738,Z7617,Z3738,Z3738⟩⟩,⟨⟨Z1076,(R Z5137 u126 126),Z1076,Z1076⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6143,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z2994,Z7177,Z2994,Z2994⟩,⟨(R Z4024 u72 72),Z7766,(R Z4024 u72 72),(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4378 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R Z5362 u126 126),Z1369,Z1369⟩,⟨(R Z2347 u111 111),Z6667,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3259 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4692 u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1518,(R Z5572 u90 90),Z1518,Z1518⟩,⟨(R u113 Z2576 113),Z6986,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3574,(R (R Z7546 u24 24) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z876,(R Z4889 u72 72),Z876,Z876⟩,⟨Z1897,(R Z5837 u126 126),Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z7096,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3826,Z7684,Z3826,Z3826⟩⟩,⟨⟨Z1112,(R Z5193 u84 84),Z1112,Z1112⟩,⟨Z2131,Z6311,Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4138,(R Z7810 u108 108),Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4210 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1177 u88 88),(R (R Z5230 u84 84) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2153,(R (R Z6394 u24 24) u88 88),Z2153,Z2153⟩,⟨Z3112,(R Z7252 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z437 65),Z4458,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,(R Z5429 u90 90),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6902,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R (R Z7499 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z697,(R (R Z4773 u72 72) u84 84),Z697,Z697⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R Z2670 u36 36),(R Z7011 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3633,Z7567,Z3633,Z3633⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5077,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u38 Z1940 38),(R (R Z6047 u24 24) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2911 u88 88),Z7133,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3874,(R Z7724 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z194,Z4286,Z194,Z194⟩,⟨Z1287,(R Z5285 u84 84),Z1287,Z1287⟩,⟨(R Z2188 u108 108),Z6522,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3175 u126 126),Z7290,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z484,Z4532,Z484,Z484⟩,⟨Z1482,(R Z5509 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2531 113),Z6935,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R (R Z7516 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4815 u72 72) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5729,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7595,Z3686,Z3686⟩⟩,⟨⟨Z1051,(R Z5108 u90 90),Z1051,Z1051⟩,⟨(R Z2024 u111 111),Z6094,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2958 113),Z7160,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z3988 u72 72),Z7747,(R Z3988 u72 72),(R Z3988 u72 72)⟩⟩⟩,⟨⟨⟨Z258,Z4346,Z258,Z258⟩,⟨Z1304,(R Z5329 u90 90),Z1304,Z1304⟩,⟨Z2295,(R Z6611 u108 108),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4646 u126 126),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1505,(R Z5540 u90 90),Z1505,Z1505⟩,⟨(R u49 Z2548 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R (R Z7532 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4858 u72 72) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1845 100),Z5818,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2802 u102 102),(R (R Z7084 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3749,(R Z7638 u108 108),Z3749,Z3749⟩⟩,⟨⟨Z1084,Z5145,Z1084,Z1084⟩,⟨Z2105,(R Z6151 u108 108),Z2105,Z2105⟩,⟨(R (R Z3014 u90 90) u126 126),Z7191,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩,⟨(R Z4038 u72 72),(R Z7771 u108 108),(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z4400 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R Z5372 u126 126),Z1376,Z1376⟩,⟨Z2355,(R Z6683 u108 108),Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4706 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1529,(R Z5579 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2595 49),Z6991,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3579,(R (R Z7550 u24 24) u88 88),Z3579,Z3579⟩⟩,⟨⟨Z889,(R (R Z4897 u72 72) u126 126),Z889,Z889⟩,⟨(R Z1922 u102 102),Z5850,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),Z7100,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3831,Z7689,Z3831,Z3831⟩⟩,⟨⟨Z1122,(R Z5197 u84 84),Z1122,Z1122⟩,⟨Z2136,(R (R Z6350 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u127 Z3063 127),Z7215,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4148,(R Z7825 u108 108),Z4148,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4242 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1236,(R Z5244 u84 84),Z1236,Z1236⟩,⟨Z2168,Z6406,Z2168,Z2168⟩,⟨(R Z3120 u108 108),Z7256,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4472,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1439 76),Z5457,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),Z6908,(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨Z3393,(R (R Z7503 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z707,(R (R Z4782 u72 72) u84 84),Z707,Z707⟩,⟨(R Z1630 u24 24),(R Z5662 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2681 100),(R Z7017 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3642,Z7572,Z3642,Z3642⟩⟩,⟨⟨Z979,Z5083,Z979,Z979⟩,⟨(R u38 Z1944 38),Z6058,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2921 49),Z7137,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3879,Z7731,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4302,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,(R Z5296 u84 84),Z1292,Z1292⟩,⟨Z2198,Z6543,Z2198,Z2198⟩,⟨Z3195,Z7297,Z3195,Z3195⟩⟩,⟨⟨Z492,Z4543,Z492,Z492⟩,⟨Z1492,(R Z5521 u90 90),Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R (R Z7520 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4821 u72 72) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),Z5735,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2745 113),Z7043,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3701,Z7604,Z3701,Z3701⟩⟩,⟨⟨Z1058,(R Z5113 u90 90),Z1058,Z1058⟩,⟨(R Z2029 u111 111),(R (R Z6114 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2978,(R Z7164 u108 108),Z2978,Z2978⟩,⟨(R Z3998 u72 72),Z7755,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4362,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1308,(R Z5337 u90 90),Z1308,Z1308⟩,⟨Z2319,Z6631,Z2319,Z2319⟩,⟨(R u127 Z3248 127),Z7351,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4656,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1510,(R Z5561 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2568 113),Z6962,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3536,(R (R Z7538 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4880 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z5823,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2806,(R (R Z7088 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3767,Z7646,Z3767,Z3767⟩⟩,⟨⟨Z1094,Z5166,Z1094,Z1094⟩,⟨Z2110,Z6162,Z2110,Z2110⟩,⟨Z3018,(R (R Z7203 u24 24) u88 88),Z3018,Z3018⟩,⟨(R (R Z4046 u72 72) u126 126),Z7792,(R (R Z4046 u72 72) u126 126),(R (R Z4046 u72 72) u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u24 24),(R Z4412 u90 90),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1390,(R Z5402 u126 126),Z1390,Z1390⟩,⟨(R u38 Z2365 38),Z6703,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3271 63),Z7444,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4728 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z5586 u90 90) u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2609 49),Z6995,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3594,(R (R Z7555 u24 24) u88 88),Z3594,Z3594⟩⟩,⟨⟨Z917,(R Z5057 u84 84),Z917,Z917⟩,⟨(R u38 Z1928 38),(R Z5856 u126 126),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2870,Z7106,Z2870,Z2870⟩,⟨Z3847,Z7694,Z3847,Z3847⟩⟩,⟨⟨(R Z1126 u88 88),(R Z5206 u84 84),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2140,(R (R Z6363 u24 24) u88 88),Z2140,Z2140⟩,⟨Z3087,Z7220,Z3087,Z3087⟩,⟨Z4168,(R Z7835 u108 108),Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4254,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1273,(R Z5255 u84 84),Z1273,Z1273⟩,⟨Z2172,Z6426,Z2172,Z2172⟩,⟨Z3124,Z7268,Z3124,Z3124⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨Z1464,Z5488,Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R Z6912 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z717,(R Z4791 u72 72),Z717,Z717⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5692 u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2700,Z7025,Z2700,Z2700⟩,⟨Z3651,Z7582,Z3651,Z3651⟩⟩,⟨⟨Z1023,(R Z5088 u90 90),Z1023,Z1023⟩,⟨Z1978,Z6071,Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z7148,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3885,Z7739,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4314 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,(R Z5305 u84 84),Z1296,Z1296⟩,⟨(R (R Z2240 u108 108) u111 111),Z6559,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3201,(R (R Z7310 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z529 15),(R Z4552 u126 126),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1496,(R Z5529 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R (R Z7524 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4837 u72 72) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),Z5740,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u38 Z2767 38),Z7052,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3726,Z7612,Z3726,Z3726⟩⟩,⟨⟨Z1071,Z5127,Z1071,Z1071⟩,⟨Z2040,Z6126,Z2040,Z2040⟩,⟨Z2988,Z7170,Z2988,Z2988⟩,⟨(R Z4006 u72 72),(R Z7761 u108 108),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R Z4370 u90 90),(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨Z1343,Z5349,Z1343,Z1343⟩,⟨(R Z2342 u111 111),Z6647,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3253 127),Z7361,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4672 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1514,(R Z5567 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2572 113),Z6982,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3561,(R (R Z7542 u24 24) u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4884 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z5830,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u63 Z2824 63),(R (R Z7092 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3794,Z7661,Z3794,Z3794⟩⟩,⟨⟨Z1107,Z5175,Z1107,Z1107⟩,⟨Z2116,Z6195,Z2116,Z2116⟩,⟨(R u127 Z3045 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4126,(R Z7803 u108 108),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u24 24),(R (R Z4420 u90 90) u126 126),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1395,Z5409,Z1395,Z1395⟩,⟨(R Z2371 u48 48),Z6891,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3297 127),(R Z7463 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z688,(R Z4752 u72 72),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5605,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6999,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z934,(R Z5065 u84 84),Z934,Z934⟩,⟨(R u38 Z1932 38),(R Z5868 u126 126),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2883 u24 24),Z7118,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3859,Z7706,Z3859,Z3859⟩⟩,⟨⟨Z1141,(R Z5219 u84 84),Z1141,Z1141⟩,⟨Z2145,(R (R Z6371 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3095,Z7226,Z3095,Z3095⟩,⟨Z4180,Z7842,Z4180,Z4180⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4198 u84 84) u90 90),(R Z7848 u108 108),(R u1 Z5 1)⟩,⟨Z1168,(R (R Z5224 u84 84) u90 90),Z1168,Z1168⟩,⟨Z2150,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2150,Z2150⟩,⟨Z3106,Z7247,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z420 1),Z4448,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1403,(R Z5419 u90 90),Z1403,Z1403⟩,⟨(R (R Z2399 u102 102) u126 126),Z6898,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3318,(R (R Z7495 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z694,(R (R Z4767 u72 72) u126 126),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5646 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2662,Z7008,Z2662,Z2662⟩,⟨Z3619,(R (R Z7564 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z961,(R (R Z5072 u84 84) u126 126),Z961,Z961⟩,⟨(R u38 Z1937 38),Z6035,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2907 u88 88),Z7129,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3866,Z7716,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4270,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1283 u90 90),(R Z5265 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2183 u108 108),Z6446,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3163 127),Z7277,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4522,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1479,Z5506,Z1479,Z1479⟩,⟨(R u113 Z2528 113),Z6922,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R (R Z7513 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z723 u80 80),(R Z4810 u72 72),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5707 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z7035,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3680,Z7589,Z3680,Z3680⟩⟩,⟨⟨Z1038,(R Z5103 u90 90),Z1038,Z1038⟩,⟨Z2007,Z6086,Z2007,Z2007⟩,⟨(R u113 Z2953 113),(R Z7153 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z3980 u72 72),Z7744,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨Z244,Z4328,Z244,Z244⟩,⟨Z1301,(R Z5313 u90 90),Z1301,Z1301⟩,⟨(R (R Z2266 u12 12) u36 36),Z6595,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3234 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4638,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,(R Z5536 u90 90),Z1502,Z1502⟩,⟨(R u49 Z2545 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R (R Z7529 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4854 u72 72),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u100 Z1796 100),Z5750,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2792,(R (R Z7068 u24 24) u88 88),Z2792,Z2792⟩,⟨Z3739,Z7622,Z3739,Z3739⟩⟩,⟨⟨Z1081,Z5140,Z1081,Z1081⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,⟨Z3005,Z7178,Z3005,Z3005⟩,⟨(R Z4028 u72 72),Z7767,(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4392 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,Z5366,Z1370,Z1370⟩,⟨Z2348,Z6670,Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4698,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,(R Z5574 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2577 113),(R Z6987 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3575,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z886,(R Z4891 u72 72),Z886,Z886⟩,⟨(R Z1918 u102 102),Z5840,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z7097,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3827,Z7685,Z3827,Z3827⟩⟩,⟨⟨Z1119,(R (R Z5194 u84 84) u90 90),Z1119,Z1119⟩,⟨Z2133,(R Z6330 u108 108),Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4140,(R Z7811 u108 108),Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4212 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1179 u88 88),(R (R Z5232 u84 84) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,(R (R Z6395 u24 24) u88 88),Z2154,Z2154⟩,⟨Z3115,Z7253,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z440 65),Z4464,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z5430 u90 90) u126 126),Z1412,Z1412⟩,⟨(R u112 Z2494 112),(R (R Z6903 u24 24) u88 88),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3328,(R (R Z7500 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z704,(R (R Z4776 u72 72) u84 84),Z704,Z704⟩,⟨(R Z1627 u24 24),Z5658,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2671 u36 36),Z7012,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3637,Z7568,Z3637,Z3637⟩⟩,⟨⟨(R Z969 u67 67),Z5080,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u38 Z1941 38),Z6050,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2912,Z7134,Z2912,Z2912⟩,⟨Z3875,(R Z7725 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4288,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1289,(R Z5290 u84 84),Z1289,Z1289⟩,⟨Z2189,Z6530,Z2189,Z2189⟩,⟨Z3183,Z7291,Z3183,Z3183⟩⟩,⟨⟨(R Z485 u12 12),Z4534,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1483,(R Z5510 u90 90),Z1483,Z1483⟩,⟨(R u113 Z2532 113),Z6937,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4818 u72 72) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5730,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z7040,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3688,Z7596,Z3688,Z3688⟩⟩,⟨⟨Z1052,(R Z5109 u90 90),Z1052,Z1052⟩,⟨(R Z2025 u111 111),Z6095,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2965,Z7161,Z2965,Z2965⟩,⟨(R Z3990 u72 72),(R Z7749 u108 108),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨Z261,Z4348,Z261,Z261⟩,⟨Z1305,(R Z5332 u90 90),Z1305,Z1305⟩,⟨Z2300,Z6621,Z2300,Z2300⟩,⟨(R u63 Z3240 63),Z7321,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4648 u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1506,(R (R Z5541 u90 90) u126 126),Z1506,Z1506⟩,⟨(R u49 Z2549 49),Z6959,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R (R Z7533 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z811,(R Z4876 u72 72),Z811,Z811⟩,⟨(R u100 (R u68 Z1848 68) 100),Z5820,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R (R Z2803 u102 102) u126 126),(R (R Z7085 u24 24) u88 88),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3756,Z7640,Z3756,Z3756⟩⟩,⟨⟨Z1085,Z5146,Z1085,Z1085⟩,⟨Z2107,Z6154,Z2107,Z2107⟩,⟨(R Z3015 u90 90),(R Z7197 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z4040 u72 72),Z7774,(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z4402 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z5394,Z1381,Z1381⟩,⟨(R u38 Z2356 38),(R Z6686 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3266 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4708 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1534,(R (R Z5580 u90 90) u126 126),Z1534,Z1534⟩,⟨(R u49 Z2596 49),Z6992,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3589,(R (R Z7551 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z4901 u72 72),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1923,(R Z5851 u126 126),Z1923,Z1923⟩,⟨Z2855,Z7101,Z2855,Z2855⟩,⟨Z3832,Z7690,Z3832,Z3832⟩⟩,⟨⟨(R Z1123 u88 88),(R Z5200 u84 84),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2137,(R (R Z6354 u24 24) u88 88),Z2137,Z2137⟩,⟨Z3071,Z7216,Z3071,Z3071⟩,⟨Z4158,Z7828,Z4158,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4244 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1248,(R Z5245 u84 84),Z1248,Z1248⟩,⟨Z2169,Z6410,Z2169,Z2169⟩,⟨(R Z3121 u108 108),Z7259,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4484,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5463 u126 126),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),Z6909,(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112)⟩,⟨Z3395,(R (R Z7504 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z714,(R (R (R Z4783 u72 72) u84 84) u126 126),Z714,Z714⟩,⟨(R Z1631 u24 24),(R Z5686 u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u100 Z2687 100),Z7020,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3644,Z7577,Z3644,Z3644⟩⟩,⟨⟨Z985,Z5085,Z985,Z985⟩,⟨(R u38 Z1948 38),Z6062,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2930 49),Z7145,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3880,Z7733,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4304,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1293,(R (R Z5297 u84 84) u126 126),Z1293,Z1293⟩,⟨(R (R Z2236 u108 108) u111 111),Z6547,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3198,(R (R Z7307 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z498 76),Z4544,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1493,(R Z5524 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2536 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R (R Z7521 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4823 u72 72) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1752 100),Z5736,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2753,Z7046,Z2753,Z2753⟩,⟨Z3703,Z7605,Z3703,Z3703⟩⟩,⟨⟨Z1064,(R (R Z5114 u90 90) u126 126),Z1064,Z1064⟩,⟨Z2030,(R (R Z6115 u24 24) u88 88),Z2030,Z2030⟩,⟨Z2981,(R Z7165 u108 108),Z2981,Z2981⟩,⟨(R Z4000 u72 72),Z7757,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨Z281,Z4364,Z281,Z281⟩,⟨Z1310,(R Z5338 u90 90),Z1310,Z1310⟩,⟨Z2326,(R Z6635 u108 108),Z2326,Z2326⟩,⟨(R u127 Z3249 127),Z7352,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4664,Z618,Z618⟩,⟨Z1511,(R Z5563 u90 90),Z1511,Z1511⟩,⟨(R u113 Z2569 113),Z6965,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3540,(R (R Z7539 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4881 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1856 100),Z5825,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 Z2814 63),(R (R Z7089 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3773,Z7651,Z3773,Z3773⟩⟩,⟨⟨Z1095,Z5167,Z1095,Z1095⟩,⟨Z2112,Z6166,Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R (R Z7204 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z4048 u72 72) u126 126),(R Z7798 u108 108),(R (R Z4048 u72 72) u126 126),(R (R Z4048 u72 72) u126 126)⟩⟩⟩,⟨⟨⟨(R Z375 u4 4),(R Z4414 u90 90),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1392,Z5405,Z1392,Z1392⟩,⟨(R u38 Z2366 38),Z6884,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3273 63),(R Z7448 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,(R Z4730 u126 126),Z671,Z671⟩,⟨(R (R Z1549 u90 90) u126 126),Z5591,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2610 49),(R Z6996 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R (R Z7556 u24 24) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z922,(R (R Z5059 u84 84) u90 90),Z922,Z922⟩,⟨(R u38 Z1929 38),Z5860,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2871,Z7107,Z2871,Z2871⟩,⟨Z3848,Z7695,Z3848,Z3848⟩⟩,⟨⟨Z1127,(R (R Z5207 u84 84) u126 126),Z1127,Z1127⟩,⟨Z2141,(R (R Z6366 u24 24) u88 88),Z2141,Z2141⟩,⟨Z3091,Z7221,Z3091,Z3091⟩,⟨Z4170,(R Z7836 u108 108),Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4258 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1274,(R Z5256 u84 84),Z1274,Z1274⟩,⟨Z2179,(R Z6430 u108 108),Z2179,Z2179⟩,⟨(R u63 Z3127 63),Z7269,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨Z1469,Z5491,Z1469,Z1469⟩,⟨(R u49 Z2524 49),Z6914,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,(R (R Z7509 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z718 u80 80),(R Z4793 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5699,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2706 49),Z7026,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R Z7583 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z1025,Z5099,Z1025,Z1025⟩,⟨Z1998,Z6078,Z1998,Z1998⟩,⟨(R u113 Z2943 113),Z7149,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3886,Z7740,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4316 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,(R (R Z5306 u84 84) u126 126),Z1297,Z1297⟩,⟨(R Z2241 u111 111),Z6563,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3202,(R (R Z7311 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z531 15),Z4622,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,(R Z5530 u90 90),Z1497,Z1497⟩,⟨Z2541,(R (R Z6951 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3495,(R (R Z7525 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4848 u72 72) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1787 u36 36),(R Z5742 u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2768,(R (R Z7054 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3729,(R Z7613 u108 108),Z3729,Z3729⟩⟩,⟨⟨Z1072,Z5131,Z1072,Z1072⟩,⟨(R u38 Z2046 38),Z6131,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2989,Z7171,Z2989,Z2989⟩,⟨(R Z4008 u72 72),(R Z7762 u108 108),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R Z4372 u90 90),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1361,Z5352,Z1361,Z1361⟩,⟨(R Z2343 u111 111),(R Z6654 u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3254 127),Z7363,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4676,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1515,(R Z5569 u90 90),Z1515,Z1515⟩,⟨(R u113 Z2573 113),Z6983,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3563,(R (R Z7543 u24 24) u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5831 u126 126),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u63 Z2826 63),(R (R Z7093 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3797,Z7671,Z3797,Z3797⟩⟩,⟨⟨Z1108,(R Z5177 u126 126),Z1108,Z1108⟩,⟨Z2122,(R (R Z6238 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R (R Z7208 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4130,Z7806,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u24 24),Z4422,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1396,Z5410,Z1396,Z1396⟩,⟨(R u112 Z2375 112),Z6892,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7489 u24 24) u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z689,(R (R Z4754 u72 72) u90 90),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5606,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z7000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z935,(R Z5066 u84 84),Z935,Z935⟩,⟨(R u38 Z1933 38),(R Z5872 u126 126),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2884 u24 24),Z7122,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3860,(R Z7707 u108 108),Z3860,Z3860⟩⟩,⟨⟨Z1142,(R Z5220 u84 84),Z1142,Z1142⟩,⟨Z2146,(R (R Z6373 u24 24) u88 88),Z2146,Z2146⟩,⟨Z3096,Z7227,Z3096,Z3096⟩,⟨Z4184,(R Z7844 u108 108),Z4184,Z4184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4202 u84 84),Z7851,(R u1 Z9 1)⟩,⟨Z1171,(R (R Z5227 u84 84) u90 90),Z1171,Z1171⟩,⟨Z2151,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2151,Z2151⟩,⟨Z3108,Z7249,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z426 1),Z4450,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,(R Z5420 u90 90),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6899,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z695,(R (R Z4768 u72 72) u84 84),Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5651 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z7009,Z2665,Z2665⟩,⟨Z3620,(R (R Z7565 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5074 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u38 Z1938 38),Z6042,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2908 u88 88),Z7131,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3868,Z7722,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4282,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1285 u90 90),(R Z5266 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2184 u108 108),Z6490,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7286 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4524,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1480,(R Z5507 u126 126),Z1480,Z1480⟩,⟨(R u113 Z2529 113),Z6931,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R (R Z7514 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R Z4811 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5725,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z7036,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3682,Z7591,Z3682,Z3682⟩⟩,⟨⟨Z1046,(R Z5104 u90 90),Z1046,Z1046⟩,⟨Z2013,Z6087,Z2013,Z2013⟩,⟨(R u113 Z2955 113),Z7157,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R (R Z3982 u72 72) u84 84),Z7745,(R (R Z3982 u72 72) u84 84),(R (R Z3982 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨Z247,Z4342,Z247,Z247⟩,⟨Z1302,Z5320,Z1302,Z1302⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6603,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3235 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4640,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R Z5537 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2546 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3510,(R (R Z7530 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z760 15),(R Z4856 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R Z5751 u126 126),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z7082 u24 24) u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3741,(R Z7626 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z1082,Z5141,Z1082,Z1082⟩,⟨Z2084,Z6147,Z2084,Z2084⟩,⟨(R Z3012 u126 126),Z7187,(R Z3012 u126 126),(R Z3012 u126 126)⟩,⟨(R Z4030 u72 72),Z7768,(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4396 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,Z5367,Z1371,Z1371⟩,⟨(R u38 Z2353 38),(R Z6675 u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7404 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4700,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,(R (R Z5576 u90 90) u126 126),Z1520,Z1520⟩,⟨Z2593,Z6989,Z2593,Z2593⟩,⟨Z3577,(R (R Z7548 u24 24) u88 88),Z3577,Z3577⟩⟩,⟨⟨Z887,(R Z4892 u72 72),Z887,Z887⟩,⟨(R Z1919 u102 102),Z5844,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),Z7098,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3829,Z7687,Z3829,Z3829⟩⟩,⟨⟨Z1120,(R Z5195 u84 84),Z1120,Z1120⟩,⟨Z2134,(R Z6331 u108 108),Z2134,Z2134⟩,⟨(R u127 Z3061 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4144,Z7813,Z4144,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4228 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5234 u84 84) u90 90) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,(R (R Z6398 u24 24) u88 88),Z2156,Z2156⟩,⟨(R Z3118 u108 108),Z7254,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4466 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1426 76),Z5436,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),Z6906,(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112)⟩,⟨Z3345,(R (R Z7501 u24 24) u88 88),Z3345,Z3345⟩⟩,⟨⟨Z705,(R (R Z4777 u72 72) u84 84),Z705,Z705⟩,⟨(R Z1628 u24 24),Z5660,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2672 u36 36),Z7014,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3639,Z7569,Z3639,Z3639⟩⟩,⟨⟨Z972,Z5081,Z972,Z972⟩,⟨(R u38 Z1942 38),Z6054,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2914 49),Z7135,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3876,(R Z7726 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4290,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1290,(R (R Z5291 u84 84) u126 126),Z1290,Z1290⟩,⟨Z2191,Z6535,Z2191,Z2191⟩,⟨Z3189,(R (R Z7293 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u76 Z486 76),Z4536,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1490,(R Z5514 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2533 113),Z6940,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R (R Z7518 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4819 u72 72) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5731 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z7041,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,Z7597,Z3697,Z3697⟩⟩,⟨⟨Z1053,(R Z5110 u90 90),Z1053,Z1053⟩,⟨(R Z2027 u111 111),Z6098,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2976,Z7162,Z2976,Z2976⟩,⟨(R (R Z3994 u72 72) u90 90),Z7752,(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4350,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1306,(R Z5333 u90 90),Z1306,Z1306⟩,⟨Z2317,Z6622,Z2317,Z2317⟩,⟨(R u63 Z3241 63),Z7332,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4652,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1507,(R Z5559 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2550 49),Z6960,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3533,(R (R Z7536 u24 24) u88 88),Z3533,Z3533⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4877 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1850 100),Z5821,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z7086 u24 24) u88 88),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3763,Z7642,Z3763,Z3763⟩⟩,⟨⟨Z1086,(R Z5147 u126 126),Z1086,Z1086⟩,⟨Z2108,Z6155,Z2108,Z2108⟩,⟨(R (R Z3016 u90 90) u126 126),Z7200,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩,⟨(R Z4042 u72 72),Z7775,(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),(R Z4404 u90 90),(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨Z1388,Z5400,Z1388,Z1388⟩,⟨(R u38 Z2357 38),Z6691,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3268 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4724,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1540,(R Z5584 u90 90),Z1540,Z1540⟩,⟨(R u49 Z2597 49),Z6993,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3591,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z4902 u72 72) u126 126),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u38 Z1925 38),(R Z5852 u126 126),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2859,(R Z7102 u108 108),Z2859,Z2859⟩,⟨Z3841,Z7691,Z3841,Z3841⟩⟩,⟨⟨(R Z1124 u88 88),(R Z5203 u84 84),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2138,(R (R Z6358 u24 24) u88 88),Z2138,Z2138⟩,⟨Z3085,Z7217,Z3085,Z3085⟩,⟨Z4160,Z7832,Z4160,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4250 u84 84) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1259,(R (R Z5246 u84 84) u126 126),Z1259,Z1259⟩,⟨Z2170,Z6411,Z2170,Z2170⟩,⟨(R Z3122 u108 108),Z7266,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4488,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z5481,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6910,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R (R Z7505 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z715,(R Z4784 u72 72),Z715,Z715⟩,⟨Z1645,Z5690,Z1645,Z1645⟩,⟨(R u100 Z2690 100),Z7021,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3645,Z7578,Z3645,Z3645⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z5086,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R u38 Z1950 38),Z6063,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2932 49),Z7146,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3881,Z7735,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4310 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1294,(R Z5300 u84 84),Z1294,Z1294⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6551 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3199,(R (R Z7308 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4548,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1494,(R Z5525 u90 90),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R (R Z7522 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4824 u72 72) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1763 u66 66) u102 102),(R Z5737 u126 126),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨Z2755,(R Z7048 u108 108),Z2755,Z2755⟩,⟨Z3706,Z7606,Z3706,Z3706⟩⟩,⟨⟨Z1069,Z5116,Z1069,Z1069⟩,⟨(R u38 Z2033 38),Z6118,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2984,(R Z7166 u108 108),Z2984,Z2984⟩,⟨(R Z4002 u72 72),Z7758,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z4366 u126 126),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1311,(R (R Z5339 u90 90) u126 126),Z1311,Z1311⟩,⟨Z2329,Z6639,Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R Z7357 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4668,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1512,(R Z5564 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2570 113),Z6973,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,(R (R Z7540 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4882 u72 72) u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 (R u68 Z1857 68) 100),(R Z5827 u126 126),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u63 Z2815 63),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3774,Z7652,Z3774,Z3774⟩⟩,⟨⟨Z1096,Z5169,Z1096,Z1096⟩,⟨Z2113,(R (R Z6178 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R (R Z7205 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4122 u84 84),Z7801,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z376 u4 4) u24 24),(R Z4416 u90 90),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1393,Z5406,Z1393,Z1393⟩,⟨Z2367,Z6885,Z2367,Z2367⟩,⟨(R u127 Z3295 127),Z7450,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z676,(R Z4732 u126 126),Z676,Z676⟩,⟨(R (R Z1551 u90 90) u126 126),Z5600,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2624 113),Z6997,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3596,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z925,(R Z5061 u84 84),Z925,Z925⟩,⟨(R u38 Z1930 38),(R Z5861 u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2880,(R Z7113 u108 108),Z2880,Z2880⟩,⟨Z3854,Z7696,Z3854,Z3854⟩⟩,⟨⟨(R Z1128 u88 88),(R Z5214 u84 84),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2142,(R (R Z6367 u24 24) u88 88),Z2142,Z2142⟩,⟨Z3093,(R Z7222 u108 108),Z3093,Z3093⟩,⟨Z4172,Z7839,Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4260 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1277,(R (R Z5257 u84 84) u126 126),Z1277,Z1277⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨(R u63 Z3128 63),Z7270,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z465,Z4504,Z465,Z465⟩,⟨Z1470,Z5492,Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6915,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R (R Z7510 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z719 u80 80),(R Z4796 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1659,Z5700,Z1659,Z1659⟩,⟨(R u49 Z2707 49),(R Z7029 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,Z7586,Z3665,Z3665⟩⟩,⟨⟨Z1031,Z5100,Z1031,Z1031⟩,⟨Z2001,Z6079,Z2001,Z2001⟩,⟨(R u113 Z2946 113),Z7150,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z3919 u90 90),Z7741,(R Z3919 u90 90),(R Z3919 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4318,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,(R Z5310 u84 84),Z1298,Z1298⟩,⟨Z2245,Z6566,Z2245,Z2245⟩,⟨Z3203,(R (R Z7313 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4624,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1499,(R (R Z5531 u90 90) u126 126),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z751 79),(R Z4851 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),Z5744,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2769 38),Z7057,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3733,Z7614,Z3733,Z3733⟩⟩,⟨⟨Z1074,Z5135,Z1074,Z1074⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6135,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z2990,Z7172,Z2990,Z2990⟩,⟨(R Z4018 u72 72),Z7764,(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u102 102),(R Z4374 u90 90),(R (R (R Z299 u66 66) u72 72) u102 102),(R (R (R Z299 u66 66) u72 72) u102 102)⟩,⟨Z1364,Z5356,Z1364,Z1364⟩,⟨(R Z2344 u111 111),(R Z6655 u108 108),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3256 127),(R Z7372 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4684,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1516,(R Z5570 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2574 113),Z6984,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3566,(R (R Z7544 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z864,(R Z4887 u72 72),Z864,Z864⟩,⟨Z1871,Z5835,Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R (R Z7094 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3799,Z7677,Z3799,Z3799⟩⟩,⟨⟨Z1110,Z5178,Z1110,Z1110⟩,⟨Z2125,(R (R Z6239 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z4134 u90 90),Z7807,(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨Z406,Z4424,Z406,Z406⟩,⟨Z1398,Z5415,Z1398,Z1398⟩,⟨(R u112 Z2378 112),Z6893,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3299 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z690,(R Z4757 u72 72),Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5607 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z7001,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R (R Z7561 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z940,(R Z5068 u84 84),Z940,Z940⟩,⟨(R u38 Z1934 38),Z6030,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2885 u24 24),(R Z7123 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3861,Z7709,Z3861,Z3861⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5221 u84 84) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2147,(R (R Z6374 u24 24) u88 88),Z2147,Z2147⟩,⟨Z3097,Z7237,Z3097,Z3097⟩,⟨(R Z4186 u126 126),(R Z7845 u108 108),(R Z4186 u126 126),(R Z4186 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4206 u84 84),Z7852,(R u1 Z12 1)⟩,⟨(R Z1176 u88 88),(R (R Z5228 u84 84) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2152,(R (R Z6390 u24 24) u88 88),Z2152,Z2152⟩,⟨Z3110,Z7251,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z434 65),Z4452,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5424 u90 90),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6900,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R (R Z7498 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z696,(R (R (R Z4770 u72 72) u84 84) u90 90),Z696,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5655,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),Z7010,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3632,(R (R Z7566 u24 24) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5075,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u38 Z1939 38),(R (R Z6046 u24 24) u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2909 u88 88),(R Z7132 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3873,(R Z7723 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4284,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R Z1286 u90 90),(R (R Z5267 u84 84) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2186 u108 108),Z6495,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3166 127),Z7288,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4528,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1481,(R Z5508 u126 126),Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,(R (R Z7515 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4812 u72 72) u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5727,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z7037,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,Z7593,Z3684,Z3684⟩⟩,⟨⟨Z1048,(R Z5107 u90 90),Z1048,Z1048⟩,⟨Z2022,Z6091,Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z7158 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z3986 u72 72),Z7746,(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨Z249,Z4344,Z249,Z249⟩,⟨Z1303,(R Z5328 u90 90),Z1303,Z1303⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z6607,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3237 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4644,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R Z5539 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3515,(R (R Z7531 u24 24) u88 88),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z761 15),(R Z4857 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1817 u67 67),(R Z5752 u126 126),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2801 u126 126),(R (R Z7083 u24 24) u88 88),(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3742,Z7631,Z3742,Z3742⟩⟩,⟨⟨Z1083,Z5143,Z1083,Z1083⟩,⟨Z2104,(R Z6150 u108 108),Z2104,Z2104⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z7188 u24 24) u88 88),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,⟨(R Z4032 u72 72),Z7769,(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4398 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z5370,Z1375,Z1375⟩,⟨Z2354,(R Z6679 u108 108),Z2354,Z2354⟩,⟨Z3264,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z648 79),Z4704,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1528,(R Z5578 u90 90),Z1528,Z1528⟩,⟨Z2594,Z6990,Z2594,Z2594⟩,⟨Z3578,(R (R Z7549 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨Z888,(R (R Z4893 u72 72) u126 126),Z888,Z888⟩,⟨(R Z1920 u102 102),Z5845,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),Z7099,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3830,Z7688,Z3830,Z3830⟩⟩,⟨⟨Z1121,(R Z5196 u84 84),Z1121,Z1121⟩,⟨Z2135,Z6346,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4146,Z7817,Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4234 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,(R Z5236 u84 84),Z1235,Z1235⟩,⟨Z2167,(R (R Z6399 u24 24) u88 88),Z2167,Z2167⟩,⟨Z3119,Z7255,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z446 65),(R Z4468 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1430 76),Z5447,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),Z6907,(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112)⟩,⟨Z3392,(R (R Z7502 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z706,(R (R Z4781 u72 72) u84 84),Z706,Z706⟩,⟨Z1629,Z5661,Z1629,Z1629⟩,⟨(R Z2673 u36 36),Z7015,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3641,Z7570,Z3641,Z3641⟩⟩,⟨⟨Z974,Z5082,Z974,Z974⟩,⟨(R u38 Z1943 38),Z6055,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2920 49),Z7136,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3878,Z7729,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4294,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,(R Z5295 u84 84),Z1291,Z1291⟩,⟨Z2193,Z6539,Z2193,Z2193⟩,⟨Z3194,Z7296,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z489 76),Z4542,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1491,(R (R Z5520 u90 90) u126 126),Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z6944,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R (R Z7519 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4820 u72 72) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z7042,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3699,Z7598,Z3699,Z3699⟩⟩,⟨⟨Z1057,(R Z5112 u90 90),Z1057,Z1057⟩,⟨(R Z2028 u111 111),Z6110,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2977,(R Z7163 u108 108),Z2977,Z2977⟩,⟨(R (R Z3996 u72 72) u90 90),(R Z7754 u108 108),(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4358,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1307,(R Z5335 u90 90),Z1307,Z1307⟩,⟨Z2318,Z6623,Z2318,Z2318⟩,⟨(R u63 Z3247 63),Z7345,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4654,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1509,(R Z5560 u90 90),Z1509,Z1509⟩,⟨(R u49 Z2551 49),Z6961,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3534,(R (R Z7537 u24 24) u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4878 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 (R u68 Z1851 68) 100),(R Z5822 u126 126),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R Z7087 u24 24) u88 88),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3765,Z7643,Z3765,Z3765⟩⟩,⟨⟨Z1093,Z5165,Z1093,Z1093⟩,⟨Z2109,Z6158,Z2109,Z2109⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z7202 u24 24) u88 88),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩,⟨(R Z4044 u72 72),Z7779,(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨Z357,(R Z4410 u90 90),Z357,Z357⟩,⟨Z1389,Z5401,Z1389,Z1389⟩,⟨Z2358,Z6695,Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z7442,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4726 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1547 u90 90),(R (R Z5585 u90 90) u126 126),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2598 49),Z6994,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,(R (R Z7554 u24 24) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z4903 u72 72) u126 126),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u38 Z1927 38),Z5854,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2860,Z7104,Z2860,Z2860⟩,⟨Z3842,(R Z7692 u108 108),Z3842,Z3842⟩⟩,⟨⟨(R Z1125 u88 88),(R Z5205 u84 84),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2139,(R (R Z6362 u24 24) u88 88),Z2139,Z2139⟩,⟨Z3086,Z7218,Z3086,Z3086⟩,⟨Z4164,(R Z7833 u108 108),Z4164,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4252 u84 84) u126 126),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1260,(R Z5251 u84 84),Z1260,Z1260⟩,⟨Z2171,Z6418,Z2171,Z2171⟩,⟨(R Z3123 u108 108),(R Z7267 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4492,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R Z5487 u126 126),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z6911,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R (R Z7506 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z716,(R (R Z4785 u72 72) u90 90),Z716,Z716⟩,⟨(R Z1655 u80 80),Z5691,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2695 u84 84),(R Z7022 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3647,Z7580,Z3647,Z3647⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R Z5087 u126 126),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z1977,Z6070,Z1977,Z1977⟩,⟨Z2935,(R Z7147 u108 108),Z2935,Z2935⟩,⟨Z3884,(R Z7736 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4312 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1295,(R Z5304 u84 84),Z1295,Z1295⟩,⟨(R (R Z2238 u108 108) u111 111),Z6555,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3200,(R (R Z7309 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z512,(R Z4550 u126 126),Z512,Z512⟩,⟨Z1495,(R Z5527 u90 90),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R (R Z7523 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4825 u72 72) u90 90) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨Z2764,Z7050,Z2764,Z2764⟩,⟨Z3725,Z7609,Z3725,Z3725⟩⟩,⟨⟨Z1070,(R Z5126 u126 126),Z1070,Z1070⟩,⟨(R u38 Z2034 38),Z6122,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2986,Z7168,Z2986,Z2986⟩,⟨(R Z4004 u72 72),(R Z7759 u108 108),(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R Z4368 u126 126),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1341,Z5345,Z1341,Z1341⟩,⟨Z2330,Z6643,Z2330,Z2330⟩,⟨(R u127 Z3252 127),Z7359,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4670 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1513,(R (R Z5565 u90 90) u126 126),Z1513,Z1513⟩,⟨(R u113 Z2571 113),Z6976,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3560,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4883 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z5829,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u63 Z2823 63),(R (R Z7091 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3793,Z7658,Z3793,Z3793⟩⟩,⟨⟨(R Z1102 u24 24),(R Z5171 u126 126),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2115,Z6190,Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R (R Z7206 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4124 u84 84),Z7802,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R Z377 u24 24),(R (R Z4418 u90 90) u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,(R Z5407 u126 126),Z1394,Z1394⟩,⟨(R u38 Z2368 38),(R (R Z6887 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7454,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z682,(R (R Z4751 u72 72) u84 84),Z682,Z682⟩,⟨(R (R Z1552 u90 90) u126 126),Z5603,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2632 113),Z6998,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z926,(R Z5062 u84 84),Z926,Z926⟩,⟨(R u38 Z1931 38),(R Z5867 u126 126),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2882 u24 24),Z7117,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3858,Z7697,Z3858,Z3858⟩⟩,⟨⟨Z1129,(R Z5215 u84 84),Z1129,Z1129⟩,⟨Z2144,(R (R Z6370 u24 24) u88 88),Z2144,Z2144⟩,⟨Z3094,Z7224,Z3094,Z3094⟩,⟨Z4178,Z7841,Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4262,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1280,(R Z5260 u84 84),Z1280,Z1280⟩,⟨Z2181,Z6442,Z2181,Z2181⟩,⟨(R u63 Z3140 63),Z7271,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,Z4508,Z478,Z478⟩,⟨Z1471,(R Z5493 u126 126),Z1471,Z1471⟩,⟨(R u113 Z2526 113),Z6916,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R (R Z7511 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4798 u72 72) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5701 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7030 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,Z7587,Z3672,Z3672⟩⟩,⟨⟨Z1032,(R Z5101 u126 126),Z1032,Z1032⟩,⟨Z2002,(R Z6082 u108 108),Z2002,Z2002⟩,⟨(R u113 Z2947 113),Z7151,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3963,Z7742,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4322,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1299,(R (R Z5311 u84 84) u126 126),Z1299,Z1299⟩,⟨(R (R Z2263 u36 36) u48 48),Z6579,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3232 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4628,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,(R Z5534 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R (R Z7527 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z752 79),(R Z4852 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),Z5745,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2773 38),Z7060,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3735,Z7615,Z3735,Z3735⟩⟩,⟨⟨Z1075,Z5136,Z1075,Z1075⟩,⟨(R u112 Z2064 112),Z6138,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R (R Z7174 u24 24) u88 88),Z2991,Z2991⟩,⟨(R Z4020 u72 72),Z7765,(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨Z300,(R Z4376 u90 90),Z300,Z300⟩,⟨Z1366,Z5360,Z1366,Z1366⟩,⟨(R Z2345 u111 111),Z6663,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3257 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4688,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1517,(R (R Z5571 u90 90) u126 126),Z1517,Z1517⟩,⟨(R u113 Z2575 113),Z6985,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R (R Z7545 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z875,(R (R Z4888 u72 72) u126 126),Z875,Z875⟩,⟨(R u38 Z1873 38),(R Z5836 u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2841 127),Z7095,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3823,(R Z7678 u108 108),Z3823,Z3823⟩⟩,⟨⟨Z1111,(R Z5192 u126 126),Z1111,Z1111⟩,⟨Z2130,(R (R Z6294 u24 24) u88 88),Z2130,Z2130⟩,⟨(R u127 Z3051 127),(R (R (R Z7210 u24 24) u88 88) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z4136 u90 90),(R Z7808 u108 108),(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4426,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R Z5416 u126 126),Z1399,Z1399⟩,⟨Z2381,Z6895,Z2381,Z2381⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7491 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z692,(R Z4760 u72 72),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5631 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z7003,Z2645,Z2645⟩,⟨Z3617,(R (R Z7562 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨Z941,(R Z5070 u84 84),Z941,Z941⟩,⟨(R u38 Z1935 38),Z6031,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2897,Z7127,Z2897,Z2897⟩,⟨Z3862,Z7710,Z3862,Z3862⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5222 u84 84) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2148,(R (R Z6375 u24 24) u88 88),Z2148,Z2148⟩,⟨Z3099,Z7241,Z3099,Z3099⟩,⟨(R Z4188 u126 126),(R Z7846 u108 108),(R Z4188 u126 126),(R Z4188 u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26849 ok26849)
