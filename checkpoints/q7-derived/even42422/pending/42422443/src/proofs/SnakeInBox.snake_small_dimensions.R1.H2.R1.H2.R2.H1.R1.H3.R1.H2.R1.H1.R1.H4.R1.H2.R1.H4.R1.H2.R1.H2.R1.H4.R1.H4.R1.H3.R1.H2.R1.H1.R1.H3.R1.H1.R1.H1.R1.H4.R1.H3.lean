import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s36512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 891820483057057840) (lf 57349)) (node (lf 1826971) (lf 1080958476085461016) (lf 1826971) (lf 1826971)) (node (lf 116561454579844) (lf 131955220676686) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852564549) (lf 990896933328093234) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 3408193) (lf 8707809073069113884752) (lf 756683911430455428)) (node (lf 1400875) (lf 8855220867485170778140) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 860285394489851912) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399415980) (lf 1004417079669555274) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 44533509398537) (lf 3178857) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288702993) (lf 94562832252972) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785989) (lf 1099000914021089292) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676557187077582389300) (lf 1098953083654111240) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10330320810210796666888) (lf 8855193839290336739344) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 123151745351732) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 1099000915765919782) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 7231970434992514236436) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1089541) (lf 3375377) (lf 990906273405468720) (lf 1089541)) (node (lf 794657) (lf 136347495333912) (lf 794657) (lf 794657)) (node (lf 44535120453701) (lf 136354072559706) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1004417078730031164) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3342663) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204810) (lf 9297996768450533867548) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131956429430990) (lf 1004423672310235144) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040714415) (lf 1062963868517261392) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 136350985551916) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 891794096455729172) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 8707754990291166740488) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 9664102416) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 1135023662652096564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 990896932791222314) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 9002947938064399990804) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1613957) (lf 3359007) (lf 9003056040948131495986) (lf 1613957)) (node (lf 88859811120685952419553314) (lf 123151745351704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291233317385788735498) (lf 8855401042256591503444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465768) (lf 1004413780731969604) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 95117487743109) (lf 3342673) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234445) (lf 783718698971414568) (lf 11611234445) (lf 11611234445)) (node (lf 102158438020456222074355730) (lf 765688908842614796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303419347153) (lf 1062977062656868447) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 7852236853) (lf 8855256906177794457646) (lf 7852236853) (lf 7852236853)) (node (lf 15034138836) (lf 1098959680724262932) (lf 15034138836) (lf 15034138836)) (node (lf 136905775554793) (lf 891789696731316236) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88521223348365) (lf 136349106503696) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399599773) (lf 138550679928886) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843297) (lf 122608700391472) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 882798990016774186) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 9003002003250161090620) (lf 7305658333200028598407)) (node (lf 1384489) (lf 1080980466318344216) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 127556167467103) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 909835982755938374) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745239183) (lf 3277149) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971431) (lf 1080956277062434856) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 909804096918732812) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 7305577260705321746440) (lf 16846332147) (lf 16846332147))) (node (node (lf 954848892909928580) (lf 589859) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120623157) (lf 954863182198259764) (lf 8120623157) (lf 8120623157)) (node (lf 138003407855771) (lf 909818390569893926) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 8707908114877520871436) (lf 16846315739) (lf 16846315739))) (node (node (lf 270363) (lf 774711497837576216) (lf 270363) (lf 270363)) (node (lf 581699) (lf 14227767368) (lf 581699) (lf 581699)) (node (lf 942183) (lf 127550328922160) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 882803388063301680) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 1044942872669356080) (lf 90119)) (node (lf 1564815) (lf 1008901980485435416) (lf 1564815) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 119860995244116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 1044932977064927282) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3522881) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 10469408796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750363153) (lf 882810539452432392) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 1044946177043005514) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 3309929) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583703081) (lf 1135001672419278892) (lf 7583703081) (lf 7583703081)) (node (lf 117112149942421) (lf 860280997248581652) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187076642734132) (lf 7674692286165279014920) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3959644179) (lf 8855211853688846254096) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 14227767348) (lf 103916399648939) (lf 103916399648939)) (node (lf 105181121531399715726983196) (lf 860285396771553322) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067180221) (lf 8117414150532183326740) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3490065) (lf 990907372917112880) (lf 1409392645)) (node (lf 123156108116112) (lf 12214255640) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535120453641) (lf 138553498501216) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 1044938474623066172) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 3260747) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 116558702215196) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 1062954524547579912) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695761) (lf 1044957723190165586) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3178869) (lf 5570453523) (lf 5570453523)) (node (lf 102266796662930) (lf 8043735273822407524396) (lf 102266796662930) (lf 102266796662930)) (node (lf 14430134423) (lf 936830092729516052) (lf 14430134423) (lf 14430134423)) (node (lf 16712130775) (lf 8707908112678497615880) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 8855256889685120040976) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124061) (lf 1135039055815114804) (lf 4094124061) (lf 4094124061)) (node (lf 1135030266232520860) (lf 1044957720505810986) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9335178535360133824700) (lf 9003056024455457079316) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 8117450201319434911804) (lf 2617319431)) (node (lf 96218610196615) (lf 14227767320) (lf 96218610196615) (lf 96218610196615)) (node (lf 129207314768011) (lf 8855446081551400173658) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925227) (lf 1004418178778546244) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 3277139) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125901) (lf 92363808997416) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361361107) (lf 122604942131212) (lf 133605361361107) (lf 133605361361107)) (node (lf 1085498367919587536) (lf 1099005867393450088) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 119858445107246) (lf 1499191) (lf 1499191)) (node (lf 16644833492) (lf 105014500917286) (lf 16644833492) (lf 16644833492)) (node (lf 17249018101) (lf 1044912086343614476) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506840682637) (lf 8855401004873196158992) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916332482716) (lf 9150539923744552026166) (lf 103916332482716) (lf 103916332482716)) (node (lf 12987084341976450596896) (lf 111057050353712) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056439) (lf 1062942977795948586) (lf 2056439) (lf 2056439)))) (node (node (node (lf 40133852274697) (lf 3195187) (lf 8707755023276515573828) (lf 40133852274697)) (node (lf 2751782921) (lf 1117024657037197336) (lf 2751782921) (lf 2751782921)) (node (lf 113813078204559) (lf 1004379691844468744) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 1004418178912763974) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 3375457) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260774) (lf 131952670539816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 945832893937762316) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 6936741458422261956616) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 783705503086870544) (lf 5838921751) (lf 5838921751)) (node (lf 3691323417) (lf 1080963973643681844) (lf 3691323417) (lf 3691323417)) (node (lf 9224371956933029675162) (lf 1004418176765280294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 6936741465019331723284) (lf 16846119099) (lf 16846119099))) (node (node (lf 778267) (lf 92363808899096) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 16107044936) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 134153237332016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 1044932977064558640) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 945864778902454320) (lf 1106053)) (node (lf 2214830097) (lf 102258474123288) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 138552693194836) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1099000916571226162) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033385995) (lf 3227973) (lf 5033385995) (lf 5033385995)) (node (lf 129204361732267) (lf 1080949679992504348) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644407632502259728) (lf 891787499385962504) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194347) (lf 1062972121162809418) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 3244397) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 837764093523214380) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 122605479002132) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028053) (lf 7305793433487435923464) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550643867) (lf 95667175669776) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 16107044916) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890978005) (lf 1004410480452206634) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224719037) (lf 7305793440084505690132) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 1098999263142838320) (lf 10000343173)) (node (lf 11611218053) (lf 1008906378532012056) (lf 11611218053) (lf 11611218053)) (node (lf 57729259970569) (lf 8043735292514105196622) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 1098983325056270396) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 80999653353768227677749252) (lf 3440975) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 136349911810076) (lf 59926403964941) (lf 59926403964941)) (node (lf 63227757764691) (lf 1099000913752653832) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279995991999184944) (lf 1099000918718709842) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376620322962) (lf 9298140892434703007788) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 118211661586583) (lf 990873288258060308) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 9002677717688710758412) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 927820693310603280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 954863182198407222) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 1099000916034355242) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 882796790993518630) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 8560181066288524214332) (lf 10134560903)) (node (lf 127004935774343) (lf 16107044888) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053962173196812426) (lf 105012488036360) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 1044942872669577284) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 1080956277062271016) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410953375891) (lf 846753702135431180) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 630578717843881992) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 1080943082922860560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855784546461073558) (lf 138550143057966) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961242) (lf 860290894061338662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 7305757406889440149516) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730837) (lf 85765396856856) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150084252) (lf 1135009369000837178) (lf 138551150084252) (lf 138551150084252)) (node (lf 141302345474257) (lf 122609505796144) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023663) (lf 7674692304856976687146) (lf 2023663) (lf 2023663)))) (node (node (node (lf 79791760605864921497911300) (lf 3178809) (lf 8707809066472044118084) (lf 79791760605864921497911300)) (node (lf 7046832169) (lf 774704901304713244) (lf 7046832169) (lf 7046832169)) (node (lf 8191291231262545068174) (lf 860278797419986952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314407980) (lf 1044943972181205062) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 9150666016837537234984) (lf 3288719405) (lf 3288719405)) (node (lf 51132995510293) (lf 1044940126306500620) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 846751500763267080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 954842291477086224) (lf 14429642887) (lf 14429642887)) (node (lf 991285) (lf 12482723892) (lf 991285) (lf 991285)) (node (lf 53332555817045) (lf 1044940128051331110) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019293) (lf 891794094777827348) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319067) (lf 1008898681950502936) (lf 1319067) (lf 1319067)) (node (lf 11953940565910847266882) (lf 963886874261880904) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990891) (lf 1004406082942500914) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 891816085010481200) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1098987168514752560) (lf 1204359)) (node (lf 270361) (lf 116553870114840) (lf 270361) (lf 270361)) (node (lf 963883583311200390) (lf 136353804124246) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 891817742196850748) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 837755297430192156) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353743) (lf 1004417075240370184) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 990906273606893648) (lf 16040943823) (lf 16040943823))) (node (node (lf 936828446616682632) (lf 3285391) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 63225878437907) (lf 1080958476085690412) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510330671253) (lf 1004406080929234964) (lf 121510330671253) (lf 121510330671253)) (node (lf 138554908754132) (lf 8707745983091911983112) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 12550627467) (lf 8855220860888101011472) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1008919572671742004) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733455517) (lf 909820589593149482) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 9002893894868871446548) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1155205) (lf 3375389) (lf 9002857882564526833714) (lf 1155205)) (node (lf 1409156) (lf 1135009369000722456) (lf 1409156) (lf 1409156)) (node (lf 12175328519692063694914) (lf 8265123242996786741326) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789404841) (lf 891820484734795844) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86321394720907) (lf 3211601) (lf 86321394720907) (lf 86321394720907)) (node (lf 59927477723149) (lf 6715389554328785485864) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 860278797688422412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107217) (lf 1062972122370768988) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 1080959575597154350) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711868629) (lf 1044957719029415956) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 6936741460621285212172) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 117657408552976) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107757) (lf 1116992771199664182) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 103360468844592) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 1044926379994775590) (lf 974943) (lf 974943)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 8560226102284798001212) (lf 13355835527)) (node (lf 1035927981531660455) (lf 1008919572671741976) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 100949364644900102929465358) (lf 105015306608690) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1062972120760156228) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723143) (lf 3490139) (lf 5301723143) (lf 5301723143)) (node (lf 25841409253391) (lf 9150404808059149271080) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043744303020015894674) (lf 1004410478438940684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896947) (lf 8559919828922833928200) (lf 7986896947) (lf 7986896947))) (node (node (lf 85771907383428) (lf 1080958476085461027) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 9150666020136072118318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 1004410480183771174) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 7305793435686459179020) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939732) (lf 981870486713761816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 499761) (lf 138550948364346) (lf 499761) (lf 499761)) (node (lf 843877) (lf 120959097602096) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 8560172049193664806954) (lf 1958079) (lf 1958079)))) (node (node (node (lf 92918464454791) (lf 3391803) (lf 9003056050843736145988) (lf 92918464454791)) (node (lf 15637749927) (lf 8043555121041219354652) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 765686709819359240) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 1062972120894373958) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175837705) (lf 3195235) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288719377) (lf 95669054717996) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 1062926485121916940) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867061) (lf 936823494652854280) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677910025) (lf 6346436645261274316816) (lf 1677910025) (lf 1677910025)) (node (lf 991273) (lf 589876) (lf 991273) (lf 991273)) (node (lf 51133398294557) (lf 1062940778773078054) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 990873288056373268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826977) (lf 94561490010136) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 116562057658446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 891817741525762098) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 990895278289027120) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 936856480001851440) (lf 90117)) (node (lf 1237135) (lf 95661001654296) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 136353267253326) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 990889780932476978) (lf 1892455) (lf 1892455))) (node (node (lf 92368171745412) (lf 3440961) (lf 8707854109065387671632) (lf 92368171745412)) (node (lf 32438747504683) (lf 819740897712701468) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750412305) (lf 1004400582565707784) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957302050988) (lf 945866978798223434) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 82209907429036952849072140) (lf 3211625) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7583703085) (lf 11543150636) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206611) (lf 860278798225293332) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582258228) (lf 9002812823478508863496) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1269787) (lf 6420241635954756255760) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446281258) (lf 131948912115764) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 68725718556701) (lf 105014769352746) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 7305757411287486660628) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 872488965) (lf 3408145) (lf 1044949469739221040) (lf 872488965)) (node (lf 10805813393) (lf 138546787024920) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 138553095848026) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 990896933999181884) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624369291) (lf 3162443) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422538) (lf 10469572636) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 123159329751184) (lf 1044940126038065160) (lf 123159329751184) (lf 123159329751184)) (node (lf 8855513644349823500462) (lf 990907373118521426) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 133603213631667) (lf 138550008840236) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248573974) (lf 1004411578487455764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 9002902895471056437256) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 1080943082922737680) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 1008926169741606964) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 1004423674591936554) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345131196) (lf 8117513229723985657876) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3473695) (lf 9003074055346641010738) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 136347495497752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 8265123246295321624660) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582760) (lf 936856481008582724) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 95118293082253) (lf 3162451) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218155) (lf 95668786282536) (lf 15906218155) (lf 15906218155)) (node (lf 120410953392339) (lf 1004396184787566604) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419314385) (lf 1062977070374420584) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852171285) (lf 11677532206) (lf 7852171285) (lf 7852171285)) (node (lf 136354475983060) (lf 1099000914557960212) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130805) (lf 909804095509233676) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914654638229) (lf 138548129792016) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021037) (lf 8043708257722201391158) (lf 139100906021037) (lf 139100906021037)) (node (lf 12986944728738600452128) (lf 108864469516336) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105583) (lf 936842186350526506) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1122313) (lf 3522863) (lf 8707908141265799938108) (lf 1122313)) (node (lf 3288670247) (lf 1008923970718318616) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967751) (lf 134153237332063) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 936857580520210502) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 3293533) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971407) (lf 1116985074618269736) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 1004413776973873164) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 8559955857719852957704) (lf 16443662547) (lf 16443662547))) (node (node (lf 116558702747780) (lf 1117005965339246659) (lf 116558702747780) (lf 116558702747780)) (node (lf 450601) (lf 963870381587218484) (lf 450601) (lf 450601)) (node (lf 138003407790235) (lf 1004413778718703654) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 6936723450620822208532) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 783718697226534936) (lf 270351) (lf 270351)) (node (lf 614467) (lf 14362001480) (lf 614467) (lf 614467)) (node (lf 843843) (lf 129755190755376) (lf 843843) (lf 843843)) (node (lf 1056893) (lf 891810587452260400) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 1062957271447273520) (lf 155655)) (node (lf 1826959) (lf 1080959575597105176) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1044957721042681906) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 954848888547082268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843385361) (lf 882780300131205128) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211023) (lf 1044946171204460618) (lf 7584211023) (lf 7584211023))) (node (node (lf 114908697059469) (lf 3342697) (lf 114908697059469) (lf 114908697059469)) (node (lf 62125695639569) (lf 6863008545114027376684) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470319253) (lf 1004396185324437524) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028083) (lf 8117414143935113560072) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107389979) (lf 783705503489703952) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 14362001460) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441861148) (lf 860290894329774122) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067049149) (lf 8560136008302017871892) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 1098993765584617520) (lf 4630618117)) (node (lf 319523) (lf 927841584031383576) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 136355548954736) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1044957721713770556) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 15944059559947) (lf 3293515) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416811) (lf 119857237147676) (lf 59926672416811) (lf 59926672416811)) (node (lf 131956429430928) (lf 1062924286098661384) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129722695729) (lf 1062964968028889170) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 3277173) (lf 10134659219) (lf 10134659219)) (node (lf 133053390700723) (lf 8265096202707324796972) (lf 133053390700723) (lf 133053390700723)) (node (lf 16577650887) (lf 1004417076045676564) (lf 16577650887) (lf 16577650887)) (node (lf 16712130743) (lf 9003056017858387312648) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 9150404794865009737744) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107771) (lf 102266795671606) (lf 8389107771) (lf 8389107771)) (node (lf 1135028616763703452) (lf 1062942977796333610) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872510601273245884) (lf 9003074038853966594068) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 8560172059089269456956) (lf 4764803079)) (node (lf 127005338443943) (lf 14362001432) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173398212802) (lf 9150593986731289870426) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742795) (lf 990899676537126980) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907479523466) (lf 3293523) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12684992653) (lf 11274715176) (lf 12684992653) (lf 12684992653)) (node (lf 120410819158163) (lf 801717705861644300) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837136) (lf 1099008064269221996) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405351) (lf 123156980039726) (lf 3691405351) (lf 3691405351)) (node (lf 1794139) (lf 91265840840742) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 1062926485121531916) (lf 16712114409) (lf 16712114409))) (node (node (lf 121508719763613) (lf 8855419019271705673744) (lf 121508719763613) (lf 121508719763613)) (node (lf 138551150198956) (lf 8265123229802647207990) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101305041) (lf 122609103093808) (lf 15101305041) (lf 15101305041)) (node (lf 2056431) (lf 9002812842170206535722) (lf 2056431) (lf 2056431)))) (node (node (node (lf 40134926016521) (lf 3309875) (lf 9002902928456405270596) (lf 40134926016521)) (node (lf 7046766631) (lf 6420223628153316507676) (lf 7046766631) (lf 7046766631)) (node (lf 131405532717199) (lf 860268901815189512) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314408036) (lf 990900776048754758) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3408225) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260750) (lf 136350717116456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 1004418175020449804) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 7231889363602151653384) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 79168327057424) (lf 12282159251) (lf 12282159251)) (node (lf 8120623129) (lf 1116992771199516724) (lf 8120623129) (lf 8120623129)) (node (lf 9224371956933029609626) (lf 990896932522786854) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 9002776801278559600660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778263) (lf 11274616856) (lf 778263) (lf 778263)) (node (lf 1663171) (lf 16643981384) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 134148203995184) (lf 1925351) (lf 1925351)) (node (lf 1056881) (lf 1062947375842476080) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 990900775847247920) (lf 1138821)) (node (lf 270365) (lf 4832264216) (lf 270365) (lf 270365)) (node (lf 118211393151111) (lf 119861129461846) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 882810542942093372) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033517067) (lf 3260741) (lf 5033517067) (lf 5033517067)) (node (lf 102815948431499) (lf 1134992876326256668) (lf 102815948431499) (lf 102815948431499)) (node (lf 12396716465226540187664) (lf 1004411577682149384) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194343) (lf 1098989367538212938) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817677) (lf 3260781) (lf 114909770817677) (lf 114909770817677)) (node (lf 32439284441139) (lf 102266124582956) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416773) (lf 1004400583371014164) (lf 16443416773) (lf 16443416773)) (node (lf 1135043461982863572) (lf 7674728314962298044424) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14698127515) (lf 7822203192758487072784) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 16643981364) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218715) (lf 891817740988891178) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 7748515297854340235284) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1122437) (lf 3293461) (lf 1099005860212703280) (lf 1122437)) (node (lf 1409192) (lf 1080963973643681816) (lf 1409192) (lf 1409192)) (node (lf 57729796874249) (lf 8265096221399022469198) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 1098981670956818492) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887580933094851559428) (lf 3490127) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538393350157) (lf 138548935098396) (lf 33538393350157) (lf 33538393350157)) (node (lf 63228026200147) (lf 860268902083624972) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991998988336) (lf 1044956066809110620) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 4094074931) (lf 819750793317351470) (lf 4094074931) (lf 4094074931)) (node (lf 135804116066455) (lf 1004423673115541524) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 747674507178983436) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 1080943082922901520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 981884780365283382) (lf 4094074909) (lf 4094074909)) (node (lf 778331) (lf 105015306240048) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 891803990382477350) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 8707755018878469062716) (lf 11208302727)) (node (lf 127005875364007) (lf 16643981336) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 105012756471820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 1044957722250641476) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154255887) (lf 3424599) (lf 3154255887) (lf 3154255887)) (node (lf 1062952877763674252) (lf 819747495990444072) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605092909203) (lf 1004406080392364044) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255348851) (lf 6936606350433440595976) (lf 8255348851) (lf 8255348851))) (node (node (lf 83418980840616371656237060) (lf 13086654488) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1107989974220161190) (lf 9150512897748741242926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357895706) (lf 1004406082137194534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 7674692288364302270476) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730829) (lf 85766739034136) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 116560715481146) (lf 1564859) (lf 1564859)) (node (lf 17248821457) (lf 115461539381296) (lf 17248821457) (lf 17248821457)) (node (lf 2023647) (lf 8560136020396645777450) (lf 2023647) (lf 2023647)))) (node (node (node (lf 79791760605869319544422404) (lf 3211577) (lf 9002956971651933814852) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 6862963500321660567580) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 747672311309844488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590572) (lf 1044957722384859206) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365777) (lf 783720896652492844) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327672045589) (lf 1044912086343999500) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 882780298319101960) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 1008885487810838544) (lf 14429905047) (lf 14429905047)) (node (lf 3557105689) (lf 954865381221548084) (lf 3557105689) (lf 3557105689)) (node (lf 68725987057755) (lf 1044926379995160614) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 909808493555744788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319063) (lf 1080956277062172696) (lf 1319063) (lf 1319063)) (node (lf 11953868501719538221060) (lf 1008923970718318664) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 909830483788398640) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 936859778536783920) (lf 1597575)) (node (lf 6509830169) (lf 119852807651352) (lf 6509830169) (lf 6509830169)) (node (lf 1035941177349128326) (lf 138552827412566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 891816086688284732) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 837765199746654346) (lf 102265050841116) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085573265) (lf 945830694914506760) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943791) (lf 1004423677142073424) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233932) (lf 3375473) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 92484965266054652776169490) (lf 116559775957036) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134705007206549) (lf 882810540257738772) (lf 134705007206549) (lf 134705007206549)) (node (lf 138555110105300) (lf 9002893888271801679880) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 14698111115) (lf 9150368766067990708240) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 1080977167783411764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 936842187357421610) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527037) (lf 8560181044298291658772) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 8117504239017405317170) (lf 13221601413)) (node (lf 1368103) (lf 589848) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 9150593980134220103758) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835915945) (lf 1004411581708681284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95117487743115) (lf 3244369) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865974057410602) (lf 94569274638376) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 102157552558725185994768402) (lf 747674510333100044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192074449) (lf 1098999263142862940) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299827) (lf 1135002771930906670) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711950551) (lf 1062930883168428052) (lf 16711950551) (lf 16711950551)) (node (lf 70926621122665) (lf 8707628891700623392780) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 103914386186381) (lf 119856431841296) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 1135007169977581622) (lf 8389107741) (lf 8389107741)) (node (lf 1827035) (lf 122608163455024) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 9002812839971183280166) (lf 909407) (lf 909407)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 8707800054874742849596) (lf 11208417415)) (node (lf 1035923583082487942) (lf 1117005965339246616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929432590) (lf 107764958093380) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 1098986074036666436) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3178845) (lf 5301985295) (lf 5301985295)) (node (lf 11142328842871013457934) (lf 102265856147496) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8929188018558074372242) (lf 891817738975625228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332403) (lf 8707493781512778776584) (lf 8255332403) (lf 8255332403))) (node (node (lf 954848892909928580) (lf 1597492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 450613) (lf 837769590141796404) (lf 450613) (lf 450613)) (node (lf 121510733373595) (lf 891803992060379174) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 8560172032700990390284) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939724) (lf 1008892084880637976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499745) (lf 8265123232001670463546) (lf 499745) (lf 499745)) (node (lf 876645) (lf 120952655151152) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 8560181056392919564330) (lf 1827007) (lf 1827007)))) (node (node (node (lf 92918464454789) (lf 3522875) (lf 8560226107782356140102) (lf 92918464454789)) (node (lf 128104447402121) (lf 9297933718055750565916) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 105012487651336) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 1098987168514957382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361882121) (lf 3228003) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703087) (lf 8855220876281263800364) (lf 7583703087) (lf 7583703087)) (node (lf 14295916741) (lf 1062972117002059788) (lf 14295916741) (lf 14295916741)) (node (lf 66528305913909) (lf 990866690986606600) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 18143619751945) (lf 6420223621556246741008) (lf 18143619751945) (lf 18143619751945)) (node (lf 991257) (lf 113254932742196) (lf 991257) (lf 991257)) (node (lf 68725718605853) (lf 1062972118746890278) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 1044916484390125588) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269911) (lf 819749693805658136) (lf 1269911) (lf 1269911)) (node (lf 14228693186) (lf 117661569302606) (lf 14228693186) (lf 14228693186)) (node (lf 7047258181) (lf 1004411580500721714) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344281824) (lf 1044938474622779440) (lf 1157563659344281824) (lf 1157563659344281824)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 945863679390810160) (lf 155653)) (node (lf 1564823) (lf 837765192095219736) (lf 1564823) (lf 1564823)) (node (lf 47833655336967) (lf 138552290541646) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274567) (lf 1004423675128807474) (lf 7047274567) (lf 7047274567))) (node (node (lf 92368641532038) (lf 3473729) (lf 9003002014245277368400) (lf 92368641532038)) (node (lf 90068884532267570048622626) (lf 837755296490618908) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843434513) (lf 860290892048072712) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554371817644) (lf 990902975072010314) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 82209907429036952849072136) (lf 3228009) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 62125695672337) (lf 1008900880973856812) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330785941) (lf 747678908379611156) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434528969722038816768052) (lf 7231970428395444469768) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3959660571) (lf 774698304234946576) (lf 3959660571) (lf 3959660571)) (node (lf 11585104750433446281242) (lf 138546787188788) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12839492374438441861204) (lf 93464864096298) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245757) (lf 7453331363877431509012) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409359877) (lf 3440913) (lf 1062963868517138480) (lf 1409359877)) (node (lf 15100813469) (lf 837769590141796376) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 131956428636256) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 1004423675799896124) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624500363) (lf 3195211) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 954848888547246108) (lf 1417261) (lf 1417261)) (node (lf 131955422773392) (lf 1044909887320743944) (lf 131955422773392) (lf 131955422773392)) (node (lf 1974385) (lf 1004423677276291154) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3506545) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 8265069181109560524844) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134471) (lf 909808494965243924) (lf 14430134471) (lf 14430134471)) (node (lf 16712130803) (lf 8560226073697495678984) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143888187405) (lf 100065222246416) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124085) (lf 1080983764853276724) (lf 4094124085) (lf 4094124085)) (node (lf 1008927827197329564) (lf 1044940128319766570) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513900345000124) (lf 9002956945263654748180) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 7305793462074738245692) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 138546787188760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 8855419056655101018196) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080093864) (lf 1004417079266902084) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 95118293049477) (lf 3195219) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059277) (lf 8855220874082240544808) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605092925651) (lf 105012756086796) (lf 133605092925651) (lf 133605092925651)) (node (lf 9445818464107210014928) (lf 1099005865245966440) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299797) (lf 1080959575597318190) (lf 64325524299797) (lf 64325524299797)) (node (lf 16644751572) (lf 860280998456541222) (lf 16644751572) (lf 16644751572)) (node (lf 16712130793) (lf 936825693676109836) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506840682645) (lf 8855364976076177129488) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021021) (lf 9150512902146787754038) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695200) (lf 108858027065392) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 990885382684278826) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13745036271623) (lf 3178801) (lf 7674737355146901635140) (lf 13745036271623)) (node (lf 26940786663433) (lf 1008926169741606936) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858267791) (lf 860264503768612872) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023324234301610) (lf 1004417079401119814) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 3342685) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 113260972589096) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045651) (lf 936825694683004940) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 9002677715489687502856) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1080983764853276707) (lf 1237015) (lf 1237015)) (node (lf 450585) (lf 981884780365135924) (lf 450585) (lf 450585)) (node (lf 9224371956933029675210) (lf 936839988334166054) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 9002758786880050085908) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 92362466721816) (lf 778273) (lf 778273)) (node (lf 680003) (lf 14630469704) (lf 680003) (lf 680003)) (node (lf 843811) (lf 129749620613168) (lf 843811) (lf 843811)) (node (lf 8658034801) (lf 936846584397054000) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 1098986069003108400) (lf 155659)) (node (lf 8191210140627507527822) (lf 1116988373152940056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 131955623329876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1062972119552196658) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3178821) (lf 5033271307) (lf 5033271307)) (node (lf 102816082665643) (lf 981870486713958428) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192721) (lf 1004410478170505224) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 1044957722653294666) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059465) (lf 3178861) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583703057) (lf 100067101294636) (lf 7583703057) (lf 7583703057)) (node (lf 14832804037) (lf 105013292957716) (lf 14832804037) (lf 14832804037)) (node (lf 136905641320661) (lf 8560136001704948105224) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537361555) (lf 6715398548333900709904) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 14630469684) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492372788973043740) (lf 882810541734133802) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719085) (lf 8707709960891962720276) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 1044956066809086000) (lf 4630683653)) (node (lf 352291) (lf 954863182198259736) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 138554572243056) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 1062954528037240892) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 15944059559941) (lf 3342667) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538124898317) (lf 123155772080156) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 1062972116733624328) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 1062972121699680338) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403094675) (lf 3309941) (lf 10403094675) (lf 10403094675)) (node (lf 133053122240658) (lf 9298113870836938735660) (lf 133053122240658) (lf 133053122240658)) (node (lf 14430036119) (lf 945837291984273428) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 666609713886167052) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 8855274904083629555728) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504349) (lf 9297996782744185028662) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232471708) (lf 1062972119015325738) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056879) (lf 6936741474914936373286) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 8707746011679214305340) (lf 4765048839)) (node (lf 100616656707719) (lf 14630469656) (lf 100616656707719) (lf 100616656707719)) (node (lf 981897982089117834) (lf 9150666044325327929434) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742763) (lf 1004423676336767044) (lf 7315742763) (lf 7315742763))) (node (node (lf 774704907278172292) (lf 3342675) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15906349229) (lf 954855485616848936) (lf 15906349229) (lf 15906349229)) (node (lf 133604958691475) (lf 1004400582834143244) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731804368) (lf 1099008059235991647) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980840616371656237074) (lf 3506559) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 100617327796375) (lf 131953073193006) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 860285396503117862) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018089) (lf 9002812825677532119052) (lf 17249018089) (lf 17249018089))) (node (node (lf 103914386137229) (lf 9298140877041540218896) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551150198940) (lf 9150666024534118629430) (lf 138551150198940) (lf 138551150198940)) (node (lf 17248821469) (lf 114362027737136) (lf 17248821469) (lf 17248821469)) (node (lf 2056415) (lf 7231970447087142141994) (lf 2056415) (lf 2056415)))) (node (node (node (lf 40134926082057) (lf 3326259) (lf 8560226106682844512324) (lf 40134926082057)) (node (lf 57727112241161) (lf 92369446043676) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 666607518017028104) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623630630956) (lf 1004423676470984774) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892968591) (lf 3440993) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664227982) (lf 138549740404776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 990868890211549196) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 7305676339897124077576) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 819734300642705424) (lf 14429642899) (lf 14429642899)) (node (lf 434217) (lf 1135007169977434164) (lf 434217) (lf 434217)) (node (lf 9224371956382669815962) (lf 990883183862710310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 846758097833033748) (lf 2072701) (lf 2072701))) (node (node (lf 778255) (lf 927833887449874456) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 16912449608) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 134155384815664) (lf 1990887) (lf 1990887)) (node (lf 1056865) (lf 1098976173398310960) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1044943972181000240) (lf 1204357)) (node (lf 6509830173) (lf 426008) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173319) (lf 123159664394326) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 882808887433527356) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3293509) (lf 9597722763) (lf 9597722763)) (node (lf 129205167038635) (lf 7822239228152575868956) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396716473473078771728) (lf 909801897895477256) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194319) (lf 945870277333106768) (lf 16175194319) (lf 16175194319))) (node (node (lf 114909770817673) (lf 3309933) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439150206995) (lf 11543314476) (lf 32439150206995) (lf 32439150206995)) (node (lf 14295802005) (lf 860290892853379092) (lf 14295802005) (lf 14295802005)) (node (lf 138555110105330) (lf 8117450172732132589576) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12550627475) (lf 7895990169053459496976) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 16912449588) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977949) (lf 891806191083634730) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653501) (lf 8117450179329202356244) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 1099008059235991600) (lf 13221568645)) (node (lf 11544100996) (lf 1116992771199516696) (lf 11544100996) (lf 11544100996)) (node (lf 1663051) (lf 8265105228598277226574) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 1099000917242314812) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887652990688889487364) (lf 3539279) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477755949) (lf 8265096193911231774748) (lf 59927477755949) (lf 59927477755949)) (node (lf 63228026216531) (lf 666609717040283660) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225898279995991730552880) (lf 1044957723861254236) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 3557187605) (lf 837765192095268910) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 1044940126843371540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 6936723446222775697420) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 113259361976336) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107765) (lf 1008906378532159542) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 122607492284464) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 936839987327270950) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 7748569363040101335100) (lf 13355786375)) (node (lf 127005875298439) (lf 16912449560) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 105013293342740) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 1062957277017636932) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301739535) (lf 3359067) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 100066832859176) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 882810539720867852) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679251) (lf 7231754255613330292744) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670547) (lf 1597464) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161174) (lf 8855392014166615818286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439179) (lf 882810541465698342) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 8560136003903971360780) (lf 8389615675) (lf 8389615675))) (node (node (lf 6936696433977169445004) (lf 10469212184) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 123157785346106) (lf 1564855) (lf 1564855)) (node (lf 15101206689) (lf 115455096930352) (lf 15101206689) (lf 15101206689)) (node (lf 2023615) (lf 8707709972986590625834) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79791760605869320014209030) (lf 3277113) (lf 9003002007648207601732) (lf 79791760605869320014209030)) (node (lf 7046766601) (lf 774704902646890524) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125265038) (lf 1004393985495842824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314358828) (lf 1062958376529264710) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 26939175854089) (lf 3539297) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695688749) (lf 6715398563727063498796) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 1044957718492545036) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 891787497708060680) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 963870385950048390) (lf 1080943082922508304) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120606745) (lf 1080966172666970164) (lf 8120606745) (lf 8120606745)) (node (lf 53332555816989) (lf 1044957720237375526) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 936830091722620948) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319055) (lf 1116985074618007576) (lf 1319055) (lf 1319055)) (node (lf 11953940559313576148996) (lf 1008926169741606984) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 133056612319426) (lf 882803389875388466) (lf 133056612319426) (lf 133056612319426)) (node (lf 17249018097) (lf 936852081955274800) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 990902974870536240) (lf 1204363)) (node (lf 270353) (lf 123151745187864) (lf 270353) (lf 270353)) (node (lf 1035945575395639430) (lf 123159932829786) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1004411581171810364) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3227975) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064430763) (lf 8043618171436002656284) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132505178595473) (lf 1004418174752014344) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 1044949469739343952) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233928) (lf 3408241) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 92487031301390908245950482) (lf 119858310889516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 882786897200971796) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 7674737322161552801800) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 819734300642934800) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 981901273039798324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218709) (lf 945860936517435434) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 9002902902068126203924) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1220741) (lf 3490077) (lf 9002947954557074407474) (lf 1220741)) (node (lf 56628540203047) (lf 116553870278680) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 9298167932724164952142) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803241) (lf 909834889686761540) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95118293049483) (lf 3260753) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 783718697629237288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102158438002440724053245970) (lf 1004393985764278284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 1099000919389798492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 6863008546213539004462) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950549) (lf 1062972117538930708) (lf 16711950549) (lf 16711950549)) (node (lf 8121131113) (lf 846753699786522636) (lf 8121131113) (lf 8121131113))) (node (node (lf 121506572230797) (lf 123154966773776) (lf 121506572230797) (lf 121506572230797)) (node (lf 33538661785629) (lf 123157516910646) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827031) (lf 107764957872176) (lf 1827031) (lf 1827031)) (node (lf 14093889000144529899614) (lf 8707709970787567370278) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 9002947960054632546364) (lf 13355901063)) (node (lf 1035927981128999046) (lf 981901273039798296) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912858300615) (lf 115461539487826) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 1098986069003329604) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 3195229) (lf 9731956875) (lf 9731956875)) (node (lf 11142328842871013425166) (lf 11274879016) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8929206032956583854226) (lf 891789698409218060) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 6936642379230459625480) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558702747794) (lf 113254932578339) (lf 116558702747794) (lf 116558702747794)) (node (lf 3691421737) (lf 100060390408244) (lf 3691421737) (lf 3691421737)) (node (lf 138003407855819) (lf 1004411579695415334) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 8707745985290935238668) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414155484147122316) (lf 1116978477548142616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441222253529661472) (lf 9298239979323086733370) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 942181) (lf 122610311200816) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 8117504234619358806058) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 756683911430455428) (lf 3350935) (lf 8707908146763358076998) (lf 756683911430455428)) (node (lf 15637749897) (lf 783712100559470620) (lf 15637749897) (lf 15637749897)) (node (lf 62127843434569) (lf 74773166424072) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 1099000917913403462) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398541) (lf 3309923) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695688721) (lf 819749693805723692) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443416787) (lf 1098983321835044876) (lf 16443416787) (lf 16443416787)) (node (lf 68727329169461) (lf 1044909887320358920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2214797333) (lf 6715371526736136437776) (lf 2214797333) (lf 2214797333)) (node (lf 11511308763640348606488) (lf 116553870278708) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 68725987057749) (lf 1098983323579875366) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 1062930883168043028) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269903) (lf 94562832187416) (lf 1269903) (lf 1269903)) (node (lf 13222035588) (lf 119860592590926) (lf 13222035588) (lf 13222035588)) (node (lf 7852630117) (lf 936853737799548978) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 1062952873400696880) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 990899676335603760) (lf 548869)) (node (lf 1826967) (lf 11677319192) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768226848834) (lf 117661971955796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 1044940128856637490) (lf 7047274535) (lf 7047274535))) (node (node (lf 92368641532036) (lf 3506497) (lf 9003002015344788996178) (lf 92368641532036)) (node (lf 90068884478223274941366282) (lf 85766739230748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 1004406080123928584) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554573168812) (lf 1004423676739420234) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 82209907429036952849055752) (lf 3260777) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3288670225) (lf 1080958476085526572) (lf 3288670225) (lf 3288670225)) (node (lf 134704470319301) (lf 1004393986301149204) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676543674628493180980) (lf 7305757404690416893960) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6107144219) (lf 774698305577123856) (lf 6107144219) (lf 6107144219)) (node (lf 11585104750433446215706) (lf 13825065012) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12839366271999406669852) (lf 122606955397162) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 7674692292762348781588) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 1098992666072973360) (lf 4630585349)) (node (lf 15100813457) (lf 100060390408216) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874311) (lf 136354475212896) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 1044940129527726140) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3244363) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350187) (lf 113260167282716) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080987069898670224) (lf 1044957718224109576) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856946225) (lf 1044950569250971730) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (node (lf 133603213598867) (lf 7896161321232462676012) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650899) (lf 1004413777510744084) (lf 16577650899) (lf 16577650899)) (node (lf 16712130791) (lf 9003001974662858768392) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 7822239221555506102288) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124077) (lf 1080987063388209204) (lf 4094124077) (lf 4094124077)) (node (lf 9298167940976811344028) (lf 1044928579018416170) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513899808129212) (lf 9003001981259928535060) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 7674728343549600366652) (lf 1543577607)) (node (lf 100617059377319) (lf 13825064984) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509461643) (lf 8265123247394833252438) (lf 129206509461643) (lf 129206509461643)) (node (lf 136355549880488) (lf 945863680263340100) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 702640716170477700) (lf 3227987) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130304812884139) (lf 819747494782468136) (lf 130304812884139) (lf 130304812884139)) (node (lf 118211795902611) (lf 76972189679628) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837160) (lf 1099005860212703327) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716799950764785684) (lf 116559910174766) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16644833494) (lf 1004396186532397094) (lf 16644833494) (lf 16644833494)) (node (lf 141303956283625) (lf 990868890009862156) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914654638221) (lf 8855391997673941401616) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 8855392018564662329398) (lf 139100905906333) (lf 139100905906333)) (node (lf 106390194929471084095471648) (lf 111063492804656) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105535) (lf 1044928579018031146) (lf 2105535) (lf 2105535)))) (node (node (node (lf 22541666230281) (lf 3162419) (lf 8560181070686570725444) (lf 22541666230281)) (node (lf 57727649128487) (lf 1135026961187029016) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717255) (lf 630578720997998600) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941613) (lf 945864779774967878) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3318163) (lf 13892706443) (lf 13892706443)) (node (lf 855780147877691534) (lf 117659019165736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995624981) (lf 1004417075508805644) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 765686706665242632) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 1080983764853276739) (lf 5838675991) (lf 5838675991)) (node (lf 991287) (lf 1008906378532012084) (lf 991287) (lf 991287)) (node (lf 8191345281055680184474) (lf 1004417077253636134) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 765693303735009300) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 819747494782369816) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 15033172040) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 129757338239024) (lf 942187) (lf 942187)) (node (lf 1056889) (lf 990889780730806320) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 936857579513495600) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 100059182432280) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 136353669906516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 1098976173398679602) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885902347) (lf 3195205) (lf 2885902347) (lf 2885902347)) (node (lf 96218878664843) (lf 1008892084880834588) (lf 96218878664843) (lf 96218878664843)) (node (lf 12396716473473078771784) (lf 891817738707189768) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7449731119) (lf 1062960569982378058) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520417976457) (lf 3195245) (lf 88520417976457) (lf 88520417976457)) (node (lf 91882494582086001678942224) (lf 8855256905078282829868) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16443482325) (lf 81370236190740) (lf 16443482325) (lf 16443482325)) (node (lf 139104664576213) (lf 8707709954294892953608) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537361547) (lf 783705504831881232) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 15033172020) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492374438441811996) (lf 882798991828877354) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719069) (lf 9002857866071852417044) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3195157) (lf 1062970465587003440) (lf 9463472261)) (node (lf 417827) (lf 981884780365135896) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 138555109113976) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 1062972120223285308) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 24740957921293) (lf 3359055) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723179) (lf 131951865233436) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 1098953083654496264) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129454063665) (lf 1098993765584724050) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 3342709) (lf 12013707411) (lf 12013707411)) (node (lf 133053390676114) (lf 8265123224305089069100) (lf 133053390676114) (lf 133053390676114)) (node (lf 135804116164807) (lf 1004418175557320724) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 6936642381429482881036) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 9664266256) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 12214403126) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 1098971775352168490) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 846767993437683750) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 7674737350748855124028) (lf 9597689991)) (node (lf 127005875314855) (lf 15033171992) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053955576127045770) (lf 9298239996915272777818) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266891) (lf 1044942878508122180) (lf 8255266891) (lf 8255266891))) (node (node (lf 774704907479523460) (lf 3490133) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218125) (lf 1008898681950601256) (lf 15906218125) (lf 15906218125)) (node (lf 133605361377491) (lf 860290892316508172) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011597586640) (lf 1099008066416705644) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 83418980840614172431630340) (lf 1080943082922598416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 136351119769646) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978131) (lf 1004400584578973734) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315284712) (lf 7231970430594467725324) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572181645) (lf 9150666003643397701648) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135011022429847708) (lf 12482838586) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15101304993) (lf 114355585286192) (lf 15101304993) (lf 15101304993)) (node (lf 2056383) (lf 7305757423382114566186) (lf 2056383) (lf 2056383)))) (node (node (node (lf 79790579942186610048679940) (lf 3424565) (lf 8117513256112264724548) (lf 79790579942186610048679940)) (node (lf 3288670217) (lf 8855193845887406506012) (lf 3288670217) (lf 3288670217)) (node (lf 8781650092566125297862) (lf 1004384089891045384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144620) (lf 1044943978019749958) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 8855419032465845207080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 1004423672578670604) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 8560054936911655288840) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 9663873040) (lf 12282159239) (lf 12282159239)) (node (lf 434201) (lf 102259413696564) (lf 434201) (lf 434201)) (node (lf 1810525) (lf 1004423674323501094) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 882786895388868628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10551960966120767406094) (lf 963862685005709336) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1613893) (lf 954876376337989704) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 860290894866645042) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 882808885621522480) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 1062958370958917680) (lf 1138823)) (node (lf 2214797329) (lf 113254932578328) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442498) (lf 131955757547606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1004410481660166204) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3342661) (lf 10403029131) (lf 10403029131)) (node (lf 129204227498123) (lf 9297978754052024352796) (lf 129204227498123) (lf 129204227498123)) (node (lf 101553901350691461298454544) (lf 936823495659749384) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194287) (lf 1004418179583852624) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 3342701) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 63225610002451) (lf 1008900880974020652) (lf 63225610002451) (lf 63225610002451)) (node (lf 16443416725) (lf 846758100181942292) (lf 16443416725) (lf 16443416725)) (node (lf 136355885498580) (lf 8560172030501967134728) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 14698111123) (lf 8043564121643404345360) (lf 14698111123) (lf 14698111123)) (node (lf 138001260044443) (lf 981897974504865844) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766869) (lf 1004411579963850794) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224522429) (lf 8560172037099036901396) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 7674692309255023198258) (lf 10000375941)) (node (lf 1376388) (lf 12482723864) (lf 1376388) (lf 1376388)) (node (lf 50033081278475) (lf 9150548944137946316878) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803303) (lf 891820491177246788) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652997285959254020) (lf 3178833) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 6420241649148895789096) (lf 59926672416781) (lf 59926672416781)) (node (lf 50033618214931) (lf 1004384090159480844) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192107241) (lf 1062970465587028060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013756563) (lf 3506553) (lf 12013756563) (lf 12013756563)) (node (lf 7852171315) (lf 11677368366) (lf 7852171315) (lf 7852171315)) (node (lf 15101255893) (lf 1044916484390510612) (lf 15101255893) (lf 15101255893)) (node (lf 9150697582724241866934) (lf 765688905688498188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186389) (lf 116557896908816) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094009373) (lf 1080963973643829302) (lf 4094009373) (lf 4094009373)) (node (lf 778319) (lf 105015977410608) (lf 778319) (lf 778319)) (node (lf 974959) (lf 990883183661023270) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 8117504244514963456060) (lf 11208351879)) (node (lf 819750800968704134) (lf 954876376337989656) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535523139655) (lf 12818571312) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 1062957271447494724) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723147) (lf 3391835) (lf 5301723147) (lf 5301723147)) (node (lf 26941189349415) (lf 8264961092519480180776) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056162730178) (lf 882782499154460684) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 7305541231908302716936) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670533) (lf 136352529055768) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 9298140893534214635566) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003542139091) (lf 882796792805621798) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 8707709956493916209164) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117288054694580748428) (lf 954848888546885656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 131953878499386) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005126304) (lf 122609640030256) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958111) (lf 7305793452179133595690) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79791760605869320014209028) (lf 3359035) (lf 8707908145663846449220) (lf 79791760605869320014209028)) (node (lf 11342766217) (lf 94568469331996) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092016033906830) (lf 860280996443275272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 1062958370959122502) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 18143082815497) (lf 3162467) (lf 18143082815497) (lf 18143082815497)) (node (lf 3288719401) (lf 6862972516317008347180) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262509879364) (lf 1062954524816015372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 909801896485978120) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13745439023113) (lf 1116971880478343184) (lf 13745439023113) (lf 13745439023113)) (node (lf 335897) (lf 1135009369000722484) (lf 335897) (lf 335897)) (node (lf 68725718605909) (lf 1062954526560845862) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329235005) (lf 945837291111579668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564833) (lf 783720896249823256) (lf 1564833) (lf 1564833)) (node (lf 97926681115941660810297348) (lf 1117012562409111624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1004410480989077554) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 945859281344233520) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 873778601320824964) (lf 3326221) (lf 945870276460675120) (lf 873778601320824964)) (node (lf 6509830161) (lf 131948911951896) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 131956025983066) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 936852082962071612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3293511) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 8855274910680699322396) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 132506252353681) (lf 990866691188293640) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 1044957723055947856) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155217544) (lf 3441009) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 92487031319405306755432466) (lf 123156845821996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002017000365523092) (lf 1004410478975811604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 8560181037701221892104) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 79169669464080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 1008922871206674484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 1004418177033715754) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104127525053) (lf 9002920916466635718676) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 8707908135768241799218) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 119852807815192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328519691862294538) (lf 8265105231896812109908) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136355549880550) (lf 909834883244310596) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 86321394720901) (lf 3293521) (lf 86321394720901) (lf 86321394720901)) (node (lf 12684992683) (lf 6715398561528040243240) (lf 12684992683) (lf 12684992683)) (node (lf 102158438020455122562727954) (lf 860280996711710732) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507057856721) (lf 1062977068226936936) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 4094074901) (lf 100067235512366) (lf 4094074901) (lf 4094074901)) (node (lf 136354475983060) (lf 1098983322371915796) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515496) (lf 882782497342357516) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121508719730843) (lf 131951059927056) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 131953610063926) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 107758515421232) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 846770192460939306) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 8560280145480326545468) (lf 13356032135)) (node (lf 1035927981531652230) (lf 1008922871206674456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131405666967755) (lf 120959097626716) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 1099000917779185732) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956871) (lf 3244381) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 963862685005971496) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 1004411577950584844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 138546787147828) (lf 116558232961156) (lf 116558232961156)) (node (lf 3691421721) (lf 12214255668) (lf 3691421721) (lf 3691421721)) (node (lf 120410684874907) (lf 909832139229970470) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 8560181039900245147660) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615890572) (lf 1134992876326060056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 13825065032) (lf 565315) (lf 565315)) (node (lf 876647) (lf 127556167467056) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 846774590507466800) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79174032212100) (lf 3375425) (lf 9003056051943247773766) (lf 79174032212100)) (node (lf 127554691580040) (lf 95667980976156) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535523123217) (lf 122604673695752) (lf 44535523123217) (lf 44535523123217)) (node (lf 138554573168874) (lf 936859779543466058) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 26940249612297) (lf 3342691) (lf 26940249612297) (lf 26940249612297)) (node (lf 3288703017) (lf 837764092583641132) (lf 3288703017) (lf 3288703017)) (node (lf 14295916693) (lf 1098955282677751820) (lf 14295916693) (lf 14295916693)) (node (lf 112434676557187077582389332) (lf 1062924286098276360) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677893641) (lf 92368640737296) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 119852807815220) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 1098969576328912934) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 1098959680723877908) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564827) (lf 11543085080) (lf 1564827) (lf 1564827)) (node (lf 116561454579844) (lf 123159127523406) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315693637) (lf 936846585403932722) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 1098981670956531760) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p36512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9456951b186ee46c28edc75d0b361e9226dc3ed09b547661db857f238d475e1eb80e102c547560198234a0df13b4837483f911620fa8e3c221238d17262d885c887ff00d41ff51d38c2619128e8c6930d2217d2499c9351265473e1bc837b06ce279a8e6c0c303b9421e3098640a0eb3e9c83a84eb210d472e3e087c90f4128d61ef802d029e45b41fb44db8dde136a4faca3513e947268068f7f09d640aa26dc13b09b5471e2d887ed0b8a44ac1ee51c587d6198c2fa4ad980720b3c11a439d87a60e7203ec03300a601f242ac87d10a928d61bb836515b127d651a836313e9470e09884dca38316f42dc8542a37f014c12e51bd8b7616f426b51bb8c36185c3ee51b9851a0e6a18ec22f063946de1f6813109b546d63af839ca2471fc489151b387da136a8d8c363144d46be302804b0c6601cc8d6c9091027239c40951ab8062020a8d4c35702de020a8d3c3e90c22106a8d2c61304b1468e06982dc873f0f4c1cf51a187a61d7c1cf519f8322076a8cec663014a0a828cdc59f0955462e11180c302350bb61eb82ec9eaf462c8c94f39a3363cec79c82ab1ead3cee84482a71e75466e79b8f3d055e3d2a7eac2b31fa946662fd8632a32f0ba48cac69f0d3617d21f9c3df07e5464e116808b051146464d78aa3015e2c52427c2b1109d463e21885fb07ed46361aa825ea317434440b4b6ba14a462c1b2837b16d5462e8528a2106ce283a8c4c03d02b1461e60f8c2d0ae630928c2c7df0ef9460e1e986e10dca0e82864c3e30ca243248be5181805645e28bfc3d30dc21b941cd517d845a024c144517b859645d28bcc5ff07f1213e2ff864d07be08b4045802b0512213c1fc489591ce22528bbc041046d20ce4738832a2eb00e411c51738f3a45c6287871aa2df0f7c0d590f9223e45b644b883590fa20d2855c61d215545ae0a381b0a2d3184c89e44738b72126c0718472a2cf1a3417e80d305b5247649e893f123945961dc83dca2c716c43f4848d0b8d1eae06180bd0f56015c00f516187be17fc1fa515f81f626f28aec5fd0eea19ca8add13d0fde1f728acc3e90b7e16f420f513b844e44ea8abc093050d219e49c8866823f2c7c3348c288233047c0fa8118a2ab00f411b51538bea1c2c33f51518276137a8a7c80d111d453601383f4a297007c858832506a945261609147807208d28a2c09b0899450e2de90b3003e06341065141891a12044da485d9292217289fc8eb107724fc41d513d8eb61d642fa513b81c20472067c65b0d45032e0658013019d44e604d844ea26f197c22587610be944d60f38102a2671d742cd87a6a1b316fc07690d8a263026c22844c98ec213242b4512f8b360f1c3d4512d8cae1a0a895c88711e323cc4785129806e436c00f51278eae062c1c2512587a61d9c891c6910fb94486377813b0659077e36f85f50e4e1c5a0eec1dd03e2077a886c5e9221a19ca88fc33d09ea04940a8511d8c16013420645ef814217bc2f582a3032a007a406c93b1019446e34b86caa2331d7c3ee51178fe21e8288ac7730ce5444e3ff888ca2231e7c343510f8bd24436486893911ed442e3b984f30e0d4426325866ea20f1934158866ea20b0fd43399103912224464988910a2031dd438350fd8342056a427d0fd109d200e401892b0e0d43fe39a817306a9228e45190fd9272223287dc1ab016d43e6300802d09ea0fe287bc6bd0d6e1f7287ac6ed0ed20cba879c4ed024e0542420c21503de1714420894911d143c61f286d5024e12fa418c919106143be4518939102d43b63a087470fb943ae28b8086a1d31a5436550e783ea07cc17687d106ad058e34b82ec82bb1d742b4408782c600540ae4085810e004404250e58c7e438e3a290df8e9a1f7233ac3eb21bd19c633a85db0ce11b3e86d81588d931b243e186cea1c3192c33950df8cc6029422750dd8bea1a8c37087dca1b704b4095820ca1a7219c49c8928908f434c42350d98d4211ca175c3d705d542362df86a108ed1eae0da81c1017a0834095908c8f531ea43df87aaa11b031c00f81b503824232426c5bf08e52026404884ca1af212c44fc8e7113d226649c88a28fff1ffc44c50d59132434e49c890091570f9c45550d19272213a464c8031191001e0038001219f181420549038c6620064008902a19b18cc2f086fe9137200444d50cb914e24c446350c9887a201c42950c78ce6431645189391219212649d8848915714741ff42e787ae0b9a403c8071155430e424893b10a1430628a90bf87ce0ffa85ec939108d0ff61f383fca17704c427f8160a173041c85bc8ef104f248c41350b5844602fc0eb50b382da05c400f50b182de05ac00f50af8eba064c2b450ad81a60be408250ab80be0972854c12f0659429e03c807b003d42961b8835b06de28d27eac2b705523f52851c12f21431b94196509f83e607ec0ed509d831e064c228503d8bf21cf437f5037a06e0d04199903ca06f40dc19b905c8037006c2f7825ea13707d40fe81daa13317b4191825ea12f2f5c1898bbe9fd73fac199903fa07e1ab43548ffaa07f3ff435790629fd7425c7f586af207d425e35686a91fd142468489093212b2f9c24689aea127121c23e8bfea12330944df848917d1255e1b7837112ad423e02b908d80b608324cdc2fb061a266a200c03b0801422e01b8160a1130ae415a82af1e6d) (ReplayFast.packedGroup 6 0x446a951c7cb24814a86190801ea53f09dc173529d831a063c853529b817e450a935c18524d54a660c6818f003d49ae1d7926a900b209c402491b92361aca8e7c62900d6473a94bc19123414a560c6815503b149fe34680d311d223bc42e88271242459c93f8102a5271f043e487a6a52319cc947c81f122d4a3628b815ea51704c427f815ea51309e48e9528784f24552942c72d0fb911663478458a5071d8c1ce92818dd21f7293fc2b10d6549f601e8238a4f7201c4215279805602da93bc05500fd49d633082a2a4e71d9c1cf52718eba164c3d3526f87761f8c1ee526d8b021f842e3526b8eaa0e1a934c7f90bad499e32c829ca4cb08843f685c8a4c71f8c930c3dd0efe2464440525f848e0d5c10181628f7b22cc3de48d391a6148a92ec0690209496e1ab8b6a928b1fac4a24825906e2092083c069020e42dc2e4525990ba208292bc2910cc9495603d80c10231494e8588356a4a3036c22d524f8ed215b2926c0c10176007a925c0d508b610ac35a524985f2034c9155247806e031a915c3dd2456040a922c763032a0c9c1d052438d1a0bec4a25241851a0baa4a2d231124e1aca41fc83f128948fe0c58552a47b03848c5523b80a6096a8d7d1af0b8d44d689a81b2a473184c12d5237844a167c2eb5235832615aa4a1c61d083921f643e8942a43348643595233833a1da42b55231842648b2917d227110e23c42e4522d8fd60f72915c829110d48a607082eaa44f1fb41ee522581c2484a895c7ed07ba44ac2e3522392421ad2910c09b0199487e3ae856aa43b1a2c201845a924f2224493521b806608da90cc5c9242f23c44925215915e2082909c69705d5484635082eaa41f1a3c16e51cf820a20ac35a51b99192224a2a8c7530aa146be3bf91a9923223aa8cbc8951085463e42a8844a2c7013c028820ca173123485c9162a2f307bc3de482b9056249a8b7c69508e9455e30091eea29b1a54362514b81aa041289bc6950d99448e2748f6ea23f039417351158d2e0ba243dc87b11e9442e43b8384a20b04ec377832e8f5700dc3d550e787aa452a420c5b11081433e1ef9104a19b17e486650c987aa46a2856c3d7232d3cee21591ae93eb0acc79d494d8bfa442a4a5c5fd22292526013918e928f1d6c891493f8126432249ec3d7237124ee8e789f492730f7c8bc493587be4532498c02d22dd24ae3289156924707dc87348f387c2433a473c3eb226d2366016911e863708bc18d4285845a0a12144c22d05110a2e116828a850f08b4143444187c61102445c21d2159171e2d885c6880f0f84203440d87c21032122c22b048909061158240848708ac121423f845608fa21ec3e308790c7e117831e87eb0f7c1fa43f187be0fc21fcc3df07f112f61f284bc88130f84204440b87c2102a207c3e1081d12e61f284b889830f9426044bb87ca12ea2a9c5b30aa511662db84589113222c444487b911621ea431c88b10c520ae445882a83df23cc0f748cf91e6233a41ec8f3107922ce47988b290fb23cc46c482991e620a240fc87d103d205643e881490db21f4436400f91ce003a471c8e711c522fe47388be903b239c40e48cb91ce232a490c9231241216e491885a90df24d443748d3926a234a48cc93f1279235e49f88d690f324fc43c4859927e216247dc94911f523564a488d491a3252446848af929222ba43bc94910ed23fe48c892a91c324644704875923221d246fc93111bd22ee49888ba914f24c4453481b9262206a45cc93b117121ce49d887291ef24e447b47fd92721ff2461c93911851ef64a687bc91fb252c3de48fb928e1ef22f4c8fb0bd123e647c85e891ef23dc2f4484591fe17a2421c8fd0bd107be42281ee900b210c0f7400f900a003a3fec7fd001d478601f8519217d15462d985508a4716d4291445b8b6e116a21dc3e3087510fe1f1843e88730f8c21c44bf87ca12fa2e2c5b10b89170e2d885c2a3bb16ec8f051d5844247721ffc27723a90f9e1f383fe82bb16ec0ae407d84ee01f2200c3e7080146d61e991b4a3870fb48e15163843e458a8bec65122f945161f59144a2a31bbc8a8513187d644c287cc3df21f144e61f59138a23b0f8488e44c98b7613220b1c3d702c542be2cd90aea41b00fc86042e987ae0ba2177c3d705dd11de2df84768acb16ec2b243fb87ce0fea229c3eb08a511361f5844c88970fac22544718b7e11c2237c5bf08dd11d62df847486a70f541a9435787aa0d5a1acc3d506b1135e1f684d687430f4c1d0439b87a60e6a1ccc3d30731137e1f684de89b30fb426c441d87d2107229ac5bd0a690d461ea835086ab0f541aa441b87d2106a20bc3e9082d10661f48418889f0fac227445187d6114226ec3ed09b915b62dd856c8ad316ec2b445678b76159a2b5c5bb0ad542761f5909c8baf16e42eb441f87d2107a8dec3ed237943fe1ea90fea41700ec1fe5209807e22aa903c6970d99481608e805704b520de49a8836a40704c40b05201805a0fda8ffd16d07ed47f628b871aa3f717b438a51f980ae08328fbc6970d8d47d60c881d4a3e7095c8f8c011046d47be38283f723db225449651eb824a28d28f4c511010d479e419892ca3cb186c309874ea3c719dc2fa51e18336057220fc05f0c3a107a8efc0e901ca007a1fbc3df07ed47762d887ed0b8946c67bc8ff903523d1a569d1b113d2)) (q (ReplayFast.packedGroup 6 0x1aac337534b87a60f5419a834326954da61b28b6c950b0f4c5429369059a0f2a9b4ca851abe32e468183d303ee07fc6a881d503524da419cc3d307aa0ce2542cd0307a60f546a28d51150a0ce61a28339269735f46a68d6b8dca0caa542ca851a8b357c1e981f703fe0b343cf936a950b357c68183d303ee07fc1eb8d511a8a075453e8a85074e29c433e8d4905f62a426afc2cf22e935161e981a907520edc65c82cf15fd14761e983d507ae4bc401e8d4d0a3a35f46af8d6b1aee08e49a582cd1a8a35446a4833b07022cd454283bb05f62ddc33e8b749ad7357c28e8d7d07aa0f4c9788d4d0f9e1f1c3338d6b1aa21e8c19d877515264dbe1d48b769ad714746be85fd1abe0f4c1e683c90eda0a949a582cb1a8a352465c864d011619cc486891521a2207414382f90169357e01e82391ad635dc1668d5e9ad70f541e992f11a9a14749a58d45054a06846be864d26de45ec0e88cb91ad6022c4a5928f016d4dbe3338d7d0f9e0f4c3e38d510f460cec3ba838116ed4d2e15f8d5f9a9222ae1ec8d508a3b0f541e992f11a9a00f41eb8239054a22ac6af851d010e06849b8934b1a8a0b0465c80b7011202349b7534b9aa206846bb82a50f9e0f4c3e38381152e32e40e78d6b0f4e1de45ec4a97811602da28ecd5f1aee22ac01e8239054a138428e8d550bfe24e4446889121a2244454b917b057e32e46a2808b0c9a4d2a6afc03d04720b3c65c82c31a8a022c1668d5111560a9405b81a1035e35ac28d8086915700f411c83d507a64bc46a681f703fe22ac6a88d5f1aee0b0c1678d4519720e049b98d6b03b606bc54d537387a61e645ec83b516e1357e455881f122e205c8688a979aa200f411c82a507aa0f4c9788d4d152e32e41608d491a8a0e04326828526e635ac3bc8d5ea6e7146c0e780869abf0bec3384a979aa200f411c82a507aa0f4c9788d4d152e35ac9b98d451abe146c9bb937a9abf0f4c1eb86490c960a8c0528d5ea6f700f41e983d70e3217c41519379803a057a9bbc76d0ce648242ff8d54a6eb1db438c5373870219348c94a978152199c3e783d30f8e07dc0ff83d50ade06bc3bc81db0f4e2a5c5508313152522ae40f8917007a08e415283d3059a0afc6bb8d450c9a4dcc1e6876d115619ca9b9c03d04720b346bb881f112e0f1c9b9871b09c2147449c8d54a6e700f411c82bf1a8a0a941668d770c9a207c48b93730cde22ae2ff88ab1aa94dce6a486ab0e9635c29b8c3d307ae06840e68cb9016e0224045808d1a8a4dbe6af866305454db627083faa117073c845536b83ae0f229b4ca8507562a4a9b3c09905354d96215860526c7012c2065361884618148cc535f8a4a46da9aec5250c2210729adc50b26b304c40af53578a260f9a5aecb5d06ca284a9a6c03111554d2e1e98673016e2b1e3b681a1079927964f283d507ae4d2c563934d166500d601a83fca6ab1b5c38253538f360f2a4f2d34b13c92b361b18acca6531b8c8e150b7a16e4ca24f2c36306ca27929a8c73d17254d3e3e387d50e9d4d2e9a58d4d22aa0cd4681534d85ee35229a5c3d307aa0ca49a4c015046d4d1e1ea83d700a6095a97cc68d25f145be24e916ea68b0ed41d58b6ea68717b420d84d389a614d29a0c7f50c7a1b1a940c6ed25014b5600f91df25a94cfe3fc8227093e175a99ec70f23294cee17582ed0522092c2fa53398d1a122c17e86b488b3036c22c53378f821f4436353358092009c039914f07e54cce0ce87690ad146a63f091a8a663037406f801ea65f0f0c8d0532d8e660d62995c7ed2653087c24485c8a64f16040d95325a02a109480453238ae63082894c09922514c8604c80cc823f047c612531f8ae6160453c531d82e614d298dc57313bd04d609c813504194c662618546a62f11dc25053158022005c066531387a6064410653118b2a175a987c191073d4c3635080ed08e94c2e1c3930b07b9489e14183a70eae062c9138387261721e4440530981324a5a962d2c507e94a5e32c829ea47f0f1494b485b8442489a42bc757247d1eb614183a7057a215c42d885d110a0b6c3d683dca60f06448da53058dca1c5a8cfc59f044a467a981c1870af245aa89ac75722cd246e47d891a84230844414883d22694c0620e8476900b201408152f7a5ee065c19452ff8092091296dc6a125b54bde89092f706554bf633082a0a5f70b24908477f8ea61dfa97cc2fd0d654bde3768568a5eb00c403f52f382d60d42978c12f065146a62e291a90ef94bbe06a80d316a54bb626f851ea35f1f848d752eba3be0bb296dc0ed05d9459e141916725b60e1a974d0d9233a4842469c01902b122c646988b0a5cf439c2fa52e5832e0832971d21502094b863df87c30ad64b7e0fe884ca5bb1f043e192cea5b721e442f52d98bf60fd296bc25b06ad4b5614782eaa5a707f42b552cd848e0ba417387d125994b4693d843ea59f091c17692cd84060d5a965c28d242303b490852c9816a4b1e40f8896a58b18cc961c801111d4b06031823b0c4209fa95fc69705d64af6164911aa5771f3c3d352b9a1b6057a95bc767052a0e7a941c3d325054ad60189163003d4ace0fe811ca5630174296861908394abe33e86caa257088489552ad825e057a955c5f10e2d4a8614992a0a55300cc11c48d791ae23aa953c3dd036620f444352378fe648da952c7f10cfa) (q (ReplayFast.packedGroup 6 0xb346a283caa79b333c1ec8cc4a74310c451a4ecb9d9618042fe8cd51abe3952765c3d307aa4e842ff8d6b19fa357c76553c7802e03229b3c02f26cd4f1600a801d018d4f0e1fc91030cdd4ec61e983d51ad54e96024817f00dd440627686d522014e8618893a0a7030f4c1ea92f0a6ff13a438253778e7a1c129a3c02f022249da962c64d1295489e2a6843e9b87108c6e1518f8c0a1aa48c751f3816e15ec870518f884e18c284bc071235a18c2762c2f1244d3196632802700463352632cc8900563192737c6050c61245673789149ceb014c97a4e6f903a4e726fcc853103a2a5a63bc6e323650ce6365863e84af0ce41ea83d718ee095a5dcc36506f62ee26c9c74b0c7d32e62878cb899b7453c1fb4ca9811602346c693971c79323e44a83f8990b009c1fb914f00e132061ea83d718ef09e48d24c6b8d7e18fa5b7c74b1971095e9c28257067126b627e91b2930b19448c7917c84af0f541eb825723e50a1613a8027112e223c40a880100e60dac8cc4257a6fe4d1c1428985191e095c9d289ad190231ac16182cd18ee2dbc6424c6b98f60f4c3ec87c707aa1b1c65486ab212e2e424d6c257274a4dfc9a38285130a323c3ec82090f8e07dc6358dc31bf239bc3638e750d56364c08b8cdb01f226b26c9c2cb0582364a4d6c3d307aa268c4d68313135139be16182cd1b27364c5b78e1898d726140138ec526fe4d1c1428c8f04c20fd430283d5111e20047379198930b095c142934726fe38dc644804b085609d44c28c6b1b7a4e944848df310264b1466a802327614b1616582c11c262dbc6c6498587aa0f5c8f94257850a3b149a3937f04ae09844c28e371912012c2158c6b1212204c11c8021007a01cc0bf8d1a98d74dfc71b9347191210ac3028dbd04c23b1431986310e7a1aac9e18e54930b261411c802726fe4d1c647825704c20f541eb801104be180c9da87392589261611c934718f64ddc63b820903ee0f5c01e803918d6319408b93a50552320419a898505f22bca647c4230862323a737c73916d534d612f8ca3802208e2142cec5268e4dfc7278e6f1946009c2128285278e4dfc737934719461094025802704ae0984039817f24fa34d218bc5eb0d09095e1ea83d704ae004411a42859d8a393c9e28da5045a4dfc737934719461094025802707be0a941428ebf059a0b3c7138cf11bbe022c07c831700e2202c40788150ffa206c44b812101620fdc0d081a909c234d401e8160862f4d1c1378ca2850b3b1472793c51b4a4dfc737934719461094025802707aa0f5c9e6828504c2095c12c9381002e17ac3018e07062e3a24227845508161ffc18c53cd9d8a393c9bf8e6f268e328c21293cb804e4f1e40a889707e90a169bf8e6f268e328c212802707ea0a949bf8e6f268e328c0258027084a01c49e38cf11bbe0b2c71393c51b4a1934446889121a224449e582fd050a0e049d28e06a7974f146d293c98c9a19ba9e3d347194603e46ef53c5a6fe39bc9a38ca3084a012c01393971d124d4c75f864b07ea225c448881512224ddc15282c10cde33c46ef830927614dde1e983d507ae0a749bb829a9d8b4f1472785ff1d7e3b146d2935385862792762d3c51c9e17fc75f86011d8a4dfc7379347194610941e993a51c0e2dbc71382cd26a54f169a3937f0bee17ec2fc8e371caa322421593c3a68e36f49e193c513ca36346de820903ee357c11c93a119aa045c01e82a9130a0cd468d53c5859a0b0c7098d8d27422dbe1998b6ea7874d1c64493c301f20b3c66a534784ee4d1a9e1cdbd07fe322407c8d5f19a92ade17c8ab6a78317ac33f53bf8e2617c433f53bd8d4a18c29ddc65722714ee63cc8712a76f155426b53b587aa2daa8f5c4f523d54ece0258072a76303e40384b6f87a60e045b753af8a2e1c629d6c5f10e294eae008801902bd4e061e983d507ae095c12c801927014ea602593a782fe01ca9d2c3d307aa0f5c19583290bda4e8e00c825ea7430f4c1ea8e5b1ad637ca9cfc09905454e7604580b4a737172c25553998e721c5a18cc88d07e90c5e32683df045e0f4c1ea809307ea223447b87fd06320c5c5d5539787a60f5c9cac663014a0a8a9c9c6ab0c614e4632688f6a71f20cc0a8538d8ca210f29c5c015217d4e264c882fb137d4e1e2f5844ea70b01041fe53838a9a2aaa9c0c5ed066125b61b3896ca6ff0f541eb937d8c3a017c12f53778bd6005c12f53738cae44c29b3c07f269b005c063534b903a02da860c605080d35f62aa91309aef14946b8c0550839355604680b69aa3172c2a04d4d80260a8a6a4c3d307aa04ec37783309a07195c33f4cb98b961522638c49d02392a161e983d726cd27961e983d724cd22ae1b383650a3b053c8f3870486730f4c1ea851d1a9222ac19c8cb9004600ac0148c711aaa340c9788d4d066e4d346be433993ca352445583d307aa0b2c6a883391a064bc41998d4c93cb147401082389157147401089e5115609f46388027004a35548608d02915714740108a8504720b344554a859ae21f643e38d770d8e1aac1ea93768a3b3524455851d22f6340c9a58cb91a922a146bb89e50fb21f1c1eb937301f231c413e8d710d8e1aac9bdc2f916714dce5428d491aee27943ec87c707aa4dcc13e8d710d8e1aac9bbcb6906ca287a9b9cd03041207dc638811702fe25aa9b8c5f726d7) (ReplayFast.packedGroup 6 0x4b1615892c4a8cf16f42dd85bf089a112c00e94658be2137a9efd3df112d512e17d8b56a2db0e841e651278b7616fc764c0a50cc6114a705c79d0b4d299e372832e93af00a409383e509d645b48c0483b8eda16a206cc0d90eda275c2dc85bb0b4616a40d084e10a22143427c850f1a72394c7548ec9005a43e4093916c81b3512c53389d70f9a1f1452a80d90367143c3d140d98b72293c4eb944b14aa16844ea82150b7629340c384e114ce0364761856f07461e7476485110a1a170c69c8e5311d223ac0169467127221dc41d833d111a06cc705912721a228dc9f383891b51512ea2585bd0b76293452484af1d5246f426d94450dc6382c69c8ec9067a2852715c5bb0b7e113400990be81b31f5c3e285b908f21b1406c8a4f0902294206cc5bf148d035e06b80d90ff9299e71589d70b76519453387991d9248342888e53288a29742748ea8a8cb38ac4eb85112896511452484af1d5138ae52a8d3913ae1e643cf8ec91c560d14a3294670802394c27a8a48a8cf138476489d728ce143472954678b7a16ec016860121f2225c449883511fe053c3838121024e1b4426f8ea8a8cb38ac69c81f9040233d40ea81a913a9518e0fc820128c3509ca2fcd5f03ad51762a69459a28a3a32a2bc5bd0b7650d2a2ac5bd0b7616fc20b84190bd6005c22953af8aea293298dc03f0a2a057a8f3c5b90b7a151a4ecd1e70e0d275e4eb89d91d9228541a194551a71276675a85b913b2293c4eec57314a927662dd8a4c93af285475a89d713b2081c3e9945713ba0d5437293ae93bb00f493e87db0fae082c10387d30b7616fc8518e0b066638ac15f82eb0a2e511438c815f1d5217b42f8801d003246342298d751d1a0d2c2a68a2e93b316e42dd945d263638ac8bd8cf5035627624ebceb528b2275a4ecd0eb1a71275ea2e8e2b0b7216ec8bd8cf521d634e40d589db13b215c44eb871106e22772a2ec33f066634e4a208e0aa8b31f343e281f904025164a2dc1db1abe1e9aa2cc3c724fa515e0fc820103ae45ec0ec54558f9a1f1437994538f42509c3d2516da2da052aa28c20b03f200d49058116a89f0f1c3d35217a42e1ad2a26d2c727f9488e9118884a89716f4525544381e212a2a1fc41900220ff2a1ec2d7048550de2de85bb0da21b5467594298262137aa0fccf5283e17eca148cd3286e50fc65b802d287a0fdc44b888f106a2004a0d87392382510c39e8d010a1e33bc0d6833f02a1510e2de85bb0242049c0928ceb199a1bbc26f543f99ea510ca1f94290b7207e410085bb010e076ca24c7990b4550fea21944519d633d4a1b941f0bf616e42de8d01287e13a41fb888f1002506ca23c7390a8551162de85bb2871510e67a942919a6507c2fd81f904021384288851709fe33bc0ed8d0119d61ddc36a943f07ee224c47f870706763334a20c12f231150fe10387c50fa6009c634921b04ee1d3c92d543d89c213d42758d0119d650ee37191bca87304c426c543784c23324139921b18d150d61f69150a85350a41309433859a08caa14d41f285217ec1fa888f1002506ca18c5b90b7a50be39c8546a85b16f42df93b3266a50ae66f841f197950a60168cb7284f0b3493e54258b7616fca11c657089550862dc85bb0f3e168aa0fc5bd0b7e10c42118c6919be507602a8418a83717ec2de85bf26c2337c20f8cbd0c0e18cc218841900aa31a2a0cc769033a0e7a168c2d1019549863f1875324c14f0e2ff93c29287017c4a1531b93b24c6c4ed51198fe24462a0bd2c30c6126b609a89aca72709cc9c95415809a090aa09d3330ad2064c1e65227811a489a9f6c1270356153454b84bf1186205a465c8cb10d5443e88793eca8230e24150540f8eba1592a06c54d1811502e32c82c70d09502632c8682a80f1cc42fa54058cae113aa01c66308a150062e584a0a7ff03e49fec08d01694fee2a493f30fea1f729fcc5a3032616b29fbc5a30b5a4fd60c9856ca7e715243948540a7e31fbc2a453ef81f202d29f6c6a90cdd4fae3b98584a7d31814215804b081510f6046864b08794f9e32682b123254f9630392fea7c7126c20d53e1919a4f7e41a814ea7bb1ce42a253db8e6a4c729ecc017089d431e046864b218e10f28cfc3c5233d4f5e149819907314f5601b8161003a03329e9d1b907f14f462aa91c2a79b007406453a18dc64e3e3a58716a54f149423a510184264a9a765c2c51509367609486dd097d34263cc8718863f2a146c6400d801a0c7a67ec64d0ce533de67b8718908b0c7c436884499ef1db43394cbf82a232ce418889307f1323e647892c96ef202444b495f8bc20c72455c02d02a108f69d8823d19fa45ec71883d91bd108f61e983d506520cac2f883d7003a0a8c368812119ee4ec49c08ecb04ae32cc11e917b19aa32fc66282d7115508f69c093b119ee0f541e9832b0be20f5c194801d054632cc36881210cce3b2c6a487cf0f8e1e8c11e8d8d1b3a2ddc6c5423d8686095c326823d0eea384c45582d71b6d22ae27a802d06860f541eb88ab166508f612b822b07aa0f5c59d8b6d12be08f41b388f712521c02659c66704ae1f3c3e383d7196634248bd87a31a2a34341a0877505ae2cea5bbc4f5005a0f4c1a2877522022ddc49683a9271d35160bf93a099ef35149e68cf6a79f0b0454253cda2f638b41ec8de29a8b4e046af83d3279a)))) (q (q (ReplayFast.packedGroup 6 0x2da8d7c5b90b76225c448881f122202dc33981a10eda169a705c4311269349e303804904da090a4e4c9c7139612bc4e44b318dba0d2c18e4b2f9cf2107c6bd484383a216e42dd851b1c150a1621882848f7b196415046f58862108c2168e6528ee3262280c505288912ce0208d2709661bd42804721856e344237ac6f51a3e00ac03285fb08460fd44488911112e207c04680a90b7216ec2df87210b4a168ca3881a10eda34f4059864b165e19aa390c6f51a3e00ac03285fb08460fd44478801112623fc44b881f011a4fb42dc85bb0b7e138428784f91a8634bc36a94310c5a1bfc352876d094e16a407881a101651bd6a28850180ca34ac22b84270b7e2f7a259c4b3270a347a259c0411a4e14042df85bd1a46107c683822b07c601949f685fb00561cec3de83f5112a51cc69e864b0e42210c3b686d1237a34bc25986f48f7b0194691873b005617ec2df85bd083e341c9f684e107f2223c40087bd28ee31bc0248c85166203ec6954721912224442fd864b0e4219aa3dec2671a211bd66938d2300ca1bd439dc5bd0b7e10c420c805518dd1bd62df85bd1a46107c683822b27da00ac2fd83f9112a0f8c42186d11122244444788010e4219ac31686f50e721c546a147218d563442327c21f235d140669181f9040202a432781d50a02347c032872128ee31ba390c02b0bf616fc2de8d23083e341c9f6826d009210c41fa888d217a0a1412245018b7e16f420f8d07045602341f1806527da16e42dd85011a5e14342d194210f3a34f46a185f70c961b54968464f80ca16fc2de8d23083e341c04693ed0b7216bc2dd947718de008c3908d1f0862193c2fd83f51a86223428788990b4e10fc3cc92268e4316e42dd850d0b49193e2fc804904da008c046843107ea223444b888f217a226440a8801048a090c21f843b00e218cc318872101b61a3432780fb0e761ef422d53ed8b7a16fc30386051a0e107c691531f956215d461352278c9634f28f9c5152909010602094829d8716f42df86070c0a3ad66ac841f1c753a7e2de85bf1b02107c73e4e8d8b7a16eca144da9a8f63a92598c5b90b7e32143188b2f81e21a942534a9d84e6377253cc5bd0b7e181c30285079ade107c7364041808252121e7c0430b7a16fc20c40d98b7216ec2bc857f18390106054806503f2080427085171a66349c0eb808d01b234f402083cf0a0e347c2fd802b07f2223444b881f016e06bc68c82cd1b510f3e69980a903f208040eb8d2f0a9a0f3c2dc85bb14f22cbc0d7931f1a321e6c59843cf8f9a08042dd82cd058634641cf81af153a0e9454640418a2e34cc69380d91a7a3a344468d33015207e410081d701b234f474f879b054a13841e784fd1a5e010468983891d53342c1548d10808315341528d9d118e229c91385db0472008402083f91a3d3a367468e9f9a320acc6884e8d854a02a40fc820103ae349c6d48d329ce715346ce4da98f36230c44c84e1079e13f4697854d244e36743288d130712342a06cc08d09c201942de85bb0bee192c6d48d2f0a0e1b8c68f84df00560fe400a888d112e224444c881f122210fc06c82a5047136a632583e309c201949138899111a24348c08d1f1b52394e152946a9b53192c2fb8d39a6d6344267ac6e5172f04bc19740d9811a47ca032c0d9054a019493e8d3880cb39cca488e53172e33d4015948509c2520c74f8eb509fa3aa40938e8d07f2223444b88991186207c25f80650bce36a4913948c9d1b5214a418e73172e3a7c27e8ea9024e3ad4a488e5319ea13842ed85dd0bfe12fc76188c7114e489ca128e8c9d3f5214287948281b35214a41850f01b2329c69c8e732922394c5cb8cf500560f7ca4284e1290607e410085bb1d6a075c53c84fd1d523a7c8c083f91d861774a1282c31d1a4fb46d44e9fa90a520c5cb8ca709fa3aa475a8d392922394c67a802b111a225c40f8065016e36a4046948c994f521428b948281b35214a4180d90a2e34e206ccb9719ea5214a4181ab0a1e3ad2032cb9719ea022c11694911ca600ac1ef80d90356049c54b80b30ffa0a9403292a9194d39cea488e53172e33d4015948509c2520c27e850f0a2e3aa475a8d390a9a06ac7469127284a36a47618bc385622a5c9638938972f5214a4185bb0b7e13f42878ea91d6a2f0ca2e8b969787520ca4285171a7203642de949702fe329c01794911ca616fc20c807f1ce604442108e9e972f520ca4285171a720364a4b817f194e516410387d30b7616fc02a80531ce60d5c2018bc306be2e5aa4bd4852906143c75a84fd1d52525474694938a9a524aa4ac5bb0b7e4512a49c5bb17c951662dd85bf2926516247ec73f126623f2a49d483290a143c75a84fd1d5216f42dd854d18255246a4285132905523e3ce85a2a91b449c746440b809a182c205548b8222128aa28c5b90b7e514425145018b7a16ec28084d9237a00642f69158a91313842a0548789c252162dc85bd0a81520e3e285b90b7a1f4ca40c74f0a8d20ee2dd90f30e0e068441d547fa85e1c12a3ec64b118e23244538893087e000c49c547b89fe5112a3cc05522b14e2e27d85bb0b7a4e2c26c54778b7a16fca0e48039006224aa3acb8f151215d45c654498b7216eca245473815251c62dc81f9040216ec2d2942103a951be28683faa8db1424a22546b808208e2a34c2cd0471) (q (ReplayFast.packedGroup 6 0x16f42df8d69083e39a24c2c62107c525663e285b90b7a1f4c310948117ae26149f693571d86515c30294771cd2324c63a81270c0e1814a3b85b90b7a15042878a79196605440d681ab1c3a45ec4ac4cb38bb232ca649c4e109d60f9c7614c758c0e181431083e3005200b44ac920b1d852f5e30386050c06081c3e98355130a4fb45eb8d5d18ea00946618c9298eb181c3028bd71aba081c3e983550c0631d4661c277237d31d64c293ed0c0a181c5eb8dfb024a16e42de8b2f17bb15040bf86050c0e17642f084e11a8a053c76188330a2624b49bb8e9e97af180c5b1c5bd0b7e105a597c5bd0b7e324c20f8c74930b16e42de89850a2e15024c2c621290525662de85bf2855211685e880a908717c4342481b845a0a9c16b892a8a332054450440d89c650321f1c3e300ca10346af8d3d00721f5c3e687c5040208e48bd82c11a323444363839f0d562f5c1d28b9087c70f8c20681cf0b7216ec2d2851107c510361f18041081a32da25ac6ab199112ce0e88086881b019440d8cfb0bee140467583e5040e1f143e9840d06ae32f4115860704d612cc3a78d010e7a50dc25a851919b2506c48088f70cda192c661912719c512d62598d010a0233ac01e84b517920d2c666812f02c22e4c0e8834119a512d627490bf19b112ce2808ceb0b7a16ec28d88432146334c666833306962d945b184af16c112c610f90b8881b16fc2de841f19be206c67d80650fae1f14363840d04ee4552206ccc90d5618142fb850119d60f9410581f918d2045c025842b272624043ff840d096219b42888cc30966449c1ec830119c6334c32582bf12b223da258c50119d616ec36a8d01096a12c428d8c449037507c8f08cd88cdb08b42fb939087c7010403287cd0f8a16f410085bf103621141f1876d0f421e9c8aa927d057e45ec13082a5265e330c67d8cc919ea19342fb86ab199a19b4486890f217a20044c28cbd083e09dc66f8c690c0a10ac9c949858c0e0b5c1a5824087c7211440d804107c601943eb820b040e1f143e9898506ae2cbc6778cfb197a1dcc3bc8d0119a649f485182bf199a0bac66186c719920d2c16b86ab16812cbe3e987c524fa2cbc3a7851729092cbe1658b2f23fa3b3c75e87791c6926164c2927d0a2e1c642f686e5007a1f6c3eb820b040e07e410087d3010e057c00c918d05d60b0415f81da930b2cbc6808ecf1d7a1de44c28e34965f2cbc3b9877719f626147174b2f99de3ae43ba8e25130b0b2c0e683d087c7211440d804100ca1f5c3e687c504021b1c93e8d87130a0f8c6778eb905960b043558e25073e2f741d28ba8930b1f5c10585bb189e1aac67d82c105d6512a1f1cd87054a16f42dd8d9f0d5633ec59782cb058252547178dad1d2234e411683e307da4544a368e8d1c1a396436883810bf626126c3c2a50b7616fc6648de71bba0b2c16085f71b76361c73c91451b9539e632690e101262434868889922fa10fc1c0854d1b6a515c6eb4d9f8b7216ec8c34d399d22153475648459a66206c69e8041196e01943eb87cd0f8a16e42dd917505961e9c68886c70d56461a40dc0411036357c65b481b9a72211440d4d399abe507c9048cd8908b509c3e687c50f4a21142dd8d5f283e33646698d0128da1ddc675854d184521166af8cee903750946af8ce28e7713f4a1d431982521b74422404180825094020912700ca0c642fb881b27da342c116864d1a721cec27084f90a1e14346978d431a3e0f948cb473ba24e342c2fb8e2b1a3e00ac39d8d9f07e934e640d8041224e342c18c80651a6634e473c8d432326456273cc0650632206c02091271a1634e46998e7922b338ac68f4e798c9a0ac49f685f700561cec73c85e89a7334cc32682b127da17dc27091591a8613f42898d2f1a3e0f948c08891122234e28acc64d056208b48c987731a3e13ec69783e528b14436281943a9cf3433c368937490370c6402092c71035367e32682b1011600ac8d74d97a586466240dd445224e50c440d8da31b220f7ca3d8d9f09c646044478801224e01948aa826126c251546cb481b856208b4a2280650bee449ca3d945d103639e472483e5284224349688dc09cf30194a22947b28ba206c32682b10bee0f7c01594670bd21b4473c8eb109c61b744278e1106fe2e5a73cc5171cf21c6240dd12700ca1f6c3eb820b040e1f4c2dd85bf0c06181c3028e9f0a2e39e438c85f10dca114c00b91591aba0bac8c645e980560f7c32682b1045a17a447b910d1036223454b85832301519e116803d00ca16ec2df8a791d7a145c73c87190da217c42f484531036007487e8a96a8bb193411685f728ba0f7c8c98a791d4a13a48cbc6d5232e4602a2ec64d056208b42fb8e491d8639341f2877328b31b54886519387be13bc962910323010c6602080651a7a0c642fd94451cb139e693e87cd0f8a1e9c1e38086863301940208d3d28ce3ab48938dad1cf22cbc2dd85bf08961924a228e5900560c641169193054a49f2a22c5151c5547ce00e8160965f16f42df86070c0a2cba8c9c3e521a223dc8c986dd0daa0dfc7068cf51d9d39e6a2a8e79084647cc72c473b8e76108c6915429903e4e72a10c64d21a223dc9f386dd0daa0dfc6fb8cf51cbd4dae2508d2aa5a339646c8864d26d527260978158896716f42dd89c88083010425992c78a225212913c3f9258e) (ReplayFast.packedGroup 6 0x57a746c055235539e63a591d29ce7183430787dc9c57026404a82ea9c3b007400a81130392031a70bc27d046938360c985689bf71f443e586f123a1379e02e84189b9707ec0f981d69b7700640b693429b5b194c2fa4d9f8c2a106a6c3c059041926d64da89bd08fe2ffa4dac48908f626d26bdcd7b0912121c4df4d7b937a122c6124d67849a0d5a6b1c22301be08326aecd7b1aba359c2158d629abb35ec6ae8f13084e3c5a6bdcd871ace35ec6b14d879aba3c426bdcd67086641926b1cd6320d9359e2178d669ad3181c1214d678862109483d4d63886610a48334d5d9aba3c942118f1c9abb10b42108f1e9ab309f490d4d47a5020cba69cc5bf01c6083266fc3e90c3a44f266dc4fd263916362a68e730b1a332646f88c69987198c052859b08a132f634580d5110e221441488b31242492c0824cb39abe1b22656c6990be9324e2eb81f103ea15ac643c7cb109931fe33487df0d6531d6181923098d30354242868b08b52fbe04c82a0965f1f0c3e587a0959b16ec9724a57844e127c08d483b88ae300237fc6d7063917a6211920086e71b9438a43698b7216fca45408197ba18841f1948706d2020439d835d0bca392409385e3191a10ac012817f27522044418814b029e0cfc70b917b19b206ac726850f165d020604083730dfe20ec13a85e5084617ec1ae862107c6521c01681270bd120ee37f83730102179421185fb06ba18841f19487005a049c41d85e987ee225c41a85e3190e31a419f85e89077009c2f284230bf6521c66d93a88dff0da41b980810bca108c2fd835d01ae18841f185e3290e00b409383f7112e223c41a881510024ea43198c690e7245cc52b81ab02960dd40a8436986d20d72336c2bf05d517a60d4815086e7020439d8ceb0c42010401485e5084617eca4383f7112e20541ae85e904ea0dca2f4c02927520dce2f18c9c810302042f284230bf60d7431083e3290e00b41fb8897102a00e42f182371abe09849d48cac81030d74040836984ea09c42f18c7e8103179421185fb06ba035c31083e30072521c01683f7112e223c40a88010c62463c3558dd1275231fc029811104ee02021aec62107c620ec2f48d810cda1b449cc8c9317de35642fd94870bca108c1b48a351076188463a83f7111e20049b082070fa60d5c1ae8bb086d320eca4385e517de3564211862118ea17ec1fb888f1002081c3e9837323821ce49b0835706d22d82336c83b290e17945f78d590846188463a85fb07ee223c40082070fa619b48e0873926c20d5c1308acd16c119b6a4385e517de3564211862118ea17ec1fb888d1186324c6598d69097e20ec44b88350b7216ec1b9814b03421bfc33685a71add0dce41d94870bca2fbc6ac84230c4231d42fd83f7111e20048e0873906e64d82336c76d290e17945f78d590846188463a85fb07ee22344618c93196635a425f85e91b02224448886ff1ade19b43ce87991ac6354c6bd83bd21c11bfe41d94870b7215d460545e99076521c2f28bef1ab2108c3108c750bf60fdc44988ff196635a42dc85bd0daa17a43b694470dfd17a606b8cb31ad22fbc6ac85fb10761b542dc85bb0b7e168c6b7840d1ac6449ca1291451a8e35ec2f48cbc9077521c2f28bef1ab2108c3108c750bf60fdc4478801112623fc44b8835196635a406b8cc31ade143c6c08cc91af620ec1a28d5328660b343cf8261277a1a1a41dc6d50b7220ea664ccb31ad2521c2f28bef1ab2108c3108c750bf60fdc4468cc31ade143c6c086d50cda358c1f080d712c3192c4b088f68cdb17941f080d7224e50946a3866d1af5330ea4385e517de3564211862118ea17ec1fb8897103e32cc6b485bb0b7e524c6b19127089a50948a28d47011235ec65e82b121f52fbea288cb31ad22fbc2898d810daa17e42868d6f0bca0f8406b85bb0b7e359c6618d63224e52546a38cbd045a112ca1286491af60ac48874cc38b7616fc22b854d17f92fbea4385e50b7e51446b384271c56358c22b8bee9967521c2f28621271635642fd8c7508464e2c6ac85bd0b760fb48a88d4f0b7232cc27e8d81067a1b5ca1791ee99674e2c6ac85bd0b760fb48a88d4f0b7214fca1d91bd0e723604368833d23dd324e2de85bb024e04946b494351a9d31d601683e2965f2cbc2fb94491cb12cbe6468025238209d40bf87391e75295e6508a21804a4ea22f2c5e5165e18841f1817f14ae3a7c31083e30f8a1f4c3a7873d0686288252bca5717bb144ca424a578b7a295c1ef948509c217945978949111e20042dc85470bca2cbc21880d70e7209d48cc4b638b7216f4a3f4a79878a1e9252bc5bd0b7e3ad24c2c12f02c1256600890be8bcb51dc2f2484186864d4231ac4ed0e09035e30186070c0a035c59794790c0e181406b8b2f0bcb35742f1c2772435035e31083e30c0a181c4c28e9f04ea2f747618431004e25642ec8603067e05fc06b84e10a1e13f41fb8a7918ea225c0938835102a052c5b181ab1c3a45eca1640d782fe181430389851d3e09d45ee8ec30862009c2ec85e30bca16e42dd85bf2876470463a873909d6049c1fb8a5f14ae29744468897111e035c41a88151002052c0398635030e15d402387e910812f763028607130a3a7c5ebc51307f526164ac862106860f8a4acc6070c0a16e42de8bd728ae25645978985004a31d40938bdc98eb))) (q (ReplayFast.packedGroup 6 0x4162a6ec0e308e1536ea2083c1172d536602d94b8a9af0bec5a554d5970a2e042b98b7ea9a7197415154d18446030c08b54cf8c2a105a994c1f32651533606f816f00c1532e00b8011049a42c4030401b8036531ea6394c997260dbc52954c786f60dc450f82fb1405131608c87d101c6118c08b81f30a6a1314973c3ed1959255e6b390e692a72dac4a98d6725cd254e4ab8b9306f6254aa41c5f5064a493200dc2ff2906006c35d94a30fa209e492d4aa1874a0ecc1da8aa0a94707cca51401b81760304364849f298e151c34886930d2a52c413f801b21665322a63c6952995520e08c849f0fa2151ca63811703e6520c35d86952992532e6cf805f04fd53262a387d1098a4742a63c5470d261a543e8820300b2131429a83ed23a153165f482fb1685530e169839d05452a7e21285f38bfe49fa266c7cb0fa217cc37884cd003d2a4654f8a9107522dd254fc3b3074a2a7aa5cc7d90f961f5c3e194b8a983196c22754bf81c6128204bc097012a083202cc059083552f632e829ea977028410654b9a376097a5a7c60d1163185c13f42ff85fe48ec4588b4ea96f276c0a38a1ca56707c495954b58cb644e2a59c013053d22c691d82f1116137ee28784f91bf552866ac8118a77b164c99f517d83e65282458c2ff11612f36882835495e315cc5c645c58b0217148be4a9580a205d2534c141028a2a5217fc69724762bc417f830314d10bfe5788697292648eca59830105fe25d44f994b506ce28ca578c697292648ec1bd94b3277a2bc4a5a8bcc898b131429a4c0188f63002a5ac247291609faa59c30324753f567ea8f38a9631f446b390ff02e6367ca3f8534a95f183432154ad8f321a12a55c4cf0de152a62f685f10d45529e1b78b9295ff165c2644a7394e629c41d48afe94e70ecc1d28a72a94b0d541a9816f04b5528e101811ca943080c08d41b18b0606c2a4fc185075a45aaa4ec74b1f15526e38787a0a93300dc0ac54978ca61a02a49c60d0c7d524617d8af2a91b194c3414cad8d3a32b2984d3091641522e03d8238a9070fb41f48534a8ff0fb437785f49247091c49144c5898a1522a3dc79d0e3551b6178946ca8f32adc3645473825e144475a547181de0832a36c301131d20fe04e829e8efb15b40fd85348e47036c0b4872283631df441f81b087071d541c14b4f85e2281a458c37b169d1c8e20187231161519e27c856ca4772c0c1b789fea40b48ec902545d80a601faa2cc2f1132151562cd9234a8a30e2414e4ab78d2a128a4c1cab728a20bfc17b8982a8a32adc4bc82f112f52ade1838301156d44fe2b684f90b59171689f85c495072a0c0a18b60913f227ca0a48b19162116a5e6c37b06ca2f32a26c2231a71512e2b58565032e46ca9c5c7e90b914c762c9856a93134e2c98e8988a88f27dc17d8a00a88b012c8d68e6ea86f436c0ba4afd826e08324fccafd13f60d6c4fc4afd86de0d9457e5319a6321522a18c60b081d50b60ce819509b92bee48090bd2829262657d8988a85705cc1ab44b38a2212ca83ec431130d41de00c807e9e533ca483b842520f950863e587c3283f0f143d354158c1650521c5c13707154dd608b937502314b0e795805f0d42367a8ccd19925860fc25f5ca3b06f62faaa0dc5210a8d50362a4854709f214d24d5c195214d25b64d5896d06d60dd44ce49ab93562e4c1af8976a7db4fb45c98b6906d6287a9f6d3ed06ea0d8451953ed979a0d7c534538b86064e2a578c2ff15e14f961788b4ca7230c0c9c853bd8602273a9d4c30305e22d129d2c19d07413cae02f825a8133039404c4d278c0e349c42386309e473c8c79584231e354e4e02e852d08390e2e1c5832ea7230c044d9538b86020bc44cc5377894204729bac22709412c062a084dd0a6927f6580836f13f94d7e5bb85e8a6a300449a8489f9096227c88e5351812e06ec066534384520832921c01324854cee1c782a08133026417345238806148a994c203022d41a6215843120d146b68d68070a64f1a84253531d85f60c344c15311826a137a984c37116054b962878548a4ff009c93f52d180aa469a963c02b289a419a93fd3cb00e149be355926f06e20dbc534526f97260dec50f4afb85f22bea578c30315e149b617086a2a497088c08e524981320322921c01700fd48ae0f881fd022d211601384310092349c4228070a43b044401780c8a3df088c0ea51e188be44e28eac055083546fea0b83f4a19f192c86751bd8446045a6a2c1250dfd32f62458cbc86330f9418c49ad8bf6351239dc73b135946be8ca933a8f5b0bc43d651ab860a49fa083c217020d465e10e922aa1cf17cc87350cf8bfe433a8c9c5f926ed1636271858ca31f09a49d251818bee4e4a8bec215264d45ce3f59242a2df08749244dad8c1a36b22f4c5fb0bd144661e99118a2b300ac1fc51518bfe4382887c47d24393c461588f109cf309ec73c4d6782de359a66dc73519b531d61db8c74a1f709b49f244d38e5a134a85cc4ff26bd42be1129310a0f7084c937506d842a49b2833c3df230125261ef8948925708b44954e178066385a832c2c926113c9628593289e3f038c8b74d758b7642ba1aec35d1ae93c760f881fd02353c5e1e58f1387a206441d04e0b8bf6382a788c08b0c9a0a1a761c55508a13ad601e81d102c13ab686d81609d3f15c48ea4e918062) (q (ReplayFast.packedGroup 6 0x1a54ac1c7f90d9955f63f4957cab03111423b557f8fde1e82abec21f091a1722562c223093a038c562811aa4971e7c0eb4ac5958a12740718f1f0d2a21343f886cb0d9a4dcc3088d771ae92b1624e80e32495271e298805d083901de26a856c80eb01dc00080749303038452b497b92f62b1417c89809327271c4c9557b882e533cabcc6190fb955de739863e97a34d145e8498f939e263aabac4252019262e5ac898a92f70c3417d897aaae7250c17686a1299d55c600f91df00a60bb2ab7c21d0d6555b610e83dc97a30e945e8556ba00640842788f74aad317b431f55679dea184431f5391a722261c1868b18aacb0ec41dc8b84aac717b402c5529aa52401c81884f51ef155862789004aabf17ac3404dc39b7a370c6ef555da00e40a42758f78aab700fc85f55598caa1a02aabc7112aab16843d4530b8f961efc363522d8f961efcaa986c690f340fc7fa485f8f961efc36543878c6e44f216dc75d1375079e17883a705061fac346838705b6078c0f3930a870f217c42e887910fe0e1c0f0922caaa718e489e408181020192aa8c63d02a71fd4366414d82a600140a6554f8c22190a537c04b0d5617dc13986050856425a535ca6b05f629ba6c9c60d1b2555369fc91ef0b59552e0d581af1ed954e61f49538aa9340b48098423200d463e012918e9d8b0884762526d8cba49b2901c1cf24054c763ae931caa8f1adca4952518d1e49426ddc72d1b7551563ae9454a8571cd4a154f2b8c3a3caa8f0c65b23c1134e0b684d2a60f0f1498351cf8916473aaa0c02f02225502911d22327154b0e30b92c2aa8b118c6cf55438d6e52baaa0d237019954fe18482fb158554e630a85f495d72bac1bc9538aa7b22e4487553b844e175a98fd31f184154e61bb8a52aa6b044436450938cb6112a600d535212630025a2c0551b3d2b06560830905ee2d12a9bc5391ae154d68498c24969b0bdc5a65533884210b482855318c2a119c8ea552f8f961f4429a81fb0ad154b61fc952b8b0a546e46f8890a3930edc5545123aa36448c8e45529aa523dfc2778f6eaa5313cc278900caa4f1aec08c55258d72046240cc8b91031548e0708116aa43185c12c4ae38cba0b4a4f9cae306f627a24f1c9f305f6278a936c61724d92b564f5836515a9542630a84630d451ace359922c9db313bc1fc4ed79dae108c76c507f8862109483f4927aa122fa2359c9270d654e36049938ca9cf539c42951dda3ba50127f4cf7b1fd224c48164aeb93d60dec575551f8c2e096a422c26d1089547629a8542a40700dc2829202aa37546c8e44f739ee63de47b7840d1eed546e27684f52009545636a87069deb3bd4801951b1de53bd6a8a951b08423bd2a8ad5151df1546e214842f20013bf677e8ef9204610c48014efd9dfa10b42198ef29dfb3bf42179008aa33528c959811d1a720162992cae11dfa3bd42118ef295c34c94215843120012b0656082fb15c1543e1d4950ea9bb1a6489894dcaa2f545c7868f05085a3c22a8bd517086610c48235517a09610bc82c4a2b86ce28aaa74c2e12979033e23380ce8ddf1bbca7452918c9a0ac4045929101690c66116838106315456212900eaa27402c80b84251dfd20ee354883aaa0f544ca83900908424052a89d003201e108c81155119f7e0ac47fe4fc9855a42247e452238fd2485a588c7eb244648c254cc575181129d653a83b707522c4253aca75074e2a62a87c185220154360a18a4ca10312bc8404fa3826a13627cacfa309d23e52a85c5350a8d54262408bde8d671fac3595123a2463ddaa83c427085a40027afc4251ebd3f467e68ee9085e3f4290cc7e9243148be11087ed245d54163f586b124d7249c9164b4b97aa0a0c5a549db8442086410989daa0db04c4378487ba0da21ec9355133878e44caa81c65b08be112aa80c7d90fae197415194df013a0832a7fc5970f4153f61aa8b6aa9f744149ed54f9809a09124d1c5110a9116762ce87a4931b268c4c654f78b2a48d2a7ac2f9166d526e2ce949b23a153ce01c80c6a9e314d42a254ef8b3a1e9a5aac37512d1271e18682f916a9264e4e382fb132553b6329867ea9d71b94287871693470c344d151f98fb21f5ca6c91f904bd5176017945c93374f14a4c401b8036266c1bd82f906e2280a4cdd4a71335006e00d8976a9d304ec26e54b18b261e824bbd4b106de0dc44bb54b197260dec4b55431936a26ba9bdc04d2861227e16b889e935300bc03f498d931a26a25a0c1f10bad268e17c8b40931b0bec4c6498b9346262a5acc30d26f5268e17d89a295070be45a649cf861a52c24c7c98f1365266e17c8a0c931f0bec4c7497592ea266c17c8b5892eb266c4e7496992ea0c3417d896892eb25d417c8a0a94d329a4541534d80224d32a63d3c5065d52c617c8b44a9371f2c3e1949a92a7076c28881d48037531ca58801b0d221a4c03d87d129d2295c06e8952a9d31f4417f801b298e1a44349807b0176254a3bec7cb0fa21df2a73c81d016953962118e6ea963531c5b586950d221a4ca588546a89f1f2c3e1859f289d538e14980a6935706644d554e1844e038c24d811aa9bf0284a694b4f84ee0d5a458c137214d131655983ab1535006e00d865329be046435c84c509362d3c35144c58036537c08c86b92926194c2a384c511621a8aa6fc01b059e0bfa82dd05b0d56) (ReplayFast.packedGroup 6 0x10ec9de86832b722b14766cecd19d12b16910809b22722b140644ecd9d9a337463385ed1aed56e66708e851d06480c69253bd8be2195c7418e61217234928c9c0070bf216dc2d985b10d0a1a1c32485f10cae1a9424788b711721ffc44c888f080e10e487c83f11cc2349427490b91d0520662db85b30126194422040b19cae1bfc0588d5f19ad125e34186850d2a1fc43ae87dd0e5a501a058c5b1232634740588be70b6e16cc24b86550ca6195c5ef8be508e653dc8c844978b6611e43418685246e2f949de9190816300a42db85b1054a0b0c1668dbf1b1e385435780fd011606a424b88190161464ea138e1507b236fa620c52517c5241e2f586828dff001c216842708664e1472b8e391916241c2fc84791b7e1abc39e82711882020c317890110ce230c8c98e471aee14942f6861d09b646dc8d98d571bea3474090833d0dfd464e2d985b50daa13b42608d1d02423a42041c03300aa181c6ab8277010531063108c411c8e1b5472e88c3125256ec8c98d1d0682509c70a4c418b6a16c46bb85250c2a30fcac18c40920f10b42138433270a38e464580070bf21384adc8e4709f213fc6bb8e4b1a3a180c30e8d570e7a0d0c1358dbf0d5e18bc48388ff0e121db43bb8317059a3852adcc4e10daa397446189292b723474addc343232556e627094270a2238547258777207956de3258c63218a19aa6d7cc631b5e3abaadac4fb1ccd56ce2db85b118c6123c45c88a4ab632f9c5f495310b9a1b12ad6c88d111e1ffc45c84072b5e3aacad68e76ab5f16dc2d886a9091d56b629295ab8b6a2f8aad2c4e91cba232444983f0a7d7101c87c83f109d23b329e8d3c502b546e62d985b10b3648dc60e50c18b6e16ccad74ecd99d232d485c8cdc9d8f14148e14ebb8a0a4f4237fc34b0dfd3abe2d985b127d539ee27483f7237239762d985b50daa12e2719c03300fd35fe8458d1c999303f46df4caf8b6616d436a84e5195e332425c4d41839e47a2657c5b30b621dcc272858497e3026c00f48c18d5a36fa01dc5b30b6a13a436a803b12710b4627784f51cd6480c690403ba37212e2003c2d11cba001c01a8cae800f00ec2db85b117e2001c6a0817f0076230440a8deb020209bc03a4cff812a026c4264c638b6e16cc325843897e3569424844078b6e16d486042d1800e350401d95ab1d5e00b42db85b30b62318c75d84f107e62234449888f0ffe238445c8587091e12440d081ab035a1a940788cff1c66101c76386a905a23b32203c5b50b62101c73d86110a4a18fc5f9853d17e1318e0038d41007656ac7578c630b6e16c4ad6888f1172123c35295b11d9a1aa4ad98ec6880f16dc2da840708124474301804b1afe190c13d8caeab6716cc2d785b50b622f945f38be30aae173429d9576ab63318c2d985af0b6a16c45f28be717c6155c2c985cd0a4e53b43ee55af811a10eaad6c0071a8200ecad58eaf005a318c8b083f51d9a17ec76385b30b5e16d42d88be517ce2f8c2ab85cd0a76149c87b9576ab5700b427583f32b5346e4746403b80763974217842d084232bc7638e7b00aa569e13e953d8066020a01dc0071a8200d4657843308523b1c73d861107fa004401d841d19fe149407d8eaf2a7a4db4746553d8b6e16c446288b9092a1a9431f853907f54b660d58e8d1992161a749c1ab0b0d3a362d985b5024e12ea707c43b1b5f226446d4007800e3974aad80070a2a39720c4c04b0811001e2db85b30b6a16c401e818919fe3a346d78ec70bf64b646578deb0d5e123c45b88b90ffe2264461888f07ea000c0028007087639ec74983e900aa026c00f8131025e3abc70786dd09814b666d78ec72b4e09cc6f54daf9d1a062467f803d1bd636bc11a8e1704c2569c6574daf8b6e16c415282c1059e36bc766864d0d5a17fc337953d091d3a36217842d08423a346574189831232bc96c842d08423a367638e7b04fa3a3296cc189195e00ac01e85b70b6237ac07e84912b5222e413e888f25b23b1aad4c02b0b6e16c4ad44189805600f42db85b10312569c07d82612b53124446088b9103e223c8b08ecd046a0a94161939d1b5d569e01e8027031216dc2d895a52b4e01c400480491afe56a467f8491118222e440f888f016a382c1528ec704f208d2ad4c0272b4a0624ad38071009235fc2db85b1092222e444791611c163b34763827915b1569e2db85b1101e22ec24855a5820237aa0c4c42f241a3972047d0d1011e0a240c487fcab471b7418e555185864a5a21fc64b087d50c60118070850b181c024888d050a42f497f4483a8622f9c2418bdeaa831c2c65652bd87aa1cac3ee51658cf217d289dc30122c938ae34b955093031fe4912849f13024af488d913b1c56550432c8684a8070294a0155a1893a03840b1959f80be567a9e6c6370be9423e394874e9fb300549e64fd7a11e097a775cfd71fb210ac775559f8c3a106a97ec39125f90a8634b816305420ba2acec5eb0c89566e37586e70fb9566639687dd0dd614d256ec0e505d50a8607282a080cf28ec4d7806715b9565e45d8890ab2b1b8436f87dcab271d7c1d05165843a4592907c7f52235036e06d920ea57b48943fc849f257a2602ac8c67d0d91563e39387250be920ae24587eb111620ac99c558d8d2e19f49a0558b8cf617d2ac4c7f523c61c94385874eab0f080c23a55858932))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc65a8c53005a083473d852d084233720adc3390106001c2aa85590ab618b41f88445092a14dc2e785cd0a7616540ad8ea709d2397446488931882020c7538c6107d616bc45b90b3041a11a423585352b32501a45bc0070c02020c01080311cf6123e2178ca482b70fac00385af091e19c40ad8021006222dcabb86950fb922de3008c5d18a210bc73d415b8ce242cc0ad8535025e184445f448f87d6001c2d7848f09ea43e45f0888d084219c44618e5d18ba399c23387dc891f16bc62a848f2aed12561f88007067218b42ad83eb0b6e16bc2d88479116e138428885390b3226d472e88c5119222e444988bb0d4a31146bf8c55092a19c445e4d7f8c5a001c45b84e1136a3974464889321f1311600388b709c226d472e88c9112614440418c410c5922ee041800708f222ec620d0f91a6d22ee31f94930ce222ea4dac8b70b3214e428884e107e2001c31686010ab6155419c83eb010611e47538d2d005a19c44da863f292622ee30888ba936b0fac3388c5d0b5e11e44da88bd81e21a5445e88ba936b1a942db85b107f2565c24a48b787e211140038083067218b42ac855507d616bc33584f509d234b47538c5d18823aac62281cf006e16b44da87f1116d31161f585b10ce231742d7847919d2311434a8dd50fba03f415b87f1137a2c7c2d68cc981c6462a622c5b118ba16bc4da8be7006210bc64d4c4198ba0fac2d784790ce243dc33f91b923d10fc61f88006917f1bc42fa462d8ab2155419c83eb0106001c2d7862d09c251bc7288c5b1c8e13b468e88bf0b9a14ec2ca957717f2113c247c695091d2fe600991f2917f001c1f888bf000e020c2aa862d28de391c2768d1d18b63944270855906720fac2d785b1088a19c44da803119162f9c2148e3908ce437c2a449b587d619c485985350c22119c86f863e917f18b42708559000e0fec1f88c5b0b5e1a549fd48bd8a5a11a49a1462d8c5a19ac2cb8539117919c63078670917b16c4613800718521be45c748bbab0e503245bc6950b5e123e739848e8ce31cb42fa466b8b62302a316c55906720fac04180070b5e14dc2e6853b07f6394462d95771ce60fc434a848fa50a17d219cc0070672110c1f8c5b70b622ffc29b85930a762fe460286f718050ce632d865f0bd60ce41f883fb0d4a020c00385b30b5e0fc416885cd0a7618fc6308e510fba149c60484e91d4d0fc62d985b10a6e307219cc5b30b6230741f8865b0cae17ac23c85cd0a760ce21f8c65b0cae197c04180070b6616bc23c8c6105a214dc2e686c50fba31142938ea707f613a472842d18b6616c460e4271936a120a058c52509f2155476185f109ad020e338866b07e2001c05882d10b6616d40418cd704e238fc24788b7118618b472386d51cba130427084ed024235fa316c5252441123e16886a90b6e16c42478495086603c46458055135109c616886a90b6e16c463195b3114a10cc45c8c8b092a01540179192810719c41f8800701620b4435485f90b6e16c4138848f117222fc48789090106322c31685df0cde0adc6df462da30236fa041c5f901061cf431642718ce20fc400380b105a21aa42fc85b70b6210cc64580830e7a09c431788bb121109c61388dbe917722fc66484948ce351bc335c66b000e19c445d84e10a2a13ec6988ea30daa397446189292b7522ee1fd866a8ce302c435480070b6e16c43388433091e22f4470936d1d5d19c6003867109c213cc1f390bf007e31b2338c00701621aa43b98eaf11c2244c729466b87e2001c05882d10d52199c2fc86210b6a16c423c8e4b195e1dcc72395b70a4a38fc3358433191654c460d8c15182e1fcc362466b800e02c416887730d5217e42db85b1091e22f445c88bf11c2243c4848eaf0ce219ac27982a50bbe3474318803d04c208d21f8c00701620b4435485b70b624ef445d83f11c7122ee05886a9277a22ec00385b70b62123c45b88b90ffe243c6208e6b0ee6394e7298670a77b22ec00380b105a2109c2198e391cd6324465795b507cd22ee00380b105a222ec21384331c72324428683e69177001c05882d1117651bc71c48bb81621aa42db85b107e3101c44e88bb091d0b4635486670bf2188423c842d2b5e56cc45b88b90ffe223c62090f907e2458449a84ef09d200840158ecd2b720fc427484ef126a16c416893bd1d4656c464d53bd81360fac1f884ef126a43e429292211a62327c0988055003d48862d985b50aaa304a168c4e905a2399a901c8a31031310621384068dff32b42378475013603ac00f44918cae17d2058d3850dfe001c2fc85b30b6a02c4248920300562b1473d83f51d1e3aac4468c410ffe3adc20385551cee149460952038dfe02c424880070bf2569467c8eab18823adc27c8be109ea480c69d4c418bf213bcad683f089233104248519381e201fa620c0070bf216dc2d88c41004e00ac01682cf198e1abc24788b711721ffc447840707e213a47664c41800e17e42db85b11cf60fd4446888f0ffe22e4203848f0d5e16d46e28c411ba92b1601590c111460fd2248c0070b6e16c423c9193158a124424780f10d4a1a0c32485f10cae4ef4065919124414ef62d985b1246e515460e52218bf216dc2d98ce10872229444c889b111a4faa562c5f90b6e16cc45b88b90ffe2264447840707ea24d487c83f10042000c01584ef09d2) (ReplayFast.packedGroup 6 0x4b9a1b0c8c106c211e441c84e1000e16bc2d8862b0a4a14ac233884d17ce0fec4b2874b12ce316c728959509221b1472b86a91849259e2d7842d1d4e318427187dd0ab23aca4b2c5b1000e1384613871b0b6216bc3ae87dd07aa23361b38bbc88cf1384460854906c21f2c27088c10c56149423384790df24fd41f488cd000d10ce216843319152336aa085ac8c57001c2d8847908e211d45f383fb0c561d2c31148c18a761384003871b09c20d841fd853b08f2164c46085d703e2057429284750c562faa1bac37516fd20e634e841108e918ae34a84672926188e5f0842d084e38e21b0c4e106c2188c38b80068c4b0fac2fa46238b6616c44da4361800e16cc2d886e50c460d8429d8ba321fe29941af8bca86c30d842d98c2086c316cc00386e30dca16bc312959508ce4f6c1b0836b06ea2d92312c6e30dca1b442d985b507aa095c62e8c5902521304466886d214a2cc21b0d0ff145e0d8450d4623800e1b942d985b108f2436442686950c462fd429d8a3f17ee0dac87f8bb28c4713840038d9310721b442d985b1183231244b289670a76313421686250c4618ac1fd8e3f0c9649ec631462b800e364c3158839800e1b8c37286d1107118ae0038d93183216cc62686e30dca1b44216862b26da2bbc6fa801b1681306600386e30dca1b4441c86a9085a1abc9b68df516832d04603c5b30b6a38fc7238cd70252130486590c0968316cc2da8b41241638fc7238d8f025213048658818968341946f248398b6616d47458e091d4e04a426088c7114e318c40c90c11d82369c8328cf289230fac24846ff832e007a37dc1fb0406321c2b6446983fa11a42b645918b6616445f285b70b66122c5fe80e3137516462d98c1e892f00d408c40078b62001c24b83ed8b6630721d6c46f08e21f440adc2030a69001e2c8815b092e001c1d683ed16820fc21d6c5b50b6211e423785251829001e2c8849702b611e41f886fb07d21bfc0ad87cb27ea11e42c8849707e21bec29583e90df219ac3e5856f000e125c3da81e903ca16c45568bd5195a1bc45c78311293e0eb48858838917b11bc23887cb25a51be62b285670f964b7a335c19d249d16462db85b1092e2ffa041c5b70b622ffa003c49702b616dc2da85b1000e020c2c88c35186630f42618597281d16462c884970b62302c29c847902b6020c3358083092e4c642a4800702b616c43e585650b2e30a2041c4970b6616d42d88c47188614e453288bd1895001e24b80070b6616c42c88083188614e462586f9174522f62d885b31179020e24b8591000e16dc2d88083186614e461d86f91731020e23c815b0b22020c335c46f07d21bfa041c15b0b221db404180070b6616bc3e187cb0fb21a543358539098655dc2b28e8b1d4e143472e8e5129da51f4760466b892e19aa5a0c4cf195916462da85b1182a125e0ad85b5092e164429e8b41186230646034c3188f223042da8c1a9833001c37e84970b6a2e2a5a0c497182523063f988c08b23125c00385b51682304c2c985911832306c37b8c06982716cc607c5b518252d0624b85b30b6a304c0ad847916824b846494b41892e30e2460c59316824c7237fc46f109a149420881fd0b9e15b237dc77d08dd173e3b087650be9056e2e7815b092f14dc29d8007088a125c52986fb1429125e1bd94a6888b303c1bd8a4882b7173c0ad8083000e16c42228eb3270a394427788c1181511169c283eb0b9e16c40ad800708f2125c37f8c410b6e16c45ff85b3183a11142e7815b07d6001c2d784790a4a13442af84c3099e302c6568c3109de11d46988c5f19da07d4071915f256a327a37fc5b70b622ffc2d98c1d188a149426884c3099e302c37f8c3109de00dc6984c458b6231066208c0b09d213bc7514c418b62230629c8671949e309c1ba8b8e892f11e400383eb02b6173c2db85b117fe16cc60e84430ce2392c24b8e570ee630a43ae87a10fe22304612449798b616dc2d88bff0b6630742d782cd092d19c662d8e4b0b6219c42db8bff0b6630742d78e150eee30a43ae87a90f4a43dc24b87c3184a310466b81af155a383484d92a6988316dc2d88bff059236fc90894d68b9f16c42da8c150b9e305e2da8c070a7a30641bd8a4a8b9f30e40ad83eb0106001c2d985af0b6a11e427085cf1882304c60c8be308861fdc3a285d72a7607dc4dc848b182e1a549e687610fb9310627093dc987316dc2da8bfa986313d42798e4a97c339c42108e50916f038c23a462d8a4a34822e7ceb309de13cc728955b1a6d0ce63008e7a82b7056c2d985b507e20ce460943f18b6a16c460a433982b6001c2c885930b6a301c60d86fd1715056e04185b30b5e16c423c833902b60fc445b844b08a2004c04f83fd1ca2316c5f084750b9e18b25f0c5b30b5e16c43e187cb0d2a55dc4dac53b183922de0ad8339117d0fc60ad8339116e0fc445fc0a308a122f61ba8ba291771f442338534916f056c2d985b10b9f173c60e43f182b60ce422583f10a4a11e445b82090fb211d245bc3f10a520ce42d7820d013e3b0a1f8c15b0672001c2d983f10a22112c45b84e9181122de2d985af18ba18b4733842117c918b6296846904190fc6003815b06720fc224ac5b70b6616c461c853718610fc62d985b12262114404f83f11a5a13d460e853718110fc630084e91cba232444991590c02)) (q (ReplayFast.packedGroup 6 0x1fd436543f38e961912121d0db1d2108d610c821d12e505ee347872281af552c79681ad1e79024e5548c110b02302a048c24301ae32840bd80650126024423c87d704161f146ee86cd0d5e0fcc11a8243228d0fce13b82ed27522c62121c09102f601946ee86af0fae1f1423c86cd194e1f340fc8201046a0b041658e25073e076454840d782f60f8c012850700c61aa403280d70126024423c87d704161f140fc85bb0b7e3774366811d0d5e09cc08089c5129e254403889cb101620543fe890b086e460445e8e8682f705ec11ac093012211e410585b903f216fc08d848282f705ec6af8eb882f702446ee87c504161f5c23c809302f639341f98ca10202141c2ff82350d5a17cc44882611222090c8a343f39c2e09f416782c10d960bac5604243854a0b049e48da2846b05ec72685ff012624d46ac8ca082f7024423c87d704161f140fc817b292a50946778eb91bba046c36580fd0d5a26fa0bdce872416259c736809108ae07e4105809108f2046c67780930b7e233c4d84093812211e437a93851c99024674d93851c9a0fcc03280910f72259465040919d3602441f983e3270a393427088c109d628bc75e40919d364e1472683f300ca17ec1f1802d07ea22444888897103e22340488ca102f63a1c11a8cef079e368c0498242879f0b048ba4235a70a39341f980650bf60f8c01683f5111a225c40f8891122205ec743803301ae0f7c04682431b460f3c6b7808104ee3af437c823512c23ae211ac2c304690f3e9c28e4d07e60f8c01686a907be08ac3fe83cf009a39b2121d3851c9a0fcc1f1802d0d52019406b85fb07be08b432887fd11ee0f3c37c8e6d1d7a0134040417ba1a24e1472683f307c600b403285fb224e5254a1288391b4633bc75c8f11273a4f2417e8ddc81233a6c9c28e4d07e601942fd83e3005a0fd444686a907be141c0488e87224e52546d18cef02ef08b404587fc8123141c74d93851c9a0fcc03285fb07c600b41fa888f1002223485e86a901ae0f7c2d788d9010208ac136933504861ff493f863102ee05ec069808d01220bf440248d9912e20d49c28e4d07e60f8c65385b90b7a3af449b88d91c0a515c28f8540926f0fcc03283e30a0e225c40a93851c9a00b449b8141153a01ca49bcebd0df2224c47f83f300ca4e1472685fb16c520e68939495284a368c67782b11d710fce9c28e4d1ab232843dc802715de3ae449b83f3112e205441c82a5166124de9c28e4d15de3ae45328e871abe33bc0468a3f0c023af42dc85bd09c21d2c29f48399abe33bc6ac8ca1103e20e449b4a3f9abe33bc6ac8ca1004e1ee449a8897102a2cc41528a3e96633564650823324fa2cc46994aef94ca3a1c9c28e4d1ab2328401387b90bfe192c49a8897112220544888aef1a662cc41198237007233bc04682a50bfe009c2dc85bf0cde1a94a2188ba9663141c13093a695df17fc6ac8ca1004e1ee428387d70416081c3e9927d22aa0a9413082790cde49fc03982ed06ae377435280f116b229be1af898c94cb4e147268d591942009c3dc9127292a50946d18cef1d72022c2ff82b1147f20e445d4a2fa8763a9250dc6bf0d0d26d607c8a6e92cf16f42df836092cb108ca3b8e6c926f02d49ce808d1b46449c74348cf81fa3772460c4f509d236a469948bda84a3ae245dd2c9126920e607c8ddc8a0f16f42df80490096141a3dcc5bd0b7e10c4212806506c239b237ac5bf1d361bd4210842f00ca39b49688ca08dff13a48ac91ed2a291aa609381250d511be636b86d50d533814a2b8ea4897f049c27686d5097d189679580ed2b3d188e3bd87b30d6116560c982250b2a07622c8c037255913de38685f4895b0f5c34f87dc8923088c06181da891f474436643618c22105a003c361000e16dc523837b18050d861b080070b6e16d429d8bfa88d7164c0ae419b83361bfa233c02f17e10d862db85b117fe001e2d88467000e0d843a4867088cf119c2708537182d119e003836108671fdc3f9871a87db11bc234884c87d305045cf43618b6210cc1b0800707d2143c60543e98b620fa421983ec87d3119c23c83e90df2149445e43e988ce123c0fe846b07d21f242938568891f110c233800708f220e424786e10c49123e21983610b62302c23385af08f2130c2b481fb03fe22ec3ee852b08e911b62e785f5088615aa233c3f1086710cc29d853706c21112219c361182d0fae2d69332875b06743b4839c86eb3aac2758e5686c316d41ba85b106c230521bac36106ea56ac1b0800709c20fec23c85af0a8a1d0c3a58623086635c42f6869d0e321d742c987dd03ee175a1bac5b3181e0d862d983eb06c20b4429d8c2086c30fac16884e107f6119c23c836103ea175c2b7873907d603ac07182090406001c37987b90f5e11b4310873f126e233c1ba848f075a10846488e79135250ac66e8dc501fa25b21d6c6f30b5e13dc2568535075a1f2436f8731092243a4abb448f885e10a471c43758b660dd451f446d86c211e41f591370b21119e1b081f508f2175c39c820909c2001c2d7846d0a5656543ee87830e2510ce219848f1ca10fae233847906c20fa4354846f08860fac39882090b5e001caca85f48d531f24297846887d3082410185af08f21f7435483e90822173a354c5350aba11ba315c90d2791119e3e88361040611b429a80070dc6) (q (ReplayFast.packedGroup 6 0x3a760038e9c9d33001c74c4d65800e35926ffc0071bfd366e0038d9a99cb001c6724ea1800e3a8273fc0071cfd3a560038e949cc7001c73151df92aa477a45bd4dd116d255e39789568e771b8c39d41078912041a873c72f21cd44d630b91f88317062c89a51ed81c621328e7c499246d47363f992709c3f001c70f51b9a85222b28d8cfe507023f0a8c9d593079144ee3f1913a936308744d848d1875655b2291c3c72399116e20188af11a2116c3db8522a3031a84a60516b8a4a250a638c0e318e1457e3a187490fb944de0e7809b248d442e35c86c12b294406393861ea1bf0ed4559504b92aa1d8c3b393cc81af035c8d849998d2a054a4bdc99912f52ba62b685670eba16b2183c30715d13c367868f050856412a786c42508463c32865c60107ed423666a832ea0c3088c4a9505b8fea47da4adc6bf264925564ad8954a0931fd431e874ea07f1cac5a74fdba11e1502436c33710d93f2644c938c9d7b222c92c91a29d731f2c3d24ea788623f6a4adc36f12b53a9639583569d37009c7044e878f921e9273dc5a10a3d39b611180c32a45396e2118f6e9cab0bdc8e3430b8616473a06dc23b01b5394e3fc849f0d9526c634589b09c9f12842558e4d81c611da71ec40324a11ad63f582fb0d6938de33585a8925f08043ee486d8c021b5c485886d125e4dfa712c72b06a52a860c88398898316d42d984c0898b131455045c58fc21712709c5ff056219bc88189349c134f2c0394e058c1653e26fcc74f1be71f243d149818d2e26021dec3bd22d537760d085a89b7b07ec0f981d89b531a542374da381da423237fc6010dfd367e5339105026e05726cbc5ed0c6e10da6c6c4012ab6075a6bfc62505d513161dd84c495431314550936e98b71d243fd4ae998b62ba26b7d2db1b3e0bb26b4c7dd0aba33ba699c7930f0e1f7268dc45d280933beacd84dc95872b0c4bf4cd5878247d2654c3571943186439a8d7099271e2418b4c898332538a643c49f2b0531a6071849d023531963f7874f0e221502630c6190e5235c25d3c0552a7911ee23d8ba695a31a545a2435994ce0d6255ecad105f62af262fc6530caa1f72561c2f91585317604b947098b70c344bf4c198d2e306262cc6e30e3131568ca85f50cb20baa629c7bf0de1314632986592451312696d94c118910c1e1848307137d312633a82e8946728cc1b28c48989b1b8c26e4c4b8e1617d2624c35b143d311e81f905a94672da41b78a32988b1e7438c4a83950626fa155c29f053619841ce428785560a1a537c02b07e90a1e16b864d1ad2002414344938926115433a496994de25a2620c7f5091d300e32c8c02987b0b1c94b4b638be22d8a4ccc30905ee26624c8c30705ee26424ccc307133130ee01683f49867038c06e844e986317ec30391be98431b2417f868518331fc43664bf9817a2fe260bc27715b1303e3e087d10d9900361c0800d0511300e3de829d013a0bb25fbcf2b2156484487f841e97e31e6433f4be181c20bb248ec0e30d2a127442646b1923a1ac25e5d1ff029927d61d18f3913ea3f225d9c4311b2e382a5d7c5550ddd2dfe6fc93e696cb0a543b383a096c70a448564b4d88ba379a5a0c2670d56181c2fb8a9d05ae2144424880104820d9c31749b5804626d259ec65f0ab21142598c45d2b3d2c3ea0192110899118604f846108992c3612e91a500ae0baa57ec45d07fa0044009938708352bd622e841a95e7091c1764aefa0c213d48244ac1a9f643fa55dc5f10e312a7616b8f1094fb0f4c0fb81ff059a0f2492583ca94cb1afc33f4a3f89de4562517c5551e4928062de9284939717b432249c58a4e1cda4d8c30d090a1aca28ec6d5024e1472265c1970996159a4b9c22303b1235e3f181870af644022e3c21d061a03549718c688aa7171c46b855292cb17b438c496185360274a5d495185fa1a343f4957d091a485a4a7c6ef27b524dea64837106f62852485c1292b4523de32b845091b318f436448cfa096411c2139044918318ec2fa48bd975e0d6c5bc4839a86e0832403c7c90a691ee6a9f8b4d15d11c8e2f5863e8df30f5c3fc86970fb91bd61ea816b15fa1a3e395835489074a640ea4437a3a21b1a18fc3d507ae2bcc1898af4854f095c1e983d507ae36f418f86f51b1a120c1538cd5047a37cc165868f1c250a9e6de82570df21bd46c682a71caa36f42418f1110a2212412b94151c6e1c8c71e86f51b1a0a9c72a8dbd09063c44868890d063e193415287d926e2393c3dc843708ba4b423dcc6f51b1a0a9c72a8dbd09063c44429881d195202a418f82a5191231949f747238dea36341538e551b7a120c78890d1121a214c403881d0152193418f82a5087a4dc422a8e4f25a2322463293fe8df309941338c891ab2393a37ac31f057e384c1ec8dbc863f0a9c72a8dbd0dea0adc155831f19a91bd66de825704c60a9c3ec8abb0a0e1be49a086f48df336f41ea82fb161e0d9450046f587aa1aa658683671641141e1eb8af8854f36f41e983d70a0e1aa44f28d8d09060a9c57b83a515e51aa628383a31b7a07dc0ff83d705860b3c6c6848319aa1aa46f993b12702396c68d81d5068a06a453e46a984ae0f4c1ea83d70d1f0e041a58b3c8ca3007400981588a0f384c1668e1307a607dc0ff942707960f246af924a8907095c16b8d8c886f184413e86430c8a) (ReplayFast.packedGroup 6 0x1c64196832b0f3a00541cf8239046e0a54625827f28ee4402671c0d9012251ec38b86e51be1309606c8c250121334e3a59304993314447484c258a1e047a611c33d23d512d613a802500e6288425a4ba39846350a546cba30b0215cc5464c2382fe32c260fcc1f005a009c6374c1f9a3e00946464bcb8696242a390c5b90b7e12a43904b4986da0dbc4f44b1d80620562558c6130c852abea32845293bb2774722842519312a9e0168bca94ff22543f24a7781f622ea4eec4210852323247ece41224e36423f2c5fb005a0fe2390d0911ba11ace87c802d27bd15361428e0a843716e42df863d0951047e3a591c081b3047c2a687cd04361f142b787a70cfa16ec2df94230f4a1c842dc80d90d662a9ca3e851709fa12846958e211d024e0c74b40d981b21ace2b781f90402086c3e687c528b6153210dc11f04360f1c2a6d49b0e4216ec1b7854c8437086c1d18721023e15bc3eb87cd04161f142dd8aa701b24dac38887a10442199c33e82c728fa0bac3f28575155e29fc34582fb0d651f9660f8aab22e62d2210dc5b90b76086c98f83712905086e390811f0b760f1ca4d837104351c862dc871f8e3e2e3a10acbbd06b62e3a08fc5b9023e2e3c2dc871f023f047c2dd821506de520a10ad3af13a9047e2dd88fd023e1f4c2dd89370e421f9450a821506ee1c448248aca8fcb1f4c2dd836f06da29344f585712092145c52447218ade07e410081d9023e1f5c11993410ade518a25ac0490bc9086e9918c2e842b2e342b88b88823f16e4390811f03422a9c2dd947d0aea085460f8b1d271623d44448c74823f086c2dc85bb096a1f948c3811f11fb15341b7949a823f1a1c09f85b90b7e2c7c5ff811f1852293c34583b9060608647179505039a18840208cfa8fcb086ca4285170ade086c3e687c528a51c865c785b90e3f0dbc52745af8b5e15f42b88c228b5f30442b98c088a9b277452644b58b7216ec5538aad14ee2abca3e94830b722ab418183b1245d086e2b787cd0f8a07e410085bb22ea075c553936b096a51f42a68a77155e1a2c2d787a10f4a199c1d189d504364faa2d7d36b01b21c44a41854f86e22ac22a6c56f040207e48ba81d7096a16ec553947d0e4216e42df81ab0942339a25ac56f040207e48ba81d726d61c842dc85bb0b7e307455681ad0356334c25a94230f36338c680854d19d6515c666833d171d12d6390856f040207e48ba81d70b722ab40d58aa7184a1a2c9b580d90f9a1f143d08cfb0e22309c3f2854f096a01922a7c5bd0b7230542b7820103f2075c06c936b0e22309c38f86f30b7630742d7862109fa23f42a78ceaa6d716e42dd8ea99d5230a460e857b15593aa6a4f8ab30ae62aaa390c56f040207e48ba81d7154e16e42dd85bf26d645d465b85b9163e1c8434186591d511c863908d3ca6d751f49b5549f8aea1604611549b8b7216ec578caf11729520e2dc85bb28e951f62408aaf0aea307a06cc5bb01b22a66a3e857f153151f65558571155151c62f88682a70706b49c14aa78b7216ec2df8bfd17fe15d455353c780224f1aa21c6d50dae3924a2b8df681b316e455685b901b2302aa1dc7270e4a1f448b29340a86f137437187590f4950a68b4848f0d9618e48b252af8fe24abaa12c5932a75501e8ca92d28e0f1b5c2fe87750c9a1c1c49490d110ce00329ffc34302fe14729fdc60109de1dcc401893889f713ec1fd4af195e22e3a5d1ca8f0af62e8a706c41d1ab9087e10f81029b0f0504796476185f648ba030c2070416018226ac76109aa383202ec05d1b0d4fae18186b2a7cf4a640eb53dd814a198c14f53cda6e6114432f87a6a79708ec8dd861301014ef6075801ea74f02fc8f7537fa62a045a9b7cf2b21b2567a2a9c187042a154a000c0010016053a9a1c6130c22018400f533da096173c0cf53318eba1e8a975d2e30d8d4b9e560959f28554b8e3e887c30e9d4b862fa89470c7d4b7e31e89988a130f1c0ee403f807e04c4284815ea1af1854abc4c418c16013416b840f21ae50524aac955188131564aa8c549897255462552d592aa562a6cbc9551b2d4b4e4aa92ea96c725545b148c192aa230227bc95509ed119e4aa846688db255423645cf92aa173a21bc955086d066e4aa819a89072554241448f92aa123a964c9552ae148b64aa922ca537255494d529992aa4a6295ac9552aa50e1e4aa8386a54f2554ac452a192aa563a929c95524a54a764aa9540a50b25549e6516592aa4592938c955293549664aa92a0935725544d5524f92aa4a72926c955299522c64aa88b0a4972554a414cad92aa32b26fdc9551bf536b64aa8daca443255499e521792aa4b528ffc955266146be4aa91aea2532554894519592aa46528fcc9552569478e4aa924ca3a325548f1516992aa4742856c95521591eae4aa87aaa2b725548b4515392aa456a8a1c95522a544f64aa914283bf25540ef50dd92aa44f2859c95521b942c64aa90b0a14f2554859509392aa429a00fc955003d17d64aa85f495bb19d4587909315b947d60ae83cca3e71f2c366492f83fe24ba2e2c2150b8923463f188d08d6b1a3435a45c7890a171a53ecd5f14f9235e1dd88d6850b09a41424af38eba53fa51fc69715e51be63008a3e846b088411a41978b721be203bc19700ed34a60038d289b9f001c6e74e43800e390a64bc007192d)))) (q (q (ReplayFast.packedGroup 6 0x2e020ccc1991a03065400f4cfb8d2a52ba677c7cd262933aea838b451df9125e905849699cf546477a4ce3893a43a266cc48724c933363fa863d23ed32de789839a90fb039c06e84a88eff18449c945518efe21f42a84bcb866e2f2a658c05b00ae036253bc02714ed329e0258275085605fc0128072993b18049004c8d867a3512641d2c31afe3caa637c1b501b1146e28d908a98bf00c41b44c5d98ba317c7d284ef1f25317e27184e51f3131767ca8fa6984b028406c4c23889e113432f8568983f036494c836897bb456caac46df8e26017436f86e10d761b0c0fc405daad21c4a007c00f00b92e8e00790d6946b003c97049ef801e442a4f6c00f22bd27a60078c5c93cf003c62f49dd801e35a24e7c00f19dd265e0078d329073003c41c4995801e4ae24c7c00f21c525860078960895b003c2564243801e090a37ac00f0de9259e0078fa292bb003c6a34947801e55da04bc00f012d23f6007959a91a7003caca483b801e55ea3eec00f1fad1f5e00792bc8fa7003c75647cd801e358a3e2c00f1ce51eae00791188e43003c94046cf801e4c4a362c00f225104d600781348cdb003c8fc45bf801e4a0a2dec00f22c516ee00789468b73003c8dd451d801e1eaa286c00f22a5140600790ec897b003c87b44b5801e4492202c00f21c90f8e00790b286d3003c367420d801e436a0fcc00f0fb90366007820c8123003cacd93108103003c0da86ce80cb003c02e841a80c33cd413b8ed28083115c5ef400f86d216f42dc8541001e010403285bf0b7a07e4a0e842307c6036404884e10a1e13e43f28e7d1cd2224c36a88ff2b75003e280800f008301845bc400f83f251dc71d85bb001e397ca21806101b202442dc85bd0b7e151c2a0873909c2144427c8d1f1c92049c1b480650bf2109c3828e45125201044618cd9097a02040148403080a25743fe43699ab207e208fc5ed0c85003e6128bdd001e3364a4a8e4103f2036404887d70f8a16fc03284b5289251dc72c8e3b00823914362883a80830da40fc400f81b202442878bdd0102047c0208029001d0206046808b11f9003e06c8091221a2f74724812703f251dc71d811f01020134032826b045608ec1f2800f109638141a58df70dca339c38b420b8c02308a0fcd48509c21f3406c80910f8a1f4c390850d09f2144460f91e70e9e259c0fc826f1bda1ce4030820b1a3e34bc69186d5084a455a105c26f0e723704137860127fe375a0fcc7cd0fa61f148f3874f12ce521439c820b01b20244288850d183e13e40fc84e100c216f42df89ef13da27a433684031a4639a471d86010a391f6e3008a348417521406c80910a22143460f84f90e4213843e680610b7216f40bf8ba307c6347c69789670daa082c69147218b7216f42a387cd19620364048948509f2327436a850d191a18042888c1f09c2018439c8c8f0e09082e212942f22ad081e36b834b1a8a434cadd41f98f9a1f5c10587c50fa6081c3a7904904f20bb40fc420781b20244a4284f90a1a13843e68061040e1f4c5c98b6b06ae09e403283e30e7a32c472f8eb1024e26b20fcc0610e42082c2dc81f90b7e4dda390c98b0e411f362dc85bd096a15022f2c5ed0e2d16ee1ef83e11c75140606c946f012112de9af8e04896b0364287809087ff143c38c435d8a1e168a10dc01111a5080601e851b25590186030835d040e1f4c10d83550401086e030835d0fb61f5c3e6820b0f8a086c9e58279046608dc008801504b64904533421b80c20d7410387d306ae08063a590a480c30d746ac87d70416081c0fc87d307fe08ec1ab84b50bca455417684b7066e0d04030917b022e086c6668db50402320a10dc0d928e60242100c5b90fa616fc07c896d2092086c4b3920d2122263c4ee8e6480c300f43e9820706ae35643e6820100c237c225bc35d0bca03640488501007a12d43e9820707fe08ec1ab8d590f9a080475884b71c6a0ccc7088061825e4bc41cf8293003e259c03044b787ca32c40248ded0476082c3eb82ed045616f40fc85bb22f60afc16681171a0236c4767802301f2022c54e82d710a6265c4ca84b7001d17963e9820707fe08ec1ab835d1ab217944e78cb1174609a41ad89e6939f179411b8039002a45dc25a87d3040e0ffc11d83570b7a16ec1a183370682347c6898cb71a3250d419482bf059a34bc1bf8d0b1a7a13a4427466d9962397c2128e7c8bcb081c1ae8d590fa60ffc11d835701b202443eb820b0b7216f413082ed214a41244b3854109c214342f2866d1962397c5d18e7d084a0d6c513466d86ba35641a18d1f18de348c30084250092273c64245e59a220d0c6f644b58fa6081c1ff823b06ae0d746ac87d7041607e41199175022e0bb4852904913121c821ffc35d07fe08cc93e82791b020d0c68343ff86ba036404883ff06860cdc1a084b5250e353ca398d52896b1f5c1058d071a3209e430982bf046e0bac008825a87ff0d743eb820b1b024a1c13c86131a8608dc19f80111c6a19b412d435d80ca329c1f18343067e338c040835d290e179471a83ff05960b346808ded1d9e26d42f18cb087ff51ac72f84230bd2225c40a83ff174612d46584ce399c61f4c3e2874f040e08ec1ab90a499c70f8c19a833f0476036404885b90b76143c6718ce7291e37c2673c0d90122143c3e9820706ae1f5c3e682010dca) (q (ReplayFast.packedGroup 6 0x518209ec13d003d269e1808175222a092c90981fd0d2e0f5c4d387f12b2647dc39091d0934f3b7c1808175222a091c90981fd23ee1efc1d091210ff21f0434b934104064844acf950a92e325c41b289a69dbf05d49088301222a567c123824b2426080c0fa81fd0d2e0f5c01082a507a2509c6af82391db6075c00a83a1065a2e6437487f50ff2503276dc6551d9f1d8c2fa4e41802239025ddca010e6217d2522cb85148a0d7c5dd417582ea3ab615292a892d725ac1b2899c98333f6c2a44391a7e6147c181c5270a8d05d61808021054a0c0c3f891f70cb21a5c1eb878903f24a844b68c1904720044009801504fe1ef412582df18aa05d450085d50a8d0c0e1808021054a0c0c34b83d726821fd432c92a103f20e441e5430386023ab418191f6934b25bc1b289a49d5b502c0104e738ece17d2734c5cf295537c601c92489b834b6c9ba4db591fa364609a91b29ad31e5c0fc4bc7a61a3b22530ca6106ca2f1a6a9cba30835333e6678f971dc610947cd4ccf999e10c42118ee0999f3b7c2158f9098070f241e887951732564a4b6c7330e5e17d21c7c19b0ad50a6632f81f882eb0f5c14c838f0bea036450081749027300c17443058cb217d2179c01d02e90ad61c780a10f790ace3c4879503f10aa66f882a91e0e108478242a9885210bc8224021804201c6152823280c309cc6c84021854a51ac7a9802100c23f541548e1704f208e40088013297a0a7c2f583d91cd20c1403884251e9e1074a158eac85530a94954807100c23d4c152946b055225b418242a9856a0acc7ae8edb08623d82038c02105e101860108f53054a51ac11c8011002600ccaa8806107b2333c7948ecf05e6109415480711e310bce03082a5047200cc0108f5327521afc08c946c80e31afc30895451aa618fa030c021054a08e4009955100663d4ca35826107b23ca47678f2108620bcc77480610d4a51b40788119093a3bac7aa406187b23d4c01082a50472004caa8946b1e523c840198ecf08624ea2010cf53054a51ac13082d507b201847348d691c2e09e411c927d060a4b6c78980110042469c0248f4f084a50544258813144201c47398f2e9ad3018418091f70fea0c0e96e8b6a86030a94954827f048e0c0a030c2a50472004c03082791ad23eb4030c2a5047200cc009801107b251ac13f824b1b821a5c0308e110836250c908852b0cb236d43de4061854a3d4c11c8013006609fc1258dc11f4a1a94123823b004249f41ec946b04c23ef49088f291e423b3cacf85fb1e320c04a22873901f2018479d4fbd854a3d4c11c8013006609fc1258dc11f4a1a5c12383d70cb21ef42fa87631f7a1b040fc92a106013ef67158c209b830a9411c803304fe092c00883d928d63704708841b281248426b4d11502c619643de81fd1ad13eb615282791f5a52341764fad84060f941814fa7a5422daa7d2c6972452038408c922b0f7a315436085be9b830a946e093909ea70a948ba4f51a56a1e9a7a7d053056e3d42734d04d056e3d3a154cecf1e523f4421782a91ea5354e6a98e689f4707dc104811c9f2b10648ea852d0bde0362667cccf0552362a7c9d09323fe029a7aad59f1e313ca67a782a91f993c867aa82a91fa53c667a882a91f9d3bbe3e387d90d8d233e467953320b2108c82749d993b20542776cf2920d23c642118f209dd7009c2fd94449d4f3bac7778ea71dd93bbe21184251ddd3d5e34287590be925b64b682b71eaa10c47a7496da0c610c48264301860225b2786d2a10e9d38467868e1120893cd630f90dc9e1f279c4cb86849d2f48ac8f743059e1e0adc76942f59d2e3d4a179c30505ea0bca4dfc301137d3c4e79a82b71f793c2605194049dd33eb41548f349d9f3ba41548ed29d634b8c9a04ead86064d045b54e9781fa03e47844e818fe21b1c17f8e7da2d21c2c9714e73856e03e47874e699bae1a02181c3031465399611d82570e420d3c4f385f49cbf0c04a2c406180c205fc7974e598b5216b42e794669c932ba42d24e458fde1e8a720c019259138ee29c89429c6b07f40fa81d89c5f14ac0fc41c98f921efc3a741bd839206f406c49bf860626fa20fc525083d35be02a959f1add21163e28404860b0bcc18288449c4305d406c4e11a0a210c47834d438fe227bc3c08d429bef18146c84327864e17d26f8d04f1e1210948234ded81d226a26ebd2a10a1937463c688d29b8331443414db58f561a126d8c30327c936b629684189b2317ec8df42f38092181c13980270bf60bca537c5fb282e29ba69ec0151731349e35b92970cb2300c0508d3c85e7349c31882f3235936060248607212d35fea548dac85e30bc45a14d698d6e34f26b1c02700e23f244054d538caa10126a7c5b904bd351e04b80c89a8b1a4c9534d438b7217d269ec6390d7a16fc2fa4d3381ba34be097801e9a571dcc3bc8ffe9a473d5c9ce4d1fa1ba1e82583cb0706de511a583d491160d342e2e78d0a9a331e243e24d1383ee082408d4d118f821f443654bc5835a1de45494b9b86ca2f121f2cea506ae183c31f43e187c20f948084177a73a05dc40b4b998e420cb2240c019002e18dc99e447b89022e6423e847a973312045cd84871731342e32f84528ac315844974d078b9e15aa1cbc39705452e0e1e9904b03f12e06518836313e12dee8829233286912065c18b7b0902) (ReplayFast.packedGroup 6 0x4c9454f44298c7a1fd415289f50d8e47dc7cb94bc884f0a948ba8427085212745dc86c1270a09440668021054a3a04915823924fa00449d384190836354c29283170f0e1e04891851f23912ee621386bf08524e1401082a5264a45d421386b90d8210a412880cd054a48ac54fca9f047249f4ab293a7234229d254fd22b019a0944152927d04723a5c0098a752aa216fc07091d714df092c62a4a63849e0e42213c4271ea61274ad080cd054a27d4651841b0bd652cc11c49098fe21e8a213cf53085203349c289090042109a484c02112123b447a0842517d5242601082b92a262faa423c0211e920ab47e344579e923cfc2118f40885309dc82744279e7e0ae480540cd854a033421388d92552357c08c442784a20084066863d1ff603c43528261054a127424f93851fde17ec2138ff12b3e3ebc9548ef10862009c6c0442780423fec2fd873901e2098421193611dd624044848ef10ffe225413b81111f5e3cf488e802b0a4252241fb40cd953e094401084290232211c54f8429023232cc128802108523bc454f8ff5085e046421380f104c20a9431c82791f5e01242f98ffd0d6e0332214c42704a2008454f86a504c20a9403d82771c2e2b4436687c1092e3fec7d786071fea3fbc531842d14de50ac9298f3d19fe5072213c25100422a7c7fa80f10d4a098478f8ff1084e3bc408c842908ae3fec775884688af09440108ff50852012c0788261054a09e48eb8bb92776482c6938ff31fde115c7df4bb99fea10a402580f11ffa17cc423d20b1fdd109e1288021153e1a9413082a504ee385c7d784971fea3fec2138fef14c617ec1a48e6f108e381254fc25101e21a941308021093a127c9c28fef153e3fec2fd8c931fe2567c7d78607187a567c5dc4c938bf603c413084231dd639bc778890104ee1ffc7d7941b223930f677880270862012484b4bb9a096507254fc251270a12740788261054a18e413c827d0d7e2a7c651841a953f008454f445788ae358a54fcfaf1ffa3bc47f78ff100922a7a531cff51ff63fbc2168a279772290c1b38a2694b30edc54443918cee4374790425187223ab412881191abe2362128cead07220a941284a31a2562f9a128c7f50c7a09fc11d825714621ae452c81f90fae4a84628825094b31e2432a868484a318f413f87f51926005c1288c3d254e34d2518c7f50c7a4d048fb8d971d621a446258cb6941328c452c8a0902f6298a6a7cf7b1cb63dc21c8cf530721336e5f28b4317ce3b145e7439199b600841528ead0232549474086bf093e1b04a13938507221a144f385470a563c5269ac317244a34d21c8ce810721324e11d825704be324c6a74f5d8bf617dc8054f278dca1fc421b4cdb9f5a4cdc7938119093e12749159329054a09fcacf8b6b0a8e1524a068ac10a6a336c76b84ff222e3d727d6cf270232127c8314f27854a385c13b90509e3709eca9a4f15a64a2faa739c10f1ce5397e390928499df25b41aa49bf81424cea010c2a5004208ca359c17f09ea13cc78a438982fe3c9c2788f1a85ff075c1e84021804233bc4df417589ea1aca010d0690ff2397c1eb82a502ea18f417f802104f2058c88a82031f5a0d441c48239216700544ae4fad82ea18f45b5452f8a5e07e272fce5f19df33bc0384d19ab3a191468c86849ce7042410690929b830e843b18e7287231e6c3cf8789072136c64f3868299df33bc0ba82a51f5a36c40708e1704f237026d8ccef1b6142963b18767118141661e981f91d9f12d47674cef804245ec82c40cd9c2e3e8c95994a319de00e4a8c8223234e33fc0664fd58f923f5282cd0590232127c834c1750c7a418e2a38279209541661528e1702e9414e10d92f498071fc460181f8a0a31b24827c49f209b151c825d42b16d505d67568174a08b493c0eb501193ce1a027edd1e50e9e1cac12f4fd781724a6a7eac66512d93f4e4d590a701b13f463b493a49f9f279c3b54391872207e27e6c7f10d8d3f264f787189eb34eb43404edf832a036409983a0996f45a434887cb046608e413f8011002652e414f8cb685e7005c1794c718ace1daa601cba3083a1cb48e842f1a1fe250a15bc8fd236505d60ba8e5f054a08cc7d68edf054a51ac0ba8c03056e0bc2601cf591806088c638959f04fd3b7e7ac8c0302ea00841528d5f023248aca928e81237a1b0406e8c3d1dd23b7c11982390d0a3c3c00a86551eaa0e841e54f559eaa2e627dec7f525d53a060fb8209022d300e7ac8021054a300c74083d098073d647d6922b054a00840ba9525284e29f411c8013002a30f41e883c9180619dc4b687aa9f5b45ec0104fa58f7e47ca7cdc29b1f2f004c11c4d359a6a09fa7c8c8d30e293d86007841c9ebf3cec04b819e856f3bb415b83009ebb0f447adc22303ad3d660ba8db09eab0d3c13f4f4f8b721f726b4c78b1ad13cee089810b01b13ca633b87f10f123c864b681f89daf1f241c68354996f0f2c1918cb684bb015c12e4e41802e3902180c3011dae10c47af4f198a763c4e00784189e0f16b42d484f90cd53c163f787d682eb05d40384ed58e6a151a56dc69707ae1fd495081f8934f29b443d8ada86033d647ad842b1da905d618089a723ee05d43fc86c9244a484425149a7934e0c040ba921300420a941e583c91dd31e7c76f4ee389e23172770cc5d09ea41d276fc1f503fa))) (q (ReplayFast.packedGroup 6 0x19e42b280c10176255c8b2896d049e494a2b2c093096a159413b80710cf215944b6807b07aa0d5c1a99253058607ec0f9820302d645f40538c690d821ae4a1181f90ed225722ddc96d06ad1596038867902324ca4a92896d0d8233bc1ab84c7849e399225ac09300e212d406080bb098e044478d8d1124a5131e25a80930aca18f4263456580e2030405d90b107aa1b2413f93371e7609341aa813723c5131e31c809300e212d406080bb12ae17d49c280c307aa151c2a490ff28561cd44e4824d146a478c38a84c70642147c973891d0b5112d604984b50b7618f43fa93411b2e3ac434884f70aca15022ddc4b50126151c2b2c5e3285512d60388093265224dc31e868f02ca4d0434891c08127024c5b54459802e469a102c2bf22d9024e25a80710fea18f4a1d904902ca024c1eb80e123ae38ac8fb89ef14dd059631e867d0b75024e25a80710c7a50ec82487f50126030c0b2827f04760b3c16582c104ae4d0446c930b1b2e10dc34891e12972536408984f70dc645fc00c8f5f0b5a15920b2c63d19c5024e25a863d00e250ec824915f0fea08149a08d970d2213dc049827f2b3e43b42a04093896a01c431e943b209208149a086910fea365c27b88d926163bbc379915f15a20454086854120de1c6400e86e30a6a05940fd821500f6057c086811500c611e422c90452a5e024c4ed95030b863f4c7c988ed050220dc43d818106ca29a222cc56f0b5a168caa683c127ea0e8c21a926511d222bc50488eb0eaa1162504ca0906ca0dbc5ad4a0994220d6c51248eba4ca23a4457822123521162102c4b50c7a01c4a1d90490de6457c3fa866717ae081413f81191d025494acf82cd08f207e47e487510a7228243f6926511d624645228ad7a3264c92522cb5d148a0ed43bd420580e219e425a863d287641248af8ad70d72081429c84f7283a09dc30f4a0994120dbc5c7420598b208147e4445996a211646024ad780e250ec8af87f522fa50a43868c58896b24ec0389127096a2b5c3a2863715da549c740850c95db12d46ac8ad780e219f43f88e7d0d8d0c9e193839e896b01c489384b4934f04dc06c44b5927601c425a8c7102321b0c23c95270e8a2e0c5c092251cda0a0443d837715ae269c576487b949e28dc52a887b13a92e0625a8c7102321b0ca9380710d7e1d145c18e81131e2e0416982370cc235325c0c4b518e2549c08c86c30e8a2e0c91583a3079a08dc8aa90b50ade2b541bb8b811caa281a69ed3fd251e44221b1c363145131c66ac84b5927641d46388d3d00e21fd48a993371b2e1d3c25a84f72251454e8b98d3ca0eb41d469e4ce399c601c269ec07118e2486c9158d3d2616454c169839d052a24ec8e0d3370fea365c3a791bf89ee441a8a9cd3d243648ac0388c71057e24ec99b87f51b2e1d3c25a84f722a534f690d8119245601c463883d32a4a1b0416682c3073234f411b51bb8fea1d3a671c2cf2a6931c649d807118e2338c893c0c1046d338e3fa86c70d261a4499b874f23ee4c2c671807109ee08dc8aa87192436004c371922b224e113c9fa85a3216931c603882cf00e219e43fa9187093a1ae490d823725423c349158e81002607e47e488d3089e143c27e8c70a35b3f2428785171eb5316638c8c590a8217b48ea8534a3270f647085187a436046203bc0770b5545ce1678070a2c7050c5c44dbb865236ec1954a09941229028afc49d25bd454e8c18718a27f1ea499885a4864f0a54193839c9fa701ec1e98c891fa544a6160917f0e3141d61658070a0df01ec84990a7026a14d2770c0a10545170683a8ee120de3172049c5c10125449e1e694d305a5449654383bb1709446689f85a8956704d44e74093812615f42bf8ab2a21b4ad40fc510b8fe2474486e8a009a8718f488585bb1a8609422ddc7f11dde16ea885c7f11a8b1b346a286c88b774cdc6cb8eb10b76312a6a1c23b04ae1fc433b8d431e19441e3728718a1ef045408680d8a1db536462c8534a1cb210c4aa4a638fe208ec12b8a6297772eec0fc50e38fea365a828d0511611436e34b9520889b028c22650d792da494a869cac10a8d425e05c80bf003d01c6038923a9f9f064c7e750698aae168a4fdc37706c627ea831c8d30e2d41461dd8a70a09f1d7c484504b8f961e9a7e7c1ff125e06447e74a7b876a0ecc53d4915922a441a58fd22f163d2ae68c983d08a7f1cd429f49e193c20d9455c491d888624722dcc2570b71402e27b83fa94870ddc1bc8a429f833f042188ee69f8f375c3224fad83b6077401892989f2f07ec05390b09ea70e9c1db8a9a9e730bcc06c48bf833622fa78fc32d1e2d2b5e4f8836515ad38862de8e209e2b48bc6054a9995323074605857915591f9e3f3950e9d8b234c3894e6f9df610ac80947318e62187a72dc56b0ada13e48d949319e8a400c8138f751fca24c48104dad87a603626c0cc4b0f45358e01b87d29a6b4d5c3a74d27804a4ffa65bc3d11ff932ce330829c99470f542fa896d0e425292649d1a726a2019261ec00f1b5a03625dcc3011d4e0ac47764a9f97ce2fb45518581146103367fd8ef108623fba038c0cd00e127d64fa80212a223ce2214c60f0e6d109e87f8b6a819b3d4c0668ead023103367a984270c7a127415280cd2b3e0946954827e819b0944066842708521ae431e87f5270a00841528ead2456) (q (ReplayFast.packedGroup 6 0x1d7c1e450f5a4fa0772876ca4724a2281a86fc70f0be9432606280bd24a5025e04b80c6a16b389425a50b391fa135a858c039046d067e00c819e8b7f47142df919ca0eb19843b55073ab3e1862837d2b108ed417e03884a2a08b07e43e286a28ac3158406c4fe981d648e26f3c7c50be91866a1584171bce18641ab4cb18d4203b41774b0d8c262c3239bc1f917461cda0cfc017033e32c2384c96d06a51c0e38485dd0e053f5666f81f88e8f1d1c3a0850d11a61c627e9c68d24313f3e4d3832e9eef32b42374f5f8a1e16b25ecc3a5076a2f627a9d0bd04813cd65f683bb15452f46288953a970b4d145e88b849e432cbc79a4f1b828e05144ea4f0b9e162a241dd8b949e170ecc86f4eef8f1a1e0453e4a7383f629ca0dfc1cb037e036255ec14115793bae0cd856c9dc71e143e24ec98b9e15a20e3c1c7037603624f1c7d11fa90c2619794a912b90bde4f1830905ee282a62ec01f134f04cc4d34a7b94f61a1a476c6930c3d17062e08c5d09e623b275ec7810b72450a758c1931d6134ce6568476957b34cc55e4eb18b323d6a72fc9e70f021a02729c25322010db61b68e529cab0a642254ad595aa2baa559cf6f09c63dda2b0c5611565394e1bb8a149b5b42843728137826e04cc6d6832a9c273fa48194dfb85321142699c3091a6537c63f7874e954b28f45be8141154936c638c94a911a50a6632d82989b3b155426c4a43948600b40158f2c9b2f19346914c0182823de2493cc01124d35fe27b92e29a9b088c66a4d3385ee2ce2693d41d1ae21a748f64d11957619fa58ec1311639338e1ea872b13cd12365c889a1091a2e3a602cc0527b9321e3f78f0c98ff11749c391d498e31fbc3d24a7d87aa3c82535ca7d061229aa59ecb3d03f131a62cd81dc94ef0a4453b49fba42246746d149e193f6278262cc5eb0c852d465a882d2980b4c3433a4bc38a7a0f9a5c1cf7509e6409a5c0c0552a892d465a8939496ff500c1d6939496bb1f443e586f119592d461d68ec8924f249c5f34b498bda19025a2c7430e922bb64f3867e95ab3a9425a4acf83ee0752564c9070c852b0e2f684de950346541764a439e7e00a47b749f3948627ca53eca6b05ee2a0253dc78d1b6129de12985f494e707cc0ea4a6f88463baa52bc7f5170529162178a76840f0d0c103457589da349a2a9c5750aa51c1e19d8706944f3d4c5394a25876229ea4c8c6b71afd26060158bc291b3008463f48cf80424dc245dc02123b10af601082bc8577008415d430f80420c3a457c2c11be11d563f99424858f509c53e42b5858e0ad22dcc23b0b7116ae01388ba845b1934709408f845a023a24fc07126e9125e186956e89030be475e42b185622dfa193c021247506568b291690c3d024e4c88ac280ef065419340718902024c24f807100ee5644957860d0fb24cfc33e946f1302089c24b88d90036339c5f544978126127c2408071224e0462240c0710126127c03b8d592b2101de049849f00e201dc64386c909020b3ca924481812601c424f80770d920b3c0498077190e1a545a28071093e1b2424b84810b560b3445e950707b2233a2d5c09314ae037424f87f90eaa123c19290928903024c52b804f2a7901de049933f093e01c403b853d0c6e1d1445784811f46046425e80c30b9e16aa457c09300ee18f40388e530902449ca9344818126127c11380770c7a260431b92050e8a01c424080c1219212d656a836386ee0d8a03bc093093e01c403b84b510bf0b3c08c44b584fa01dc56c84818126295c02795a680ef024c99f849f044e1fe40388e5310be1a446ac9527023a30cc06180df096a12048f194291bf601da25ac093044e127c6ac811d01be394c34884972a4e18343ec898100e2120400d924b19ce289a240c0931ca618343224093948a12d456c88af0902024c51293290d1d29165228093115e1cac24087f5096a47dc3638693294929a68f19328948b22bc049872b090201c452280c101761272522c093148a05bcad3932893e329a41b7836d13e129a650e8377159d21ee43d8b4906ee284a522c8af012612043474a35a3e248e2504c6bb0d8624ba465cd9d1196242a24ed0b106a912065048a35093a22bc3fa809307aa1cac03880c3021602ec06090b10226036409b91e309021b1c348930b1b2e0b2c6c091c089031fd435d848103f128d604988af093a28d425a87f50d8e47dc51293291b2e29141918436948b1cac522801925ad291653392e2946b282404988af0e561fd425a83d50d762e0c8598236944b12d490d4a09893a12d436482371ab200e408c491d86de2b2a476c4e71dc641ca475c01704b520de3fa86b71cbd159635b86bd0c26328a24ec49d096a2b6224ec4b50aca12748c3456580e2024c4768679115e25b48dd86e512aa2f5c3fa91690fae459433e84b507aa15947e484fd0a1e247490d88eb24564ca42b383570c3a289441b8a091692449241bce11106e2d24a6a4a2595ae21ea504c3d92649247637280710cfa0e341c591ad079923b6038867912da0f5435b86bd0d7e1c848be91650c260d5a475c09307aa01c44758f1d22fa04648c591ef0f9a00c469948eb80e2024c33c896d0cfa12d41ea86c10d721c847e7915523dd22be25a8aea90f72d2456448379e163fe4139905e8eab45f460783548acb5014a11801d21e912d60498071096a) (ReplayFast.packedGroup 6 0xdee1bd8b9a810307fc040428784ce0a1a233d34d08cd2b4e3a58ad28d3f1a7c729459d8fe61672383c1651a850abe15787068e631a743984d4d81863532171c65d05c53e5602a8f949f47550c7e34c938c22324a7aac7c11ea9339e7d18ce69bdb04246f64f9380f63e4a359c2cb22510e263598388810307c4040536181364f326c0c7ef1b0101860138060a6bf23fc38150e580423fd47a282ad1f852c260fd820321c929c694c81da8b032c24538858116094d46835818f12a520fe0ab8155003d0b8e171883ea68b17b439794a4a67f477c8ca82eaa36346c47fa451d8476095c28e5317a62e2e4a99ecb9507562dc2769c7c11da54cee2dc8356a65b3b6c1cf4077865a01dc195452f8a0a14ba991c03d0fa54c7e127835696ab2d547bf833f1ffd2d561a083431ed925d65aa8974a62f0dec50149d186f6274298acb91061a2682989c9a706514c4690691ec985b063c0534471909a11c434e841c9387270c1868c2c9c6f38dc1e652ed8a7a0fea5c1cb83204111be86c8f2b08dd4bae1c581d6a5c3409c3bb90209dcf3b9c79b80fb1f8547cea1c819323e5485e1249216a5bb3ae4a7652c98a7a12aa95ec1c3036e16f295cd50108ed41de00a9076a53726bc1868be88ac314a42938560a23f4b6c88f51998bf6466223ad09508e94a5e1e98328a303066c6a2511fa23e4602942c6151ae1090e12181d488cf4f142334ee38f1a3b8a941c52d0a8d3c0680c95751e013c4e69c8f12a2db45b479f476b8fe654ea032c0650832354c2f6876b0a4a159a574c53915d14a068f8937ca4cb55cc07480ed08314916856924524810e4629b92ec85eb0bd41c8525182164c5a925c7810f1a251a924c4f52005491e1619418a483477c1735225a20a147a802c5cb0b8114be47e852e967b401480684e5200d17362e68b3ca4334b6c5f084a4a23f19d488f520fa422500c6d15205aaba139cab05127a24e2de2900c24b05c2375a8fcc0eb04bd272601b9499139204b41cc4f3ba932266c095812d1e7511be238846f01d6547a8f9d1b7287217b468351f1a422567c856956305cd47b62d08508a3d731548eec1fd03ea0752836c2e9215a0b9c3e887cb23be04bc83651ad813e501251cc3a5076a28e284ac0e7277935ee6bd909517d145ce23a80e711ed3ae63e18eb884ab077484f909b02ae4cb412a8c1ea24f0ecc5514e878f823a1a874d1dd28451cc62088730837307140dc80d8a0d7004c9bc4ec78c1e265a297cec70aae14bc83550e5814e429a83fd0dd0f4941e697890a920eb1bb4987439581b20e547e7506b91fa46da791c7c11e45284650883ab144541668ed9436a09b5064377839b07321baca164aef95de3e227b0c1930acd3c8e3e487d117753b8e387878117464b52769c7c90fa21f545dd4137826e0cb254fcf35153d197e32f91388cdf449c3374e099e4641fc835842b20f135162e7856c979318f411b436786ce0dc41ad8bc8984b009c0248e0886cf2e4c1b38b6095a7145c38b4a759dc60fca4f0d0071df610948094983805a009c76e496da1ba1e8a17ac2f501fa0404769463994ea3cf21c8cf3d1fea03ec7784195813a309200bcf610ff2005c1c889830cf209fc4b68f0d254218e424c86b9096a0f5483988d3032918e600b8f6104fe1fe436686950c7246b24c1c391002e3d844b68d4509321ae413f8983254e440483984b49307005c1c88d4504fe3d8435c84990ff225b429d8317082e260c3a7872b13c22b4c010932493070c5c03887430d0a416467189e710262b4c4c18dc29a8b3d8400b896d209a1fe46a2504d802e25b4872839094af1cf42fc857492db005c13f8aea9277105c20c85eb27b10e4600b827f0721186629d841887233d841c884990c32005c3fc80710d8e47dc31c8093264918e6a6790730a7624ea30cc01704fe21ea1c8c6c9002f3d843fc8a570d6e43a431e8639002e19e48b28b6b14fa25b43768352802f43a431e904d1ec2295c874863d0c721adc35f87f917d63bd45b583d528560e4430c80170d0a210c2219074a1d347ac7b08aeb14ae1fe435b863721d219e441b90b4a1d31d148f59172802f0d8420e801701d623dc4264a57926e1d1487486bb14ad43a67b089370c7a14ec3fc8071241e1b2c87494cf10f6024c77a51eb87aa12d252bc63d096a0f547128ea502d6295a8f3d2b5222d479629389dca39326bc17c8b42a09b00849844f6180e241347b091c904fe12d4752820302c6024a030c43100c14766a3c86c6a3af15046a98534a3933d8482687f504fe47241ea8e251d4a1caca1581f304061d3c37291d723b219f48b281951746150428b850f1f9e0e346de887b1e1603328ecd04d1ec2472471287f50e561d3c3728436a3af09fc11951c99ec209fc25a51c1803203bc4d351ad9aba21ea73ece7d0f5546a63c289eca34f10442a05075909a3ddc075841c97832f041b28a5487270e4c83a4a6d94da02bc4bf4f61a09a46a41ea8e251d4a1cac0b58a571ec21aec35b91a69ec341348d483d51c4a1cac752816b14ae1aec31b81f303f650ac7b0863d1dea21ea52bc7f514ae25728d4d04d0c7a12d28d3c63d00e2483c049518b9ffe3ff43b98ff8a2e714348b9517f8a4a533a8b9c9e70d0945b67a484311da1457e03889aea2a7073c9235127a2060fd27cbc2031f2d2d2e9178b4aa24b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc33b86b900e22eec15992a10f360f1c0ed945502ae3f647a78b459cf615123abc59f02ae1cde6af81dc8317076ca2a8157246e17543f9859f239e062c0ee8dbd03b207f40ff818d196219ec06292990eae1cdc771870f1a651cdea1b8b450e6e11dc3e894f08e6f017c23184130b76234c39b4757a5ba1d5a658c157246e17542cf818b03b207fc0ee8dbd04ab126c01c8d46831748dc24d91cf03b651540ab87f30b3e0e8c1e383c50f121e6ca38825503fa07fc0c682b51962062c29b90570721062ea3883fb09ba170458d8c0d136e2f4c604818b168d32c66d18cb10d4238bc4a142558baa517a0edc157246e17542cf8657213a517a0abc157246e095432b909d0baa167c7ea93bb284e076a7ead23702ae095432b909d0baa167c7ea83c7059e076a7eac157239e44b412a4e119b2203625cbcf2523861d643d04b3daa360fe2538cb3d172e44a23abd07f082a11da0abd27d02ae0b3c12ad27d0eae0f1c3f9859f04a9167683b8e9082af1d5c93e83c70fe6167c0ab82558f521e9c28b815f8bca43720abd23724fa0f1c33d867d0b3e17540ed909b0fe6055ca1693ab0a2e3a1c75c907f02be502c02a92bb0949057e00881db031a063c84d909f268609fc8aa4157a46e49f41e3867b28aa167c2ea81db031a3fdc0ff909f0eae1fcc0af801102ae151476985352a8a3f520afd27d246e48341e3859f0baa076c0c6818f03fe426c84f919f0fe6057c53891250a2e1674029907f0eb20e548ad82551c211d5e2cf87f324fa0f1ca1787a728521d5c6cb944f0a1a48dc2ea853d0e9648249d5943f19be45549a0824b049e50b406189a927b24c9445e4e119c22510ea219445a7be2852a21c3a506b62eaa708ce11171550fe29e93ab0baa440430c8465041a00f40af542fa46e175429e859f275649f41e382cf285b00f453854298b3e49f41e387570fe61ea43d2874f0cf61d64a12c8c122a91d5e3a18e8683cf50945c68a1516e22e449ef875703ce38941238b36a84b0dbc1ad8a3714a22934514875703ce38941238a06a83707243d05417a0e64f6a8a2c53d126d41665c4836f14913fde3f9859f09fe3c9482c458d9fbe3fcc7f78ff70b1a3fe2226d145089a075a837c20320dd2d4e345868d16a55036915940ba49e486a6e8c7f10f0219dc35b8dd11bcd4bf60fc92b51d894bde890933325ed45363d492fd2afd417e11d82570a193c3e35f86828f571a1c35b86bd1e1d128682f84a085430f5c3f881f90f56437412582a093b31b5c09289d8a29712648a6445b81aa452c22d8820a80301e490d53ffa43604729fec1cf1e754f962829358a4d70d4c37285f4a08b0a64822491d86da24744f550b5a16a2baa35ac2fb24d61ad259fcb3f06ca281a9f0d25316d54f7e1b2836f16bd412e3e1904a8a031aec2809062956f01c455b4dd79bae18fa57ac61115e94f664b4898aa55f1a5495753d784f209f400b51fba3f618fa9e6d2651b453d3e47e8bbb09bd2fa62e5905f28011b7e3a586de890b2fa44d7848517bd201e6d1847703fa07d410188071e9d1cc6398910aa6ff1cc42e74c5381be4dfa5c5cb7906de28ea5c3c7c118a50886110821914392966801901b204e3dd4812864b14b105ee5af8b87171605ec59b53cb844e038c24d811c819f185406753bf87f614dca1f4c2b985e19a461553bd80e2249a9d7c5cb2a512dee28f852516f54ea603894c4a74f0bec5994d918a5236429d2c7771a5640d2390d02f0eea40c21c9c721072607e2583c021160d4e2e2fe85f720653c863d091cb1e41081610283d0a713181c1225387853230ca9c1c74b22854c065a48716988f1f0c3e587a290f3311c43c4ba3974610728a1d5690e2d2d163a4874313ce450c5a2869d0f0227b2436c34b10d94aee23b85638146158c4974b9b8f322e6a1cbc0a1125e19841cb529781c601c4250494f929e43fa206cff71ff23fbc2068ff2a3eb0ca48e3c015047146a644c84388e6f1e043c68736a29f1e3c3c1892ea1e34f84878512580be007a881c0a3089d42163d091250f51420e3a586468ac7158c2284f158b823c52828d29d235140ee3ae944a9d4f43746384b059d4e38422c0ca25160a16048e34ea79d4e0ab41804f019da614d21acd265241d06ce0d983590f51336e66d8b1483671f043e481b32525365e3e392ba94b317f4339910321f128965128a5893c3544c4f087731e0101be01383f9229e01ba5dcc53d124d296652c905085df250c1778cb1299d157e0148bb91d4e0c046cb8eec827304e42af4e5f80e240ec08c4aaf8f921efc72f455f8146157c5574ba9a66647d259dcb3b05f62ea282bc683291a241c1fe865700224c0281dd4bf022d163e0d5858e855f3fe4818902f1fce0abc7e24fdda0ae4214841903b055e3f72931c24725b540ae1dc926297334a5c5cc45679846159a5cbc4ef09c640aa077d471172d025604a80ee95072a0c9c451f9a3f211da9bcd4f513412a0e1868a82986b16c42da85b718694dde835844ea307460c1e6537598964a842564f39806e057a770ca51061a25ba09ed299027934061cc93d71a012afe17c8abe813b0a8c770809d1e714dc60fc861f0b9d4dae0aa851c93a327445c95129a05213a48184fc7a54246ea7cbc67b1bad394e3cc8d109a873e5c7524b45968a4efa5cdc67b0f263c32359c6b322e9) (ReplayFast.packedGroup 6 0x140625683c70a025554422c711126d142698b837106de2832280c1570a9207641e387ef0e561d3c280878321ba1e8c12791550a111e8e39590c9213e3a92284d0b10a1114060ec87ef0e561d3c38584ad22660f540ab81f9195a31944a7917f282d12b60ec83c702ae19f42568501108a1e8c2554845908a19f428084ad089a076433d8909002238ca484d24300fe013c02a805321ae0b0c94f88bd27b2541a422c1570a0212b40ec83c70f47030c927849123de2e6c4d14501a43612b616781570cfa12b4255844d03b21e8c28091550a111e8e161867d0cf609fc3078beb1dfa35744bb91f112ea2d62307c7ef1d7a321a280c1570cfa076433d85a117e21e4c60c44ad82ae088c0618e5e84ab311c7e641d9878e14040ec8255095a167e3f7863b12d912b61e381d904aa5554173c1570a91040e11a810284ab1d2c12a956905ce12b45698508895b16848a142e784aa18fc309860f21922daa0ecc50104aa0f1c0ab867b05ce1e643c687810b3e12ac6bd87010c7e551c4a3860f095a3bbc49781f707a6095c0ec8cf51b9a37f41a5898c8e031c2c460459f8186356484d94d085cf055c17382230186356472f42e78a0208c40ab8255078e35ec255867b0a020ff42cf863b1d4e1684173903728fe09e4161870120ba3fd48239055068613a47c3906d13251c061a083d9204d0b9e2cf83c70a0219ec3b6825502ae12ac6bd83fd059e1ce446086d1054a068413c82c30e020b9c83691dc8e03262c80190271e8a3f0c30087010056022c9a5892c8b3f0b3c1e383fd02ae09546bd84ab0cf6140431f95472ad2183c30986110b3e09f4161923f0f4640dc19781330b760caa3d1c98b1dea2de22cfc3c707ae46bc4cb909a8a03140416782552106167a3abd003204a3dd480d802d219d1c3e3e08df28b3f14041e38c47018609542cf870f12f62ac4174470f8a020f1c3d481cf225e030c2268255054a055c3b68c59095635ec8988a588b3f0b04280c50122aa47b2280d15504aa08dc00a859f2a9e14022cfc3c70b3e19060ff8ace8b3f09549808741078e07743c1878f0f3207e43e28ae3189514061e385010fde167c3e487d10faa1c9c7cb87a28b3f0f1c5398c6904aa055c08f8b008a030f1c5398c6904aa055c3208b490c1e1374a8e43198c9a0c62226c44d07f5128e3c7878311a6379a226d20b262110a606290be84ab19f43f883c704aa3d442d082ef87f64f5a12ac25508520fec1774429a16247b2177c2ef070f356400b42ef80e2055c17784a3254a28d2177c255078e0bbc2d083fb27ae0e1c85891dc870f0f1c12a869505de16841fd92af070e19f43f891330c8a56743088477198644c416943878cfa1fc49a083871c8a140490d8c81002d0bbe34a867d0fe244cc1e387a70a1243749b086111c6a11da12ac2552412076a12ac67d078e242495a915483b74f5c8aa41b3810a005a0c5d06b0545055e3f9818b03b6055c0d9874b0e1610da0d9c18b03b6167c0d941578b3e076c0c5815703671ea41e38254832f4efcacf8016831b01a44bf417b82f62de20abc2ef03b601c40cb93c7246e26a40d985450b3e17540ab899117ae06348e7818b0fe617943ab841b2272515462693db04be005a177c1b3246e076c2cf85d502ae01c40cb899117ae0634422818b0fe607740eb8dcb0f0a07fc53385010bca1b1c95482390fa2005c008918c8367167c91b85d502ae076c038819713220634422818b0fe614dc938870f05de11340ee81d71b961e140ff8961125e06cc21486c6889b065c8ba41b383b6473c0ab859f246e175427e8d75089a062c93888450fe6278c0fc878521ba36f412781b285df076c0c592710fe62f5c90d801723a61b1a0cbc1db0316055c3f9859f078e14243d3930b1ea242c20c6c1db246e062c0ab85d50fe6167c0cb83c70a1203148fb81d90f523d441f989cb0c260634a034197a2ea48dc0ed82ef0d2e0f5c0c581570baa1fcc2cf81dd03ae1e140fe89b7032e1a5c1eb88d3147e1b1c2808537085126de53a86c69323005400c8fd927cd21160c587f30b3e1d7ca0f4415a5d60772177c18b0b3e076c12ac7f30f4248b411941dba70a055c2cf92370baa09540eb818d0326063c0ff81fd030607741d18509233e076c24d818b0fe624dc29e853b20a213648e5914d0b8237ec1778b1b0f4217043a88c0d17a62d1c8b389b685df0bbc6d14255a46e076c0c581570baa1fcc2cf88451322095489983c7289e03140ec87a726c207f494c875b08ee10542098c4b21be15124c8c18b0b3e45ec6cb425582ae48dc2ea859f22f636f412a81da908b062c2cf917b0f51076e0ed8845078e51aa422c1570b3e482c0ee415f8f52057c3d347578bd64aac68f452397de26fa15ac36f12dd076e91b84a502ae167c0ed81dd0a4645d20f3c7a128361d6c3ac88c083b745141e283c702ae167c82c81db03f6064c0c68937123a14ec26c85c114ce1d0c1aa81e713f1076e0ab859f246e17548bd81d683171d5c1e381db28e21d5c0ab859f246e17546af81d7056a0f1c11c8011058e3ba4954823303b61e6c3c4818b0fe621142dc827918aa3f6c49b484585ce09fc4c88844937f26fc0eb41db8eae0f1ca358757058e1d5c3c492370d721fcc33b879b03b651540ab85d50b3e0acc5dd92a11962075c0fe8091168932c691b87570f12)) (q (ReplayFast.packedGroup 6 0x6d405e907926d649cc86b40e985820b2c0748aa1139103a616582cf05820b9449e80e909c204b426281cf055e2e543bc8777206904b6aaa899a81d30b2c49e82cf01d22dcc1d583a917422a2c0e787a881d30b9401b80e9098a073c214935914e103a616782cb0f52073c506409985960b0404c887913350266160921105aa0b948aa826105960a9401b80e920da2d8c856924101321b8c2f6812d12d2114c0aa8fbf1fe63ebc4958851109250548f88ff082ab03a41609155006e42b42f6906d248a0b3c165898b121213144ba8154931700dc83682e901321c6c8a9904a81d34554160921105ca0b2c01b827904ee092c956808726b22fe407481cf036a01dc2148c2312d210348f89325170924260af90dd167e360489b869b121125a62e7856d226e15a2172c51d05ca266c03b89c290f307040e7803726d64a5492042e58a3a25a443c899b006e4554160876d02be07044ba815526d60b9438d415584fe49040aa874b0e3525d60af80811c650b964ca871905ca1b844f64879a2aa0b0428e8969059e0b2c01b906d04f20f6496692111466129443c4827804e209a49ec3330682233a074cd0101d224f228ec51d14c242c228ec51d006e266c05e82cf266e12745b5899b017a07040da851d059e00dc3fa8975266e3ef482d86c7241a127489a8517002e41dc79c4975806e2f2228ec12f02be4c6c8c481b5038202f428e866d002d25a64b4812f13160b041659189039e41e428e87a312e92cfe949904b0a1925a60af8037133606d40e080bd12d2083406c801f02de4f624b4c203131625a43478974966b1f043e487d1031d28369e2908a8f4b37a42748dd282bf350450680a9241a08f40af87cf0f8e45ec3d293cf04ae0f4c1ea8b351bd236cc6c18db706960e043bb8bac966b4f3c12b8ab905ae0f646c54ab987aa0f5c59f4a0da79e02a4906823d04ae0f4c1eb8da11c02376416b917b1c46146e199838116690c6612b823b1ab2483400b415f8fb21f1c8aa927d059e057c363920b27ad057e93e83cf22f6283418c927d059e45ec3e385170e961c6c0af81d9278a146a3ead17b14190c6693e82cf079e45ec01b8b7115720f54851935b172e095c3e383d50faa0f5c5b593d91a6a377c6d98d831bc6374c7ae860706660c625cbc3d507ae4f646db4b71a2aa095c11d827e9573030c87541cd839a2ae25acc09b18fd0b8688085f483e30a3c17087d10462494a0c8c3d303e207f40c89322969300ac9134b47805a32fa5a2cdd124952b8eaaf8ae30c7d2d06a4986e322d12c6e3fc9206960344ac5c74ae38e9a1d148084acf83361372560d397014a31720ccc1992341183e307867e953719849c9850d0b9e0e4c67749fb9ab227a2179c2f3032924f6951893c8c6b1b5431a43a58ca62a6c1d28a888ca70ea41d98b708b7f1e6428794ad10860c5c32993b9054329644f6419d87ae19dc35c82a11e464994360921125b60d649e689fb049606742df83c523a21e7c3738ba894eb45cca114a61a70a4f5a52cc6551ead0a0e1418ee6897b1af425e87c52542191251fd0f906864d7c4494a3589ea3272506c51700e2021c06180771a220b4a4fcc279156127a632391d3002d05d61a1817493c71e6c7ac49bf99420d4a4dbc04b084a50c24d2c27b2435264e3958df0919f264c4d282a5059a0b2c15f90431e9a3fb47e5864d136e3c0c01180f9273a205c40f90d1122e2a7478888cf1f760b544c89040936f264c4d282cd20860afc7e582cb1e9a3fb46ac90411682178c7dd49a5864e3fb24d1c94321fe4a024c9d03907b23fb24c8c279146925c69c28016929f1554a0148ef8bfe10bc337482788621aac2fb802100c2177c33740818436013c0088081038216f22c6cd2700fd12c6310827f00f200cc2f5858d0962435c2dd801d22fa478c193458d8bd609fc01992e3220215c475290d720e633fc8be457180e228ca280c071285612c429c8a60896301c49f644ad97762e8a251c74b0a1e128c38942db805a00ac79841df9bf600744e7418f83f227b495581de83170154719412b8a2e3a42081c03d251503960469151251e49e2068d42b1e562b0203bc4ad03b20f1c2808b6b0fde37e41e3850116d61c2c06885eb0eb601dc98387ef095a1e9c2b784b501ca055c10a816514660764095847927be2cfc17d8103225504aea218878820728541d28a3681a312b428084b516d6039438583c72aae1fbc89981651466055c10a818f0f961d7c3c1832b0316030c898939f27b2034471a84ab109a45049ef91b1146d03462808b6b096a059425680e5078e555c0c7875f0f06062c06193d902ae085411a844d0fde44cc89880c501521c2c19587cf0bea28cc3f4876d03424eac5cb8f39038206d4095858d183e27a406891a71eee11e42e488ef104e040c16d897112d615c41998fe6831707740c582d2831f14045b587ef095a0f1c3d3856f0e1617d42dc81d9096a03940b28a3302ae085413f8063031e02a406193d9096226920c7c50116d61fbc1e3870b0bea16e40ec84b504fe12b4aab894f031e41ac8f79242929f14045b587ef095a0f1c169870b0bea16e40ec84b504fe039415193070322428c85091ef20ed039638587ef078e46bc072909b05a61e0c148937481cb1c2c8d780e5232a1fbc89981d9161e24242fa824b1bda09fa484c75b24ad) (q (ReplayFast.packedGroup 6 0xeb45e346d780464fba006c7750bfa193467e890d21a2219c36b800c91df1ab44774b63a70a3e025aec4fd0a912d2e34682dc95fb172c0e98afc8f4f17d486e89e70f4d2cfe08888829673430c11f4b198ba21e3c2d64afd8f3a3d7a57ccaf90b5a16942a493f30fde35a49984af98a1e3d7c3c7878327e607e2226c44d28d52a8e0af8e729543057c9fe408182be0202548c5ff22112a062fd94e494c70f4c76f4a3984124e1a1cac7cf07291b160af86c493671fcc4d94a118fa241ba073c0e72b01206e038881a838307040af8c6e80cb003c0324a0da7e6475a505c021169527963e88f5493870f5c90042b7a3ca0ada376c2231fad0e563768394936b057c79d47218bda1c823edc3430fb526ce3ae94b092f3493c915496b9ace007a48ad3a92391233e53086cc90f301c41384865a13217d4127832c90370b0ca0446af9da621e2321c0e11501140632c850105861a0a280c6590cfa298435b89e51f4612f4309875f102632ca26ec7ef26ea321a230c0e1235d10767c0842d1f15087e24490b7043d0c3e719827e85db35f42aa85f108c2137470e813485b70bb416d8fa885db0c3c7d593850d5d0b6e16d8fa1061e3eac7bf86ad00424e147cc82ed0a0235647728b190202107408c89b2872711745f442db861e3eac9c28f990a020b6c772839310363d921c9c2db1dca0e4c48a82651efd0e4e9c28f99061e3eac16d8ee504da3ea411d88650a0210947ce8611272618fc1f287451efe0c9c15f83930f961974a9c846322fe54243788417051a36ea1c9c5010c7e1d34187896d1f1e0b6c77286431efe34fc43289791e6203e43a284050b9e42941c984c5119e3a5c199896a92f30b041934915a70a3e641878fab05b63b9402488650bfe49fc7bf80f9079e3cc2136c0490bfe382c218826d0c0e223474d8bb3217a0dac87d48659ed621947b293851f320b6c7728027061e3eac2ff8f7f0042099416b89151f3a47c44bc8f3101163c4407c94e692f33dfc0108af91efe0b2c4e14915884a50545bb893490cb0b6c772830f1f564e147cc850110373dfc41389f91f5119be86e84048c6311748ea430f9efe0c3c50645f7886217ec43245018d4a0b6c77285011f563dfc010866f1e62008c07c86311f521b242fb89b51f3a209c7cc8afd1a7a3e7a318c6a50a023eac7bf80210cde3cc416d8ee5004603e49c28f9910363dac03893d70c6225e415f89c290cb49fc00485aa8c6318c47bf481b8bfe2452337d20b0a023eac3378fa90d5f0b6c7728f7f104e3e62337c2db24164f5c8a4866f1906005a337d20b27ae14047d58f9905b63b9435291491ed619342ff80271efe00847ce84250cdd14067bf85010c630b6c1378ee48a0314046af8f308a0314041878f7e8a030b6c77280710a023ea47bf802101f251ac83e8f988a0301c453086bf1efe3e8401080fd12f112c62fd827327d24354a72441d8bfe0a9417680270cde19341608f6a85db10bc2168ee51ab23ea216dcd591f520b6c40d82db1efe35647d4921b04ee18c47ce80551c660bb47d086af085a12c47cc841d07f6138428042ed9ab23dfc5068fa905da1aac7d5830f859a270a176d21b04ee0b6c6ac8f7f0c623e7402a8e33021a2e0417680f11f523d94303826114223dac16b8b39061e282c1af8f5310c9284690d82db04ee28343188f9d00aa38cc08a811100660afc7c7848314662a4492c89be8c6335643188fa8941b0c9c7bf481b80e238cc02a8f9d0c63108c31842db9efe0c9c16d8631806a3e6216dcf7f004235647d485fb10363eac355863105b60b047b593c9121a434485e82870bc63d92318cf7f1ab23ea440d8fab0d5617ec01083f50cde223c2ef88010c62273e130921a903735647d485fb1efe008416182cd059e3dac7c78f3105b60fd4446889721a2207c9ce80f100fa3d9416b881b16863e7c88f82e8939311749dd49c387b23e3a4d4c6570aaa3b0ca81801d139e1e4c3608d0282b71df49fa84770f92056a4cdc31710861a141828657250248448fc498ba6fe2eea4bad5470c7e3b1c9e0496997b24cf2484ca391421220e4d49367009e01440de405b8476095c9a6805700b606f2396d3850e5921e6950854690a346445bc8a3b1b0e2a8a396c6770cfa1cb435c88512552005c5318b6a8e5b19dc42887f10cfa2984610872d10df1b3434a8cea90a34a8438890488e5b1c1c5f547218e5a39a222cc4591a151ace87f8e65285516463718d9084bb080c1aa825c8a3b429c780442995e23f721a8d239002d0d1e5ae84768623462c9d2872085cb05bc1a842af813249f2074cfdf066e3ffa04cc099006e03a49e8415592864c92074c51701d10266157809900ee4cf404c80e905820b2c0aa42af80ee026407482c105962f640aacaa102aa1aca04cc0e924121bcc04c82e50a3a0b2c0548fef055e0b2c167915504c21474054836f12de29443f5836f027e55b4441886f068e0c44214916f140d10a67fe85ff09163fac6ac92871de230947d742af966e26845c880d30fd6465c096c48b16f103a617282cf059603a47fe8fff025a3f7c19b899b039e1ea47fc8d2b172904b616082cb006e1644096812f22aa00dc978832f12ae02f432840e9806e03a495680e9059e0b2c0aa9555288105560979155006e0554978832f098a02f44ab415585820b2c01b812da882) (ReplayFast.packedGroup 6 0x21c10c80b7047a09fa05bc0e1016d08f6085810901d2073407083cf007247fc09781fd073245d406180dd01c640dc0438219047a01c45dc863e847b03848aa827f0c224e1448a83a5055108669438219093a4df49068d5d1229086603887c117a2249a0e6c3cf007247fc09781fd05960732104c3cf03fd03a61e7803923fe04bc07481ff8faa49f2074d175059624f407441f7a046409c4208f7483ab408c302900e834b09e48a3417da00e17fc81741778d2e4c9a0b1cab70955057e0bf81ab029903ee1bd8a2b14b502de03887b881274e140498257016e0a9c07d854d18f503ee1ea88bd1d5a02dc07d8d0d016e0a9c049842d1b9a18846e1805525ea00cc3ec81ff07aa08e49458b6b269e43ac28b807712ca4f8c3189181042a07542d78dd881f700cc0498621016e370c02a83d5276a03ec2b8807e81f702dc0af93b11b660cd412b834b01f604941538093085a315c2fd868d0fd6058c434890f063a242c2f386d10db61b646e9891b09fa33da0b1c0b702be4ec46d9833504ae0d2c39c809304d621cc1be83d527bd057e05b80930c42057c6f440b7864e058c05b80a9047a024c31087d90f8e0f541eb82cb059e1b1c4c683d904ae0d2c6f74163816e024c038832705960b3c1ec817c816f024c31087d90f8e0f5c05b93530d8e2c1c0b183d3016e4d4c3ec87c70126188436381ff057e05f40bb8491074905de04980b726a61f643e386210d8e058c15f817d1a260f4c2e5817723d21f3a0bec3d51c5a1aac5194177812618841e987c703ee07fc1eb817d20c201dc9a88c1915760a8a0b1c3d7016e4d4c3ec87c7012618843638a82816f02dc03883d514660bec55c40b784320f5c48a80930c421f643e386c7016e0a9c1e981f703fe108c16392a90cfa058c262864112a616720b1c62104ae08240fb83d51b16386416b805525ea345407d8def1b5a38c40afd34f108103ee12b83d507ae1ad205bc0930c42095c11d83d704fe005c740897a81270a9c07d8177016e024c6d293cf19e20f5c1e993951d12389c01093531d7e057c3b6865301c9057e07d8177016e024c1e989691c4d024e0af93cf103a0f5c12b823b0412024c5308a8282bf0c9c6c5815f103a0b4c1319381063d057e1e980a9047a098c06183a4816f05dc07d82a704ae0f4c1ea83d71b6e360c9ca8dc7016e499c542829d0536378c66285f1003a0cc46d9834b05720f4c1ea8b0b07520eac07240b787ae0f4c9ca8dc71b6e0a9c12b82a5034a057c662802b011a058c0d080b7102e207c4338899122e4e049a98db31bc60d2c199864b087e4574485854b1bd23c946e941a59b6e0f4c1d2817d8c82030c457864082ef03ec1e9817702fa06946ef8db71bc60c646db8d0d1c2e31ec0bf83db070e27fc12b82d91b6e0f4c15687ad146d0e1e1e983d713ee0e9c50241a587b2069218fc3d306330b3c3e741a584ae0b5c0bb80fb1c4e38b418c82cf103a06945cb43198042141a0bec15f01f64e0418f83191c4e37bc40e817c8633095c07d831f05ae4e041e983d70632146c703431982be0f5c40e831915050c7e9c0825707a60f546db831f1b6505de14080fb0cce05dc0af82d324f905de333828101f6095c1ea83d7070e0b5c0bb80a9047a0f6468a8def0d6b0d2c19a8b32870f199c07d83d307aa377c6868db71ab20e1c63d8db302fe12d45b58d6b0b3e24221c3cdb704ae0f4c1ea831f87020d2c5d5417781f60b4c19340fb84ae08ec18f80fb02ee20741c3821884c705f46c4421987aa0f5c9ec41a584ae08ec1048a61012505f612b83d507ae098c1a5898d27ae2afc4be417781f60b2c19340fb82ee343418f83a304ae08ec1ea86b5015220740be81a51b66356419a834b18f6005c5b480fb1339069615383d31a924ec46e987a51bd2049c30090f9112623fc1a18b47158e54520bec6b51a1a0a9c1638de3034a05f46a48dd30432275a0becdb31a1a095c1ea833502fa0d2c50746b5a2f633120bbc15f063e214c66293811b6620741d182a704ae0f54a13927d22aa378c6ac82a5057e4f5c2ff8c7b0696360c0458a4502ee2f644ce417784ae057c18f8853198a509c6f1915504c24e046d9834b24fa0afc6c18d5918f6012454b82a70bfe0f7c32682a5011629149eb802b07460cdc0bb8de901ee1ad45e94a9796723c420bbcd23062a05da429c15f103a0f541eb915527ae4f6240ecd591d010c7e153831f0056377c010825707a62bdc16682bf1d7e36942ff8a9d10a6434440e890d152e2b1c67e4af7864e377a18fcddf0042095c1e983d7047a33c47038ecb1b4a0b2c16b831f15ed2fbe27a8206836701c40d94bd9843a2da25e9c64d00564f0c270938296d30f541eb8b330d6a2da2155c5cb0a1e0aac2a047cf874619041d242ab97d2118c1c985cb0a1e1494295841117a64b940ea89ed0f0635142d141d58a1e4b9472483d707aa07dc1e987cf27ee1e643ce80771b0235ac3328a85055641ac0ea4bd3a29e4fe25e4c5cb0a1e15025e3d1690d2e4d1486d4bb3a2d227b25d6c52518ed2ea619b93548fb705fc3ed406b84c201aa4dbc0c312f23d6a205d0b105a501b62128265081614644db406b80ce01ac036896e816314940584b8580720b0499040b189f2367400e80b096ef049c8784b7384ca17ca0b1c3d3074a36da049c09302c60c1a5b8d19d27ba)))) (q (q (ReplayFast.packedGroup 6 0xd6c13dc93704f628a449b93df04f7247413d872b24be0ad40f8d2cd048e07c45f042d794520d6c50a42c797d226da15ad31506de3b82154c74b126d0a9e90b92d2828306840a08a491e3628520a0c14122c50a6e33e9337012619f43f8910d0d8d09ee14d807126f209ec17c82b4853709ec17d8b9106de2942143c0931b6109ee59b836f140d09ae04987c50b7209fa133c09323c2117413284a10cbe30f429585d3125d099622e893a84c7024c292873a847b1b248484219a72a4ae20d2c2b922b905e600f829304710406372871522d24d0207fcf27209d023e92c824d01d101365b1808f1dba01340ff807c80c3434485e8286809b3db40478edd1ec603fc7c5804d1f0600cc02a81ff00fd01360308f8d0d56099c0108423009a086454082d7120224147b487ff122223cc54884550cea3e1207fc27b011f0fbc0ff8063011e1094218842f1f063e2c7c38611272603d400b83e50c7e3db49ec92db24ca14ec25440f58126184413c89f92586250c31291d321563cac361852b24262a6c4c7408f80c23e347b6808f104e3e2a047cf6d047a01847c685ff126a225c40f808f1e5e03e414d86d6811f01847c685ff126a225c40a80271eda08f44468891122204047c38263034a3d8c132804900e603fc07a806307de07fc68b801702f24e6c7c4808f1ed20b049c8408fa17a17fc1ef864d19fa4f24a1e808f0fbe1dc4353860922f106960308f8d034a0b047b493c90d4a27e2131c0611f1a17fc49a889112223db411e826b1ed24f24352826300922dca135c23d03fe0b044c3410180c23e34013823d1eda23bc3258f850c9a3da408085ff126a223c45c86ad092508f60108f6c83ff4e147c080611f1a08f47c58f6d03fe209c76e41ff847a3e2c0308f8d1eda1aac0ff82db270a3e042ff82a9054a01c4019921b04c209dc7b1873d1466181c1a4862f1202241486890bd12220a1c1208a911ed20b547c280e9272908f67b6826b1ab23b740ff82db00c23e349c28f810bfe01c4078823d084a27e47c18f630c221d34024826527263a944b68bc127be01bc37e8a14847b356476e80611f1a4e147c085ff05520a94078823d1e5e16ac14dc00904de17ca11ec2a9270a3e046ac89831dba01847c685ff054a0b047b4864d11de3e1c1fa888d21a2245416a9229125647847c241ff83fe08f47c5826b97d6356476e93851f0201c4212863f0c223e0a11ec1ff00e201847c6926f1ed907fe154807100c23e3411e82311eda1d2c7c586ab03fe3b742f1807914661cac9298e251d4a007405d80dd14ce07cc1698ac1191108f690d8edd293a07fe0308f8d270a3e044138f6c81fb4e4c1f24061855203f40308d591f1501860498b8b05363e1c07e80351f0201842b786670c42108c7c185cb07260aac02a8b811f0a0b6c13580710d8219f433c84ad0ea23f1c39e8c27185e193c4e040fd9eda008476e82a71f1609cc16381ff1f0203f407885f704790b1e030843128de3e02153c09300c20a6c7c386bf171625d49c28f81084a3e0c5f487450e9a118c4cb8aec853707fc5c5829b1f0103f67b6891525361a5c07e41ffa8de01869c28f8103fe01c415480610d721afc7c580fd0862108c76e8f83174e0154118807e81fb3db44d78915059e0b0c79782e901f20a9a030c06103fe1fe415480711eda3e1c93482c703ea26bc48a80fd257e3cba030c1ff055201c47b680611f0e0b1c13889af01fa245497d8f2e80c307fc15480710d4a3e047b686bf09423e2c22a80611f06108c2588edd122a0b0c03e911480c307fc15484a108aa1afc7c5867d0d4a3e047c48f6d08ba3e1416c8edd0862382c0308be717da22342ef857323510b660ff807103150b1e7c0842f083a108476e8a61174e3e0a154c3271ed90a9e03e8edc847b0b3c79741ff9f023db40ff8f87047a35ec493881b2422245414dc42f083a09ee6ac8edc847b07fc7c38f6d047a206c3b5953b27821f0c3fb92290c7e107448a423d9f023db45418307253610bc20e84211dba09ec7c192db25a107fe7c08f6d03fe3e1411e826b053612941838a831b464b6c931824b1ae20a7629d8b6a85373e047b6881b1ab2486c086849b1f164a7c03c8915084624dc30c8f8284d73db401084a109561154078881b02223da4797938d005646e211ec1ff1f0a3e047b680211dba08f425084ab08aa206c7b4938d115a226442a888d1256382c16b8f8b04c727e47b1423d9dba3e0411e93cb171610c42128f8b1f0618441b0853b18d508f67b684a51506484432c929b08623e2c2808a6483ff3e047b6823d1dba07fc13184a508ba3e0c212929a84c7195c9e58c332776127a0ffcf6d094212ac071845d08be206c17581fe847b3e047b68263094212ac071845d08be206c6ac82eb0479098e04982631f023db4135881b1ab2486c08a810d29c23e2c94f8f09122a24dc2118f191f0509ae7b684a5060e2a0c22f82772431098e088937308ce16542554257aa06117c2c984a0847b3e0c7c584231229086657d8a808413024c59f41ff9f06109448a41cd851a4912074c2950526435a05bc1cd22ea00e48ff812f03fa02dc10480e30216037403880c3010e03a429e8bd10f8212745b540e989c204bc1e7813108f614443d48567085102de1e781ff01d2038401c91ff025e0424071810b01ba073481b91750186) (q (ReplayFast.packedGroup 6 0x242ef8ce90eda103c4818cdc800718042db85b307f2000ca13843b19a222a43bb88e112a5130e36087930d0d008e01184c29207210c85c444180461104261c1f51b91110641293851abe022c011883b088217e426183271b7d23de2d985b11d2520ee0fa8cc688831904220839919e5110641d84411d160e6635f8f0f120e523432a8398907713d42798e511c961c8e35f883b10d21d14483948d075111062208601110511060468e510d7e16dc2d98a1b1e1e1db4324872308821ce445488ff06861c0a320cce51cfe390c30084c389ea220a25ece8b1032369a256c1f51a1d008e0458d5f104a008c67284ad270a390a256c657097a3a7445c876d04ae3a643c38793095a13a43208e9528e215542178695089512b6015865712c2398c26188931292325ca988055095922e632b86848c8313d42748d291d763a52261c8c91cba22e225ec6570d0a195c3b682571d321e1c25e86828047022c6af88251206008a12bc5b30b621be4277952a8047195c78786830d0a331c6f0864118fa008c9c28dbe8047008c03886571e1e37842d985b50b6210c48c8833902ae37545fa8bf30986134412b464180e21b0435c86570b6a16c401a92431b7e23dca028c7f0eba12646e2864108462fca481c08b064d1b5e04690c121de1b5a45cc0b11d29220e86088a322b1201e30090cb22ae223c2f08902897b298425e42658c82220c2ac85cf0aae1874403408b83ea022a12bc6b90d820ada0d7c52504c902d68c38d291d2a49549f2408b854a357c41280b505860b346638dcf1b0a36e49c28dbf0116138427784f509d2376c6878dd50b962fa401e8131117212ac0b190950d8214bc23b408b805618040458dcf04ae37240d78ddb0b960e4c2558dc50d7e37844b0c42321962576889840684af480c8ac40b59abe20941668cc71036361404580f1054a095c6e48819115a207c9c28dbf005602d212bcdb900e2340c40d8d850116373c15293851b7e180412b8ddb09de06be0d78b4884af195c3c982570f0e143453e8fa692a716cc2d88584928f13bc27a8d3091fb108c203482783ea373a164c2c9064d027e68d845d013e028c47e84a088b3184431f87450e9a4e4c1f285b70b62117457a8299082e116400885f50a4a14ec41386f1164a07346dd493d927a318a4a2c43d127b431454844098b6e16d40258425081120960fa8dea872b1f241ca8354812f00e404b4807a7b6201a0c0c06905d220940c0493b896a1a3c57543638cda37c212dc36304c2486c1118aeb0e5624eca688e6d0186080c06f8ea506aa096c2f6823722aa0054846493b84c208ca49ac071125f28cc911821492571bd492691e28f5b1eb438d49278f964784a7b491b82da478a1f4ca5f07d22ad248bc68b08fa25121adc9091ee50bb61768a2d06b62862121c223249e044412149158db6007a176c36f05d9243e0fa8f149213050455449058a0200c401b81168f5b4c043f887ac91fb175431242ed86ca2d82049c09305d923ce0498af88f4f024c3d348ef81262eca2c8c0930b21234e0498b349173024c4d448838126262a43cc09328991f4e04987d285e7024c179486981262b8a337c0930cdd21560498b448e63024c39848538126220a41dc09312e920e604992bc832b024c0ca418f8126063a256c093095916fe04985be8f57024c3d544a38126128a25ec093097920de04992fc83bf024c0ef48278126411240ec0931bad1b7e04986de902f024c5d148078126201a3eec0931ac51f6604993128fab024c76247cf81263ca23e6c09326e11f1e0498f96813b024c04e47c581263c4a2b0c0930ac1025e04980968487024c12145cd81261732297c0930a5d06e604981b8856f024c15b47b9812642ca3d6c09320c506f604981bc8f4b024c506477181262bb23a3c0930e8d1cee0498fce833f024c0cf46ed812637ea36dc093134d06fe04981be8db3024c37646b581262aba0e3c093038d0a6604982988d5b024c72a466d812629ea32fc093106d1966049910a8567024c1594653812643da327c0931f9119060498bba8c7b024c71046318126324a312c0931879187e0498d688c13024c7c845f3812627922dec0931a3116be0498c028b57024c6a9459581263e522c9c09318bd02460498090801f024c0074573812627ba2b3c09313d9153604989e68a37024c4ee450d8126265a283c0931071140604989948963024c4b044a981262802249c09312cd11ee049895c887f024c4a3442f812623f2216c09311a510a6049883a8843024c3ee441d812634e2202c09315990f8e04987cc87b7024c3e243d981261cea09ac09302690f5e049866c87ab024c2de43d3812646321d4c0930a190e9e049913c8733024c202438781260f8a1b4c09306d10836049820c83f3024c0fc40d9812603621bdc0931b690d460498e1080bb1d2c27e805c8663024c3f8875d0f890c7e11b917700220d4218cc9cb0e250c260258e9a860f024ca5488fc85f3024c184801d23810ba610b925c85b709e411942d9a32a48a215ac093131d0a863e48ece851b21e449341f583ea0c9a13dc093054246ea0ffc141010e07fa0fac27b06920ad4a22406581260a3466686792b1a50ec31e87f50d2e1d3c4699165235e0ffc125861f03fa07d407691ad00c90a360498ccd28761a5c3fa81f9051a3b6c1259114856b) (ReplayFast.packedGroup 6 0x33b475180372515095e0138827104a06e404581130216069474282671cd6109420491132195069630081a482eb000c69d8003104e003467c8de50042209475b84ef006e042c08980630b6616d40ba8eab217613fc0da94d106a22ca42678b2682eb20940018eb709de009c30093d31cb901be078803b000620942d9813f04ae00941a1817f067a18044a3833b16ee0bf46f2826f02ea002c037433d84ae05fc412834300e2000c72b8dbf067a39443558a1e867b095c07888250006395c2fe803b1c96209c6df8773004201c44fc8d57231e202c40787ff122210648708e3908b238fa19dc4250812444c51a42fd904a18041fc889311c2209c0458eaf1d463a140078e6a84af04fc01d8827104a02d44a3802d037206f608881f518f906e64128601001a000c67c8ced034b2cf475740b5904e003466b8111191500fe44d84188077110401f8827154200fc41381b904ae06f41c9803b18da1094690403b904e04e42e58003104a13d405a81a5084a32ac01d8c9a834b209c1c98003104a39dc01d81a4837b00fc12b81390372209c2e58825037a0bf464a8d25084a13d4730833b00763a0a19dc5b50b6213e42928c3e85fb04e42da85b118c6022c01d8c15114a13d444d8c6d1a5a102431641bd84ae209c0dc8be90b96000c41285b31a763a3c6558425086239dc760846508c618449c981bd11e613e475584bf118e229c40c8b851b55095e10488268373209c2e585b117cd069641385cb000620946908e671cee13d405a808b1cc104e6013802d18d900fe0068cd7007e32d4006800319f200b441284f50116338441385cb016a00ec67440b58b6616c427c85551885022e63188a3127100fe006808b19d2003401f882509d239744618929001a000c67c85fd0eea0d04a8a408b801a14140dc80b50116338205ac00d19a2141441385b30b6215544a78baf1d76540c660904d199610bc1c085d117b5022e412800d000633e466887750b6616c43258c63113224340458c0918224734605408b801a000c67c882509c213a467481311d6a334421c915c807f12cc668400d811620940018ea102723a540068e990ee6095c72180b5007e34a205ac77304ae390c2d884f30b1e238448992c51b3602d41a2946b057e387a05ac4f3011a39fc3b985b10b1e238448992c51b36029433188e3125a06ac01485fd129a27642f38dff1296069415294111c3d0036045882500063a8409c8e9509f2003405a83fb1c8502d609c8e9509f217f405485b307de43e427a8641111a224c2aa8baf10ce23fc6ff833d191a4d541b58a5c801b022c41280031d4204e474a84f90bfa02a42db85b31a5204c40dc803d1c3e0ae43ba90c71cfe15545d78d9d1bfe149419d800d1b3619d45b88475261a1a546238b571b9e02d462782fd139906e60988eb4827304e47218caf28de3a6209cc02b0075022e4128139067200ac01d843b104a04e40458339005617f41fc889311c23abc44687ff0372003c2618e6b12c2102420c8eb3193e26946b641b9805617f41fc889311c23abc44185b103723a1219cd385088106e627c85cb1815022e2708825027217f405480030b6e4db419c808b0372161472386d509da34742c58e3f180e431c6fa82b9025e3ad470a458b8b9612842d985b108be30a460e8d7511e516162db84c31c7e431c0108dbe83730ce40458825027217f42db802b007613d421d84c30372349486380211a1d10ee0fa8dd4883316dc2da937a8373022c2708d510a5206e401e90ba837304c42e581b9094200f484a408b811610ea19cc08b0876209437e85cb0b622e3a045c4e1104a13bc27284f30116391c9068d2c811704e4412877301160fec00185b50b6238e468e8525287230544d98c1a81171dcc2db85b30b620fec68e81310832162c46d87ff1132022c21e8e3e811704c419c808a883300f487e4339809616dc2da93e9081e39443058d5713f21aec36182b6811b02342db85b3067104e60018139270a395a19cce0f11ed04e6412860100060ce473b85851d5614940078e8f110613842778d511d6d003e292845d083230d409c85d5001d161600183391cee209430084e91106397474788c90726224c37c8eb68673000c2ef8ec10672109436b43398006177c760802b104a180456283391d1e3aac2c28eb70df222343ff84090daf356465545858b6616c42c245df8056209430080030b6616c42118961158a0ce42778e8f1d563adc2c2c5cb0aaa2fd2297c95d22c1130e2d985b10aaa172c60e4003a70a000c220c1f51b7d022e7488c8a804739442158c8a8007008c41286010006220c277808b087707d46ed408b904a18040118003110613a45628441011616d42d8843b1a5234b42e58c150732149469b84231a4110ee2db85b30046000c046843b115a207c4128601110613a401584c31d2a373c01086d71aaa325c0d08b1c8987209430080230006220c2748ac5011616cc2d885cb098630740fa83990b0a1ae46f08dd50a5e108c6e245858986444434391db23d1000e01184410116357c4128ce5196a000c2778ced0e46357c67288250116008c2208cb5000613bc67685cb09d233a409885b119e63264633843108722c5a001cce50b62000c67685cb0a222cac21cc021198d000e2db85b30b6a16c4001888d11261ffc44c88c311c210ec21c8e5d0b0a))) (q (ReplayFast.packedGroup 6 0x6c641380830baa20ec0dc90c1113222340ad8339000613841338d3109c634b40d88d370bf6382c5628c6d0846098c69041b18372020c41380030dbe1d2c0f58855075e06c2133c4e10372020c4138339000616cc27884eb1d46099c75986df03d6055ca868aaa84cf209c04185d503720ce400185fb1c1630ec64f84231cd6098e292941d08ca098a0f5c6e30ba61b7c3a5931d0eba40ec21f8527141106e61c080838b6616c40418c1c8363056c19c883b1a4a34ec2ff8ac4810706c44138003055616dc2d88bff0362020c413800303d6140c2ab85ad163206e494e8670837316c42da81b9182907ae13385b70b622ffc2da8c1501061df423b81fd15d207aa133c5b10b6e2ffc0d88827000615542ac845f08ba159c0f5c5b1184e16d460a93db119906e629381f88363020c2d88aad02b620ec0fa8ddb0356343a041c08302b6001c2d981e503da1ebc2d881b103ba372c1d18c1d03ea064c43c8a4f137a0f74443882905d22f9a0d8c00303621e641ae80030362020c413859907e2394c36085730d2a099c0dc82648363209c00181f503620aac6e241b185a216642cd83f10b62302c5f381b103ea09bc41380030dbe37820d8c15b104e0ce41f780031a760dd42688bad0dbe39dc0c0c4231d81056e001815b0dc60cf438c81eb067a0bf4a2a808682b70cf40f5818105fa04fc41380030b6e16c41f88bff181606c40ad87830ada07f4155877d08ed056e09f82fd030207ac2d8833d181606c42db8bff07e2209c00185ad0556056a0d8c66b0b622f5400186f30f6a07a40f287af281e3d8461481b1155907ae2d985b1183a06060018517030216cc5f285b507f22f8a0c0c2fd027e209c00185b70b6a0ebc0c0849b07ae2fea0c0c827027e0ebc17e80030b6a06041eb8a4a8303209c09f83af03ea001c0f281eb03da06042da89b907f30bf400183d7810e515429d871a875f07d400385b70b6607940f581ed17fa293424d818113750bf619e82fd104e0ebc0fa849b027e000c00381e503d607b42da83d702ae1c6c29d8be3149606044dc43d7867a021a1d7c33d010e000c19e82fd02ae2aec9bb433b8676186438d433b82ae021a17ec5b70b622ffc19d82fd07e216c487f8bbc85fb209c22f800305fa3c942ae80030b62159c1d742fd904e117422f83f10b620b4407382fd0a6a1ca41d7cc2706d6293a17ec2fd0b6207d419e83f1104e0ce41f7800303f607cc0b683d702ba1b7c9928be685fb209c2e58827075e117c17e80030b6616c460e8a4f177a15641b58567184d0ebe41384a10703172c41341b1875e06c217ec003145e209c17e8c3907264f6a17ec003104e28bc22e82fc868b159c38d433d8a2e000a0c8ccf50dca0644851433b8006209c19d833c8323455493e803d0e320644047932e867b000c67a90a3067a142c1a2801325590d1679286e5025e428c8db8735068a117c28d85d30e924c621a2c4a1089e10cc14c433d8b6e16cc9998c1317fa11749ed433ba14628bc15582fda7b62f22137c83b067200ac211852e84cf1e6428786bd0d6e1d2c3ea408d811a34ea12bc5b30b623a1469292d91d05023675b808d1d1d07062738e8c837319543cc850f0ace1c4a006c407001a3292094c6dd025213020d7c65710aa29920d2c5b30b6213c401685ff2a5906265eb800282eb172c37187991a224ee483486b90acd02d6211806f92ba17a201dc2ab00074e14001400d8b6e16d40c44003801a209401d806f000602d466b8e4b09e60abc68e40b5800601bc01d800d104a13bc4a382af19d9000e05a806f007605d401381b9055e00ec0ba80b5004e20940e082670676230c12b8e5d000620940d781a503ea37920d7c82700063adc751808b035e3a12133c175016a009c4128601111a0fe212bc003104a39ac0d28e768383000c4128d31034a34ea0bac06f0076003400188250b6616c466b8e571c961dcc6d78e3f013605d446d81c082eb003466b88250006395c01d8e4b1b5e38fc04d877300de16cc2d88175038316240d094f282eb003466b806f11c624b415788251186397472387ff104e000c72b803b1c9636bc71f80b51a3a05d40d78e3882eb16dc2da804b081e17841a1894c816b01bc01d8827001a000c41285b30b6202d466b8e571c96322c3b981751b5e38fc04d8c7f08ce38e40d0858911b61ffc20c807d1aad05d605a8c8b0076392c0068cd700de209427984e51a3a070472340b580de00ec41280b502ea13bc2748947193e3a8c0e0d2f5163a014402781c082eb02d4037803b02ea327c12b82af1a61095e001803b1d6e209c412802d01163a1404d8c7f1cd625840decd591d6505d605a8003104a05d401681a51956000c412802d034a01bc0de8d591d8106f60178825005a0694001896124ee39da0bac06f016a0abc25640b5904a01bc01d800d000633e46768c6709de32bc75781b911b600b43ff807d19761064766406f807620940378175016a095c0de84ef001a000c67c8c67198e356467986ab243609844128caf1d5e23747668801150106f60de882684af209c0068ced0222327a0bac06f00760034001817519ae395c7258d1d006e095c133928b1c8d099e4128773104e16cc2d88e5d118e237c2c481a11369095e01d806f02ea209c0068cd71a3a042c08984e1120905d6006882502ea095c27784e9128e) (q (ReplayFast.packedGroup 6 0x387c74c8d29086217ec025403f804600dc21885fb000e45ec002800d007e348470d804b82fe0cfc27881ad154d00fe0118063000e00fc8f89265229222bc5c2827f01c2092436c403f8046018c01b8431000e00fc13f90b0807f000c003917b007216cc2d8916b0c3a250c02f8b3104be460429590ff17ea1b942e9853b0f4e1c5201bc023000e45ec0028e711d3a38a46f0800d1a6e05fc19f803b1d6613c40d6802b029a3b0441689c90592226425e402b8ef20692011c005000e008c7388e9d268e3292011c00700720014011802b1922325c639916b001a326c598813918da13ac64a808b19560b3c11c402b804600dc01585e3000a001c6ad8d651af22d640178d60806f001c60b80371a95008e00280070476008c56c827f006e373c9a38dc4806f001c16783268047001c01583cf004500be01086ab127900ae00280071b9e37149a38c7c8047001400380210046366c6ca8dab18f22d64355893d1b31008e0028007004639dc65593471d41008e01085fb00c21aac315400f89d656a44a4400d800e00dc157927d0226042c0618368800b000c413800d000a13f400780230dbe1db419c8425005e01f464a85ff18c600ac452803f18e500be0038003005e044492180c90096031a015c0030e9639e43098c950c7e1a94adb4023801a209c00380230222490c015805d059e487202ec18900d900ae4138007001a008c088800f031200ac71f805d113a229c631402b904e001c00680230222003c2118e8b18c6229444d84190055003e002800d001e0234011c0230846109465240238312008a046c00309fa4e8203ec00d104e062403e8e57191600242158e5080fb00344138423084a32940048caa80db060472b400f800e209c04d921d000a000c0c485b70b6a003c4e78dbf00da355c6248419188222846c78809058a38145bf834902764282036c00702225172007c007104e026c90e8003000a13f408884670096003421181f51bc10016002843a801b001421d81890882000c27e8827000e0034017811124864874063800f0097076436f400f801e003441380070222273c00385b500fa22bc6b98da7113e3782006c00f000613f437180070e2e1d2c0068ca5114220540258a211a6e00dc9ac404b800e0984858400f800613f437185fb0c0a23f43ff8901000e000c38b90b10e7209843194005800e482c0028003001e347428b804a801f003c0028e43000e16dc74688c5113610646ab806d011a394408893e91915023620c8d5700ba01b6001874b2511017620c8d570b6e39449f4807d1915003e0028e43000e000c2d884e10096003c2738e4b0b962bf470a833f0412322c0bf8a1c80970014721800700ba04a4462889b0832355c025806d1915012e00185b70b6a012c9b2840f1ca2180c041c3f30e9601be530863e80bb04fc6fa812f000e3ce4007c00708023472002c00509c613ac270800f0252231444d805c801f003c20487ff111a382c003806f006e020c55081cf130a37fa041c0031d66334c701406f800634a469b8b6f1a61003e0418007001e001c017806f255a37fa037c007022241dc0374083800e325c6368aa1193d003e69482091a610016002888d0ffe230c746805c800b000c2d985b5001e3a3425d84b9000a04842ee86d107ee108c212808318da2b4c652408380de34a469b8009127234ea037c12b0005003e462889b001e017647e841900ba35640038d371d3a35cc036c1111ce9017620c840918e631b49438ca508460032007c8c51136106420483ef000602d40078ca518e61d2c30991d327ae18fa007c0b5118a226c20c8003001e359473c8e9c801f00b405a88c5113610640038111001e00ae03e8d72801f10644d28009127235e2004c2630005001e41380830b96023402e882710760ce400185b30b6201b400380090356161c46d88e11186224c0e090670fca003c04f8e710e9606ba007c05d104e39dc0078eaa8013020c41385d300ba056c19c80031a421174598809f00de341469d8c6d04da34dc3a5861106c218fc32285370a561aec41b400790760ce402e815b104e000c0dc80071a6e1d2c0d78d3b20ce095c446400790760ce401580070f761ed42db85b303d207940f685b50b6206ac2c388db11ca238486887ff106a207c44984090832419c8ac85db0bb2103c004800b24f202cc0a88021020a2084411885d10ee216416e8335067e0e1414582ba80db02340ad83391a6201b40378e6b016a06f2037c8270106174c02e800308ba0154aa2941d0c3216ac2168537092a1d74389406d993e056c698808d00ba209c19c806d1d6610c44a4806f050a39ac5988d6c80db000c64f833907de20ec2db874b13d24f5c13c863f1ada376c30880f900da39aa046c339036213c42758ea303d639ac04681b91d65023619c81b109e213ac751808d000506c60ad83391a62138c69681eb1a4206e40d88d3684af1ffc204841918da39e468241eb80ba003c41341b9867217ec41d802b084625741fa41b18006056c19c8d3109c634b4046c6e309c24e3a02ec1b902b6209c41d8339000616cc2d8808d1d0a34940d584f104ae161c47088930fca419c7458e8f0e961afc42a805c811b06e40ad882710760ce40158003218222a447081b1011602340f582638e961afc42a91fa83d70ce441d88830bf6056c75988f71a6d) (ReplayFast.packedGroup 6 0x1d2c77e8850823b1b946b5832d0786471a08dc5d50451041e3728107065e00541fe4107878651aa082c1ab1ee9024e03e80930786032a07fc7910f0a16e41a7829921bd024e37294c700fb01f403b823280fb01dc03e80930f321e6c93e87368007000c8bc40ef80062012072c00303dd031e00188fa812703fc07780e500fa024c38880c7005e041405487ed16d625dc5f58489020e087c91780d301aa0ec42849263142d041603e871100ee00bc4bb8beb091248bc1d190f481ff01f4049871102ae19c207cc7910f0a07e2077c07d01261c4403b930881cb01dc010807d01261c449844093818e024c03b807d22ea43d43c88785031d03267ba81d51df2403c9b185191441031e049807d0f1e1e0c2d0818e8127024c0178157018e032435d84a681930324063809300ee01f40178157089a211419382ef212249f49548f752ad63be40bf8a48819301f4049807722ea1e7430687d1247627d413c865d0e0249ac5b540c780fa024c94e86952925024e03b927d00fa02fc04986e51959024e03b92a90472004404980bf0d421a743e8807d019209fc3ce8a7307a502fe03b9175018e03241fd80be819301f403b927d0f961f0c3e894211b964aa411c826b04fe004400a8a6706aa0f4c34d84dd16d5031e03e807724fa1f2c3e187d10b424884a108dcb255208e4135827f0022005453383d2817f055c01780bf0b361f443e186ad00fa1e7403b876d034202d491d8177094e27d47cd80ff260d02fe23c823c812701dc8ba408d86660cfc7f282011ee901f603b927d018e0234017807d017e26240ab919b1af6024a063c08d018e0e8c017807d017e26242b78157091a2c02063c08d0b4202fc017815700fa26245aa848d0b3608d45c88b8d17122c0c5c78b3713421fa48d58e9e817f2474383808d0b420b9a046c91d011a02fc04d8b6a817f51ac03e927d018e023448e802f02ae02fc06487950f12357c11c92a923ea0044135825f042a005c51988bd090e12ac49840c9a4fa45d40ee40bf80fa2474017802113121c1c354408da4fa01f4046946b018e0c9c05f40c7a47e0f1483281dc817f49f4a94808d00fa357c11c81dd1b96004400a8795017e39ec063832f0be216ec16d8fdb0889031ea94868f088902fe88290ff06aa33bc3978657018d023693e807d123a00bc3d491cb165e026c22683c5011a26248ba80be818f515426f40bfaa52372c222922506a902e6697849c816720fc2a1408b80aa09fa03ec07d123a01dc04587d10f862cbc34b869b1d7202e405992cd1246091c29180ef06a502ce0458077064e1a8434b802f02ae2dac344823525c61884848892e811701dc03e891d0166022c05f922d222d02fe03e80770166022c3f880b9123a1c1c0ab872d1026092c32c854281731d7c53c40b380fa2474967824723963a1c1e2881281172dac045807d123a026c15987270e4a3ba462a409b8fde079a045c07700fa1ea4483807d1d4e2daa03ec91d011601f43f88697119d01f6045809b21b201dc03e85a1005e055c3b681a121220fec05980b5120e51c493e91ea816b07d480d8ff5200640947a282b901c902ce01c8fd91abe22bc8ef8c4705d5026e2cd8cc324222b72045c91d005e055c0bb808b03b20a6c8cd408b80fa24740178157233612840ce808a80fb00bc0ab809b02ee187c0e5878b0f2e0f1c2cd81570942484496d920f06b214cc03e409b8f2e1e7c0e883c5078e0e8c2b7802f02ae446c974909103ea2c04049d02706863dd2046c61f23ce3f32045ca6104a901f61e2819505be1ef40df87a080db4414891404ba40a2accaae402f8096088c0ab8e5f00da01f40e885a1005e486c086824280fb01f48de802f02ae4a5a03ed21b00f2088c7d683c7291501b6036940d1eb501b62d0822302ae397c6ac921b00f601e4241879d0f2e3062030d3f30c3d00be111815700963c7408c811b29420f5407180e1089a00bc0eb91ef0b360f1c1e287970f1616ac0fa950719b500be111804b023603740709187023201ec78e83d522fa00bc697930700c2074403b84b103ea43948d88b1280c3088c025811b01ba461c08c807b1e3a0f54697930701c245f4017815721360e8c1e384b103ea3f0c5058b1e80bb07d4a83404b818645d2017c22302ae00bc02580e327fe047403081bb03a601e407180b9017e088c84983a7026a11c40ae805c80c301e407180b9017e088c551924f074e25cc238859b00bb44c445b85eb1ae1012e0ab93bc805f046c07193bc80571ae43e1802b005d00fe173871a8077021c0ab84270a8500de34b93452a42005a017c2cd117100ae32b80710cfa1e7c01583270d2a1a5c34986b722d2112ca608675220644e4874947f1b822bfc00990bf19d62c544d78b43179e490c141402b8cfa195c15992a1119e16f4366402387fa005a007c78111dd003627e8c76801315343424005885a17d2001c00f000a000c003c61101050016001800f000a001c731920b0e9638e40048e7722f6003470d8d21005632e4735400f8672008c0028007000600dc0ad803f0a1e00ec7318dcf1a52003c74a86e30a4a4edc73f802f1d420b3c2df403b8006143c0028007007634846e2800f1cce024c0ba8e61005e39da01fc02300c6056c01b8431000e45ec00285b5009600fc6ed8d311cd609cc0078ea30a4a45ac13f8ade8097))))) (q (q (q (ReplayFast.packedGroup 6 0x35640ed80c510be52320a3c14715490746927810d0222418412141c58d0e1cac33689928213424c08486da8133026401e893703a207143959351093907963e087c90fa24c3c23d4099818602620e1c0c312f212420dbc6130e8e1eb20c6c1b703860362082c2bf24f901ae0828f4480cf019c035818d13d5077e7ba8343066a409c1b98fe483bb17ac03741db856a0f6c03741d98fde2bca0eacf7520463be48138a57203d074e19490750659073e11193e683971fe48a541c7a99a05ae0b58a6880df01bc32241c183ea0e947fc41bfa17a219c4af92fe837b07740c441bb8f1a07e20dac6af03f1059616689e2800b1d0414c8004828f05940a389d2825308c413b93e0817f24dc02bc0bf00ae17c42f681b10fea3c348058573133210b45c581f519d5015e05f87f5036201f44aa86b9036a17ac3938f0d03f204a42878056825306f405f81291abe06ea0dec1b5017e01f418b41b5817e06c44aa86b90252357c0da807d22ca09ec3e4872b255209fc11c83050022005478f91eb04bd04a603e81b1036a04a493e41b98b964fda094c071287601948dd85170e3208c483589652756255c12f830e817f1fd40da81b1266e438c7de86c70d2213dc05f81291ace06e48358231017106e60d89337036a04a46b380bf21c63ef43fa86c70d2213dc34a86c900724c2c5f481dd1b960f0434791050dca105411287a4825302fc87181b11f7a01c43fa86c70d2213dc36481b500fa1c6411886e3025209fc2ce83e715a2490c28e8d5103ea054602582ec825306c47de87f50d8e47dc2f1937d02a222f4080c1f5264902fe0d887f50d8e47dc0da8101255208e405f827e8203438c0d88fbd0fea1b1c34893370d9200e40da807d24d60404347927d047229cc00994e9025106d60d8807d15d61fd40da933721c63ef48fb86c7096a1a448df94a4836b2bac3fa81b100fa357c0dc86791e1a12d40da864f0a2e143c0ddc2cd03b906e657587f500fa12d46718684836b1cac8dd8fa512aa2b6c37293448363298448e41af849a0b920d5c76d0d4a1a1c4ff8669031207d41df8cb6834b059c10b8069033906862ae81de801f4a9c33b85ed001e321a0cec47f08b506264ea836f1511060690a8e3c82fb19a481541778fbe247c4a0862282eb136ca15912082e3206c91441478286051c5094165828605145434161a04609d477c4121807a1c6403e8160818b07d403894af00b2128423180c50216044c23c860d0d12356431080710c7e45d4061892b13b624d2062c05909423564994922b083a083c0fa805908f21a243e8862100e2031449a4107810e088c48240c593f20d5a05fc0112971016603880bf03ea016408380c10216030c0628071024214f4a494121844e1f4c9d79058820f0314113849b0c1a1f0c3e88d5900e248ac99481172a4628e4a5494930a76172c29e89f903ea341c1f284d714e20bb2062c0711b2502f69948171123501660388d9300e2524c05e805900e252341138d590b9614f429d8b2f018a07f408582e313ea49f417f40c5864e126c24f94b520b24ebc53891f327a902f603880be80b301c4a46849b1ab2364c2e580bf00b2031458a405980e252346c98b2f064e089c3068d590836105c02c862522fe02f46298537093e06d42e0831116590316597832713c22c8a05fd2ed292502f66ac841b00b218c48de8c52812f117c2504095a27e39241d1890e80b70a6422387f7094100e601c917480af172c5f48d510b461d941324039a162357c9a0807100b64f1453080950d2a52d43e5805709422fa429e85d502ca100416588af0072025c1c781fb09b20e7c0ba405b9abe42c402b80bd018a1fd49c28121268229840388ccd21ce52e418740579abe42c4530807100324d349a08695296a02fc04a8057020e014402784a110a614f42ea892700b60f9c367817480af357c8588a6100e24f1c04a93410d2a33343fa82cb270a04840bb805704fd016e29e892709b1015e9a687cb115e4c3c05f94b500ae016c97183d9246a1c340ba4177a69a08940b1417583ea25a42064107a69a0144083415d88ee368c7f440958fea01c429d91d880af015c04a415b8f921ca440b4151a2d21a5ca5c870d12b1022e530807101160c3a09cc01d06e504ae2cc83ed08d208a42ad80d882530f2c1508f16823b00c497a883902b1041e02781c681ff076c9c140938c023b62017c7f329dd00768bd8bd703ea007401790eb01e20474372838b0f3a1e6c3b68a430126041c0ae804b2806046c484871101fe04ac094854f151104aea0180f11e963ccc79f8f370bfe24e43268897112220544888673054a4aa48c78ed0825306ac0be8fc5252240ba08dca431efa3d9c7968f6f0bfe4a42083c0930f221e1409d910509fa0f0c15b865b255208cc135947e81271b941c5879d243e024c27e86ee81271e7400e802f21d61b941c5921f108a012c1ad401d8f361b9404983c3065e00540998019020e04743c88785057e08dc9668121003a3a9421f830e803b1b943cd8791020e024c1e1832f002a08dc090801d0f3a367c67a82a500fa04743c2876d0bc616e41a782790bea03e4376869903ea0be408d8efd090a1d5a049c11d0f3601f41e483210126041c3c887850dca4aa4119826b0242129465680f90cde17ca090d3d7086d024e954927d020e024c0fa807d126e) (ReplayFast.packedGroup 6 0x4b844018092807f00ec9068f748077001c01d83fb016100ee0039027203e13b401f4007a03e001c01d81491ee900ee904803b2006138c81080291dfa064493e90eb013222f2003c00700523be40b082690e963ed49828261210e2f1c0db4007800e3dd4904807300771d2c56986e5007501ce01480012045001e003803f0e961c5c37283351fc900fe014902307f60002003d01f024e00a477c802502fe053c417880d000e408c4d68132800f00a41fd80070063023477c402980623dd40148033046e178c0d14029806200a47ba403180e63564811803f204e00c427f8515203e400c39e85e31f6a21b4044403180e6356401f902720460fec39e90030bc63ed4018808126b23f94436901e807f01c428b927d010e234c03e923d199200fc55d89650e920e1a039c03100e601fa044c0811fc901ce9d580531f6a0154807860b2436098427085170a2a409c801827d2046541c39e91988017356477a800b200618446ac808300de448477c90270e721d3480f80b1004e180427486d51eea00f493e812f25e242a41528b9906fe07342f880cf0d46406c22a80730e0a0d0449f8ff5057e3f0a039cc8f200501268118049204e428c28b874b007700ec38d40498092009c30090cb190a223444b90bd102a01cc044834b06be0dac7f291570da242a2044c04920464bfc11f860300de2edc5d8853d12a22ed2023cfb520063be401383490016432c44690bd1c0a4bfc807860301f9002e77a877f07c9000677c90030c42252444690d100023dd401e800b1fca04bc0b082851f6a011c813927d22aa1b948518cf5054a023c2f9933f049a02e41bf88651f8602243248288808f25244478801112623fc2188027034d002e0008f7520063be42188621004e05840058b7d02ea145c813400ba0062524142822f111a4344218802707be0ccc7fa927d284e04148bd82a5204a3f0c7a285f7130208b44278f11015603dc0798b4b062a06143fe8861008e0392000cef9200600047f28125066a26b2000c13f20063be44a48897102a20d42188621004e05840bf8285194e01cc7da900f001600044a187db067e409c7fa86e5003a077c29c8718808b01141a58fb4834f00f42fd873d100e43345d4834103da3f947fa9473204102060148f75025e02042708e908103400c0148f75025e00cc8c4928b1932407c81086d503da40f449688950df23d141578081212d00a6014921a834700b47da41758e7a201a0a4c4eb02670fec80140b1a006407c6ac8ef9204e18040589003203e13ac0938ef90fb603be77a80b58c2201ba058c7390ae9023677a93b3201d01d6130802d1f6a09e403a90231df205fc0128fe5066a049409f83fb09c2053c417880d194e403c289916b03a901d68118ef902fe3f9419a8125027e3bf480185fb135a082c27584e12ad6409c80f86e3008a0d2403a8309201d01d620f852526fa4edc86c40459fca0cd40929003135a138409f956b02fe082c81384eb203e1b8c6228ff509e200940228149105a20bc433880d10e60c6c510807506fa0eac8d8900f01e21ce49dc80b1115e02d2022c17f004a0cd409281a7034606a4022880b1022219c43a831b0fce0df2022c07300ea011402380ee805b3f9419a812504c208ec1a5802d04fe3be4530802502fe01240df880b105a21c4039814f06fa138439c83fb2acd00b613e90230c4208ec13f8fe5005a409c5f78035200500b6310823b04fe02340168fe506960cd413093570a1e400c25b900f137e2d82046c02d04ee3ed413e8261006613849ab900309d6407c3718c452732400c81185fb1fca0d2c09283350c0e023448086332a0e01546bb852500fe18549db941d08e61502046cfe50c0e42f44338e052712090418d900f00860b541bf91b10a4a4e542c6402d9fca09dc7da827d204604fc016808d26ae55aa046c27d204609dc7da8fe5005a40841a58335011a04cc7128b5e82673ed47f2834b024a0cd49d687150e121b443718b6d063a407c9ab886b1196400c419857b115502367da8fe506960cd40469357200604cc27e901f121629fc43541338bca0d9c95588d324d50236712871116c100b609f90271706081a014c08d04fa09dc019902103de00b4810813f0dca08e40ba833f1fea45eca3482bf1e8a01ac8128fc300520ac41bf832f065604cc752417584721b94810813f02ea1c64270853d03ee45eca3482bf1e8a01ac8128fc31302144c80141f7a04207dc3d192f715e107de7fa81ad098a2a4c5e28a8d248e40920bac07d003a1c447fa8175035a407c2738a8a83df04fc0fb837300fa00747fa833f035a2742046c13f04fa0234a7581f6811b09f401a900304ee07ec80f84eb005a1b9428783ff188a1e0c7fa8567011a4a746758b7c805b09f48118035200600b42fd82771f6a1ce41308033204e0d0c5f784f51fca201ca838c610e9e37c43fb81ef204207ec80f8635125224b44618833097e43cc2a58ddc83f713e40ba41ef89ea28fc0f6c7770ee63fd4a34902483d71384a9491c314e106ee3c081ba83d33fd47a290272006407c1a086fe83cf1e1c3c9879f0f3207a40f5850d00e21a0c32b890703ce51bc40d8d5f255208e400881ed038a1cd45f59309102e2c120f6cb6b117a423c0ad8e0d1c9a2fa20f5c7870f26079c3cc92e3126d07a63c3879303ce2e6c49b41e780e2)) (q (ReplayFast.packedGroup 6 0x2944334868b11b24fac49281e31166443c06740898fee08940148a5513fe0ee402b8a510cd21a1c8a28a490fbe07d410e913b1362125c4408a470f661a24346891902fa1dec503856f0aee13bc27280ed149a14ec0c9837b1b1a41c2041c02914aa01961da8a148053020c8a2806513fe29240148a491476022403289ff00ae29440fa815703120edc072856f0af229344d98667122e291c064849b0ed5032602b8a5103ea28ec03289ff03120edc48b8a4718ea2214490888110b21fac4b7848b01924be41409211140d039603289ff00ae29440ab818918ea221c1db8a3b03ea03944b7848b015e0842072c157031202240328057044e03940c18187149a26cc3aa931d08d651c424d91ad06a1039603289ff00ae29440ab818918ea221c41e821314920ef450a4029949e22ec0144089908a015c52881f500ca27fc50a83b10106055c0c49231110e20f41098a49010e0504981804d149a1e7400e83c924663f449ee8663011224da041c06513fe28541d8805714a207d4527885b110e23c466c8a3a80cb247449b805714a207d403b8189142a0ecc918806512de084c3f58a3b197a291c06d8a072422020c96d40db89162214490887f10ba221c41487eb0d1a468c99c92c11115019602b8a5103ea01dc0c48937142a0ecc918888711e228ec9c280f10eda3364527853d00ca021c0a082cb057e0b3408d40d7890e28ea032c1ff0311015e49b807112de01945278a3b091206c40fa932b245e23d444480d700ae295473e872b0145015e1dd80570311035e0fa8a37074a234403e8a5480cb019452983711429033e29d8a4a80cb03940d8853b14964e143fc807112de08740fa8a3b019e291c03287c90e5610a4514816915c20672032c1b101ca033c51d853b14964e143fc91bb01ae036c34b8ccd03761534032868481b7291c201807112de11fc0fa8a0721da03cc45a806310c6036c00b40d7836228ec9c287f901ad033e24c81cb1c56033c00540f380e225bc23c84991116060452340e5836214ec9c2807103ea28ec0428155002d033e9c28a3b0fea01c44b7847f148e1a54067808501ca1d1431b80170a9a328c12c40e5a70a1fd406bc1f510dd033e038896f147611fc96f8a4681930edc05782bc817307d403e879b01ae062205bc1f501ae06f2058c07d017e1a1a055c10f0211028e9ef82d6813307d4250828d0001024e2558000811f0bc4712408d885a1c62044c7ef0f0a4dd2041c2911385020639583a880eb0a541cd40738e4e18dc476406f8fea56148ec4045a12a007c022884c80d718ec3a34049810e088c28040478d2e1a4c34a88eb2981011605180d8807f071c752403b8e56494a018c4791af636a4138402d8d6a05943cd94970acd00a603e8188804f1fbc0ad905e804b08343629093022d002e0fa8000800f1b9400e87188003001c081800709f6001c00084f91eea009c014807509b6149480785211df205fc012826100623bd440580c90ffe09e488e8fb48003001c27d800b1eea009c13080291df2400cab580012046298413c8fb5005a05fc01d400ba042002c00384ff02620fec801807309de0112005c029004e29849069003000e13fc810826113f203fc7da902709de00fc024804700163f941a58b60808b409c3718120807f3ed49069003004e2984310826100523be4277803e804f001c27d8007004e1384022806b00de409c80184f51eea00f40139003000e1384022806b00de409c27a928b1ee901be3a5808306323134198864680d7001c040802709c2011403580150262134c7ba806f03ba42fc801956b09ea409c5a084a28103001c01384e1010204c42a2806f808a1d2c0374081804e138400384db008a00a48d986eb1396047c15a84fb006d01ae308852526ba105c00c91b30dd6272c67d82b4808b009c27080070102149426d8fe500d63dd481180291df213ec77e916b02c20112040c06b204600a477c806f04ea0202037cf75004e409c0379248810301ac0148ef92046403c2158007019214849a4800c80d7040c0034027804e45547ba402780523be40bf8007004e13f437191770e2e1d2c0394027800e00a4037800120460204014806f1dea28f4014813f00de00048119027004e20c447f8ef9004a001c27c902100d6048c4f483430e7214f40a6815f0e0629040d685c4804f224c0148ef9004a001c013902709f6001c01490030002432c8118ef5010345ac00b954e80df13ec00340278052009c039874b13d1009e00384fd07f5001e014800709c2009c81385130002408c3a5806f13d101ae7ba814b216201aa037c0291df2001c01390270a2e3dd40bf84e10a260004811900304c209e453080751f6a00ee0059334804f407c36a86f3000e13840148ef9270a400c0008027204602c47ba8511204201249fd803b204901260148001204600f48018ef9066e08dc9438fe504c229847da800b007f011c024403b8de61384a138ff506820202003c007204e407c014803b1eea00f401f900309d20004811806f0cce02247a29067111a219c04692ad1fc902365e592871f69022615780b7020d01be8128d5f000e409c01d8f75005200fc80f900309d2000481194271fea0d0477c80270daa02040f4876d00de3bd45be406f8c2201bc3a2874d0a9a1eac33f82c314c2005c32f8bf68103409c80186012042) (q (ReplayFast.packedGroup 6 0xa7a06cce250392446424182bf28a102e628f85071c4a49f4a2082bf1f590256025921b00f201ec08681151ab201c409a90930142065405c85290a8e4b8c0e48e4f071e0512048c81b0096486c086811500e204bc0bc9395012a04d484980a1032a02e42948b2f243e02440a287f31c9d02560978179021a045403e921b1036164c025807b08f2036485f817d27e64fc49ca809529be0e5a0bed00520b103660978179272a043408a807d0b26012c6ac80350a3e172c5f4817d01b228446f840d9825e05e49ca921b00f201ec08a86532a0217bc06c417d8096043408a807d2436164c01a851f17d2172c0978179272a151c0be8653032a0864458852b29f905f62a3928302e61f641a34179821a045403e921b2552164c025807900f60a3c00f86db026a05e49c2851f235e165c5f48b87099a1d64254835882f30454086921b00f601e4954828f003e04d436d807d0b26012c85f9059200a17048d785a50e421502097d2a9243601e403d810d022a26ac0978293122905164e38531158503fe6b78594817313e407f408b809635643e494808097022c90d8111021a0454954804b0386164c05b404ba43601ec03c80b900961c5404586e106e604448fe81cf019f0f344d58204811702e48b8804b8172486c03d8111021a04540be85010096172caa683a30096172c2b7921b00f6043408a817d0a024d5c23c8d5903ea416401482ab01ca033c0a28d4e8097486c03d810d022a05f428080b926ae01e408881cf011607d405b9059079a012c91981808117486c03d810d022a05f4280811100f2073c05c8749030a0f344d5865301164ccc0bc4185822202da0bec5170222486c03c807b0a1e073c29e870d0172128405b8cad079a159c1c680a30bc638920bcd5030119036603895371c9d02e649b870b01b2043408a87111a1202e206cd21b00f624dc38890bf021a045403e807902f21e7406c81f502f903663858711011603620bec10d022a164c0be41798222043408a807d0b26486c03d89370bc64aa43858643030a01e4169818702f20a4c4d582950db6530a0c3c9370e16178c08681150e76389405141858f061e1405b4181826a313205cc07d0b26044405c417d809641620bbc03d26b105961b993ad02c905d645e84870429050ea5b8143028a2a3a0b4c03d06d105963848b6a82c30974175415f8c26005a0adc7d7161905562e0851f20b1053e2e09058829b092c96d40cd819a45b442382ad1f81052e0f59058829311e401b4141944e1d7c512413fa4364c92099c75b0eb223040e441318fde167c6fc412f878646d2091d2f3014500de607921b024625540a991bb0dca2f5c01b412382464e1402e89f282474e1436486790cfa3e9403881b31e5642ac641959f2586250c02f936f16362b6c1478a7721fe05cc587837321ce00f409140e98f9e0f42003d107000e08e446990a114ce359c07481988257088c0fe80dd01be20fc0eb41278e4a1bc2092c5f10cae3dda091c54922d604ac28f411da0ee0472090c9ab14c618f206cc0d9026a2b3a08fc07105ee2af4535411b9cb2341c75481c0822f063410d41098212151a087ce8703ce1c3a084c73516d5020631d8080820f2e745458b9f17421d4c3f08552820b1e0c2d3400596620c0413c89f90c26474c36186bb0009040e5a7921a81ff194c2948d5081fb357c01c86c881ef40247b7900d1f62081c7f0402d859a00b2079c2990ac502ae055921a80eb1d9c03a40ed8e220762045c4fd011503960fa8b0081c701c492840db8aca469206bc1f5153d033e0fa8a3081931fbca0d40a98ac20dea045c2030b21014e90d905300fa4bd4029808b107241dc16180a9035e028a054c1d303ca359a045c25114c221a2044c6791ab23f1a011c9711ab2195c01184510d0a1a540389077010a022cac2823108ea1abc36087cc804701c400992430045020e1b7802880cb30ac590402980ca07d40148a4f010648ba032c029149e015c06b8a50805328ec02b8a51005229543ef81f500ca25bc48e8089140e28541da80db2ad9022648e805700ca07d4528896f0916000425280890052295493192cb242228a451b82810756234443f887707060c4c50a406581124514524802914aa07d4113806501c6126ca7093cb19924ffc05480bb0fba10046ac818911ae424ca838a4d026a101429692b10df6012c94285cc80cb4514524802914aa015c52881f5148e1a2c23e800100ca06242c1907b077622040648b11123227ac310862714a61fdc06785cb04fe567c73740cf844e01ec086807907ce1f4c9d786f3230a1d442d58be92a9101960fa805714a2291c23e8001044e02248a280c300ca033c03d810d00f201245f493e6819f00a48a28a490112291c03281f500ae294423e800129a2037c163955b007a4d645f48a710e361d2c19d932480cb015c528868b005229544f58065019318a40fa847d1622096c0c440898052295402b8a5113fe19a48a28a490fbe07d40d583b90112294c37b862702ee24cc39f87b10f6e1ac43bd4089844a00a452a89ff0772015c5288669228a29243ef81f50fee022423c85d7215e15bc29d8a4d149612bc93081e10aa102264ff9145011225bc06780c9148d033e3fb82250052295402b8a5113fe19a43438a4901c6126c29d90af149629342499080819300a452a83b900ae) (ReplayFast.packedGroup 6 0x102c3ad875d0ebe0414030805b096901869cf80b6804f006c02c807d0e220184013854080c303140354027804a01b403e806100b209fc01385350942006c38887ef253a39340d0818e804f567c23184130822009a03ec01b05520184016802500ee006c010805904fe151c03e8b312b3e118c2088cdf01f207e43c790eb0a9202dc86f82c10cc901f6036805916ba14d2036c02d004a02f2030c05902121d0c00dc9370146006c0418f050266016425089930a720084076802d004a02041ac899115a9006e010801b00fa022a00dc07d010e00b40109385004a0f0c0308b6b088a020400d91cb179a170200dc061005a2dac57581f1004a020422283c300fa021c9c280590a7e187c1aa801b00d90186046805901060182046c02100b201c42a0808d013612d2046c0c92856026c558408b80b21ea462388f2810305bc0b5402d811607d4016802100b211e403e89370fde42142b7808d225608544f8899301060202046c3a302823912045c02d126e01f43888059005241640c4836f0e3e22ec581403f82860fa2016c1f500520dbc5ca80590e3e48ec1dc8479245d00860108399004203140168171004a01c46af899126520f9401f867b103a18ec5b5403f80e24f040388d03004a357c048922b059a206c02c932d023500b60109385004a01c44f4954f156200b401f84b4805b00840388ac88043357c0469385004a4ca4010887b15d612d449d8ad5005a0244a20808b199e047c0b88c510d3e35fa045c81b1905008602c84a100420094166809104fe48ac40d8071013e093c996808b08be340c22e87c721a5022e166827f049e4cb4118808b12ae4b5408d409f804a206c01082cd012209fc915805900e22dac30785eb0cf6195c939811a80430094050827f011a4e14010930913fa07d4016ce3b2649008601280a124fa09fc046881b270a01c401088bd038a2faa010c0211abe4c94066809f134644440168b7a814301c457581c509690236050805900e24fcc046874d0ee2028402c93f30a82023403893830e9a031415a80a703ce01dc159875d0ebe2a640e040a78a9a01c43408bdd026650ac25a408d80b24fcc0508071011a1a1c0388362811b01649f980a1011a37c438581bb195a1282046c0a10152029c3df808d039102a603894ec814f029c0b880590a82206c0128ad9286648ac1cf80d10969029e0b880590a82206c012807104fe340c6af82cd04622c24915839f014e4b9c12788790235029e02c807126fa393a050c0590a91027629c9434812b088c02c8e5e8123088c02c80251cbd022e43e80a681070314971407b8446534406181fd03ad016648e807b00b224dc29d863b0fee4e140fa85cb05520ad429e85cf20b21ee4538407b8936009448e8b8b04fe4e14acf810080b729dc5f0404b855e0474169404982ea15c2012c0830096356449b92e3243601ec086811500b600945e1853d0fee172c02480a90b822862012c07100b6287c90d8937021a00940258d5925c60bac50182fb022211e41108a1d245e3f4c1d186672112074416981310b01016e02d808b2551016e02d810d004a012c6ac893725c60bac23c849b0a7605ea045c93700b6022c08680250096356497182eb039211e40388221012201f43f78df118321c94087872707460b342fa8af30cca51d421a809506ca2d9a04ac5c311d2235404e8365274e48ba048c93700b6022c08680250096356497182eb08f201c410a8a3326d20d945ad8b3307561d82045c10d004a012c6ac92e30392486c03d8111022a11e44d583a114c604840458b99224214ec29c84350fde0fec02492a919aa0fac2d685c1020d016e95489370122486c6ac8115021a1bd4849872b00960724971802513560e84045865306460d3402d8173169a0b82048c9370122486c0258d5903924b8c3eb87f7022a043437a90931e0a009408883cd249e30b43298173169a025204ecb7510ae2e9204ac3a308f212840738af101c902460258d5925c60724782921b004a01ec088807105a6178c6818d428117009490d8111021a04544d58a631f25009602580250b960244045920d03ea29c48a2905881230454086921b00f6009424d80ff0cea174c2e580791ab201c409a9093032a14a454a809109be0c1c14792a881230e3c3e487cb0cc21bac2fa824f0f99022e0258025243601ec04590bf02f9022e01285cb009600d428f40258096486c03c807b0222043408a809515820294a018663117e007c0128405026a05b42a085471d62022c2ac81272552500c90d8079022a043403d8ac1014a198c45f808b0ab202448d780cf16fd022e086921b00f601e400f8115080a05b409a85690f7e022a04ac0910096486c03c807b0222043408a8095013a25e40cd80a10b5200949c28154813b012c6ac8071013a393c05c8071013a393c329804b1ab205cc971921b00f21284038809d1c9e1a746d1825f01b201ec04a87cb1dd61154048881b009604446ac801b07c204bc7549013205e3edc80e9031205a3d1c8148605271608ac325843d0daa49ea097d21b00f2044408a8fad057e4aa206cc071013a393c3e58653012a02440dc80d90a7205cc5b540d98096356405cd2e30a8d0276329809509420244025921b00f201ec088810d022a35649c29393250614b42f5861d029a469c05c851101b202741798f071a9a)))) (q (q (ReplayFast.packedGroup 6 0x19e400482c3270a005c0108025004e357453086b70d7a076c30980db161a1f247328160804f0b349c280090d7e464a012c00912b60002010c2cd003e02fc9c2867d00121a940fa80010d7e457c5ef8bed1e6a062406a87e3232e3bc47f88fef1ff602b413a8df6803f002c35c86c10bc6007c0388679006600745b5401f801201cc044842d22c9007692190d6801301c4004959f270a062c00b40098012178c004921b14c201c402a830e8013007c530827f001249f400f8009007a01c453095850c3a4e4c02f86950586459494089a300320c943608045017e08a2004c01f0c3a4e4c02f8a610d2a00740388009059a0b0c8b282cf270a4a0496689a3003242641928a670d82009c05f84c48013250c295801d00421b040044021a8d6007c01091751286298434a801d00e2054c01290ff06e6009c05f8a24804f545c17a81f516aa267a012c695003a266a010c695003a266c05880e8803f1a5400f86bd03b602d432a865f011e42ac4b8401f803e3cac4b8401f8d2a499496d84112156007c36086b2803f00dc119401da70a007434a801f002e017c66f85ae803f007434a80552436298439685af001e337c3988544803b4e143f880712b3e005c96880552436003c97a872d0b5641cca0e87870f0214942e0836680370124a708618803319e467784c70b750056002800a802708542438bbe80230464002c00500221d1449b4011802200140138aeb0023004400287c90f8200b402c80250462004c13f826b0036005411180c329a239b4994922b01ba037c2108fdb027a1cd40594015800a005400c401b804a00143e487c104d609fc01686e9069e17cc23093a280330164084401580b2276c01280050f921f04009826b04fe00b43e8871d003600849c2847900e21c94395846104be4df410d8a33042a1fb42e488e90032382400a8ccf1dda0d0c59d86a70ede031a00cc0050e5622f2009c0050fa21f243e0801b0ace1822008c013000a1f4401680110182042c0898135007e0a9c39587c9004a0b2c95082b5003a09fa008c0050dce1f44016801101c20bac5f082910c3617d2008c01115d6009400880050f921f0402c826b1daa1b9c4e24011803e0044010802d004a48ac99480050dce1f243e0801b0e561ca43939121007e09fc7ed801907c646cc26f820509f211b45a88e5a807f0014013c72b0969007e00287450027001402c83028023006c00284fd0fa21f241a24005804a016c04a800500364e1402c802500e2004404b85a9072615640fc87fb002607d400ac2b52649004e02c801b08f2035a008c00500b6006c01682a500424e1402c80f10022001400d80590b59004627084f903ea3c2c71b8fef1ffa3cf49638ff2800b016c00d802d054a00849c2805901e200140fa8011002600f4043815909c2132c754901d200e40bc9638f468027062400d8f0b005207d402c8479002a48cc0304011805a0094915932900364e1402c807104465344736887903ae04ac0bb905914e2316c1434005802200b402d802524564ca400d8059000a088ca68887903ae12441f180dd0256114c01e801f02ee1354a09854900361c64a1281c8800b009c00280a5280600fc25a8011004a016c9948cef06ae510430982530c3a004c43d403f8bda006c008802500b648ac994802d08c24c7c15192f70ed208141d64013a70a0094667811f26490016016802700b60084169801b079a00147e892f7004a4ca498f891c800b009c02d802d00420b4c00884510026194411b8005126e0094915801b0c7601b40e48204800b00442288651004e17b416c801b005a016c01082d3079a0094994805900e20aa462d80051dae4cea002c01b005a008416983cd06fe4e1401280f1096a09fc9be88bd199e157c002402780220084016805b004a48ac00d85f5004e1b8c764940323060b4a013c011004200b402d85f5004a48ac00d9385004e1324a0182d3079a3704a3f94410a3d009e008805b010e008401680252456006c02c802705a60f340358dc0804f00b42fa8087004a48ac00d938500b20afc03a84c5009a009c82c803f0afa15fc1c489de80eb021c00d80590ec60e74035d47f07d601aa00ac01b005a009403d801480c33aa460080e4802317c4012805b2456006c016805900c24adc5b283c129b6004491981f500523aa477d817f1ef10046016801100b60184118802524562d9403a844926664bdc09d896a80eb016c2f8802d00c21d9c012922b16ca4adca6d801b00b201c414c87fb0cb6159c036d38500d6027428f406ba70a1bbc0a740618be200b42f5802100b60094915801b270a018416983cd044653440eb812b0e3205dc76481f5029501862f8802d00221184012805b2456006c02c82970cc649d42b581f512d20afc2488ea91ff100468aa805b003600b4012807b046e004400ac3cd016d004600a80110be217ac012805b24564ca4016829516ca0b6496b832c80b700b4165805b005a042c061811302d2009402681f5005205fc778405b805a030c00d8f0a804f4e145779058803b17c42f5802d0186044c085805926fa04dc12f8075033e128422180e28037009c575801b0e16016c8ca8027005a00840128071096a018400e929d0102102c9368ad480c312d43e894a50c2e42d202dc01b0e8600b403b801b0e22021c38587ef004e008402c80f903f2) (q (ReplayFast.packedGroup 5 0x50ac081801d27121c7432490bd109224043178b530fd6171c10e8a5b12c630dc47c81670da6000a02dd3ed0b8e03ea029c01b006601fc02885e30fa2496a01ec03f008207d400d8023006601fc04292430bc6014c01d8057007a016696483fa807b09f40e48423009e0154028900d2a9200f47f78c7106821ddc9b48a22807b45ec08b803d2a52448428f82ec80af01040fa801b0046172c0164053807e108c0fa801b006601fc0428035009b09f40288055009e403439e8b9310820d046a781171fdd012600d8976807f006c01992430bc600fc5f54045803607d4011802c8083006c042827d006601fc02a803500ba2fac00d808504fa00cc03f8055006a017492185e3007f00ec45e403daa5203dc22b8e1308463ecc7b89019040e3f8a01bc087028e0132018cb7906de015a016cd7b012500ae00d800522f60462013c1391d4a4282012c025004e07d400d800501dd009e01380250c7607d400d800519ce009403881f313f23a92013c011228e0044012807101760304558803a8023006c008402583ea006c0028efc8037001401a921b004a45f46ac801b00ba22f481f8bea804b4aa405d80ab2802178c09191e28037178c90d8079000a45f400a8ca900362daa011c071010a298492180090066178c99b925301450086530831e803f1514a15836680330024365400f8d9200260d8801f001200649c2800f08f2017433e80bf1e69007e00c82cf0032007c130938503ea00840048019270a003c23c805d03ea01c40298a430d4a0b342f18fef1ff630c47d7402184c2003c23c80090d4a0b347f78ff11ff60bd45378ef0803f00640a4800e80334e1400c87f9003e298435b81db2436057c52c401fa70a003c23c800900ba00643fc8071003e032c8c880210d9a01c48c880cb03ea003c23c80090d2a3d040118c050056506431c402383ea008a010c1f5001e002401094231e82008e0208f428043003c23c80090d2a29d46d4401f8032003c23c815710861fe424740198032003c0048479051a04943424019801e11e4004828d0d2a01c40188a75024a1fc43ae81b4801f007c00580190d7e003c24c85490e5a008a00cc01f001612643608695001200846d1847701d64e1400c8317004a1f24013825f0fae3b52013c0711c66005a012c01f0d2a006400583170d7e09ec49b4019803e1a5400586c10012008423b82030046006405140238012002c9c286bf004a21ea010c01f0016126405f80d7001622e40048021059a4e1435f8ad68043007c010827700450086004800b0d7e00849c2802583ea04fa010c01f0016126405f80d6803f007c9548b8b03ea4e14012401f803e) (ReplayFast.packedGroup 4 0x2702006c0051341001e2528005971601c400a800500524e140128365002500169c2801b000a04648ba81f50056089c00d8005000e14f429d80110186528c95987c51dea449c01b400796d600945f54003806a000c02081f50036008c019807f010a41dc92185e3000e00b402780510066175429e92a916d604a40b2839505ca255c399802725aa00ba003c01b010a07d4019807f00ae41dc001928d0bc6001c17281510036178c019807f000641dc042800705ca003414e8044800700d4019801b00fe0104022800303ea021413e85cb205a007402a90150bc63ee4305903300860984804803b048a212c44a801e80770d245b5401fa1f21be47bd82af1e910076019801b00fe01540fa808504fa000c2f19033007e010401192430076016402b9549201213bc00e802c800700fc02081f50036008c019807f00aa021413e92430bc600f480c80030076016402b9549200213bc022801d8a7a0bb2001c1f50036008c0168b6b0bc600cc00d807f00aa07d401e805300ae404c80c8085004600fc39e804904fa010472085d507aa060c0018035009a13bc00f85d3009e11dc07990772486255c00e8733238a195c2218f21202e0e4402580648007006c019807f00aa07d42f18fb30c0e08ac2fc873d00460144021808504c2018c977805b0692))) (q (ReplayFast.packedGroup 3 0x8424c81f5005221ec57583770a762b9400981a515cd002e005800f0042005c237801a802f008c4b8400f83624e1400b8695004a1fd45f580230202005c22e800e803700a41bb887b15ca11fc00940178cea00849c28023002e011c00d861311ce02643fc815b13f5006e01287f901310046152801b06f2004200cc02700721fd400c802b0d2e007a015c0fd004f00845754015802a0086011803103ea4e145308009264a008400289368043008404c402580121b1a010c023032d00460c48b21015e0042001c00304fd007e6ac8020800b0014037401d800a058a00dc00514d900560028066802700144bf4011800a) (q (ReplayFast.packedGroup 2 0x4f7a003c12d0019000e014821701a61a343f58b7900d2122c1858481105608ec310800315950016002800680132e44002c013004625c49c281f50016003c04c801d0062005c07a800f004607d49c280130132008400a8455003200243528ef31dfe3bdc7688005017e00444a240178042057499240138016) (ReplayFast.packedGroup 1 0xa41b7836d159600240018001166d000e001800c80030034004830d000e0004014800524c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36512 : (runProg 6 (evenMask 217) (s36512,get4 s36512 0) p36512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h76 h82 h88 h90 h96 h100 h102 h108 h114
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R Z7522 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R Z4949 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5793 u38 38) u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2549 49),Z6434,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3615,Z7821,(R Z190 u100 100)⟩,⟨Z1023,Z5099,Z1023,Z1023⟩,⟨Z2038,Z5978,Z2038,Z2038⟩,⟨(R Z2801 u114 114),Z6604,(R Z2801 u114 114),(R Z2801 u114 114)⟩⟩,⟨⟨Z372,Z3793,Z372,Z372⟩,⟨(R u32 Z1196 32),(R (R Z5330 u90 90) u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2167,Z6100,Z2167,Z2167⟩,⟨Z2987,(R Z6805 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R Z587 u44 44),Z4781,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1452,(R (R Z5547 u90 90) u100 100),Z1452,Z1452⟩,⟨Z2364,Z6292,Z2364,Z2364⟩,⟨Z3208,Z7118,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R Z7548 u88 88),Z35⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4977 u76 76) u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1819,(R (R Z5809 u38 38) u102 102),Z1819,Z1819⟩,⟨Z2647,Z6508,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3651,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u81 81),Z5137,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6016,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),Z6647,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨Z1273,(R (R Z5388 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2189,Z6135,Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6854,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,(R (R (R Z4817 u38 38) u90 90) u102 102),Z671,Z671⟩,⟨Z1499,(R Z5571 u90 90),Z1499,Z1499⟩,⟨Z2393,Z6334,Z2393,Z2393⟩,⟨Z3224,Z7157,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3460,Z7631,(R u82 (R u65 Z71 65) 82)⟩,⟨Z939,(R (R Z5017 u76 76) u100 100),Z939,Z939⟩,⟨Z1897,Z5840,Z1897,Z1897⟩,⟨(R Z2695 u114 114),Z6540,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨Z285,Z3696,Z285,Z285⟩,⟨(R u82 Z1108 82),(R Z5212 u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2109,Z6043,Z2109,Z2109⟩,⟨Z2899,Z6703,Z2899,Z2899⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨(R u28 Z1301 28),Z5440,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6167,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3099,(R Z6950 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z708,(R (R Z4874 u38 38) u102 102),Z708,Z708⟩,⟨Z1534,(R (R Z5624 u38 38) u102 102),Z1534,Z1534⟩,⟨Z2454,(R Z6364 u88 88),Z2454,Z2454⟩,⟨(R u127 Z3249 127),(R Z7401 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z139,Z3542,Z7729,Z139⟩,⟨Z970,(R Z5039 u76 76),Z970,Z970⟩,⟨Z2007,Z5943,Z2007,Z2007⟩,⟨(R u113 Z2744 113),Z6571,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3746,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1168,(R Z5274 u100 100),Z1168,Z1168⟩,⟨Z2136,Z6071,Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z6739,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4553 u38 38) u100 100) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u28 Z1398 28),(R Z5514 u90 90),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2340,Z6263,Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z7034,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4921 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6391 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R Z7491 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R Z7528 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R Z4962 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,(R (R Z5797 u38 38) u102 102),Z1787,Z1787⟩,⟨(R u49 Z2609 49),Z6439,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z194,Z3619,Z194,Z194⟩,⟨Z1048,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1048,Z1048⟩,⟨Z2048,Z5990,Z2048,Z2048⟩,⟨Z2806,Z6618,Z2806,Z2806⟩⟩,⟨⟨Z380,Z3799,Z380,Z380⟩,⟨(R u32 Z1200 32),(R Z5339 u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2171,Z6110,Z2171,Z2171⟩,⟨Z2991,Z6832,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z630 15),Z4796,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1478,Z1478⟩,⟨Z2371,Z6298,Z2371,Z2371⟩,⟨Z3212,Z7124,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3397,(R Z7553 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1825,(R (R Z5813 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2666,Z6523,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3666,Z247,Z247⟩,⟨Z1079,(R (R Z5158 u38 38) u102 102),Z1079,Z1079⟩,⟨(R Z2081 u100 100),Z6022,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2871,Z6664,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5398,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 Z2219 108),Z6143,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3050 127),Z6881,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,Z4835,Z688,Z688⟩,⟨(R u32 Z1503 32),(R Z5585 u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2398 u102 102),Z6340,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3228,Z7171,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z7693,(R u1 Z91 1)⟩,⟨Z949,(R (R (R Z5022 u38 38) u76 76) u102 102),Z949,Z949⟩,⟨Z1917,Z5863,Z1917,Z1917⟩,⟨Z2700,Z6548,Z2700,Z2700⟩⟩,⟨⟨(R Z296 u102 102),Z3703,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1112,(R (R Z5225 u90 90) u100 100),Z1112,Z1112⟩,⟨Z2115,(R Z6048 u88 88),Z2115,Z2115⟩,⟨(R Z2908 u88 88),Z6708,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨Z1341,(R (R Z5476 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6238 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 Z3109 108),(R Z6956 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z712,Z4891,Z712,Z712⟩,⟨(R (R Z1547 u90 90) u96 96),Z5636,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2479 u44 44),(R Z6371 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7409 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z159,Z3555,Z7739,Z159⟩,⟨(R u28 Z978 28),(R Z5054 u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2016,Z5956,Z2016,Z2016⟩,⟨Z2768,Z6580,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z343 79),Z3758,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R (R Z5282 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2144,Z6079,Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z6782,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4736 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u28 Z1402 28),(R Z5518 u90 90),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7071,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4927 u76 76) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6398 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R Z7498 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R Z7533 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R Z4967 u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R (R Z5801 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6448,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3635,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1053,(R Z5112 u90 90),Z1053,Z1053⟩,⟨(R Z2052 u38 38),Z5995,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z2834 127),Z6624,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z392,Z3813,Z392,Z392⟩,⟨Z1235,(R Z5353 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2175 108),(R Z6116 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3003,Z6839,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4804 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1482,Z1482⟩,⟨Z2375,Z6312,Z2375,Z2375⟩,⟨Z3216,Z7128,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R Z7563 u88 88),(R u65 Z63 65)⟩,⟨(R u82 Z902 82),(R Z4987 u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1834,Z5818,Z1834,Z1834⟩,⟨Z2670,Z6530,Z2670,Z2670⟩⟩,⟨⟨Z268,Z3683,Z268,Z268⟩,⟨Z1086,(R (R Z5163 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2086,Z6028,Z2086,Z2086⟩,⟨Z2881,Z6672,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1287 u81 81),Z5411,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2230,Z6155,Z2230,Z2230⟩,⟨(R u127 Z3061 127),Z6900,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z694,(R Z4860 u100 100),Z694,Z694⟩,⟨(R u32 Z1511 32),(R Z5610 u100 100),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6348,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7310 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,Z7702,(R u65 Z116 65)⟩,⟨Z953,(R (R (R Z5026 u38 38) u76 76) u102 102),Z953,Z953⟩,⟨(R Z1922 u102 102),Z5875,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),Z6559,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨Z1122,(R Z5232 u90 90),Z1122,Z1122⟩,⟨Z2122,Z6059,Z2122,Z2122⟩,⟨Z2912,(R Z6717 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z484,Z4039,Z484,Z484⟩,⟨(R Z1388 u92 92),(R (R Z5480 u38 38) u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2318,Z6250,Z2318,Z2318⟩,⟨Z3124,Z6983,Z3124,Z3124⟩⟩,⟨⟨Z716,(R (R Z4907 u76 76) u90 90),Z716,Z716⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5671 u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2494,(R Z6376 u88 88),Z2494,Z2494⟩,⟨(R u127 Z3257 127),Z7437,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z164,Z3581,Z7757,Z164⟩,⟨(R u28 Z988 28),(R Z5074 u90 90),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2025,Z5966,Z2025,Z2025⟩,⟨(R Z2777 u38 38),Z6591,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨(R u32 Z1184 32),Z5310,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2154,Z6090,Z2154,Z2154⟩,⟨Z2961,(R Z6795 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z556 79),(R Z4744 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2349,Z6282,Z2349,Z2349⟩,⟨Z3185,(R Z7086 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z742 79),(R Z4933 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u38 38),(R Z5768 u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2534 113),Z6408,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z7513 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R Z7538 u88 88),(R u65 Z25 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R Z4972 u76 76) u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1813 u100 100),(R (R Z5805 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z6498,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1064,(R Z5128 u100 100),Z1064,Z1064⟩,⟨Z2064,Z6004,Z2064,Z2064⟩,⟨(R u127 Z2846 127),Z6639,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3823,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1254,(R Z5379 u100 100),Z1254,Z1254⟩,⟨Z2180,Z6128,Z2180,Z2180⟩,⟨(R (R Z3016 u90 90) u114 114),Z6846,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z658 79),Z4810,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,(R Z5562 u90 90),Z1494,Z1494⟩,⟨Z2381,Z6319,Z2381,Z2381⟩,⟨Z3220,Z7136,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3451,Z7587,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R Z5001 u76 76),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1892 u38 38),Z5828,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2680,Z6535,Z2680,Z2680⟩⟩,⟨⟨Z275,Z3690,Z275,Z275⟩,⟨Z1096,Z5195,Z1096,Z1096⟩,⟨Z2104,Z6038,Z2104,Z2104⟩,⟨Z2888,Z6696,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1294,(R Z5428 u90 90),Z1294,Z1294⟩,⟨(R u108 Z2271 108),Z6160,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3071,Z6935,Z3071,Z3071⟩⟩,⟨⟨Z704,(R (R Z4870 u38 38) u102 102),Z704,Z704⟩,⟨(R u32 Z1515 32),(R Z5615 u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6359 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7317 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,Z7715,(R u65 Z127 65)⟩,⟨(R Z965 u81 81),(R Z5032 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2001,Z5903,Z2001,Z2001⟩,⟨(R u113 Z2733 113),Z6564,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3739,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1141,Z5245,Z1141,Z1141⟩,⟨Z2131,Z6064,Z2131,Z2131⟩,⟨(R u49 Z2927 49),Z6728,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4301,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1393,Z5506,Z1393,Z1393⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨(R u127 Z3151 127),Z6992,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z720,(R Z4916 u76 76),Z720,Z720⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5679 u38 38) u102 102),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u49 Z2509 49),(R Z6386 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z7450,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z173,Z3591,Z7767,Z173⟩,⟨(R u82 Z1000 82),Z5083,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2030,Z5971,Z2030,Z2030⟩,⟨Z2783,Z6596,Z2783,Z2783⟩⟩,⟨⟨Z365,Z3767,Z365,Z365⟩,⟨(R u32 Z1190 32),(R (R Z5318 u38 38) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2163 108),Z6095,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2978,(R Z6799 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u28 Z573 28),Z4768,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2355,Z6287,Z2355,Z2355⟩,⟨Z3197,(R Z7091 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4938 u76 76) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1737 u38 38),(R (R Z5789 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),Z6414,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z7518 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R Z7524 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R Z4952 u76 76) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,(R (R Z5794 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2594,Z6435,Z2594,Z2594⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3616,Z7828,(R (R Z191 u76 76) u100 100)⟩,⟨Z1025,(R Z5102 u90 90),Z1025,Z1025⟩,⟨Z2039,Z5980,Z2039,Z2039⟩,⟨(R (R Z2802 u102 102) u114 114),Z6607,(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩⟩,⟨⟨Z377,Z3794,Z377,Z377⟩,⟨(R u32 Z1197 32),(R (R (R Z5331 u38 38) u90 90) u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2168,Z6106,Z2168,Z2168⟩,⟨Z2988,Z6817,Z2988,Z2988⟩⟩,⟨⟨Z618,Z4784,Z618,Z618⟩,⟨(R Z1469 u31 31),(R (R Z5548 u90 90) u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2367,(R Z6294 u88 88),Z2367,Z2367⟩,⟨Z3209,Z7119,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3393,(R Z7549 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R (R Z4978 u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1821,(R (R Z5810 u38 38) u102 102),Z1821,Z1821⟩,⟨Z2655,Z6518,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z238 65),Z3661,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1075 u81 81),(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6018,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2855,Z6659,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3830,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1274,(R (R Z5389 u38 38) u102 102),Z1274,Z1274⟩,⟨(R Z2214 u44 44),Z6136,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3037 63),Z6855,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z677,(R Z4823 u90 90),Z677,Z677⟩,⟨Z1500,(R Z5577 u90 90),Z1500,Z1500⟩,⟨(R Z2395 u102 102),Z6336,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3225,Z7159,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z7632,Z88⟩,⟨Z940,(R (R Z5019 u76 76) u100 100),Z940,Z940⟩,⟨Z1911,Z5843,Z1911,Z1911⟩,⟨(R (R Z2696 u100 100) u114 114),Z6543,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨Z287,Z3697,Z287,Z287⟩,⟨(R u82 Z1109 82),(R (R Z5213 u38 38) u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2110,Z6044,Z2110,Z2110⟩,⟨Z2902,Z6704,Z2902,Z2902⟩⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,⟨(R u28 Z1304 28),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6168,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3100 108),(R Z6951 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z709,(R (R Z4875 u38 38) u102 102),Z709,Z709⟩,⟨Z1535,Z5627,Z1535,Z1535⟩,⟨(R Z2476 u44 44),(R Z6366 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7404 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z141,Z3543,Z7730,Z141⟩,⟨(R u28 Z975 28),(R Z5043 u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2009,Z5951,Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z6575,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3747,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1171,(R Z5275 u100 100),Z1171,Z1171⟩,⟨Z2141,Z6072,Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z6745,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4643,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5515 u90 90),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2341,Z6264,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z7057,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4922 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2516 49),(R Z6394 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7492 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R Z7529 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),(R Z4963 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,(R (R Z5798 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6440,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1049,(R Z5108 u90 90),Z1049,Z1049⟩,⟨Z2049,Z5991,Z2049,Z2049⟩,⟨(R u63 Z2814 63),Z6619,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z383,Z3800,Z383,Z383⟩,⟨Z1201,Z5340,Z1201,Z1201⟩,⟨Z2172,Z6112,Z2172,Z2172⟩,⟨Z2992,Z6835,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z634 15),(R Z4799 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1479,Z1479⟩,⟨(R Z2372 u38 38),Z6306,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3213,Z7125,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R Z7556 u88 88),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4983 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,(R (R Z5814 u38 38) u102 102),Z1828,Z1828⟩,⟨Z2667,Z6524,Z2667,Z2667⟩⟩,⟨⟨Z249,Z3668,Z249,Z249⟩,⟨Z1080,(R (R Z5160 u38 38) u102 102),Z1080,Z1080⟩,⟨(R (R Z2082 u100 100) u102 102),Z6023,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2872,Z6667,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5399,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 Z2223 108),Z6144,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3051 127),Z6882,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨(R u32 Z1504 32),(R (R Z5589 u38 38) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2399 u102 102),Z6343,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3229,Z7172,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,Z7694,(R u1 Z92 1)⟩,⟨Z950,(R (R (R Z5023 u38 38) u76 76) u102 102),Z950,Z950⟩,⟨(R Z1918 u102 102),Z5864,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2706 49),Z6555,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3704,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u82 Z1119 82),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2116,Z6051,Z2116,Z2116⟩,⟨(R Z2909 u88 88),Z6710,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z481,Z3883,Z481,Z481⟩,⟨(R u28 Z1343 28),(R (R Z5477 u38 38) u102 102),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2295,(R Z6239 u88 88),Z2295,Z2295⟩,⟨(R u108 Z3111 108),(R Z6957 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z713,Z4895,Z713,Z713⟩,⟨(R (R Z1548 u90 90) u96 96),Z5643,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u108 Z2491 108),(R Z6372 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3254 127),Z7422,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z160,Z3560,Z7740,Z160⟩,⟨(R u28 Z979 28),Z5058,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2019,Z5958,Z2019,Z2019⟩,⟨(R Z2774 u38 38),Z6587,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R (R Z5283 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2145,Z6080,Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z6783,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4737 u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u28 Z1404 28),(R Z5519 u90 90),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2345,Z6278,Z2345,Z2345⟩,⟨Z3175,Z7081,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6399 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7499 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7535 u88 88),(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1809,(R (R Z5802 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z6494,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1057,(R Z5114 u90 90),Z1057,Z1057⟩,⟨(R Z2053 u38 38),Z5996,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z2837 127),Z6627,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z394,Z3814,Z394,Z394⟩,⟨Z1236,(R (R Z5354 u38 38) u102 102),Z1236,Z1236⟩,⟨(R u108 Z2176 108),Z6120,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3012 u114 114),Z6841,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z648 79),Z4806,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1491,Z1491⟩,⟨Z2377,Z6314,Z2377,Z2377⟩,⟨Z3217,Z7131,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3418,(R Z7565 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R Z4988 u76 76),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1837,Z5819,Z1837,Z1837⟩,⟨Z2671,Z6531,Z2671,Z2671⟩⟩,⟨⟨(R Z269 u38 38),Z3686,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1090,(R (R Z5164 u38 38) u102 102),Z1090,Z1090⟩,⟨Z2089,Z6030,Z2089,Z2089⟩,⟨Z2883,Z6691,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1289 28),(R Z5418 u90 90),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2235,Z6156,Z2235,Z2235⟩,⟨(R u127 Z3062 127),(R Z6918 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z695,(R Z4865 u100 100),Z695,Z695⟩,⟨(R u32 Z1512 32),(R Z5612 u100 100),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7311 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z7703,(R u65 Z117 65)⟩,⟨Z961,(R (R (R Z5027 u38 38) u76 76) u102 102),Z961,Z961⟩,⟨Z1923,Z5879,Z1923,Z1923⟩,⟨(R u113 Z2727 113),Z6560,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3719,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1126 u88 88),(R Z5237 u100 100),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2125,Z6060,Z2125,Z2125⟩,⟨(R u49 Z2917 49),Z6720,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z485,(R (R Z4068 u76 76) u90 90),Z485,Z485⟩,⟨(R Z1389 u92 92),Z5486,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2319,Z6252,Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6985,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z717,(R (R Z4911 u76 76) u100 100),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5673 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u108 Z2497 108),(R Z6378 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3258 127),Z7441,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z165,Z3582,Z7758,Z165⟩,⟨Z989,Z5076,Z989,Z989⟩,⟨Z2027,Z5967,Z2027,Z2027⟩,⟨(R Z2778 u38 38),Z6592,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨Z1185,(R Z5313 u90 90),Z1185,Z1185⟩,⟨Z2155,Z6091,Z2155,Z2155⟩,⟨Z2965,(R Z6796 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z557 79),(R Z4747 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u28 Z1408 28),(R Z5525 u90 90),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2351,Z6283,Z2351,Z2351⟩,⟨Z3194,(R Z7087 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z743 79),(R Z4934 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1734 u38 38),(R Z5775 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R Z7514 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R Z7539 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R (R Z4974 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1814 u100 100),(R (R Z5806 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),Z6499,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u81 81),(R (R Z5129 u38 38) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2065,Z6007,Z2065,Z2065⟩,⟨(R u127 Z2847 127),Z6640,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3826,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1256,(R (R Z5383 u38 38) u102 102),Z1256,Z1256⟩,⟨Z2181,Z6130,Z2181,Z2181⟩,⟨(R (R Z3017 u90 90) u114 114),Z6847,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z659 79),Z4811,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,(R Z5563 u90 90),Z1495,Z1495⟩,⟨Z2384,Z6323,Z2384,Z2384⟩,⟨Z3221,Z7142,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z7614,(R u65 Z68 65)⟩,⟨Z917,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z917,Z917⟩,⟨(R Z1893 u38 38),Z5833,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2682,Z6536,Z2682,Z2682⟩⟩,⟨⟨Z276,Z3691,Z276,Z276⟩,⟨(R Z1098 u18 18),(R (R Z5199 u38 38) u102 102),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2105,Z6039,Z2105,Z2105⟩,⟨Z2891,Z6699,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1295,(R Z5430 u90 90),Z1295,Z1295⟩,⟨(R u108 Z2274 108),Z6163,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3082,Z6944,Z3082,Z3082⟩⟩,⟨⟨Z705,(R (R Z4871 u38 38) u102 102),Z705,Z705⟩,⟨(R u32 Z1516 32),(R Z5616 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6360 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),Z7331,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,Z7716,(R u65 Z128 65)⟩,⟨(R Z966 u81 81),(R Z5034 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2002,Z5915,Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z6566,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3742,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1153 u31 31),(R (R Z5249 u38 38) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2133,Z6066,Z2133,Z2133⟩,⟨(R u49 Z2930 49),Z6729,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4388 u38 38) u90 90) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5509 u90 90),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2330,Z6259,Z2330,Z2330⟩,⟨(R u127 Z3152 127),Z6998,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z721,(R Z4917 u76 76),Z721,Z721⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5698,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u49 Z2510 49),(R Z6387 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),Z7458,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z179,Z3596,Z7779,Z179⟩,⟨Z1006,Z5087,Z1006,Z1006⟩,⟨Z2035,(R Z5974 u88 88),Z2035,Z2035⟩,⟨Z2788,Z6599,Z2788,Z2788⟩⟩,⟨⟨Z366,Z3769,Z366,Z366⟩,⟨(R u32 Z1191 32),Z5324,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2164 108),Z6096,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2981,(R Z6802 u88 88),Z2981,Z2981⟩⟩,⟨⟨Z576,Z4769,Z576,Z576⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5543 u90 90) u100 100),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2358,Z6288,Z2358,Z2358⟩,⟨Z3199,(R Z7092 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z747 79),(R Z4939 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5790 u38 38) u102 102),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2544 49),Z6416,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u96 96),(R Z7519 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R Z7525 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R Z4954 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1774,(R (R Z5795 u38 38) u102 102),Z1774,Z1774⟩,⟨(R u49 Z2597 49),Z6436,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3617,Z7829,(R (R Z192 u76 76) u100 100)⟩,⟨Z1045,(R Z5103 u90 90),Z1045,Z1045⟩,⟨Z2040,Z5986,Z2040,Z2040⟩,⟨(R (R Z2804 u102 102) u114 114),Z6615,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨Z378,Z3795,Z378,Z378⟩,⟨Z1198,(R Z5336 u90 90),Z1198,Z1198⟩,⟨Z2169,Z6107,Z2169,Z2169⟩,⟨Z2989,Z6829,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z621 15),(R Z4785 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1470 u31 31),(R (R Z5550 u90 90) u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2369 u38 38),(R Z6295 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3210,Z7120,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3394,(R Z7550 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z4979 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1822,(R (R Z5811 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2661,Z6520,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z239 65),Z3663,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,(R Z5150 u100 100),Z1076,Z1076⟩,⟨(R (R Z2079 u100 100) u102 102),Z6019,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2859,Z6660,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1277,Z5393,Z1277,Z1277⟩,⟨(R u108 Z2217 108),Z6139,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3045 127),Z6866,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z682,(R (R Z4829 u38 38) u102 102),Z682,Z682⟩,⟨(R u32 Z1501 32),(R Z5578 u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2396 u102 102),Z6338,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3226,Z7162,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z7688,(R u1 Z89 1)⟩,⟨Z941,(R (R Z5020 u76 76) u100 100),Z941,Z941⟩,⟨Z1912,Z5844,Z1912,Z1912⟩,⟨(R (R Z2697 u100 100) u114 114),Z6544,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨Z290,Z3699,Z290,Z290⟩,⟨Z1110,Z5219,Z1110,Z1110⟩,⟨Z2112,(R Z6046 u88 88),Z2112,Z2112⟩,⟨Z2906,Z6706,Z2906,Z2906⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1307,(R Z5470 u100 100),Z1307,Z1307⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6234,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3105 108),(R Z6952 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z710,Z4880,Z710,Z710⟩,⟨Z1536,Z5630,Z1536,Z1536⟩,⟨(R Z2477 u44 44),(R Z6367 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),(R Z7407 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z146,Z3545,Z7734,Z146⟩,⟨Z976,(R Z5047 u76 76),Z976,Z976⟩,⟨Z2010,Z5954,Z2010,Z2010⟩,⟨Z2750,Z6576,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z340 79),Z3749,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1174,(R (R Z5277 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2142,Z6075,Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z6747,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z4697,Z512,Z512⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5516 u90 90),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2342,Z6267,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7067,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4923 u76 76) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2517 49),(R Z6395 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3269 63),(R Z7494 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R Z7530 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R Z4964 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,(R (R Z5799 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2621 113),Z6444,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1051,(R Z5110 u90 90),Z1051,Z1051⟩,⟨Z2050,Z5992,Z2050,Z2050⟩,⟨(R u63 Z2815 63),Z6620,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z386,Z3810,Z386,Z386⟩,⟨(R u32 Z1202 32),(R (R Z5343 u38 38) u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 Z2173 108),(R Z6114 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2994,Z6836,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z645 79),Z4800,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1480,Z1480⟩,⟨(R Z2373 u38 38),Z6310,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3214,Z7126,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R Z7561 u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4984 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1830,(R (R Z5815 u38 38) u102 102),Z1830,Z1830⟩,⟨Z2668,Z6526,Z2668,Z2668⟩⟩,⟨⟨Z258,Z3670,Z258,Z258⟩,⟨Z1084,(R (R Z5161 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2083,Z6024,Z2083,Z2083⟩,⟨Z2875,Z6668,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5402,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 Z2224 108),Z6147,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3056 127),(R Z6887 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,Z4846,Z690,Z690⟩,⟨Z1506,Z5597,Z1506,Z1506⟩,⟨(R Z2400 u102 102),Z6344,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3234 63),Z7296,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z7695,(R u1 Z104 1)⟩,⟨Z951,(R (R (R Z5024 u38 38) u76 76) u102 102),Z951,Z951⟩,⟨(R Z1919 u102 102),Z5866,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2707 49),Z6556,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3706,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u82 Z1120 82),(R Z5228 u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2119,Z6052,Z2119,Z2119⟩,⟨(R Z2910 u88 88),Z6711,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z482,Z3885,Z482,Z482⟩,⟨Z1381,(R (R Z5478 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2300,Z6242,Z2300,Z2300⟩,⟨(R u108 Z3114 108),Z6970,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z714,Z4897,Z714,Z714⟩,⟨(R (R Z1549 u90 90) u96 96),Z5650,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u108 Z2492 108),(R Z6374 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3255 127),Z7434,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z161,Z3561,Z7751,Z161⟩,⟨Z980,(R (R Z5064 u38 38) u102 102),Z980,Z980⟩,⟨Z2022,Z5959,Z2022,Z2022⟩,⟨Z2775,Z6588,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z346 79),Z3760,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),(R (R Z5284 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2146,Z6087,Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z6784,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4738 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5520 u90 90),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2347,Z6279,Z2347,Z2347⟩,⟨Z3177,(R Z7084 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z739 15),(R Z4929 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6400 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7500 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7536 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1810,(R (R Z5803 u38 38) u102 102),Z1810,Z1810⟩,⟨(R u113 Z2632 113),Z6495,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1058,Z5120,Z1058,Z1058⟩,⟨(R Z2054 u38 38),Z5999,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2840 127),Z6631,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z397,Z3816,Z397,Z397⟩,⟨Z1241,(R (R (R Z5373 u38 38) u100 100) u102 102),Z1241,Z1241⟩,⟨(R u108 Z2177 108),Z6126,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3013 u90 90) u114 114),Z6844,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z656 79),Z4807,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1492,Z1492⟩,⟨Z2378,Z6315,Z2378,Z2378⟩,⟨Z3218,Z7133,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,(R Z7566 u88 88),(R u65 Z65 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R Z4989 u76 76),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨Z2673,Z6532,Z2673,Z2673⟩⟩,⟨⟨(R Z270 u38 38),Z3688,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1091,Z5174,Z1091,Z1091⟩,⟨Z2095,Z6031,Z2095,Z2095⟩,⟨Z2884,Z6692,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1291 28),(R Z5419 u90 90),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2241,Z6158,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6921,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z702,(R (R Z4868 u38 38) u102 102),Z702,Z702⟩,⟨(R u32 Z1513 32),(R Z5613 u100 100),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6352 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7313 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,Z7712,(R u65 Z118 65)⟩,⟨Z963,(R (R (R Z5028 u38 38) u76 76) u102 102),Z963,Z963⟩,⟨Z1977,Z5883,Z1977,Z1977⟩,⟨(R u113 Z2731 113),Z6562,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3733,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,(R (R Z5238 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2128,Z6062,Z2128,Z2128⟩,⟨(R u49 Z2920 49),Z6721,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z492,(R (R (R Z4088 u38 38) u76 76) u102 102),Z492,Z492⟩,⟨(R Z1390 u92 92),Z5491,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2326,Z6254,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6989,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z718,(R (R (R Z4912 u38 38) u76 76) u102 102),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5676 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u108 Z2498 108),(R Z6379 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3259 127),Z7442,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z166,Z3585,Z7765,Z166⟩,⟨(R u28 Z990 28),(R Z5078 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2028,Z5968,Z2028,Z2028⟩,⟨(R Z2779 u38 38),Z6594,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z359,Z3764,Z359,Z359⟩,⟨Z1186,Z5314,Z1186,Z1186⟩,⟨Z2156,Z6092,Z2156,Z2156⟩,⟨Z2966,(R Z6797 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R Z562 u76 76),(R Z4748 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u28 Z1410 28),(R Z5529 u90 90),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2352,Z6284,Z2352,Z2352⟩,⟨Z3195,(R Z7088 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z744 79),(R Z4935 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1735 u38 38),(R Z5779 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6411,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3295 127),(R Z7515 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,(R Z7542 u88 88),(R u65 Z28 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R Z4975 u76 76) u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1815 u100 100),(R (R Z5807 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),Z6500,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u81 81),Z5133,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2066,Z6008,Z2066,Z2066⟩,⟨(R u127 Z2849 127),Z6643,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3827,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1259,(R (R Z5385 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2182,Z6131,Z2182,Z2182⟩,⟨Z3018,Z6849,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z660 79),(R Z4813 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,(R Z5567 u90 90),Z1496,Z1496⟩,⟨Z2386,Z6326,Z2386,Z2386⟩,⟨Z3222,Z7144,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3456,Z7617,(R u82 (R u65 Z69 65) 82)⟩,⟨Z935,(R (R Z5014 u76 76) u100 100),Z935,Z935⟩,⟨(R Z1894 u38 38),Z5834,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2691,Z6538,Z2691,Z2691⟩⟩,⟨⟨Z281,Z3692,Z281,Z281⟩,⟨Z1100,(R Z5208 u90 90),Z1100,Z1100⟩,⟨Z2107,Z6040,Z2107,Z2107⟩,⟨Z2896,Z6700,Z2896,Z2896⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨Z1298,Z5431,Z1298,Z1298⟩,⟨(R u108 Z2280 108),Z6164,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u28 Z3086 28),(R Z6948 u88 88),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z706,(R (R Z4872 u38 38) u102 102),Z706,Z706⟩,⟨Z1517,(R (R Z5621 u38 38) u102 102),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7351,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,Z7717,(R u65 Z129 65)⟩,⟨(R Z967 u81 81),(R Z5037 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2004,Z5931,Z2004,Z2004⟩,⟨(R u113 Z2739 113),Z6567,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3743,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1154 u31 31),(R (R (R Z5268 u38 38) u100 100) u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2134,Z6067,Z2134,Z2134⟩,⟨(R u49 Z2932 49),Z6737,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4389 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u28 Z1396 28),(R (R Z5511 u90 90) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2338,Z6260,Z2338,Z2338⟩,⟨(R u127 Z3153 127),Z6999,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z722,(R Z4919 u76 76),Z722,Z722⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5706,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2511 49),(R Z6388 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z7470,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3613,Z7794,(R Z188 u76 76)⟩,⟨(R u82 Z1012 82),(R Z5088 u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2036,(R Z5975 u88 88),Z2036,Z2036⟩,⟨Z2794,Z6600,Z2794,Z2794⟩⟩,⟨⟨Z369,Z3773,Z369,Z369⟩,⟨Z1192,(R Z5327 u90 90),Z1192,Z1192⟩,⟨(R u108 Z2165 108),Z6098,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2984,(R Z6803 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u28 Z577 28),Z4771,(R u28 Z577 28),(R u28 Z577 28)⟩,⟨(R u28 Z1418 28),(R (R Z5544 u90 90) u100 100),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2360,Z6290,Z2360,Z2360⟩,⟨Z3200,(R Z7093 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4942 u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5791 u38 38) u102 102),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2546 49),Z6422,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z7520 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3326,(R Z7527 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1786,(R (R Z5796 u38 38) u102 102),Z1786,Z1786⟩,⟨(R u49 Z2598 49),Z6438,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3618,Z7839,(R (R Z193 u76 76) u100 100)⟩,⟨Z1046,(R (R Z5105 u90 90) u100 100),Z1046,Z1046⟩,⟨Z2047,Z5988,Z2047,Z2047⟩,⟨(R (R Z2805 u102 102) u114 114),Z6616,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨Z379,Z3797,Z379,Z379⟩,⟨(R u32 Z1199 32),(R Z5337 u90 90),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2170,Z6108,Z2170,Z2170⟩,⟨Z2990,Z6830,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z622 15),(R Z4789 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1471 u31 31),(R (R (R Z5551 u38 38) u90 90) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2370 u38 38),(R Z6296 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3211,Z7121,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R Z7551 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z793 79),(R (R Z4981 u76 76) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1824,(R (R Z5812 u38 38) u102 102),Z1824,Z1824⟩,⟨Z2664,Z6522,Z2664,Z2664⟩⟩,⟨⟨Z244,Z3665,Z244,Z244⟩,⟨Z1078,(R (R Z5157 u38 38) u102 102),Z1078,Z1078⟩,⟨(R Z2080 u102 102),Z6020,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2863,Z6663,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z415 1),Z3832,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1280,Z5397,Z1280,Z1280⟩,⟨(R u108 Z2218 108),Z6140,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3049 127),Z6880,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z683,Z4831,Z683,Z683⟩,⟨(R u32 Z1502 32),(R Z5581 u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2397,Z6339,Z2397,Z2397⟩,⟨Z3227,Z7169,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,Z7690,(R u1 Z90 1)⟩,⟨Z948,(R (R (R Z5021 u38 38) u76 76) u102 102),Z948,Z948⟩,⟨Z1913,Z5853,Z1913,Z1913⟩,⟨(R (R Z2699 u100 100) u114 114),Z6547,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R Z295 u102 102),Z3701,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1111,(R Z5222 u90 90),Z1111,Z1111⟩,⟨Z2113,(R Z6047 u88 88),Z2113,Z2113⟩,⟨(R Z2907 u88 88),Z6707,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨(R Z1313 u18 18),(R (R Z5474 u38 38) u102 102),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6236,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3108,(R Z6955 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z711,Z4886,Z711,Z711⟩,⟨Z1546,Z5635,Z1546,Z1546⟩,⟨Z2478,(R Z6370 u88 88),Z2478,Z2478⟩,⟨(R u127 Z3252 127),(R Z7408 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z158,Z3553,Z7738,Z158⟩,⟨Z977,(R Z5050 u76 76),Z977,Z977⟩,⟨Z2015,Z5955,Z2015,Z2015⟩,⟨Z2753,Z6579,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),Z3756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R (R Z5279 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2143,Z6076,Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R Z6779 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4699,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5517 u90 90),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2343,Z6268,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z7068 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4924 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6396 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7497 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R Z7532 u88 88),(R u1 Z18 1)⟩,⟨Z758,(R (R Z4966 u76 76) u90 90),Z758,Z758⟩,⟨Z1791,(R (R Z5800 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z6447,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3633,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1052,(R Z5111 u90 90),Z1052,Z1052⟩,⟨(R Z2051 u38 38),Z5994,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u63 Z2826 63),Z6623,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z390,Z3811,Z390,Z390⟩,⟨Z1205,Z5349,Z1205,Z1205⟩,⟨(R u108 Z2174 108),(R Z6115 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2997,Z6837,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z646 79),(R Z4803 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1481,Z1481⟩,⟨(R Z2374 u38 38),Z6311,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3215,Z7127,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,(R Z7562 u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4986 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1831,(R (R Z5816 u38 38) u102 102),Z1831,Z1831⟩,⟨Z2669,Z6528,Z2669,Z2669⟩⟩,⟨⟨Z261,Z3680,Z261,Z261⟩,⟨Z1085,(R (R Z5162 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2084,Z6027,Z2084,Z2084⟩,⟨Z2878,Z6671,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5408,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨(R u127 Z3057 127),Z6890,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,(R (R (R Z4859 u38 38) u100 100) u102 102),Z691,Z691⟩,⟨Z1510,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1510,Z1510⟩,⟨Z2401,Z6347,Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R Z7309 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,Z7698,(R u65 Z115 65)⟩,⟨Z952,(R (R (R Z5025 u38 38) u76 76) u102 102),Z952,Z952⟩,⟨(R Z1920 u102 102),Z5867,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2717 49),Z6558,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3713,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u82 Z1121 82),(R Z5231 u90 90),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2121,Z6058,Z2121,Z2121⟩,⟨(R Z2911 u88 88),Z6712,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z483,Z4037,Z483,Z483⟩,⟨Z1382,(R (R Z5479 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2301,Z6244,Z2301,Z2301⟩,⟨(R Z3119 u92 92),Z6982,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z715,Z4901,Z715,Z715⟩,⟨(R Z1551 u90 90),(R (R (R Z5663 u38 38) u100 100) u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u108 Z2493 108),(R Z6375 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3256 127),Z7435,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z162,Z3566,Z7755,Z162⟩,⟨(R u28 Z987 28),Z5070,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2024,Z5960,Z2024,Z2024⟩,⟨(R Z2776 u38 38),Z6590,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z349,Z3761,Z349,Z349⟩,⟨Z1181,Z5304,Z1181,Z1181⟩,⟨Z2153,Z6088,Z2153,Z2153⟩,⟨(R u113 Z2958 113),Z6790,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5522 u90 90) u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨Z3182,(R Z7085 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4931 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1712,(R Z5761 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2532 113),Z6406,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R Z7512 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R Z7537 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R (R Z4971 u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),(R (R Z5804 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),Z6496,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1059,Z5126,Z1059,Z1059⟩,⟨Z2055,Z6003,Z2055,Z2055⟩,⟨(R u127 Z2841 127),Z6632,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3817,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1251,(R Z5378 u100 100),Z1251,Z1251⟩,⟨(R u108 Z2178 108),Z6127,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3015 u90 90) u114 114),Z6845,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z657 79),Z4808,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1493,(R Z5561 u90 90),Z1493,Z1493⟩,⟨Z2380,Z6316,Z2380,Z2380⟩,⟨Z3219,Z7134,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,Z7581,(R u65 Z66 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R Z4993 u38 38) u76 76) u102 102),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z1886,Z5826,Z1886,Z1886⟩,⟨Z2678,Z6534,Z2678,Z2678⟩⟩,⟨⟨(R Z272 u38 38),Z3689,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1092,Z5193,Z1092,Z1092⟩,⟨Z2096,Z6032,Z2096,Z2096⟩,⟨Z2886,Z6695,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z449 65),Z3863,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1292 28),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u108 Z2269 108),Z6159,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3068,(R Z6932 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z703,(R (R Z4869 u38 38) u102 102),Z703,Z703⟩,⟨(R u32 Z1514 32),(R Z5614 u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6358 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7316 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,Z7714,(R u65 Z126 65)⟩,⟨(R Z964 u81 81),(R Z5029 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1978,(R Z5899 u88 88),Z1978,Z1978⟩,⟨(R u113 Z2732 113),Z6563,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3735,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1130,Z5243,Z1130,Z1130⟩,⟨Z2130,Z6063,Z2130,Z2130⟩,⟨(R u49 Z2921 49),Z6722,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z503,(R Z4116 u76 76),Z503,Z503⟩,⟨(R Z1392 u92 92),Z5502,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2327,Z6255,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6990,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z719,(R Z4914 u76 76),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5677 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2504,(R Z6380 u88 88),Z2504,Z2504⟩,⟨(R u127 Z3260 127),Z7444,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z167,Z3589,Z7766,Z167⟩,⟨(R u82 Z999 82),(R (R Z5079 u38 38) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2029,Z5970,Z2029,Z2029⟩,⟨Z2781,Z6595,Z2781,Z2781⟩⟩,⟨⟨Z364,Z3765,Z364,Z364⟩,⟨(R u32 Z1187 32),Z5315,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2157 u44 44),Z6094,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2977,(R Z6798 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z567,(R Z4749 u76 76),Z567,Z567⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5531 u90 90),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2354,Z6286,Z2354,Z2354⟩,⟨Z3196,(R Z7089 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z745 79),(R Z4937 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1736,(R Z5781 u100 100),Z1736,Z1736⟩,⟨(R u49 Z2542 49),Z6412,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),(R Z7516 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3380,(R Z7546 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z767 15),(R (R Z4976 u76 76) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,(R (R Z5808 u38 38) u102 102),Z1817,Z1817⟩,⟨Z2645,Z6507,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1072 u81 81),Z5135,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2076,Z6015,Z2076,Z2076⟩,⟨(R u127 Z2850 127),Z6644,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3828,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1260,(R (R Z5386 u38 38) u102 102),Z1260,Z1260⟩,⟨Z2187,Z6132,Z2187,Z2187⟩,⟨(R u63 Z3024 63),Z6853,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z669,(R (R Z4816 u90 90) u100 100),Z669,Z669⟩,⟨Z1497,(R Z5568 u90 90),Z1497,Z1497⟩,⟨Z2390,Z6328,Z2390,Z2390⟩,⟨Z3223,Z7151,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7630,(R u65 Z70 65)⟩,⟨Z938,(R (R Z5016 u76 76) u100 100),Z938,Z938⟩,⟨(R Z1896 u38 38),Z5839,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6539,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨Z284,Z3694,Z284,Z284⟩,⟨(R u82 Z1107 82),Z5209,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2108,Z6042,Z2108,Z2108⟩,⟨Z2897,Z6702,Z2897,Z2897⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R u28 Z1300 28),(R (R Z5434 u38 38) u102 102),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6166,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6949 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z707,(R (R Z4873 u38 38) u102 102),Z707,Z707⟩,⟨Z1520,(R (R Z5622 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7400 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,Z7727,(R u65 Z130 65)⟩,⟨(R Z969 u81 81),(R Z5038 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2006,Z5939,Z2006,Z2006⟩,⟨(R u113 Z2743 113),Z6568,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3745,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1167,(R Z5271 u100 100),Z1167,Z1167⟩,⟨Z2135,Z6068,Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6738,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4419 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u28 Z1397 28),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2339,Z6262,Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z7006,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z723,(R Z4920 u76 76),Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6390 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z7490 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3614,Z7795,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5093 u38 38) u102 102),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2037,(R Z5976 u88 88),Z2037,Z2037⟩,⟨(R (R Z2800 u102 102) u114 114),Z6603,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨Z370,Z3774,Z370,Z370⟩,⟨(R u32 Z1193 32),(R Z5328 u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2166 108),Z6099,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2986,(R Z6804 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4775 u38 38) u102 102),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1447,(R (R Z5546 u90 90) u100 100),Z1447,Z1447⟩,⟨Z2361,Z6291,Z2361,Z2361⟩,⟨Z3201,(R Z7094 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5792 u38 38) u102 102),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2547 49),Z6423,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z7521 u88 88),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36512 ok36512)
