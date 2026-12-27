import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s19552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354743910500) (lf 57349) (lf 57349)) (node (lf 303113) (lf 9372026976508780085344) (lf 303113) (lf 303113)) (node (lf 136904298930389) (lf 8560289158177139441734) (lf 136904298930389) (lf 136904298930389)) (lf 3522875)) (node (node (lf 1155211) (lf 1080976068271767596) (lf 1155211) (lf 1155211)) (node (lf 135802505322647) (lf 8191102041038283653128) (lf 135802505322647) (lf 135802505322647)) (lf 1925347) (lf 3359091)) (node (node (lf 14161207443) (lf 5771952186) (lf 14161207443) (lf 14161207443)) (node (lf 113263053914246) (lf 6124994653782087483412) (lf 113263053914246) (lf 113263053914246)) (lf 7315693645) (lf 16644489351)) (node (node (lf 4228112407) (lf 1080992560946430024) (lf 4228112407) (lf 4228112407)) (node (lf 7449862223) (lf 7305649328194964455450) (lf 7449862223) (lf 7449862223)) (lf 136905708339416) (lf 131951596797980))) (node (node (node (lf 1335431) (lf 116553870278684) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 5682227753418909384712) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 120410684874907) (lf 3457357)) (node (node (lf 385055) (lf 1080992560946429996) (lf 385055) (lf 385055)) (node (lf 12819292335) (lf 7969930263337716285448) (lf 12819292335) (lf 12819292335)) (lf 127558718357668) (lf 3473791)) (node (node (lf 1252017190627065862) (lf 1144034160575987770) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 57729259970569) (lf 8559982885914686996500) (lf 57729259970569) (lf 57729259970569)) (lf 16040943823) (lf 16644104264)) (node (node (lf 1297089471455674384) (lf 8855491109851092566092) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 101553310987325458780586000) (lf 7305658340891777351716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204243271902) (lf 131953610391664))) (node (node (node (lf 9463472261) (lf 16643702812) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 8559955857719852957704) (lf 7449468971) (lf 7449468971)) (lf 140202833862815) (lf 3391835)) (node (node (lf 7600842271574581133446) (lf 16644489288) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 13624713411) (lf 7453151215494289850380) (lf 13624713411) (lf 13624713411)) (lf 1108016365787725990) (lf 16644243591)) (node (node (lf 119307817394327) (lf 1026932871938015304) (lf 119307817394327) (lf 119307817394327)) (node (lf 129206375243971) (lf 8191147083631627206676) (lf 129206375243971) (lf 129206375243971)) (lf 132507191877809) (lf 16643702795)) (node (node (lf 11476983971) (lf 8855491114249139077204) (lf 11476983971) (lf 11476983971)) (node (lf 6107586627) (lf 8560172045895129923620) (lf 6107586627) (lf 6107586627)) (lf 3244303) (lf 10201251912))) (node (node (node (lf 1237127) (lf 123157516910636) (lf 1237127) (lf 1237127)) (node (lf 7583703085) (lf 7231844327605877866504) (lf 7583703085) (lf 7583703085)) (lf 1585320401054597152) (lf 3457381)) (node (node (lf 14026940553) (lf 16644489302) (lf 14026940553) (lf 14026940553)) (node (lf 125908377182403) (lf 6125039685380314759180) (lf 125908377182403) (lf 125908377182403)) (lf 109412288167125515646877738) (lf 131950455947308)) (node (node (lf 119857371897994) (lf 131948912230472) (lf 119857371897994) (lf 119857371897994)) (node (lf 114912724082885) (lf 7231862349700968775702) (lf 114912724082885) (lf 114912724082885)) (lf 2023603) (lf 1144039659006836836)) (node (node (lf 15302172804) (lf 1144046255204073558) (lf 15302172804) (lf 15302172804)) (node (lf 119311307415701) (lf 8191327237512327004198) (lf 119311307415701) (lf 119311307415701)) (lf 3277089) (lf 136353670168660)))) (node (node (node (node (lf 155659) (lf 139654620971134) (lf 155659) (lf 155659)) (node (lf 860209) (lf 1117024664284954724) (lf 860209) (lf 860209)) (lf 136354476007636) (lf 3547567)) (node (node (lf 1155085) (lf 136353669611564) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161174) (lf 8191147077034557440008) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1876069) (lf 3187075)) (node (node (lf 1220629) (lf 128649974579258) (lf 1220629) (lf 1220629)) (node (lf 40136939708425) (lf 7969669061156398088212) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574827) (lf 119856096297018)) (node (node (lf 12819112095) (lf 954875276960628812) (lf 12819112095) (lf 12819112095)) (node (lf 16040730831) (lf 7305766421785276301338) (lf 16040730831) (lf 16040730831)) (lf 1007707) (lf 10201137196))) (node (node (node (lf 1597579) (lf 128649974579228) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 7674476113383164837896) (lf 26941055131661) (lf 26941055131661)) (lf 120410617757850) (lf 3375445)) (node (node (lf 1187975) (lf 12214403130) (lf 1187975) (lf 1187975)) (node (lf 17114325151) (lf 8560262102494514708488) (lf 17114325151) (lf 17114325151)) (lf 16040927431) (lf 12215058567)) (node (node (lf 10256777031044682629126) (lf 1144037459110920250) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 57730333745161) (lf 7010483405318030360596) (lf 57730333745161) (lf 57730333745161)) (lf 17114718415) (lf 1080976070084001868)) (node (node (lf 15100813471) (lf 1008922871206690900) (lf 15100813471) (lf 15100813471)) (node (lf 132506252353743) (lf 7305676355290286866468) (lf 132506252353743) (lf 132506252353743)) (lf 3195139) (lf 112160387203130))) (node (node (node (lf 10000375941) (lf 1053965465221333020) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 7674521149379438624776) (lf 11879702699) (lf 11879702699)) (lf 1008928926708908190) (lf 3162463)) (node (node (lf 2214731785) (lf 116560447062100) (lf 2214731785) (lf 2214731785)) (node (lf 14161600707) (lf 8559955859918876213260) (lf 14161600707) (lf 14161600707)) (lf 7584161893) (lf 9328492572)) (node (node (lf 720660063086346376) (lf 116554004594760) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8043708269824413548682) (lf 7453376399873705295892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1085498367650955440) (lf 136354072715354)) (node (node (lf 15235113123) (lf 1144050659022061652) (lf 15235113123) (lf 15235113123)) (node (lf 14295916691) (lf 7969930278730879074340) (lf 14295916691) (lf 14295916691)) (lf 3195157) (lf 131951596798024))) (node (node (node (lf 4899086345) (lf 4832313388) (lf 4899086345) (lf 4899086345)) (node (lf 483379) (lf 6272631650169745866760) (lf 483379) (lf 483379)) (lf 123709622460577) (lf 3441003)) (node (node (lf 7674638256168252833928) (lf 1026943872557416544) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 125908377182341) (lf 7305631306099873546252) (lf 125908377182341) (lf 125908377182341)) (lf 130857656139978) (lf 112162400985164)) (node (node (lf 18143888236557) (lf 1026940568519524424) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713499443340) (lf 7674737329858134196246) (lf 112713499443340) (lf 112713499443340)) (lf 135255098540210) (lf 139654620831870)) (node (node (lf 819750800901554310) (lf 1117015867520712794) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118761551593620) (lf 7969930285327948841008) (lf 118761551593620) (lf 118761551593620)) (lf 3260711) (lf 125354526933078)))) (node (node (node (node (lf 548883) (lf 16643358748) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1144050660498456682) (lf 1400875) (lf 1400875)) (lf 1794139) (lf 3260743)) (node (node (lf 81000833945388945089052676) (lf 136354072313900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11585104751532957909034) (lf 7969876220142187741192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 13134568224772871192612) (lf 3416479)) (node (node (lf 117108257235077) (lf 1026932871938015290) (lf 117108257235077) (lf 117108257235077)) (node (lf 57730333745223) (lf 6125012668180596998164) (lf 57730333745223) (lf 57730333745223)) (lf 16175194347) (lf 16644137018)) (node (node (lf 14966579355) (lf 1117009269511323724) (lf 14966579355) (lf 14966579355)) (node (lf 14966972615) (lf 8191327230915257237530) (lf 14966972615) (lf 14966972615)) (lf 69826438225983) (lf 16644243500))) (node (node (node (lf 7158066364012550996100) (lf 1026932871938015260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 6051198663690790535176) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 69825498701911) (lf 3490133)) (node (node (lf 1302667) (lf 16644489274) (lf 1302667) (lf 1302667)) (node (lf 1564833) (lf 5903624713299868942348) (lf 1564833) (lf 1564833)) (lf 16040878247) (lf 116558434230356)) (node (node (lf 6715326495144419672198) (lf 1144039658134208570) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 50032947060803) (lf 7969714097152671875092) (lf 50032947060803) (lf 50032947060803)) (lf 62129856913489) (lf 136353670062164)) (node (node (lf 15100813457) (lf 8265123246295321624660) (lf 15100813457) (lf 15100813457)) (node (lf 1080987069898670284) (lf 8560054952304818077732) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3178761) (lf 123155503644730))) (node (node (node (lf 13221666949) (lf 1080989262411497500) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 6272586614173472079880) (lf 11745452199) (lf 11745452199)) (lf 1144036915530023070) (lf 3408225)) (node (node (lf 5436088337) (lf 1053958873251922004) (lf 5436088337) (lf 5436088337)) (node (lf 1613893) (lf 6272586616372495335436) (lf 1613893) (lf 1613893)) (lf 16712016101) (lf 119856096296988)) (node (node (lf 972865490711117960) (lf 1053958868151468104) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1679437) (lf 8191264177221939052564) (lf 1679437) (lf 1679437)) (lf 974931) (lf 1053965467167572064)) (node (node (lf 6778363941) (lf 1026943867054456918) (lf 6778363941) (lf 6778363941)) (node (lf 1744981) (lf 8560262117887677497380) (lf 1744981) (lf 1744981)) (lf 3277079) (lf 1008918476918358092))) (node (node (node (lf 684626317392527492) (lf 116553870278700) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 417813) (lf 7305649318299359805448) (lf 417813) (lf 417813)) (lf 1013431976446263456) (lf 3309935)) (node (node (lf 1812127763) (lf 1144039661892517988) (lf 1812127763) (lf 1812127763)) (node (lf 1026937276495052932) (lf 7969732107153134878732) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1071985919098699946) (lf 12214952022)) (node (node (lf 1279038238836817932) (lf 1026943867054456904) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5436465223) (lf 6272613645666841002010) (lf 5436465223) (lf 5436465223)) (lf 16712130743) (lf 10201022492)) (node (node (lf 3288653833) (lf 1117024663613866074) (lf 3288653833) (lf 3288653833)) (node (lf 103367511432038939215151174) (lf 7969885260326791331908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457325) (lf 1008926173499752538)))) (node (node (node (node (lf 1204357) (lf 131953610063900) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 891802894427799588) (lf 58827831877675) (lf 58827831877675)) (lf 12765696388194831515674) (lf 3162443)) (node (node (lf 112159850864778) (lf 1053967664244621356) (lf 112159850864778) (lf 112159850864778)) (node (lf 69823216705583) (lf 7969885227341442498568) (lf 69823216705583) (lf 69823216705583)) (lf 127558718603460) (lf 3539325)) (node (node (lf 116558232961156) (lf 1144030862041055290) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729796874309) (lf 7305604288900155785236) (lf 57729796874309) (lf 57729796874309)) (lf 17114734831) (lf 125353386082376)) (node (node (lf 1318945) (lf 1117015866581188684) (lf 1318945) (lf 1318945)) (node (lf 53331750395977) (lf 7305793446681575456800) (lf 53331750395977) (lf 53331750395977)) (lf 14093884496544365527102) (lf 119858982486106))) (node (node (node (lf 4630585349) (lf 136353669611548) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 7305577260705321746440) (lf 3288719399) (lf 3288719399)) (lf 123710025195727) (lf 3490135)) (node (node (lf 1695879) (lf 119858981978184) (lf 1695879) (lf 1695879)) (node (lf 4765294659) (lf 6493920523659648335884) (lf 4765294659) (lf 4765294659)) (lf 1108016365787955398) (lf 123155503964256)) (node (node (lf 819742003734659206) (lf 139654620758074) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 113813212455107) (lf 7305658332095684329492) (lf 113813212455107) (lf 113813212455107)) (lf 13577312605488510795824) (lf 125353654517846)) (node (node (lf 11208532131) (lf 9371954912317672259668) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 8191147092427720228900) (lf 1728595) (lf 1728595)) (lf 3195149) (lf 16644243514))) (node (node (node (lf 188423) (lf 136355146186780) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 7969687068957837836296) (lf 16040452263) (lf 16040452263)) (lf 53332287299617) (lf 3514795)) (node (node (lf 11879456909) (lf 119858981978198) (lf 11879456909) (lf 11879456909)) (node (lf 55531042054213) (lf 7674539165976971395084) (lf 55531042054213) (lf 55531042054213)) (lf 1925227) (lf 16644104220)) (node (node (lf 85232590957989897477251082) (lf 119852807929928) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 44535388872717) (lf 8781623037976501747732) (lf 44535388872717) (lf 44535388872717)) (lf 811059) (lf 1053967666459263076)) (node (node (lf 15302172834) (lf 1080989262411497558) (lf 15302172834) (lf 15302172834)) (node (lf 12544182333624451366932) (lf 7674728331454972461094) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3490077) (lf 981901277200597076))) (node (node (node (lf 106507) (lf 131948912115756) (lf 106507) (lf 106507)) (node (lf 105015642841239) (lf 8191093033839028895752) (lf 105015642841239) (lf 105015642841239)) (lf 1876195) (lf 3441009)) (node (node (lf 12013707411) (lf 1144046258962284656) (lf 12013707411) (lf 12013707411)) (node (lf 98530627489893313900199942) (lf 7969876222341210996748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315742765) (lf 123157517262944)) (node (node (lf 4228128799) (lf 1053967664244621384) (lf 4228128799) (lf 4228128799)) (node (lf 6375989323) (lf 7674566195271317061658) (lf 6375989323) (lf 6375989323)) (lf 136905775456473) (lf 10201251868)) (node (node (lf 7046750217) (lf 1117018066946654304) (lf 7046750217) (lf 7046750217)) (node (lf 48934106603593) (lf 8560262135479863541828) (lf 48934106603593) (lf 48934106603593)) (lf 3473717) (lf 1080987066072694880))))) (node (node (node (node (node (lf 90117) (lf 1144039659879252068) (lf 90117) (lf 90117)) (node (lf 860197) (lf 1144050659827368032) (lf 860197) (lf 860197)) (node (lf 123709622493337) (lf 8191327260602071187536) (lf 123709622493337) (lf 123709622493337)) (lf 3277119)) (node (node (lf 1269899) (lf 136353132675116) (lf 1269899) (lf 1269899)) (node (lf 135801968320663) (lf 8560036922513145774088) (lf 135801968320663) (lf 135801968320663)) (lf 1859747) (lf 3424627)) (node (node (lf 12013756563) (lf 119852807815226) (lf 12013756563) (lf 12013756563)) (node (lf 44535120453701) (lf 6493929535256949604372) (lf 44535120453701) (lf 44535120453701)) (lf 7315693613) (lf 16644489355)) (node (node (lf 6375596055) (lf 136355146186824) (lf 6375596055) (lf 6375596055)) (node (lf 14027448523) (lf 8191120065332397817882) (lf 14027448523) (lf 14027448523)) (lf 16712007896) (lf 16644243484))) (node (node (node (lf 1597575) (lf 5771952156) (lf 1597575) (lf 1597575)) (node (lf 128654538793098) (lf 5903588682303826657288) (lf 128654538793098) (lf 128654538793098)) (lf 122060489244874) (lf 3178833)) (node (node (lf 647215) (lf 136355146186796) (lf 647215) (lf 647215)) (node (lf 12819292319) (lf 8191291192222633558024) (lf 12819292319) (lf 12819292319)) (lf 16040927459) (lf 3506559)) (node (node (lf 10256777031044682629126) (lf 1026943867054456890) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 57730333810761) (lf 6051252713483388846100) (lf 57730333810761) (lf 57730333810761)) (lf 16040943791) (lf 16644137032)) (node (node (lf 1297089471455658000) (lf 1117021364139409484) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 101553901283135817486237712) (lf 7674593222366639472676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140204243271870) (lf 16644489368))) (node (node (node (lf 10000343173) (lf 1008926169741606940) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 5682272789415183171592) (lf 4228243495) (lf 4228243495)) (lf 140202699612367) (lf 3440987)) (node (node (lf 1187857) (lf 1053954475205410892) (lf 1187857) (lf 1187857)) (node (lf 14161584323) (lf 7674512144379207122956) (lf 14161584323) (lf 14161584323)) (lf 1108016365385072806) (lf 16644243595)) (node (node (lf 119307280507017) (lf 1053954470104891464) (lf 119307280507017) (lf 119307280507017)) (node (lf 129207314784459) (lf 7305766418486741418004) (lf 129207314784459) (lf 129207314784459)) (lf 132506789224625) (lf 16644137046)) (node (node (lf 12013854883) (lf 1117021364676280404) (lf 12013854883) (lf 12013854883)) (node (lf 6107586579) (lf 7674737337554715590692) (lf 6107586579) (lf 6107586579)) (lf 3260687) (lf 119856968712264))) (node (node (node (lf 1368199) (lf 125356540198956) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 7305631303900850290696) (lf 16174686383) (lf 16174686383)) (lf 123710025179345) (lf 3506533)) (node (node (lf 11879587985) (lf 1026940574022533210) (lf 11879587985) (lf 11879587985)) (node (lf 125908377247941) (lf 6272613637970259607564) (lf 125908377247941) (lf 125908377247941)) (lf 131407411962059) (lf 16644137004)) (node (node (lf 119857170497674) (lf 16643702856) (lf 119857170497674) (lf 119857170497674)) (node (lf 114362968260804) (lf 7674584207470803320854) (lf 114362968260804) (lf 114362968260804)) (lf 1859795) (lf 1080992562758418538)) (node (node (lf 1324083581831888902) (lf 139654620758102) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 118761551708356) (lf 8560289140584953397286) (lf 118761551708356) (lf 118761551708356)) (lf 3293473) (lf 1144030863786229844)))) (node (node (node (node (lf 286731) (lf 4832198684) (lf 286731) (lf 286731)) (node (lf 7046832137) (lf 9372026978707803340900) (lf 7046832137) (lf 7046832137)) (lf 123159866671256) (lf 3162439)) (node (node (lf 24740957888517) (lf 125351037157420) (lf 24740957888517) (lf 24740957888517)) (node (lf 1107986125593821334) (lf 7305793433487435923464) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 13134568226422340206660) (lf 3219847)) (node (node (lf 5704491029) (lf 131948912115770) (lf 5704491029) (lf 5704491029)) (node (lf 48933703852103) (lf 8191029990041315360788) (lf 48933703852103) (lf 48933703852103)) (lf 13503584177088541573198) (lf 125353654517818)) (node (node (lf 14966595743) (lf 8265096220299510841420) (lf 14966595743) (lf 14966595743)) (node (lf 13893198023) (lf 7969849208440028119066) (lf 13893198023) (lf 13893198023)) (lf 1007675) (lf 116558433779756))) (node (node (node (lf 1335443) (lf 131948912115740) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 5534689829625983565832) (lf 24741897609229) (lf 24741897609229)) (lf 1826911) (lf 3391829)) (node (node (lf 1302673) (lf 116560447045690) (lf 1302673) (lf 1302673)) (node (lf 140200551833759) (lf 8560289124092278980616) (lf 140200551833759) (lf 140200551833759)) (lf 16040927399) (lf 12215058571)) (node (node (lf 100615582834835) (lf 1053967664244621370) (lf 100615582834835) (lf 100615582834835)) (node (lf 99135754527527676485861384) (lf 7231844334202947633172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114718383) (lf 1008922873824018516)) (node (node (lf 10805780625) (lf 1026937269984608340) (lf 10805780625) (lf 10805780625)) (node (lf 132506252353741) (lf 7453250307880231714852) (lf 132506252353741) (lf 132506252353741)) (lf 3227907) (lf 116558433779770))) (node (node (node (lf 11074117765) (lf 136354475016220) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 5903651732698609958920) (lf 11879702695) (lf 11879702695)) (lf 1144037465621479582) (lf 3277151)) (node (node (lf 3288473609) (lf 981901279213862996) (lf 3288473609) (lf 3288473609)) (node (lf 15235342531) (lf 8781316788803793485836) (lf 15235342531) (lf 15235342531)) (lf 7047258185) (lf 12214919196)) (node (node (lf 972865490711134356) (lf 981901273039798344) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8634004080183119200394) (lf 8191246162823429537812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507124760752) (lf 1144034161180262490)) (node (node (lf 8338730055520019054755) (lf 1026940568519524438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569923) (lf 8191291207615796346916) (lf 14698569923) (lf 14698569923)) (lf 3227925) (lf 16644243528))) (node (node (node (lf 9740205138888510980100) (lf 125351036928044) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 6493992579054663139336) (lf 12282388643) (lf 12282388643)) (lf 123709958062288) (lf 3457387)) (node (node (lf 1204243) (lf 136354475720800) (lf 1204243) (lf 1204243)) (node (lf 1026937276964839618) (lf 7674566187574735667212) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130857656139946) (lf 116560447463508)) (node (node (lf 15944730714125) (lf 1053962166686400584) (lf 15944730714125) (lf 15944730714125)) (node (lf 114362968211596) (lf 8191327228716233981974) (lf 114362968211596) (lf 114362968211596)) (lf 8523800663) (lf 139654620864638)) (node (node (lf 319525) (lf 8855464095949909688410) (lf 319525) (lf 319525)) (node (lf 52232775721031) (lf 8191327243009885143088) (lf 52232775721031) (lf 52232775721031)) (lf 3408169) (lf 131951596798038)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214403100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841543503907) (lf 1144050660901109872) (lf 25841543503907) (lf 25841543503907)) (lf 52232909840411) (lf 3293511)) (node (node (lf 81000834017453136398098442) (lf 1026943867054456876) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11585104751532957909018) (lf 8191237149027105013768) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13134568226422339960868) (lf 3441021)) (node (node (lf 83572884127876) (lf 136353132675130) (lf 83572884127876) (lf 83572884127876)) (node (lf 48933166964745) (lf 6272586620770541846548) (lf 48933166964745) (lf 48933166964745)) (lf 140203907735787) (lf 116557292929096)) (node (node (lf 12819095703) (lf 136353132757068) (lf 12819095703) (lf 12819095703)) (node (lf 16040714439) (lf 8560262112390119358490) (lf 16040714439) (lf 16040714439)) (lf 14093884496544902529118) (lf 12215058490))) (node (node (node (lf 1089541) (lf 136353132675100) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786243596) (lf 6493920521460625080328) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 69825364451415) (lf 3539285)) (node (node (lf 1433739) (lf 112162400469064) (lf 1433739) (lf 1433739)) (node (lf 12819243169) (lf 6051198665889813790732) (lf 12819243169) (lf 12819243169)) (lf 15235342503) (lf 10201653334)) (node (node (lf 711652314142883974) (lf 136355146186810) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 58829979623499) (lf 6493992585651732906004) (lf 58829979623499) (lf 58829979623499)) (lf 62129856716849) (lf 1144030862645379156)) (node (node (lf 1008894837821472912) (lf 8412724220483030745172) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1080978823360118928) (lf 7305703376888051138596) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227913) (lf 125354526933050))) (node (node (node (lf 13221798021) (lf 136354743484444) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 6493947543058389352456) (lf 12819226795) (lf 12819226795)) (lf 1843297) (lf 3440993)) (node (node (lf 5436219409) (lf 1080980471016194132) (lf 5436219409) (lf 5436219409)) (node (lf 46734412161093) (lf 7010456379322219577356) (lf 46734412161093) (lf 46734412161093)) (lf 16712081641) (lf 125353654517788)) (node (node (lf 1269787) (lf 1080980466318344264) (lf 1269787) (lf 1269787)) (node (lf 44535388921925) (lf 8560199058696801173524) (lf 44535388921925) (lf 44535388921925)) (lf 1007715) (lf 136354475335776)) (node (node (lf 827429) (lf 1080987063388209238) (lf 827429) (lf 827429)) (node (lf 46734814781461) (lf 8560289139485441769508) (lf 46734814781461) (lf 46734814781461)) (lf 3326231) (lf 1080976070956417100))) (node (node (node (lf 79174032212100) (lf 5771952172) (lf 79174032212100) (lf 79174032212100)) (node (lf 303125) (lf 7453223270889304653832) (lf 303125) (lf 303125)) (lf 123709555343520) (lf 3342703)) (node (node (lf 3422773267) (lf 1080992565644099690) (lf 3422773267) (lf 3422773267)) (node (lf 1026937276964839556) (lf 8560027917512914272268) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7584194667) (lf 119858982346842)) (node (node (lf 1302559) (lf 1053965465221333064) (lf 1302559) (lf 1302559)) (node (lf 6376005711) (lf 7010483408616565243930) (lf 6376005711) (lf 6376005711)) (lf 2089207) (lf 10201137180)) (node (node (lf 7046832167) (lf 9372026973210245202010) (lf 7046832167) (lf 7046832167)) (node (lf 103367511432038939215151126) (lf 8560181070686570725444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522861) (lf 1026940572009267290)))) (node (node (node (node (lf 1335429) (lf 16644489244) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 936838890701586468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122610245066955) (lf 3195211)) (node (node (lf 112159649513604) (lf 1080989262411497516) (lf 112159649513604) (lf 112159649513604)) (node (lf 1432179320012783646) (lf 8191246156226359771144) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 127558718603428) (lf 3359103)) (node (node (lf 116558434312324) (lf 123151745466426) (lf 116558434312324) (lf 116558434312324)) (node (lf 44535120437257) (lf 7674539170375017906196) (lf 44535120437257) (lf 44535120437257)) (lf 140203907735759) (lf 125353654517832)) (node (node (lf 53328528793629) (lf 8634103159368411021388) (lf 53328528793629) (lf 53328528793629)) (node (lf 62127843418185) (lf 7674728328156437577760) (lf 62127843418185) (lf 62127843418185)) (lf 140204310388959) (lf 123157517369440))) (node (node (node (lf 1409392645) (lf 1144030862041055260) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 7453151213295266594824) (lf 7449485359) (lf 7449485359)) (lf 140202833862875) (lf 3227993)) (node (node (lf 1433759) (lf 123157516910664) (lf 1433759) (lf 1433759)) (node (lf 5033730115) (lf 7010429357724455305228) (lf 5033730115) (lf 5033730115)) (lf 1108016365787955366) (lf 125354527252580)) (node (node (lf 84122774184073) (lf 954875276826345544) (lf 84122774184073) (lf 84122774184073)) (node (lf 120410416455883) (lf 7305676346494193844244) (lf 120410416455883) (lf 120410416455883)) (lf 13577312604388730732592) (lf 131950455947350)) (node (node (lf 11476967587) (lf 8855464092651374805076) (lf 11476967587) (lf 11476967587)) (node (lf 5839167571) (lf 8560081973902582349860) (lf 5839167571) (lf 5839167571)) (lf 3244301) (lf 139648178307130))) (node (node (node (lf 319495) (lf 136355548889116) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 8559982879317617229832) (lf 16040583343) (lf 16040583343)) (lf 1585320401457315920) (lf 3375461)) (node (node (lf 14026940557) (lf 123157516910678) (lf 14026940557) (lf 14026940557)) (node (lf 55531042086981) (lf 7969687071156861091852) (lf 55531042086981) (lf 55531042086981)) (lf 61030076604459) (lf 16644136988)) (node (node (lf 85232590957989897410068490) (lf 123151745466440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12249124497688531386436) (lf 8560289130689348747284) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13651140118577370775602) (lf 1080989263955099748)) (node (node (lf 125355399856260) (lf 136354743484502) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531272257522401300) (lf 7674737338654227218470) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178785) (lf 1026937273474383956))) (node (node (node (lf 221195) (lf 16643588140) (lf 221195) (lf 221195)) (node (lf 100617327796375) (lf 8560027915313891016712) (lf 100617327796375) (lf 100617327796375)) (lf 15772459235) (lf 3457393)) (node (node (lf 14161191059) (lf 139654621216894) (lf 14161191059) (lf 14161191059)) (node (lf 12027628456416746422278) (lf 5682272796012252938260) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7584194661) (lf 125356540485732)) (node (node (lf 6375612447) (lf 1080989262411497544) (lf 6375612447) (lf 6375612447)) (node (lf 7449731147) (lf 7969714100451206758426) (lf 7449731147) (lf 7449731147)) (lf 136905708339416) (lf 119856968712220)) (node (node (lf 401445) (lf 9371972933313251541088) (lf 401445) (lf 401445)) (node (lf 53332287348809) (lf 7969930297422576746566) (lf 53332287348809) (lf 53332287348809)) (lf 3522869) (lf 136354475475040))))) (node (node (node (node (node (lf 155653) (lf 136355146563690) (lf 155653) (lf 155653)) (node (lf 7046733833) (lf 8855491123045232099428) (lf 7046733833) (lf 7046733833)) (node (lf 136903762026649) (lf 8560262142076933308496) (lf 136903762026649) (lf 136903762026649)) (lf 3309887)) (node (node (lf 1400971) (lf 1026937269984591916) (lf 1400971) (lf 1400971)) (node (lf 855784546461073558) (lf 7674638242969750470664) (lf 855784546461073558) (lf 855784546461073558)) (lf 15772442819) (lf 3252619)) (node (node (lf 14161240211) (lf 123151745351738) (lf 14161240211) (lf 14161240211)) (node (lf 48933166964805) (lf 7305586274501646270484) (lf 48933166964805) (lf 48933166964805)) (lf 7315497005) (lf 139650191679614)) (node (node (lf 10805829787) (lf 136355548889160) (lf 10805829787) (lf 10805829787)) (node (lf 14027448519) (lf 7305703371390492999706) (lf 14027448519) (lf 14027448519)) (lf 1040507) (lf 12215058476))) (node (node (node (lf 1204363) (lf 123151745351708) (lf 1204363) (lf 1204363)) (node (lf 128654337392778) (lf 7231754255613330292744) (lf 128654337392778) (lf 128654337392778)) (lf 122060489244826) (lf 3244369)) (node (node (lf 81605370723245044590002182) (lf 136355548889132) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 17114325175) (lf 8560226073697495678984) (lf 17114325175) (lf 17114325175)) (lf 15638225063) (lf 10201653276)) (node (node (lf 1252047976952643590) (lf 1080987063388209210) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 48933703852041) (lf 6125039689778361270292) (lf 48933703852041) (lf 48933703852041)) (lf 140203773485263) (lf 1026932874555457612)) (node (node (lf 10805829785) (lf 1117024662674341964) (lf 10805829785) (lf 10805829785)) (node (lf 101553901350691461298454544) (lf 8191102056431446442020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140204243140798) (lf 139650191786110))) (node (node (node (lf 11074084997) (lf 1144034160575987740) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 7231799291609604079624) (lf 7449468967) (lf 7449468967)) (lf 140202699612319) (lf 3473755)) (node (node (lf 2214731789) (lf 1080976072969683020) (lf 2214731789) (lf 2214731789)) (node (lf 15235326147) (lf 7969660049559096819724) (lf 15235326147) (lf 15235326147)) (lf 1908841) (lf 139648178380926)) (node (node (lf 119307817394325) (lf 1080976068271767624) (lf 119307817394325) (lf 119307817394325)) (node (lf 129207314800843) (lf 8560145015501272629268) (lf 129207314800843) (lf 129207314800843)) (lf 132507124957392) (lf 139647037456470)) (node (node (lf 15235080355) (lf 1117024663211212884) (lf 15235080355) (lf 15235080355)) (node (lf 14698586323) (lf 7969885242734605287460) (lf 14698586323) (lf 14698586323)) (lf 3293455) (lf 123155503644744))) (node (node (node (lf 1630343) (lf 131953610063916) (lf 1630343) (lf 1630343)) (node (lf 16174686353) (lf 7674566185375712411656) (lf 16174686353) (lf 16174686353)) (lf 123710025179297) (lf 3539301)) (node (node (lf 14027071633) (lf 1080983769551077466) (lf 14027071633) (lf 14027071633)) (node (lf 117111747289221) (lf 7010483400919983849484) (lf 117111747289221) (lf 117111747289221)) (lf 131407411765419) (lf 12214951994)) (node (node (lf 981871590588432522) (lf 139646433149000) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 936861435992506508) (lf 7305793441184017317910) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859763) (lf 136355146457194)) (node (node (lf 12282290339) (lf 8412724223781565628506) (lf 12282290339) (lf 12282290339)) (node (lf 118761551708308) (lf 7969786166841337839658) (lf 118761551708308) (lf 118761551708308)) (lf 3211559) (lf 119856968712278)))) (node (node (node (node (lf 548875) (lf 125351036813340) (lf 548875) (lf 548875)) (node (lf 860169) (lf 1144050660095803492) (lf 860169) (lf 860169)) (lf 136354006204568) (lf 3211591)) (node (node (lf 42334217805837) (lf 131948912230444) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220062870) (lf 7453367386077380771848) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 13134568226422340206628) (lf 3375485)) (node (node (lf 10182981046450943836164) (lf 16643588154) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57729796874311) (lf 8559964871516177481748) (lf 57729796874311) (lf 57729796874311)) (lf 13503521126143666798638) (lf 128652189450298)) (node (node (lf 10671579287) (lf 8412670172889455689804) (lf 10671579287) (lf 10671579287)) (node (lf 14966972619) (lf 7969885237237047148570) (lf 14966972619) (lf 14966972619)) (lf 25502367852) (lf 125354526933036))) (node (node (node (lf 1597587) (lf 16643588124) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 5682263782215928414216) (lf 26941055082509) (lf 26941055082509)) (lf 53332690034775) (lf 3424597)) (node (node (lf 1433745) (lf 123157516910650) (lf 1433745) (lf 1433745)) (node (lf 1144019320927797406) (lf 5534689831825006821388) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16577798311) (lf 10201686074)) (node (node (lf 100615985504407) (lf 1080989262411497530) (lf 100615985504407) (lf 100615985504407)) (node (lf 1663051) (lf 7305631310497920057364) (lf 1663051) (lf 1663051)) (lf 9372026984762365821102) (lf 1053958870366240852)) (node (node (lf 123705863905425) (lf 1053958868151484500) (lf 123705863905425) (lf 123705863905425)) (node (lf 123709085556881) (lf 7674611236765148987428) (lf 123709085556881) (lf 123709085556881)) (lf 3350935) (lf 10201251898))) (node (node (node (lf 13221601413) (lf 1144037459110920220) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 6051225685288554807304) (lf 12819243183) (lf 12819243183)) (lf 9371954918371161129118) (lf 3318163)) (node (node (lf 5435957257) (lf 1008922876978135124) (lf 5435957257) (lf 5435957257)) (node (lf 14161633475) (lf 6051225687487578062860) (lf 14161633475) (lf 14161633475)) (lf 7584161865) (lf 12214951964)) (node (node (lf 972861642219094152) (lf 1008922871206674504) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8634058124478226456714) (lf 8560181044298291658772) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132506722107568) (lf 1026943869403299936)) (node (node (lf 1351717) (lf 1080983764853276758) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 8560226089090658467876) (lf 14698569875) (lf 14698569875)) (lf 3162391) (lf 139648178307144))) (node (node (node (lf 84122371432581) (lf 131948912001068) (lf 84122371432581) (lf 84122371432581)) (node (lf 12282388627) (lf 7010501413119470108680) (lf 12282388627) (lf 12282388627)) (lf 123709958062240) (lf 3539307)) (node (node (lf 1543675923) (lf 1080989267109216356) (lf 1543675923) (lf 1543675923)) (node (lf 954875284410613892) (lf 7969714092754625363980) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857655943338) (lf 116560447496276)) (node (node (lf 18143888187405) (lf 136354072313928) (lf 18143888187405) (lf 18143888187405)) (node (lf 1695823) (lf 6051252716781923729434) (lf 1695823) (lf 1695823)) (lf 17114800375) (lf 10200907804)) (node (node (lf 2617548809) (lf 1117018066544001114) (lf 2617548809) (lf 2617548809)) (node (lf 48934106488855) (lf 8560289146082511536176) (lf 48934106488855) (lf 48934106488855)) (lf 3195179) (lf 16644243542)))) (node (node (node (node (lf 1106053) (lf 123157516910620) (lf 1106053) (lf 1106053)) (node (lf 32438747504683) (lf 738665113934135304) (lf 32438747504683) (lf 32438747504683)) (lf 12765696389844703002698) (lf 3342663)) (node (node (lf 112709673787525) (lf 1080987063388209196) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104749883086422042) (lf 8560172030501967134728) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 128108474425541) (lf 3473789)) (node (node (lf 954846693886673028) (lf 1008922871206674490) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 57729259986953) (lf 7010456383720266088468) (lf 57729259986953) (lf 57729259986953)) (lf 132507192090831) (lf 9060401224)) (node (node (lf 14966579351) (lf 8412697194487219961932) (lf 14966579351) (lf 14966579351)) (node (lf 16040845519) (lf 6125057710773940551712) (lf 16040845519) (lf 16040845519)) (lf 14093884496544902529086) (lf 12215058504))) (node (node (node (lf 872488965) (lf 1008922871206674460) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 7010429355525432049672) (lf 1433647) (lf 1433647)) (lf 105784551419033653416149022) (lf 3359063)) (node (node (lf 1695883) (lf 116560447045704) (lf 1695883) (lf 1695883)) (node (lf 1450145) (lf 6124985642184786214924) (lf 1450145) (lf 1450145)) (lf 16577847463) (lf 10201686102)) (node (node (lf 819738705199775878) (lf 1144042956669141050) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 99739700883462732043010058) (lf 7305649324896429572116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13577312605488510992464) (lf 119855827861590)) (node (node (lf 1335331) (lf 8634085149367948017748) (lf 1335331) (lf 1335331)) (node (lf 1080987069898670224) (lf 7453277329477995986980) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3260681) (lf 128653061865530))) (node (node (node (lf 7231862348606289805445) (lf 1144039658134208540) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452267) (lf 7010456377123196321800) (lf 16040452267) (lf 16040452267)) (lf 53332690018337) (lf 3473761)) (node (node (lf 9731940489) (lf 136353670414420) (lf 9731940489) (lf 9731940489)) (node (lf 55530505183301) (lf 7231817308207136849932) (lf 55530505183301) (lf 55530505183301)) (lf 136905372803301) (lf 128652189450268)) (node (node (lf 50031738724379) (lf 136353669611592) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535388921869) (lf 8191327227616722354196) (lf 44535388921869) (lf 44535388921869)) (lf 1007699) (lf 136354475368544)) (node (node (lf 6778363941) (lf 136354475016278) (lf 6778363941) (lf 6778363941)) (node (lf 1531272257522516036) (lf 8191147093527231856678) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195163) (lf 136353133297740))) (node (node (node (lf 83572078723204) (lf 123151745351724) (lf 83572078723204) (lf 83572078723204)) (node (lf 169328146415636) (lf 7674584199774221926408) (lf 169328146415636) (lf 169328146415636)) (lf 1859683) (lf 3375473)) (node (node (lf 10134659219) (lf 136355146809450) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 7969759128750899150860) (lf 1630279) (lf 1630279)) (lf 7315742821) (lf 119858982379610)) (node (node (lf 2214846491) (lf 136354475016264) (lf 2214846491) (lf 2214846491)) (node (lf 7449747535) (lf 7231844337501482516506) (lf 7449747535) (lf 7449747535)) (lf 17114783927) (lf 112160387203100)) (node (node (lf 319497) (lf 1144050659424714842) (lf 319497) (lf 319497)) (node (lf 1777753) (lf 7969930296323065118788) (lf 1777753) (lf 1777753)) (lf 3375413) (lf 136354072821850)))) (node (node (node (node (lf 1597573) (lf 139646432919580) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1044925281758674980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 122610245066907) (lf 3244363)) (node (node (lf 253969) (lf 136354743484460) (lf 253969) (lf 253969)) (node (lf 1432213954964602910) (lf 8560181037701221892104) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 1044961022799544484) (lf 3383707)) (node (node (lf 1237015) (lf 16643702842) (lf 1237015) (lf 1237015)) (node (lf 57730333745221) (lf 7969687075554907602964) (lf 57730333745221) (lf 57730333745221)) (lf 140203907735727) (lf 128652189450312)) (node (node (lf 10625756950164884652048) (lf 8855464088253328293964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 62128917192781) (lf 7674737335355692335136) (lf 62128917192781) (lf 62128917192781)) (lf 140204310257855) (lf 125356540624996))) (node (node (node (lf 2483134469) (lf 119852807929884) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 7969660047360073564168) (lf 3154468903) (lf 3154468903)) (lf 123710025195679) (lf 3277145)) (node (node (lf 1695903) (lf 125356540198984) (lf 1695903) (lf 1695903)) (node (lf 5033746499) (lf 7231790286609372577804) (lf 5033746499) (lf 5033746499)) (lf 1071984269831225510) (lf 128653062135914)) (node (node (lf 119307280507029) (lf 112155958018120) (lf 119307280507029) (lf 119307280507029)) (node (lf 129206509478091) (lf 7305703368091958116372) (lf 129206509478091) (lf 129206509478091)) (lf 132507192074449) (lf 16643702791)) (node (node (lf 12013838499) (lf 1117018066141347924) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 7305793448880598712356) (lf 6107603027) (lf 6107603027)) (lf 3162383) (lf 112160387203144))) (node (node (node (lf 581639) (lf 139654620758044) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 6051252706886319079432) (lf 1450033) (lf 1450033)) (lf 1585320401457315872) (lf 3391845)) (node (node (lf 10805715081) (lf 125356540198998) (lf 10805715081) (lf 10805715081)) (node (lf 117111747289283) (lf 8191048000041778364428) (lf 117111747289283) (lf 117111747289283)) (lf 109412288176133265261609034) (lf 139647037456412)) (node (node (lf 86871821664394) (lf 125351037157448) (lf 86871821664394) (lf 86871821664394)) (node (lf 12249124497688531386380) (lf 7305604289999667413014) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023651) (lf 1080989264223535204)) (node (node (lf 125355399856260) (lf 136355146186838) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311307530437) (lf 8191246172719034187814) (lf 119311307530437) (lf 119311307530437)) (lf 3211553) (lf 1053958871238656084))) (node (node (node (lf 352267) (lf 1026932871938015276) (lf 352267) (lf 352267)) (node (lf 105015642742935) (lf 6494001586253917896712) (lf 105015642742935) (lf 105015642742935)) (lf 15369789635) (lf 3482023)) (node (node (lf 10403111059) (lf 112155286896698) (lf 10403111059) (lf 10403111059)) (node (lf 12027664488512367419398) (lf 5903633724897170210836) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 7584194637) (lf 125356540518500)) (node (node (lf 2080595991) (lf 136354743484488) (lf 2080595991) (lf 2080595991)) (node (lf 6375989319) (lf 6125057707475405668378) (lf 6375989319) (lf 6375989319)) (lf 16712122600) (lf 125354526933020)) (node (node (lf 3288637449) (lf 1117021365481586784) (lf 3288637449) (lf 3288637449)) (node (lf 53332287332425) (lf 8560226107782356140102) (lf 53332287332425) (lf 53332287332425)) (lf 3359035) (lf 1144037460855996512))))) (node (node (node (node (node (lf 548869) (lf 136355549216880) (lf 548869) (lf 548869)) (node (lf 401417) (lf 1117021365750022244) (lf 401417) (lf 401417)) (node (lf 136904298930329) (lf 8560289168072744091736) (lf 136904298930329) (lf 136904298930329)) (lf 3350935)) (node (node (lf 1663115) (lf 1080980466318344236) (lf 1663115) (lf 1663115)) (node (lf 1107989974220161190) (lf 7969786148149640167432) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15772442787) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 125351037042746) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729259987013) (lf 7453160227091591118868) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 9328721978)) (node (node (lf 10805829783) (lf 139654620758088) (lf 10805829783) (lf 10805829783)) (node (lf 14966989007) (lf 7969786158045244817434) (lf 14966989007) (lf 14966989007)) (lf 1007723) (lf 10201022508))) (node (node (node (lf 1335435) (lf 125351037042716) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 7453115184498247565320) (lf 26941055131685) (lf 26941055131685)) (lf 122060489179290) (lf 3342673)) (node (node (lf 1187979) (lf 139654620758060) (lf 1187979) (lf 1187979)) (node (lf 17114325167) (lf 8191327221019652587528) (lf 17114325167) (lf 17114325167)) (lf 16577847529) (lf 10201686044)) (node (node (lf 1252047977422446598) (lf 136354475016250) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 57729796874249) (lf 6272613642368306118676) (lf 57729796874249) (lf 57729796874249)) (lf 140203773485231) (lf 1053954472319729740)) (node (node (lf 123705863954585) (lf 981901273039814740) (lf 123705863954585) (lf 123705863954585)) (node (lf 123709085573325) (lf 8560036937906308562980) (lf 123709085573325) (lf 123709085573325)) (lf 140203706269886) (lf 10201137210))) (node (node (node (lf 13221568645) (lf 1026943867054456860) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 7305586267904576503816) (lf 7449600047) (lf 7449600047)) (lf 1144037465621479630) (lf 3539291)) (node (node (lf 5435957261) (lf 136353133543500) (lf 5435957261) (lf 5435957261)) (node (lf 13624729795) (lf 8191020978444014092300) (lf 13624729795) (lf 13624729795)) (lf 62129454227529) (lf 139648178413694)) (node (node (lf 119307817394313) (lf 136353132675144) (lf 119307817394313) (lf 119307817394313)) (node (lf 129207314768067) (lf 7305793440084505690132) (lf 129207314768067) (lf 129207314768067)) (lf 132507124957360) (lf 136354072682586)) (node (node (lf 12013887651) (lf 9372026969911710318676) (lf 12013887651) (lf 12013887651)) (node (lf 14295916739) (lf 8560181053094384680996) (lf 14295916739) (lf 14295916739)) (lf 3326223) (lf 125354526933064))) (node (node (node (lf 1122313) (lf 16644489260) (lf 1122313) (lf 1122313)) (node (lf 131953275027600) (lf 6125057697579801018376) (lf 131953275027600) (lf 131953275027600)) (lf 123710025113761) (lf 3359083)) (node (node (lf 14027202705) (lf 136354073067610) (lf 14027202705) (lf 14027202705)) (node (lf 125907840311429) (lf 7231844329804901122060) (lf 125907840311429) (lf 125907840311429)) (lf 129207851638955) (lf 12214919240)) (node (node (lf 18143888236565) (lf 1008926169741606984) (lf 18143888236565) (lf 18143888236565)) (node (lf 114362968260748) (lf 7674728322658879438870) (lf 114362968260748) (lf 114362968260748)) (lf 1728691) (lf 136355549110384)) (node (node (lf 12282355879) (lf 8855446081551400173658) (lf 12282355879) (lf 12282355879)) (node (lf 117112082825364) (lf 7969885249331675054128) (lf 117112082825364) (lf 117112082825364)) (lf 3227943) (lf 123155503644758)))) (node (node (node (node (lf 286739) (lf 131948911886364) (lf 286739) (lf 286739)) (node (lf 10920940892388130586632) (lf 1117024664687607914) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 136354476007576) (lf 3227975)) (node (node (lf 80999653353768227677749252) (lf 16643702828) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638576050203) (lf 7674728314962298044424) (lf 34638576050203) (lf 34638576050203)) (lf 13134550210374361710628) (lf 3391869)) (node (node (lf 117108257235091) (lf 139646433034298) (lf 117108257235091) (lf 117108257235091)) (node (lf 44535120453641) (lf 6051225691885624573972) (lf 44535120453641) (lf 44535120453641)) (lf 13503584177088541343790) (lf 16644104250)) (node (node (lf 12819095707) (lf 8855392030659290234956) (lf 12819095707) (lf 12819095707)) (node (lf 16040714443) (lf 8560181047596826542106) (lf 16040714443) (lf 16040714443)) (lf 2089087) (lf 131951596797996))) (node (node (node (lf 1597603) (lf 139646433034268) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 5903624711100845686792) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 69825498701915) (lf 3473749)) (node (node (lf 1695889) (lf 125356540198970) (lf 1695889) (lf 1695889)) (node (lf 1564849) (lf 5682263784414951669772) (lf 1564849) (lf 1564849)) (lf 15637995687) (lf 10201653320)) (node (node (lf 100615985488019) (lf 136354743484474) (lf 100615985488019) (lf 100615985488019)) (node (lf 50033081294923) (lf 7674566191972782178324) (lf 50033081294923) (lf 50033081294923)) (lf 1974385) (lf 1080980467862077524)) (node (node (lf 15100813465) (lf 136353669627988) (lf 15100813465) (lf 15100813465)) (node (lf 132506252353681) (lf 7969759141945038684196) (lf 132506252353681) (lf 132506252353681)) (lf 3482023) (lf 119856968712250))) (node (node (node (lf 11074183301) (lf 1053967664244621340) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 6125012661583527231496) (lf 16040468655) (lf 16040468655)) (lf 1144037465621381278) (lf 3375457)) (node (node (lf 3288604689) (lf 1026937275487649876) (lf 3288604689) (lf 3288604689)) (node (lf 15235375299) (lf 6125012663782550487052) (lf 15235375299) (lf 15235375299)) (lf 16175145189) (lf 9060286492)) (node (node (lf 972865490711134344) (lf 1026937269984591944) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8634058124478159274122) (lf 7969903248337021779988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974947) (lf 1026943869671735392)) (node (node (lf 368677) (lf 136354072313942) (lf 368677) (lf 368677)) (node (lf 981901281160872082) (lf 8191327236412815376420) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227927) (lf 954875281389813836))) (node (node (node (lf 684626317392527492) (lf 16643473452) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100067571941522) (lf 7231862342004387381256) (lf 100067571941522) (lf 100067571941522)) (lf 123709957996704) (lf 3285391)) (node (node (lf 1812111379) (lf 136354744156260) (lf 1812111379) (lf 1812111379)) (node (lf 1026932878448541828) (lf 7453223273088327909388) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 129207784521898) (lf 12214919254)) (node (node (lf 1279039888305635348) (lf 1144034160575987784) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5436465227) (lf 6125039693076896153626) (lf 5436465227) (lf 5436465227)) (lf 2040055) (lf 12215058460)) (node (node (lf 401447) (lf 1117021365078933594) (lf 401447) (lf 401447)) (node (lf 52232641372183) (lf 7674737355146901635140) (lf 52232641372183) (lf 52232641372183)) (lf 3391789) (lf 139648178307158)))) (node (node (node (node (lf 1138821) (lf 125356540198940) (lf 1138821) (lf 1138821)) (node (lf 32438613270563) (lf 738671711003901972) (lf 32438613270563) (lf 32438613270563)) (lf 12765696389844703002650) (lf 3408201)) (node (node (lf 79174300680324) (lf 136354475016236) (lf 79174300680324) (lf 79174300680324)) (node (lf 1564735) (lf 7674737322161552801800) (lf 1564735) (lf 1564735)) (lf 128108474179749) (lf 3506557)) (node (node (lf 116558434312338) (lf 136353669611578) (lf 116558434312338) (lf 116558434312338)) (node (lf 48933703852101) (lf 7231817312605183361044) (lf 48933703852101) (lf 48933703852101)) (lf 132507192090799) (lf 123154362794056)) (node (node (lf 14966841503) (lf 1117012568046256204) (lf 14966841503) (lf 14966841503)) (node (lf 1712209) (lf 8560027928508030550048) (lf 1712209) (lf 1712209)) (lf 14093884496544902398014) (lf 116560447602772))) (node (node (node (lf 2483101701) (lf 1026937269984591900) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 7231790284410349322248) (lf 3288719403) (lf 3288719403)) (lf 105785658228184424395685918) (lf 3408215)) (node (node (lf 1302663) (lf 12214517832) (lf 1302663) (lf 1302663)) (node (lf 12752126112) (lf 6272559594774731063308) (lf 12752126112) (lf 12752126112)) (lf 16040648871) (lf 119856969113690)) (node (node (lf 819742003801809030) (lf 136355548889146) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 99740291233317385788735498) (lf 8191093040436098662420) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13577312605488510992432) (lf 123154362794070)) (node (node (lf 2886000675) (lf 1117015867118059604) (lf 2886000675) (lf 2886000675)) (node (lf 1080987069898653840) (lf 7969786163542802956324) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3326217) (lf 131951596798010))) (node (node (node (lf 73735) (lf 1080992560946429980) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 7305604282303086018568) (lf 12819226791) (lf 12819226791)) (lf 53332689952801) (lf 3490145)) (node (node (lf 10805715085) (lf 1144030865799495764) (lf 10805715085) (lf 10805715085)) (node (lf 42336097181701) (lf 7305604284502109274124) (lf 42336097181701) (lf 42336097181701)) (lf 136355549880548) (lf 131950724382748)) (node (node (lf 85232590831888008332066826) (lf 1144030862041055304) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336231399437) (lf 8560262109091584475156) (lf 42336231399437) (lf 42336231399437)) (lf 811091) (lf 1144037459715145824)) (node (node (lf 11074289796) (lf 1144037459110920278) (lf 11074289796) (lf 11074289796)) (node (lf 1531272257522515988) (lf 7305793449980110340134) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293467) (lf 116558433796180))) (node (node (node (lf 83572548509830) (lf 125351037042732) (lf 83572548509830) (lf 83572548509830)) (node (lf 105015642841255) (lf 7969732104954111623176) (lf 105015642841255) (lf 105015642841255)) (lf 7181475939) (lf 3408241)) (node (node (lf 10403094675) (lf 136355549462640) (lf 10403094675) (lf 10403094675)) (node (lf 47834058006599) (lf 7969786150348663422988) (lf 47834058006599) (lf 47834058006599)) (lf 7315742797) (lf 123157517230176)) (node (node (lf 2214846487) (lf 1144037459110920264) (lf 2214846487) (lf 2214846487)) (node (lf 5302214727) (lf 7305631313796454940698) (lf 5302214727) (lf 5302214727)) (lf 2023607) (lf 116558433779740)) (node (node (lf 860199) (lf 8855464099248444571744) (lf 860199) (lf 860199)) (node (lf 53332287348821) (lf 8560226106682844512324) (lf 53332287348821) (lf 53332287348821)) (lf 3424565) (lf 1144034162321113178)))) (node (node (node (node (lf 1204359) (lf 112155286896668) (lf 1204359) (lf 1204359)) (node (lf 95668988559498) (lf 5460866824533992112136) (lf 95668988559498) (lf 95668988559498)) (lf 122610245001371) (lf 3342667)) (node (node (lf 385041) (lf 1144039658134208556) (lf 385041) (lf 385041)) (node (lf 11732696719070832476190) (lf 7674755336560062316552) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 125909249589412) (lf 3408255)) (node (node (lf 47830836371475) (lf 136354072313914) (lf 47830836371475) (lf 47830836371475)) (node (lf 48933166948361) (lf 8191048004439824875540) (lf 48933166948361) (lf 48933166948361)) (lf 17114718443) (lf 131950455947336)) (node (node (lf 10625756950164884652048) (lf 1117018065604477004) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 62128917192777) (lf 6494001601647080685604) (lf 62128917192777) (lf 62128917192777)) (lf 140203773386943) (lf 128655075508330))) (node (node (node (lf 4630618117) (lf 123151745466396) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 8191020976244990836744) (lf 4228243499) (lf 4228243499)) (lf 140202833862863) (lf 3359067)) (node (node (lf 1695919) (lf 131953610063944) (lf 1695919) (lf 1695919)) (node (lf 13356277955) (lf 7305577262904345001996) (lf 13356277955) (lf 13356277955)) (lf 1108013066850189478) (lf 131951596986480)) (node (node (lf 88520954929289) (lf 981896874993221704) (lf 88520954929289) (lf 88520954929289)) (node (lf 120410282221763) (lf 7969786154746709934100) (lf 120410282221763) (lf 120410282221763)) (lf 132507192074417) (lf 16644104278)) (node (node (lf 15235063971) (lf 9371972926716181774420) (lf 15235063971) (lf 15235063971)) (node (lf 6107619411) (lf 7674728330355460833316) (lf 6107619411) (lf 6107619411)) (lf 3211535) (lf 116558433779784))) (node (node (node (lf 1122439) (lf 12214403116) (lf 1122439) (lf 1122439)) (node (lf 3288702993) (lf 6125039683181291503624) (lf 3288702993) (lf 3288702993)) (lf 1585320401457250336) (lf 3424613)) (node (node (lf 11879456905) (lf 131953610063958) (lf 11879456905) (lf 11879456905)) (node (lf 125907840311491) (lf 6051252709085342334988) (lf 125907840311491) (lf 125907840311491)) (lf 109412288176133265261609002) (lf 12214951980)) (node (node (lf 981871590588432522) (lf 128649974693960) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12249124497688531337228) (lf 7969687076654419230742) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2023635) (lf 136354743804004)) (node (node (lf 125355399856260) (lf 136355548889174) (lf 125355399856260) (lf 125355399856260)) (node (lf 117112149942421) (lf 8191291208715307974694) (lf 117112149942421) (lf 117112149942421)) (lf 3244321) (lf 1080980469002928212))) (node (node (node (lf 614411) (lf 1053954470104891436) (lf 614411) (lf 614411)) (node (lf 135802505322663) (lf 7674593206973476683784) (lf 135802505322663) (lf 135802505322663)) (lf 15369789603) (lf 3506545)) (node (node (lf 12013723795) (lf 116553870278714) (lf 12013723795) (lf 12013723795)) (node (lf 12027664488512300269574) (lf 6051207677487115059220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7584194605) (lf 128655075401834)) (node (node (lf 4228112411) (lf 1144039658134208584) (lf 4228112411) (lf 4228112411)) (node (lf 7449731143) (lf 6493992588950267789338) (lf 7449731143) (lf 7449731143)) (lf 16712122584) (lf 128653061865500)) (node (node (lf 7046832165) (lf 1117024664016519264) (lf 7046832165) (lf 7046832165)) (node (lf 1549291054346960968) (lf 8560262136579375169606) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3391803) (lf 1080989265095950436))))))
set_option maxRecDepth 524288 in
private def p19552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x331e1c88c94998b0a0413c8568985f096c6174cbb88f613ba656c39106013296134829099470d640484ca18bfa1a3264ac2bf0601321e1f7812298f70ae417d4c438c7e1052162c2c5058615a261fc69b0b25306634a869d8cae116a34cc0db012d1a5e0258cc28d2313fc1184285850a1584146468f8b0a321a2d6c3770b59086e03e821a8d1701fc6514689848632b2343c05d18311a161bc8c7a8d071314621407380ca01ca33ec065197519ce0bb8ca48ce30c9461f406b80ae01aa270c58709c1137e2c384de89bb161c26e44158b1210520abc07b02ad056e03d815a85f7017417d408f80f2023a17cc05d05f10bfe02e82fe85fb017417e415980f605620f1c05b03c5048e02c8122824b0164092412780b2049a090c05902410cd603f8334812301e4048409380f2024a10ec07d04390cde03f83368b2716142c942918b160a4220bc589082d0a562c582948527162c14945958b0a16522ccc5850b3119be34386828cbf1a1c32f46598d221a3a2f7c6910bdd004e34280128c771a1431d45cb8d0a172a30cc6891941182634486188c03182430045fb8c1217ea2f9c6090be5195e32c86568c73196431c46318cb218c22ecc6590bb119ae33e866a8c4319f431046618cfa1982333c69d0ccd181e30386728c4f181c313464d8c9a19c2325c66f0c9518f6337863c8bc319bc2f045a98d1616a22c6c6990b191a5634b858c8d1f1a3c2c6468d8d1a1632349c6950b1916ae349858c802716ac00945a98b52004a14dc28f02fe08fc14d4c6b81e201646354c8f80c6323a629c5891929165e2c28596989f02146274c51810a3142622c085188930760328c1c8693021c1a4409b8102026a0f4c06303d10d2e043834a843f021410f4221810a0882111c085044530560428c14844b0214112413180c204c209bc061026d04e6030813880ef017c03b40998102026209ac061026904ce030813282bf020c0af415d810605720b1c08302c530d62b78c52858f0b1c61a40d581c231e2038c04700e1010602080d518d117c633e85f09987035c04bc081012d330628985a68c0b1934302461f8c0e187a65fc083032232e265ec045184d305e0dc81da8b87021460b40a58b86029265dc0e7070a030265cc0e7196f0e1c0604c6d80ae029402b8c6c996b14cc1d1460b8c1616c22d6c05700fe16b46534c9399260682651c2bd1945186e345861a8c1f021412480c0869b021c1a645c181c606ca2dec0a50b7a170434486850b62183c035800705f132ce13e82ac99630364657434f810e0d3a657c06304960302656c17f00f632a2655c38708a132a60788128994f0dbc02b82bd061e0bea2e3c5c70149329602b81229947136c19b4ca18b7a0292301c66f0c05327e2a182668bd3004c05285e90b51327603081950265185630386148b7f16fc0524c9b809e32660dc81d6992f16cc2dd421b851e086a64ac3bf085a105a350c0630d4117fe34885fe9927173c2ef4c2580be010c6124c85810203646424c91835e11ca647c24b03d101be05580b700dd1a8612586a0991b1a7c320c6910c8117162e280a48c571a4431545978ad610c42cb4c8b87120302644c04300e9320e06a8c8298df011403a4c19836e078a2f3c6850bcd1a062ef85b38d0a16ca094c059014a31bc09445fd8d3a17f22dcc68b0b71156e2ad858d18321a02643c5970d37163460c869a990b012c04b45ed8d1617b2641c0810082025a2d6c615014a16b42e34c818b82029263fc6850c1d31f61c6845098f70af41f782fe98f30114611406f808601ba63bc08718eb0e0c0604c7398de0292638cc6d0149173e34285ce98df173c34285c098db170c61d81208b9b1a242e64c6b82fa0482634c05f00dd175634585d48c171a2430545e98d1616fa0cec5db0339058604181608ba3174433785e88b93177434585c883c302140f04c33810e30ca0f0c253044507660ec801b03c1059604180fd02c9319e03182570d4306e40f4467b8d4214dc2d7c5af0cf5319600e802f03ad318e0238c2098c30e5c1b14c5f8106059262dc5190b4507160e181c50ad105be0aa816e88bf163422f8c5b0d1d31762b8857e8ca711741dd86530c5a0f5a62dc6910ca11a0e341855a8c5b1a1c3164c598ada168a62bc4d318ab15bc2be463f8d3a18fa629c4d30af518d634e86348bef1a1c2fb426384ca098c0604c5184a6087a627c2510441313617183628ceb0d0c1b143b78b0a164c29a869b0d3a19d21d8c3b1015e0eda625c3f918930eec1ea4c47803200b41764c458376087a03ac05f00e9307e1638c1e9887310c550830d1531310e61f8aa506222a5a620c0af017a06ca61fc32306162a72180c065060130f63088c3b8cde174261cc493186f163432f86870d2506fe0de81bf0ad130d6032838b060130ce1c6834e986315142a6824f185f0e540604c2d831611222c0c56f0b0101c606e805f028e01c2324c6890c9130ae2b6857e985315bc2bf4c2780be309606f80729847017c0394c1f810e0e2c1a4444b810e0b0460f4447889602f42234c2180be03840394c1f86c20e0c1a44c1d870a0c0260dc58d0c7e306634e868c982f09541114c158382087a32ec6910cb9304e1178c118b1a17c433e8694883316241998418981f1a7434d4c0d880e15fa0afc10502bd302e1e383c9006130261cd839f1331) (ReplayFast.packedGroup 6 0x13ec39b83bb07b218bc31486610c6a316c245875108ea3524261830f0a3e1baa365c109098a0e7c389871909f61c5408d862f0c5a19840e9848d0aa616aa329c6cb051a008c00a86531b0a28da329c6cb18520fd4030805f0d5e1c5c38981490e2a066432946cb8d9607d4367828d00ca018c0118015061e0c6c5eb82f1092e09cc5d046cb8d961b3e389810b0d9d1b2e54286cb0dd702e405b805f004600542278d8515251b2e6c186cb02161baa542c28d017202dc032805f06062a6c2278d830dd613445424a3780ca28dc187831b168d28de032805f14720c0c51b4d9189f61bfa600c06500be3644600832715353646187830d15551afe35c839f0d7d33a615c8ce897bf02e405b8bde851b0a346144bdf8ada113a551c1e30ba2048a146cc55051a02e405b80a900c6017c22784d3076a2a8c0fa8bde8d3b1a743514d8f8ae215f26c6c06500c61464260428d851a360c3544a8585b21bea146c56d080a15f414685a10b4a1bb45424d8b88f212fa146c56d0afa02e4054828d09a60ed26c4c0631b12081c1008b9e9b13018c02f8a7d03f6299a146c56d0afa0a3462c8a85854a2a126c3cadd1a112a1602f8023002a1b9c3758d8709a21bec17881f505b22a3a146c56d0afa018c030859f051a361c054805f03de07d46698a849b0f1b9c032806300be008c00a8bdb14fe0c245ec8d8589a20bc2376c0b901521bb26c1c06300c20a9414240078b6a184418782f9000e01aa6c0c4e509ce12e26bfc143026535f615c830505f135ee02380749af312042784cb384ae32ca6bbc5750b4535d60e281e89ae705f407881229ae308f40f14d6f80a20bba6b6c2e9009e127a6b3c1b11acd35ae349866b09b935a61a683669acf0eb42374d65865a13726b1c77d02161f6a6abc5191a8f15cc2d04c5b85b2306e23b848a970715d415285a495bb13ec1fe84c705b2348a1e9c55707a61242334c47b197619a42744ad186860da2382c505011a0d7e349862106bd1bf6026809a8cf3197c33c46e5880a15fa08ac1150dc91be62b98c5a8deb074424944e189ee1382378c39b0a691bb629e83b48dd3009c0f446df873a3062366c2d31a9d045636f81150df21ba437a8b730dda1bc42c586fd0d2a18c41fb83bb07ae042c36646e98dd21b3237fcd3708b91ba60aa86f90dbe1bf42c586f11836314a08ac7030dbe0454374840118511ba636686df0dd215b42bf84070d551ba63828155082202d40588081010a020c378845108662e0c56e8219011a1bfc6ab86e8822b1b3405a80b1010e009400b808501061bd45b98ae3084e10a42af85630afe101c6a3811509de2b426b0c1af0295357e0438085199d355e04380851976020401480171aad357631883d48da7021c04284f90a061b5465d86d29ab711242d34d598a22151a6abc2f106d117e633085f89aab2c8c0b48ab2964f021c04083ab06cd2b4656882190dfd2b8e04380830876109a568c08515a22b8c0b4816b164d2b8e5688081010a2adc0b38ae29aa70ef41eb4b73810e020c5b94afd95f62ab40b48afc89c311dc10c833309c1352e2fd863296e70f1421444a3894615a25b8c6930b5e14d2594c4c70e452b46040808501062b445b8816d16251a6e33584de8b2b1a6c2ca47278d2616bc29c4725810e021427984fd09f61c9c65d872495cb021c04284ec8523162c14847598eb213ec27a87628eb31d64279875c95a72b4c6a58b2902d62b92569cad316e51bf6043808509f2140c37f8cbb0df92b660b6816715b135462d786929a9f344c1ea4d4d8cba19642a9848c95a72c540b68ad29a97059c0b48aba95db05ac5764d498a9e155c1f8429189f2086414841c7838e07242b44d4788ca113a6a2c07f06f218626a1c0e31a8306240604d3f81c6062c0604d3d8492311269dc35506a62af2305c60b05f1323664684169a73039406b8ac29a6f195c34a4d3581da03c45574d3380a600c2698c5770ad134be05780ad0b3e14b2696c18d01fa04e2639c17718e6049a695c24b04cd046e1dd83f707ad03de07b815c822f046c00c81169a530f141f1466984aa3112179c65f0cd10bae175801d05e5349e34985af0a7534961e283e49a4718ac32e848b0aae0f52690c3c507cd347e60882309a3b1a4c33584e08587158c24d849900a60b0c1764d1b868610a268cc2e3093d345e1d584729a2b0f5c689c6310d29344623d84e89a1f0d0c2114d0d8bb21a52685c62b08623426328845a9a0f11fc0184d0588fe11f40184d03872e116a680c3c5084533fe28e80c099fb063c66e4cfb8206057267cc253188933de23d849a99eb1a3413485fd052933ce134829499e3020406b80c099df00640eb429f851e0a7a1a6c34d069e0b041b54ced8316039465b468580b20fbc3428c3d024533ae24084e899d300e418482fb0c17182c035441d831a03f40ae415f883a057a673c0df19cb011c6114ce383020482670c49705dd337e0c2815c99bb05740b0810508450b2e13380bf07650b2616582c90ad1336e28d85a099b30afc60e4c9780c2064c06045cd806a0c6c1ac806b192e0242292c5250b4106762e6819c99af005c6114cd588f61262276c51309d9334e127853f04cd33461268197197130be0cb8c2e999f12042774ccd88b20e8228ac5150181332e07a8138999300b41804ca1832604ca148cca10521)) (q (ReplayFast.packedGroup 6 0x1f9226fc47709bd30de2c38c368cf319e429d4d87873e361a729cadd1b711a6e34984770d35266e62c83951b3d0f3e01783ce90ff266c43f4e519b86124a6aec2db1ab9393e1cd835a9c9b126402981d69c97141c2158de49ab702fc12a8d5a9c9319fc22d4c61865a3182684cd090829391e13085369c8b18fc20b4d0b87fa342c625467f8cae19fa721c39d0732254a720c38d069538fe28385a0893b11e424e4e3d803600bc1764d3188f234c271dc39f04c2349a71cc261045d38de47583fd118138d61c6844e9a3b38dc68e8e349c6f26dc4ba83f913a938d64d783fb12a938ce09982849c63314c2168d089c5f0e341c78de49c5b097415b4e2b815e1122714c5890b0e27ba6e6cdcd06d1389e1b48e2581b60ed2711c0bf08911066346863f08313886160834a96c32d8427c84f31149268e4d184f709f2220a4d1c8a30a0a268a70fc4bf09760e4c18041bf837e075a70ec2d912e537fe2c48dfe96c7141c29b4b61941e13fc4514a0583aa30e2450c8a1140a0c6c1818a70940b2d8c1f78bc291432ef41f78b609133228427f84fb1131228650285031141386e1df8414939710bc4e54c37986e306a70cc5f70ab209d270bc5771c2b120c2b4454b81b2152a709c433085e2752191c5630abe0794261431d86460c741888bee9c2310cc4e84d6f878a35ba707c479099e12626b7c3e31a4a0b046b74e0d87ea0f92027c3c500a6013c1f34e0b8a0619626aecc1b0cc735743314e09877a0eec4e74e07898a0f62702c1e90985380e16d82d91285380623a849887ab0ff416c83d49bff0ef46a74dfd85b6348a6fdc2710ab537e60ea8dd89bef0fbc5634df58036323a6f9c4310b2537c62b882869bdf157c2d24d078942126c1738d0687e3195c31c86310ad60eec21883f09bdb15dc1454deb875611ba6f4c3ab08d5379e1d585449bcb15b42d04de38096026a38cc1af08d9152626a8544897b133c6f084bd0a921c64350499b89ea378a43fc99b0a06140443f499b913214144cd4de389f213dc43e4de188f2133c24d4ddf87060d2a6dac4d31b69344e68983da9bbb042c68a4ddb85b631226ecc58708ee13d46ebcc37091935ae2c3847709ea35aa6eac36107060f8c1e383c5069d374e2b784c29ba30e0c2354dcf82aa209a6e6c34f07060daa6cdc0870062044c6cd49cb8862272a6e5c4c7130534263208d089b9300740ee4dc7873e133429a4dc58ae611e42614dc38c62198a6e0c575050d36fe2b984c29b7b0b3c160849882cb06340b24dbb81ca0ed2510c4d114412b5e1cf8ad69b7319dc29a4db789a231526dac56f09711a0e2178431134d0fc61ea83f10606116a338c6830ce136ce2fb86429b63321c0a74daf8216046a6d6c2d9189536ae1fa857e9b530fe44c14da790b6042c4e2440d835e1032639c05918e5369608588589b47066415b4da1873e14ea6cfc56d0b4934761fe83f712c533d62c384f508ee3472670c58b19e9328e0298ce0833b03240ce4007819a001a342c1830d090a7e11f829e8b5b03342d64aa9872e2aa2525c0ef14951c4e18a8712818f031c6514d43849a350a64fc0e7193d173606385cc843708fc10d468b86ee1a2a343c2410d0d076e02981da85770dbc15d4d9d828e2f7a226c19108992a4e0c88a929967064c6594d2b81be34aa039c0df00e5057e0c8815e982b094460a4d9b85820f9a6ccc39d08b5365e2c58692846307541184d95898a15f26c9c2a51aed363614b8d769b0b19dc29b45bd8b7a000c006860a9ae313ec2454d37850a1c02654c567051532660228c98990f04dc665815098b7036c04c4b7b836e35c2576c04f0231268657689a109fa13ec4cd49a195da281428089a095db13cc27b84f5133929865308aed16f52aa618783208e3315dc23c84b88d071c6434146718e322a943388aa88eb7253c08588268e331d6c38c4c4f899a25f20edc4970376076a61ec3c508490cd60c880f685770aec1a98334980307046274421820a108462f4bdf81ba01da0cec17d033a31aa226c38d083e11325d0c485068213a2406c1cf03a620325cdc08700c20a0c13d81c50ad20b3c0184b99809a025a5bbc04718d12d1e06f807695d300741804adb8a02122a56bcd3708c12a7e231841108912a4e20f8c5e950b05dc067812894cb30f417f4a63879e15a2530c16d02ce2b6a193c183190d0c86193831b06422ff2193cbef064e2fca525c03b02d60432524c0b7003e057251bc499145f158c1f34a2994c229941818a6294470c0c5244713861a1c4a510c47909311d6e189830f062a30123a8c5f909251cee00882fe8af715b42bd472f82ee0682395c229045a29a21abca9f06ae28a238fcb99061e2e6a38cc719064a0c9c5ff471997f60ca45fe47158c2231fc61d8c810012048a389c307151d1bd623b84f509191bae23c849a8dc3135c23c849e8983186c2f244bd8982157425e46cf8d9e2ddc0b58ae88d9f05b40b38ad68d970d0c27446bf8ae63632357c17d1951194e3298a2f143e05a451646538ca6288c0b58a4a8ca705b40b38a2087b315b42be428d98520a341ec84050d5e1afc269828d0afa2f7c60043d998aa1344329810918520f6426283f509a61c7c397875b0e760b641dd83d70c5e198437086358a061bd21ecc28d1852194c0848579098a0fd403280630d961c5c395874d05b2) (ReplayFast.packedGroup 6 0x682397c75303322f7439783e508021f2a624c4ff09f621da61fc0ab017a0eca57ec7bd011a1e22397c199018a1d4c5ee816d02d2022422983dd079211b40af8a2d006a01ac2da85e10e5e068457e817302652f76201815097230e0c7104b77930a30fc4c34b6b8ea60664239840107c2100c0b6819908de331c0b480890f962dac0c88161083e0d9c3ea808d0f212dae58c8b1b061e28b259cc19102b904de0ca8136960302d45b984509537014c01882e103bd292613e82b68ea70664023875301c211cc201807481db03b40bb816d0076043608681a0914309ac70b476982ee324c090475383322ddc201874d98c611ca3a3c0e100ed04c60e0825103d101be07a806f02611cfe07e8e4c8e6b0c2c666473388761092390c193026d1c3e21c8dd108450e8e1b783a283bf014c0ef46fb83ca075a167c563084a10a41678e408def0e341a4465d8a12197437a4271877609c2379c48109751bbe2408ceb058e130a376c2c71d0d1b9e0d286dd85460ada36cc05315e11b160c2808301ca31d2360c0d319691ae60dc81e88bff0df46be445d81c2017c0cb8cb68393088c10f81c909d102e607e8a9280cb11ec27540238172008c6c18700804717fc37780b908ba0a342158c2b080a0f646f286ed0bfe1b9c73a806500c2017c011801500420bc40ee86fb03a62282359c39f09f6394a327c405185517fe6c180b888bb02e43598d830d721c041468c2b085610b4379874d081502e605c873f08ba1b1400f80150226007c00a864e88bb02e4031806100be1acc0a486ef05620a1205cc0b9016e113c54d86b900c6018422e828d0ed21c04142828b052e159c2cb870f0d3e29242ff84251d3a1b640aa874688bb1b04362845d0d72007c00a8bdd0c9f101408c445d8d821b141fa86b900c6018402f814903321b743b48bdd08ba193c6078597052e34da36ec6c50d720a3420284310e6610c4032806100be1b7408586f714560fbc51c46f780c6018437b81f516011bde032806307de07d459c46c18d821ae2362c6b900c2017c362814d0d831b04624828c8d8b1bdc3908a9b0ed21b943624721803e005408c8ea50e6a0a3439f8ea50e6a0a3405c80b7089e1ae400f87470db2317c3a9872107da2e440aa870e8e4301845b583fb0e411d361e2874c9d4b0f1405c80b7089e1d32751c14f022533ce275821119e53a8619684e89d3f018c030828498a705546294e9d84d20a4a340c68100d51d161848bf68e6b1ae43a28431085e1cd2624c6c508621aca5eec76908621cfa54dc56f0aee1c023a9c43100ca018c02f8a9b03ea2f723a6ca4908491cde07b842487b7042c1ed47178aca157414546f7803e005408c462b8c56312235cc6f700ca018402f8023002a00843a986b9051a15bc73a8c550dca1d340ee873703a61bb438b82f1114139d623c806500c639d237bc75300ca018c0308dd30ade159414586f6853f05fc14f44dd89ea137226fc4f509bd306e27a8c1a9243161449049358b0a24d238ac571181919ce02c8c708c17016438a4039863600e40354007800e0c3c61d86730022001430546af80f61aba74dc3af1c013a662b9852b0b453a5e6ab85190df2133c66885469d2b398437c4e938ada3032748c44108dd33fe0d88e008a37146c67f4d3f849e34fa700c2a9054e030238cc4030e31156e21d846e84e316ac31683d71a9e09c41688e010ab53a1e2758c150985384e040808706d12f96095828a976f157c2b08106976b0b8c24c447d88fa0b8424c4baf95e210a225ac4b50ad11d2e709874b13d12eae2188c188b930a444ee422f843208ba086c5c9021924d62c58587126924862c4858b12412bde28884ea95eb084473f4aef95de2ed41148baa95e3021c743422b87762562113c22717ca2bdc1158bb6844f2bc4113822d15e92bc65788229175d3a3e12482229d1b092412784ea9d1711ec6f085111a7a13aa744c249043d39360c681329ab3014c24c40c7899e356201fc03f018d06f62b281bd1c9933be0158cee9d0f0b040184e858246002430c4e83859a0d22740c101027132861458ca1050d39b60558e6c9cff141c2754e359c6a10a273ec5770eae15a273dc28b1cf304042b4475784d61d5a71bc87b112e0ff444447e7832a053a3abc26d00611d2e21889ce8d071a0c3f347458eae1d2c21687448fef159c14347f19c6e23523f3c9a9086626c23f2c7e50fe210cc3f347ef8fee10b43f745bd80ba16f273bc5711ce503e607c80fb0ad139d6268856f097d39ce1368286915b09a44564cf1831633c2684c42f1a1139c61e5834a876f14241db4e6b99a63162619c2d913090ce61b3834d067230ca5b3c2d9186d2d961de8e44948b2d9c522830f16c9137623b84dc939b0ef41dd89cc9b730b6c735465d8cba36e2722ce450d1939be2b588e0991b15ac21983bf191a164a736c0af08a139ae16c89469ccf0b6c7334e69887e169a733c2d9127d0eb61d683a7018110662c3841885bb0b741f34e658212399271fc42b1c7d399616883e89cbf14242648e5e9cc7140c27a88a29cc314646ab854719a2151272fc5030cb21a346ec86770cce14dc11384de9cbb0b6c16c89449887310c32d4e5b9b3e266c2244d8787fa361a72cc4c518a9395e2a884169133226427984f909ea226a72ac42f0862273261fc5090ad630fa3f2c42f0862))) (q (q (ReplayFast.packedGroup 6 0x66400283e108da11cc1ef8051010e0d8422582c1172210f421d80ed0d4a0bbc0778561022600ac04882b718a2019412d8d310559024623d809081df11ec07c811281db066400283e100761d4c0a7403b833200141f0846d08e60f7c028808b0ea6018407a81950076021c1b082c115e22e442438ccb0eae15a414082b701233a3465c403b87c211b40ca83df007603dc214403b87c211cc236819501ea01841cb805100760adc12e811301da0244283824f19721b4436486d70b121b4c3934091832a0e1c0488db081db0654030838704c6150408a80919aee114201dc3e108e611b40ca80f5070e0144089803b01220a84665409188da06540308473070e03046d882a51cd900ee05383ff0229004e0e3821e800b03143a9808b000a00ec1e8845301da004c048819917ba1e0a048c19917ba114c1e8840118ba11b451a8137148605d4077810c80270f4422980c5000a03b40cc875317ba022c0d185df0b66172c3408a4b0f0610042398c5d08da28d466c81370bc100160cc875317ba022c002801308e500163a9808b03322f743b981990ea62f740458005146a004e2008782800b33640cc80c50ea62f74045807908a60ca40ba819f0bbe17742ed85b9000a28e401a8091011e004c61e8b4b089610d45a4401386a2015c0ba8463070e18ec1f28d25160a3a0c0788b490ef60cc419780130c3206d41098235043e2cea002c0c50116114c3a9819917ba0ca40ba819f0bba16e430d85d5026a0a5c0ce800508c618ec1884005987a28fc225837d14760af4209833702ae056400280f30522023a0cec135018a022c229875303322f741948175033e17742ea8299187a112c0ce82f70c92064c31e813301d6055a17bcb0b086a2c1a14cc0c50116114c0cf85dd0b7200d40488351011e0c4c2f1864d0ea606645ee8463070e065c1f28d25055e114474187790ef62cfc2c7859f169e098417b83330a162d6209ac0c50116114c3a9819917ba0ca40ba819f0bba175409a829907ba118c1888313033a2c22188ca3d14560fb43bc4299853203c40ab8411089618f42318721147a0c44520472186260c545ab429994560c54586413580ba031404584530ea606645ee832902ea067c2ee85d50bb6336403c863b187a0f74225872f0c7a20f40ab815905ee03ac30c813505322e0c422463d8c7a0c5451f8413147518f65ad841316a518ee231819507ca0f2409943dd80ba0314045845302ea067c2ed8079187a112c31d8b5106ee0f7231dc05d018a05d40cf85db00f20df41eec3dd0c3110d6209877a87bb08d40cc8c9f056d0ca666c80c500f2114c5168b1900ae0c4c18a8b1d1642118c58f817b06fa067c2ed86190652192458a8243047e2c4460a8b1286532bec1f78778811706640b4816d16d6022c31d8cd9086a0ca451a8b1d06262c62194c43516d6022c31d8cd903321d4c5ee832902d205b420083dd08c618f458c8b1f062a2c843248afb07de1fb2324c06103261c84099827d04f20a041508025003200b473d83ad092a0bba31ec16d0e7e33643f6863d0c92217c18a8a548c93063c0b0842306c20b041578ca30c91217e5ad83ef1699192632483ef167a07f459a4649968207f459b463d831e2c1418a8b0d02c2108c1b082c1055e328c58181fd15fd10d65b5863b19b20664062875317ba0ca40b4816d08a628e4516873f031e28ac0bb8a3508c628fc1be83ef0342177c2ed85cf0c92048c21a80eb0822317a31dcb6b01161d4c0b4832903320f8423682af07be014422983350c76331c07a811310be294c52b863d14a2293c0ef81fb1499077e24b81de949f294c0e281ef149d296e0e38c5094a3065c1408db090bf05a442f8313040e2e1242fc16915f918ee19a805102d206640a7811301d6217c57e831319de336431d485f818a1da4521432981162dac3a98199056e217c1f0846d066a0e1c1f0805101ce05a40cc845319b22944089814f032a321c38a832914b618f2194c0e7171a295c1948b8f14b7150c1d982e309ad294619a8169018a03ac07a85e102ee068452885df1712173c6714a5182ee05a406281a10bbe173c09183ed19c62e2a42fcb6b03320adc073808b02da05a40628753011201e42298cd910be28b45698b1900ae0c4c18a8179163a2c840d084630a86176c58f837d0c3208d4133485f8332217c51ac46d02be0f9242fc19916d60adc1ee846310be28d4528815d02c6108c1b08b91187e150452cc48109d5295651c820d169929460738019005a0bbc1d5836119ba02ec1334a3596d6066415b83dd08c6217c1718a35084633740b18c3f19de378251ac0e707062e441d9847b0a8213aa42fc0e7049234f4747821f003600ac017815d02c602f4211834307660bbc2a18cf68e5f28d45a18315168918f631e83130622296a31eca59062a2e4a31dca57170207f45c245e194862d7c1898b5c87ff065415282a11602325a116c2971b45022e062875302d2066439783e108da0cd422983d1011617841ff863b0c7a177c2da81a102f21a0452a82af14a608b443d871510bd08b6114822d14a233e452645e1818a296401a806b0b6a17840d0817917160abc57ec207170d1a0601a806a81170f840288169018a044c01580f50d020f4457e878907fe0b8c045863d03be1f1c2da81d500d62932340c0c514b22d7c01a81770d02) (ReplayFast.packedGroup 6 0x287c1b6812d14a22afc1be837706fe2b1c5608acb08c607d42278449156a15d420d827b096215a2528c3010aee0b2413d885f83ea2ad209fc143027e217c5288ac294ab29540a880e11586217e1b8836f10be2afa52acd3901c60dc41ba8ab9157e243c5654a5194a203840a84a5194a20542529c36d06ee0dfc5608acb010e030412781f115712946096806106da03b455f837706fe2b045658087018209641278ab5149f07bc55c4a4395262aba39ac20d094a2b2230ec2c51a6505960b28303157a011c6738ab903de07ec55a8ab30747125c60b416581a20af402e836f00fe017c1d18ab90d82290c30e8625190205e40bd817702ea2aec5638aad155e03f40b283a50e3b2b140a18c9c82cb020c1b7852f0a662b2c6178d2f09b20cdc20881648747034415e836f19ce34ec5a383a302ee2ab40a18ac50e6a1c743124a4b84fa2ad21d1cce7157a037c06882bd00ba0dbc03f82fb18fe189464083a3046a14bc1334a4386de0af438e407180fe0c345648303157a339c55c86c100e22ac4068837100ba05ec30c8a428d8308e411d86c11569290e0388ab108ae05ec06885db034128fe6178df6945f0df45178ac68e5b1cb451ec1ef15691cb609286c189562b2a092ca3f147a2ab45218ab917be07bc55a8147158a0dfc06e8ce5157a0c146be861118fe30ec312805f024a049c69a81730302060c0418abb158e095c22e80c115860e3439686c0948728fc1bf8ce7157a36745628d7d0c2230ec0938181147529064128ab4947f28fc1f68d9d158928fe5568a3d830e037409f8133003231a251dc2b3157501c6187830b0606287c5628071157928e62728c00946b37d4611442185460acc558842102ee34d40904a2f86ee0dc45608ac3010e1172516c6c10a1a0d4426c834a94570b1c55f490f896e12a455a81f383e62b2242fc2c7158102e605c8aae908b2aec1588ab0907b081c50f4825997a129e0f58ab28947129c25147fd8ffa2a441878bf48ffb0c0c1848aa08e5b0d641a98ac08dab1b54085872c874b0dc422c830b07491fde028811887470d4c1d146f38a221bca3f7c7ef174e083453347ef8402080c54141bd837a07623f2c5850b16243a3bfc95d0eb6046a3bdc30f06062a522bdc31917f50a362038446845315ec5728513045237942a2842b08c60a3220cc4f708311de60d782b68eeb162c2c3870c8ee311245c140c594c203123accd5f0eb11db61718e128e1316242c587088ea71be428c82af0a8d1d4604380851af115862b0856509710c8627d84f30ebe19e43b24315898a0c54190472f9aaa2c3a395cadf16da05ac5914727816a02c45b9840108911b4e10686d28e430efc20b46e982d62b82369c115098a1b4c6c78767099a1c8a369c6d30d9f378400b802703ad024e36780928da71b4c36bc0a719ad1b4e05980b10da61ba436b857705591b5e262857d0dae1d7a374ce590dd11c7663f82fa8dd31d7c00b8085004e020c38881dd03a629b4526828f14d11b5e26587228da713141ec875f0e061b4c6c943318ae6120419846d38a322ca43b346d1816a02cc2bd8c350a5909be017802d04dd1b261718a2f1a311a962b98e148d0300b41e5842988522ce42114679810a021c65d464987ea30aa31ec41f185918ee0e981cf1125178e08588248bc3042c41645dd89ea30da2e5c2f70a8916e63f287ef0ff90a561348219052908a628985450452151a285c4810a3e13aa243c2851ce632721ffc4c307fe09dc2b4443583a21bd21ffc2571ae90f7e166841b069d0f76143828b032639ec09943d1878a0f941b0c429066a108a04dc1c501350cc628f84b88137095c13b81e88093012404d432f89a60f62194c51f1b250c4628c84cf1d2e151217bc3951a7d0bbe28f8de4858313ec10082070cf2124a14cc395071a33aa148c6e7054a35dc15b81ab0a3508a66f28cd118b1089e1de847705b62b6c1998c42842701441f141a389022bda0cfc51119d506760b68167159d05662af87f682af095c0f4413782f203442e34135885e303c31f8e570b25043670085a481ef0b5456d40f588d6039423640ef81de05ac0b38ae681df2b540b68b748127024c55f409181222ad2076c0e1183a007461140c5958a2c740b48b3081272cb40b48b1881232c440b48b24811f074c0e788628117132c504407989fe349a01ec4db0e3900ee37480c0806b00dc035400584b614b2000c079033203143a9808b000a00ec22981a30bba16e404880ed01de0f8423685db066a00f404980f5046a03dc086808f006a00040ba8a4c821b0224113810d14d60c4c5d9410d84521cac1898ba881ef0f84028819919de3a8a07ac079033203143a9808b000a00ec22981a30bba16e404880ed07c211cc2368335007a024c1ef842901120adc0288197029e1dec08986a70d4a1db40168cef075a2bbc3ba82ef066632ec3bf4079833203143a9808b000a00ec22981a30bba16e407683e1007a024c02880f4800301e400080350c3229c41bb8a7281eb053c15b811301e700ac628409387c211cc073846d070e03d4049835101e60eca07ac3e108e6039c236838702120b4407983b305c6053c3b887810efa13fc1348275098e1d42079c4730a86053c2c18782807b00f40e7808e81df066400283e119b211ca076c03b033200141f08753029e022c3b940918116)) (q (ReplayFast.packedGroup 6 0x49e0fd8ab8819b03841c3800d019a2ae436b8caf01a3188c55a40cd81aa01ce0fd8ab280d332b40348ac9003a01cc55c84af147901a6656801d184e1432006c20b143e00340348abe816f03340688126801b003455a80b702e707d450f40b782e62ab40c48143016d06260da8ac302e62ab40c38ab1032a2b1c22b8ac508e20c2c1f5895a82e706d45618371001a2ad40b981891562034411c83ef158e065c0c88abb155e34d412182ac847306d45618189156203441b883731576063c55786af001a2ad411c8ab9036a2b0c0c48ab106e203440038a1f001a29021b9c1b515860624558837101a2003455a8243001d06260da8ac306e2003455a84a7030a062c0c48a1f155e2b1c55d80cd07de1a220efc21f156d06d60da8a1f01aa2acc0068372836b06d4564800d156a02ec0f881de85f712a455f421b83e22ad2105c00d10bd077e64f8ab8836b00340fc8ab4831b15041da412f94a62b02067c0bd01560ed2065c0cf0196049e5588125143d02de055807680d302f40558ae9184500360b980ab017601a45568193032a061c55d8ac71562003405b81e90d72006c5598c6902862b1421b820308aa2b2c56483810b2233942578abd07be2afa05bc00d00d22ab4055812d18d20114559820303f62b240af8ab880d3003400884ab095e2b2c55f837f0156339455e8125156201a456180d5156611745498aba80d30dfc15c80d10606082c17d8abb0c22063c0cb8c3b1a6a0c9c56340119592180c286400d83862b2450f805702e602ac05d84ab095e12b45658abf06fe00345568193031a06540c38abb155e2b1c55882470b2201ec0648ce90b7e171455e85ed0c9a143c297801103d204c40da8ab7043609841338ab8802302dc05881e5040209ec097861d156500360e18ac909562b2c2578abf06fe287c034800d158e062c0084069943e02ec0f481b914c900460ef8ab0801b2afc1f78acb02e6049c2e9861505fa0bfc034800d002219cc12382a3157510de05d85a9025a1ae421b45a9815631a40228437956612ac39643df87d617fc21b864b0c210bf61f782fc83bf287c0ef8a64841705cc123837f04160fbc5638191155e34d4156c07b0ce5082e3058c7303ff003417f41df83862b2450f80c9037212bc55f84ab15960dfc67481df1579070e1068a1e8383082c50f403783822adc03e81b915662ab4530825707de2b1c0cb81b503fe16a40e18ac1006e2b0c07381fd1571070e05781e50382070c12b819709060f7c35282ac87bf13ac1ef45a995662ab41f78ac7036a009c010801b01820e1c1c68ac3158200dc08fcc23143d00de15e805d006e329c2d6860d023e16a20ffc1b91566009c01084b703fe28fc55f4a6183822adc0dc8ab3004e00841208acb14c230bc56383ef096e2afa530c24103fe2b2a303c23704822ae456580e7071232ba301c0df1846181c564415f82be2a44561415f99ce2af4141827b094a15a40928ab104fa2aec53080d1095e057c1818abe82bf12bc2558abf159601741b882b9048e0bec3088c7f0c06320414e807b0b222abc0af8ac694cb0804559445d84ae049455881770dae318c22e8abd158e0ae45324a95826e2aec0928ab102ee080c0f581fb0dae2b2455a8ab919ce095c06f8a35157a28bc15c8421158611745638a6587de29940934421894a09fc13b856919ce2af415c8257145e0494558816506062b0417d86111876108209bc125156205dc02e8a9515860dc40f58ab5040607ec5648ab919ce2af415c830309560bec56586110c2a091c61d81370012048254ac3731527049414b872d056e2a462a18d2a8e5b080c5644125824a2b2406e820318f22aca253c4a71569049606e8a91157e0494565872d19a62ae2548c4a708cd181e0228203156514361048ab8894f03742534467895e2ad20f1c0bf0176163c2c88ac7089e114c23381a11561034e1288ab700fa092c55c82591596016411a80bf0176034c1ba85330b8e16fc30385d50a1a143c26d858f0b222b0456384510822107c5578d35051e056a007c18100b2002c64081290bce003c0f1400b8012002c5514a83846a092c55a81b714e7078c2e88d7294c305dc0bc8aad04fa2aea0ffc4ab159202bc05580ad014e298450f82bb03fe2ae2530c4ab040a2b2252bc0ff1cf128e626c82208c470384253cc79094d182631286230b9e3a122d8cc7915660e8e257837383d62ad215dc05f01be0302033c07b14a900ce06180a9006a01ac0fa8ab300662ad40dc8af08073019c0718149027e039c56180c3015e00e464a8abf194e0c3c1068615159216dc01a806b03ea2acc01983a3156900e60738ac301c62ac406180af01562af469d8039063616c42db86090c4e0aec1d0841108a6115c2248ac6814b09f455d8259027e04ac0968061010e0e3c06080c306e62b140a08ab1014a28e455b40a582f201f411f80a50c060a6c52ac15d155d294e2728220921f01f411f8c8086e7019c1fa815101c6081c55c436f89562b2209fc12d00c20db409f8a1f14ae29541b78abf06ee0dfc5298ac115962ad4043825901810dbe030813f14ae05441b78ac3143e2984565837b07022b04563808703ea33b40f38ab486df0dc41b7837306ea2afc5608ac71596021c17b890f1571295e09f8a1f14ae29b65618a6986e20dd455f8acb14c312dc42f4a57827e) (q (ReplayFast.packedGroup 6 0x1c4557802d003e0094006807d00fe2adc560838d083e0d3c06080fd1cd9041e001800b158e01c45578101005a003405f806b00fa01fc55b8ac104aa107c1a7845101fb139c6df406b81e605fc556400380162b1c0018251156e0964565807d006a092c55c80cb01e62ab402c8257157606042e3861f01a618642ed80bf001a01ac55881810892114c0d040d380e22abc0808abf0822107c3458ac080d7000c1288ab700fa00d41258ab9019603cc556805904ae2aec0c085c70c3e096456580bf00162b1c0388aaf02022afc06983ed158a11940358c2d1582104434540d38006092c55c80cb01e62ab412b8abb0302094455b807d006a03ac09440038006287c0388aaf020a00b400c801f004a00ac0f48e7d094a0042001c0f3155a034c0058ac7014200d4075800318da05dc0c0884480d70e3431e400382022afc187800b158e01c4557802d001a01fc0018ac100d60e3420f83490b6e11241a8862708a60e82069c00b158e02840388aaf02022afc0798aad006a03ac00f8025001a2b0c6768387156203040bb80e1143e034c1f68ac508c6112420f8ac100fe31b2069c00b158e01c45578101157e03cc556803501d604a42de807f06122b0455e841f0895028600f8025001a030c05b80c1070e2b0a005c00b156a02840658ab90496034a050c101157e03ac0798aad064e174c30a818307de00d40ff8128801707bc55c8101157e02840798aad03060fbc01a80eb01a6002c09440a182022afc0798aad01d6092455b80ff064d027e015807d00fe04bc55b407181422aec0388ab901fa027c55a8101157e041c5178234820f01c455c80cb03bd028603880a1157101c60838acb013e2ad4012800d049e04840b98107159603cc556817d00f6040455f8059006a0db41c783950712171c5608ac71586185415e83ef00e20be2050c0fd0196041c565809f156a03cc556817d00f6040455f8059006a007c012802b001a056c2df85c50d12047c30d860507de2adc56380a10442030426c84e515820af419b84111cda163c14e415b82022afc00f8025001a0db41b880c11586038411a40fd8196041c56580f3155a05f40808abf01d600b400680bf04b6095455d8ab7051e03f408f815b06fa0ddc2088ac715820d3c2938450820f06dc55c80cb020d06de0f180bf02022afc04f8ab501e62ab40be80eb001a09241268ab7157606dc541828f048a0fb43438107158e2b142f280b70baa2b0c54f815a83c7034c083c101157e0dfc0ef409f82a6040455f80f3003e0094015800d013e095c06981e904da041c1e681df06da0dfc1be80c115962b1c2cf8e6c83bf03cc0f840d382022afc0798aad01d6007c012800d018602dc0608ac3070e0e0c56386851581027e0798153176e00ac04f80cb1572323c1368288813f03cc5568abb013e2b242558acb00b2040455f837f02fa00d403d85c50c0a18642ed80d30056077c08fc0f3155a01ec0be803500b208fa069c17d04a2034c55b8ac303c60a7a04fc15302022afc079801f004a0034262811f04b207cc1b68371013e03020f9c0f30202054c262811f04b204840f8caad02fa01ec0bfc059006a03ac638411f976e158425c8563020d04066648391158e03cc556836d03060e1456180b701d600d41c58ac100fe19ca07fc5d116f503f611b85d681e703cc07e8acb04b22ad41278ab9020203fc25181f281fb03cc08f8ab90492092c55b8ab501fa17945bd40fd81fa2abc079811f1572093455d8249156e0a3c1258ab5036e05fc05f803501d600b42f685d5043a056c26c84db08220d3c560411f907a03cc08f8ab504ae0494716411f81e602b400c81f1023d05fe07980bf01fa2abc00f802502ea05fc5588abb024a350c12b8a1f04362ae20b9c2bb02e50dce07f84a281e703cc17ec24115690a6e1598ab0848307bc55c81f5104a287a11ecab1024a05ca050c36d00560e4c1ca838f157e2b1c5608413057a028211ac1f1143d048600f8025001a030c05b80c107122b0a079c0fd155e01ec08080ff006a03cc141812b04fa15a455d817f02422afc02e823d09022b2c600837f156e08d411fc5c5046f181414d42358032030c6348735143d048607980ff02020a0c259856881e700ac0f440a194720cda01ac235005603cc01a81e8813f2b0c07380e103822ae201ac035159608fc55f823701e6028c0758025001a09b4255851f0a4208f45648101079a2ab42288ac7064e1a142e98ac10c2a139417e8ab7061a0dcc5614035846e141c67580f3046a00ac0f4823704822adc273823b1572091c55d8507047e2afc07980a30142027c075826d04fa09fc2b48aad079a12e401a8a1f01a21084561403599d2048455e8c3b0896076c2da8ac315660c3c01a423f847e2b041c58cc8847f0cb411b80f3096e33aa11bc0f3046e2b2c1208c01156d01c61878071143d08de11b8529071e2b041ca8ac707262afc079823501d600ac1108ab7047e2aec6598685155908de0798235004a00ac0068221156e08dc55c82bb143e090e255820d159108f625884b481e72ad41218abb047a03cc55b43738c0e08f455a4245848a0fbc539405b80b2016c5258aac855b0dd41bf837b15862afc56080870cf908e612780c1072a2e0a105c375048e3202068c0d101ce03545598a35095e057c55f81b5952a2ab20c4c24f1915) (ReplayFast.packedGroup 6 0x1a6a03fc5130b4501f60cf81a3183e360203dc5170a2901d616d8ada80e70b941f3406989fa1b32033c02d003a044a02ec42d13c101664f38e5513e5015e620844e807b157c2b3828880771ff418d8a98807309a427a81d5052a0864118816b04e900de282808d1a3d00ce2838064803f0d0c2774011812e02b406d8675044100362c48b64801715942ae82868013096c6a04007867a33aa001c009143e217c0058009143e000c55d824704862b2a001c00b0146002450f800700062992005c0110012287c006800b14d234e2005c00d001200cc00880e900162b0400f8a2a801700241bd8379001500ce00680110012287c0738a6c803f00241b8837f06fa2b0c005cacb00162b1a001c011037215dc05480a70012287c00182770c3a081c55e801f1571003600880a9014e002450f8003001a090455a800704ee09fc103820115722acc01d801f1579001e0198aad0022030c0568009143e07a46338ab303fa081455c8ac901ce038c2578ac315622afc01b8006801b2aec01c807b155e000c006815c807706e430e40398022030c0048a1f00ae00cc55681811902173c001800d18d62952019c011018602a40538009143e000c0068139026604fc01d8abf00662ae401c8ab5050609ec01e8ab3037218746748abc807b00240fe8a1e8073293c019c003001a04e40048a1f00662aec13e885e806700ec55f8003001a04e4099813f00662ad400880c30012287c0f68ab301c62ac40bc805719d207e455e8ac903b6017455b40338022038c558817900762afc0048a1f01ce2b0c1878003001a04e4099813f0186015c6748039157a2b0401980a50b662b2c033820a8077000c0068139002202bc0048a51143d00d60a0813280230044004883c80232ae40088ac9006a0904233403585fa004401e803515960164004800d00c6092c01d8caf0c1e1d440418087156e2abc56084db0e1a0a3c55d827d0566052435e403d80b2003401e8ab7010a01a201ec21100e62b0455f8009143e2b0c187805900222b240068241156a12942558caf09e200f4565407380b200340438069995e0bf202ec90f00b7179c5bd4059802202fc5648009143e334c133854304022acc25e81d88023070c004c01100122b2c17d80751586049455881651582016c556800300ba0fbc563805900f6290a02cc07d15721b0402d8aad00b20494558817700ea2b0c05b83711902173c30c85db00ba0fbc563800915960594560838f001a06842298449089e107c2cf8d3519c62aea02ec1251562016c5568075158602dc03e8ab90d820dc40bb860b00ba1cec542405d80fa2ae4360805b155a01d45618371024a2ac40bb80b70c1607fa004c07d15721b0403a8ac3016e0494558805b155a05dc02c83750a66002455f805d158a0e941f6860880bb2afc03a8ac300ba28f2004c07515860dd403e8ab90d8202dc0928ab100b62ab40bb805900d22b1c22b80730bb61864004876880fb32f4559807d07462afa03ec05b036901d603a80d1157101d607686c10196131401a8acb00b62ab40928ab1019a2b1c1c08177157e30841f780470c162af415c82fe80e7032c0d0405b8006003409c807d158604940398abf15620594560807f00b601d455c407f956205ec0ba80b9158d01f6001800d02720354559812700eb057c5204073824a2ac40348ac702f601cc0768ac280e7016c55c80df0b61016e03a86c104ba049455880b7000600340398abf00d2068456385db058e04e45608d4500b60ada03ac1251562000c22b84590e3a2b1a039c003001a35fc51e8125156205945608125010e017c00181fb156606e463c8045006202b403a82cd0d722e6c0a5405d824a2ac40b28ac100ba31fc03f8ab900e601f455e407380be000c0238af1037201ca03ec37100f901fe1b88ce700fd017604e8143155a049455881651582017455c80df197a28d4559813708422aea02ec5df024a2ac40a18aad02ee0dc402e80b7000608ec0d08c8108ae01ec5218ac6813b0494558816515820dc45a380771af601d404e8ab9015e2af400e861318fe08ec29983030c9a1894516409d86e235ec03fcabd00fb0c0c63d407184ba08b2035c47b093d00d601a8ac9157212ac51e403595920344255885f143d007e125801f157e00341218acb055a33a4064829a803f12bc56486030385003e07381888017287c007801f001a002c1278cb8803f021c3698ac115920ddc17d400f80c6217a005ca1f157207d455a81c106dd000e0068025003e00b40808abf00e22abc081810500060db41bf837d06ee0dc45658ac715822b0c20f834f0692138c2b4859b089a0eb412c824f156a2ae406682348007002c563807d014201ac0388aaf02022afc0798aad006a03ac00f8025001a027455c8cbf1586000c5588177000e287c15d838d158201fc094400380fa002c563809d157201ac0798aad00062ad40508035001e28ea04ec003147901f60358003156a03cc556803500fa003c55d824d149d01f60358003156a03cc55680eb013a032c55c8249024603fc55b406b80062ad40058ac702022afc0798aad001a0fb4562806b016e032c0508ac3157202fc231824f049211245658ab716f61304069406b81e62ab40018ab500d605dc11e406b820e01f4565809f00d501f608380f3155a00d407586730202000c283800b158e))))) (q (q (q (ReplayFast.packedGroup 6 0x27a1a2c015019a363c1528b831b26266c28e853d0a7e0adc6788d6884831204743418380c60a642b68183129623fc4a9894f09f61efc6068949129a0efc21681751041060e14c81830f920e1445f41838532089c0c18241070a0d1445c43858ada30341528e5b06bf02ec05582670dcd0d16624856d181a0ef41af42418f86089c14c818318560fd43c48773068a042c120810686bf0d7c4094183989215b40318903077a1e9c2bf8c0d07ea2404482842d0d1a1a546ff863f0cae0b440c1435f80c605d445d842d116d0be617c86f485ff0bbc4c0429992aa25f4486896d10f60ef446081d5170610ac416835f02aa105c6d98106844f0a64197822685f30be43324299928e089c48683930ae614646ab86f91b260a9c14c88b90a32364c45a8d5708560ef44c18333082a191433582fe853312040cf8299183e0e141a443938a32364c45e4385805e381217fc4e110f506de26281b6844f0e1411389451286250426482fb83a63762113c38505f60e4c113894b1cce25ac70385dc844f0e4c1c282fb05fe0e9411383a2874b0e4c1c289a105f6254470183bd00c619246a74393870a0bec17f8393129d0bfe484890711fe240c113ce0705b60ccc1138e4b05fd0bee1c289a105f624fc47e893b074a055440f43a580c62d942158b8311650bee1c282fb129623fc4a8894f07470ccc67a821910e10bee4c2896d070a24341c982db1342018c1d182fb06660e863498d6b0c420e821d1c2db0bba260a1d0c53106b50e4e4b48979077a373c20c438b80560f3a09fc1d5021604fa04dc56d0ad2147c6e9809b18b10e160918c1f0a16120428f8c151b7d0e0627e850112f50dfe1748d6d07cd0df61a18cfd084d0de64aa8db912f908162b683c51bca367c61e8d0109c608142b4434583aa1f1a004c01508762b8c004834486bf17844aa434588761682097c345025d00ce108803281d7147c6a340638b161f942c3890900c6147c3f2858b1aee22a2031c58b0fca0a94454404d809a19d2030c7c508761f3202fc0e7195d008e52b8132804303ac51240158046008402f801500c601843548285055e0d7a1bbc30917b10dd61dd8d14804300541af80210e010dc610081d783ea2e92010c2af1d3d005600a802103ad0d7e1af81f51b110dbe1848b9c86db370c6b8405f880e018402f81af029d0d7e02f8d8903d60d560f78a6a867f1b2c2b18d0e866f196c33285fd0be617ec01c432782aa38c20f1c1e3154a1d145fe401389d213bc12a801283c72aa40f18a9c863f0b8c51b431389aa315206ec0dd028e33941f4430789fa1bc217fcc1b05e70bcc26e416d82da1cba0b5c2ff02d605a459742ff8006059c57542fd908620fc219884c85f7281c6e58a0e82db1cac0b6816715990be62f981da81170be4045898485f3132462742f7811a000a16ec3070af50b3e5fc8bff06063012166c3db0216082a164c41b071a3a0a15ec56905730f341e58030855b0fd42158d9881f703ec57640098b4a11b4004846a853f2bb43fb849e853b15c4372429b8a0230e20d6c1ad01d10a562c2858b12710a3e70889fa850710bc216896484ff042c3c042778872109a13ac5a305ee169212dc0e7076909661d5854d06ce036412bc36717320d8a128ce63113a13e4503424b85321122124c3970ab5091e2ba843b0b4909161a18cea8487038c26142419a96354a006c3bd02aa162c0068d1508aa02e211fc4c70d6508f61ce853a847700b400e8118846f148c6754235807a095c0c44231903a042c48c422f988e1fda116c7e102161e0a110c6590ca20b4c1cc83fd1a2611840b6835e808301046bd874706d5087624f806b059d086e1d5854c8417352c13a4205831e33ea0ffce6f11f507f63a589f483f3043c088803081cb14046fe400981ca00220f9c3f907e107c62b58df283d3133c3a941e3861a1dea0efc33f0d01076e27c822e836f06dc37c41b5817606d209bc0e7026d072e06f8a34806b061c01a413b810232c2037c13b00dd070e27a8d5c8383161472f41b78d7e39820dac2a71ab506864ac896f0862259a0c6c2c719b20d9a0c5c1a5056d06262af8ca8807700ec3fe831306160c14547403b8076062418f8317152d06265f78325151500ee01d8bf08307116c6308414830319641cf865116e238fc22d417f8a32364a0bec44319b505ee27e86de80af062c02b409789fa025a0bcc1e5039505de7408ccb07c905d60aa8e4482e711e468c400987120022033c3c700ce0b720b7c2e31c1d00ee01d8bfa82cb13446c7415f89fe38e207ac0f5076611aa0adc56704d605745d7404d85e201341b3413f891a17e4083413787120632081c10319bd04be060844302533374213412788861492092c08d182208ca091c51f19d504862e5854c823f33bc576410784d209d2082cc9d1b3d002e00584ba81530fdc6ed40a581520292080ce5d12a60b544c740ff8cf6166207ec3fb085a3062079c4f516cd004623d801f00d62b440dd804b002103b62b9843f0a521682075ca8f06aa2a32071c2c90601036e015802f1c7a341c17840d381ae0262068c58b0cb103362898d92819715cc2d240c987060d2205ccd0d02dd02de3a58a02815307dc3f740a58fde07d40f58a7a814700bc10f822504aa2e82050c34309d9027e2698e94813b111c0cb86f8812f0e7429a408589ea) (ReplayFast.packedGroup 6 0xe24296419d93960a3a048c091033a1ba45b743bd98c6128218cc47917690c5618a871315160c6454b424b8806092a0dbc6d3036d0eb605d8e22870311e41c042bf88f2362c15f8e1e85d30b8417443818da6131423e8380874b1d340a843a385420a121c9c0bb0156099a1c0ce1f03ca1264174c47905d202821adc43d08dd0c7e2c58918859311f4171831f093207e623f81f8855715d415582c884b3379c12c85071ac90b6e2c582da851f0a3c4f243598296053c0218c2086af100c64841a3834630543794353878a15a21a2c1e507b902860508248866318ac34f421384260f92126c1970151079e5c183951b250496282812480170a840f382b70aee0934127800a865f09b45f243118a5614a405442db8b0e24aa018c12b0061082e1dd810b04160f5a04bc509012d0ae62818a04849706bc68b41c9834210bc219895a80c310bc347400980c205fc0e48331001108960e38224839325f43918061121a21ec281882d057207244c18477066e06dc24641c9819a23020bec575170605f422280e50391027616d82b68137355c04e824a80c30184004809b0c9e1f22030c3110012026c327858f18920cbc1988c5d054a2e0c6c98d8f07ea266c28384c50856018c34985af0a6e097415b8199185a364403043318c9e1e52197c0090136193c3e3431180120af404d4123854a364c00782b6813725f404d80630b1a17ec2f9868d0bfa20b4486887b0072260c28f8481024615cc37642ff8cb6199c26f42f58a3e2e84180833084eb0acc13a402180420d5c1a98359144d0b6e1528115027d0b2622085a4857b1004615428b82360a2a137c4bf1c3e038e13780e28487158c2b382428573075443d426582161dca097c265025d0a662a085a6825f03940978e68802b005415e4291802a0ae213ac01504e907e600a81f882b700540ad4121802a048206dc01501b5027e00a809e80f7005403d4277802a31da131c0150c39094e00a86d8801f00540074239802a08e2124c0151cf9089e00a8d048393005414841c3802a0c420c1c015153504fe00a8e00825f005428d4127802a0eb208dc0150ead043600a8d9a81eb005461740e5802a098a060c015186102a600a80c08063005401840a1802a302a04dc50309f621e203ac43b1a1d0026004832f00e9021621d87331ce2109a03fc2db103d01d64aa8183001201d403f8227053202144b18975130620b4085811b0c5e18a431985f10bfa17ec01c887a810b060c0048075044e347403f806312ba25e43ad83bb1a2a13e443b407f8a260d0c05086cb03921574129807e80eb255404d8085001202a40bf8074815321fc68e806312ba0eec3ad8d1481370054004818308762b8c1c983af0752380408685a70abe14742a0873308461b1415b408585d600240c1851315ca026c0428d1d081202a44a3837910f620b40468af88153316c2a58098810b0054572843b19823a6c1c9407580ea018c2d5862d0109026e00a80bf015e02f40974085916622ec05488b680eb140427a89428013060c042800900ea253c43883a112a20f642628df880eb060c0048085053201d44bd882b10f2140c1d0898108ee0f64262813e80eb060c042800900ea0a642b6806318920f6426280e5013616ac346858d0bee197c31685fd0be6049c07a81c3104600e44af41c38236042c6fc8828824f049c07a81c305a218d20e1c3431c4e19d207ac80b1b5e21ca04dc3a10135039604281830012312403a806312e216ac316877e813721d44b9821900c616342f981d102bd01d6571827680130214031800900ea254c4a7893b129a13ec721809b085630ac1fa8c18813701d44a98009129a24ec721894f09f6092404240758012021403182ff08560d6c61583d907ea131403a8945127a13ec1dd8ddd103d01d621580e50c6e03d44b083bb1bb6070c31789810cc201d423a8d4905ea0b2404d40f581ca194431b842b0ada0d1407a895b0c5e0eec33081c300ea25cc23a8d490a3e0bd462c83ff05930b24091435b80c625ec4a0897112ba0e741c083f718310bfe1ad8085170600242b6857f07ea0f6426288b305fe25841a2895a85ff0eec0e182ff068a0bbc4b9435b810a00244bd894112e20e041ce897b04933794283806307b213145b84009810a15b40c18c0d0f7e15b400483f5181a1f1c3de856d181a0e043e082db0ada10ec2d282a91bb618bc3108129002a15b421d85a515c60cb4717835b19fe092217fc1c305fd03d66ed8d9912b5021614c818300c625f407a8955130a13ec1d1842b087625d468e8963077619646a7865105a2116c1cb8675130621ec10c80850a0e364c46043a3970623021d0c34302450e4e21d855b081a11aa07ac95505d603d41d88947130a0de44ba839d081234745fa40f5930a060c00483f5087625f44a3837909f6018c6a785ab0772155c32f80eb084601d44c1832d0741002621d800901ea157c3874385802a15cc076810c85330054383890d013e24342b688ff120e1c1c0c18063121613ec6ca829911fa09dc43481d51bf230e448482d10cea2b440938e2484ef00542b6843b1b3e359c154810d1c5e337413b42998ada365414c89051b560d1616d84fb1a46194433b8d991c96025a14cc56d0876002448083f507760bbc48484c90385089e21d8de9081a37aa0c1c015044e060c14c8345022a)) (q (ReplayFast.packedGroup 6 0x158c38b873f08cd0e9e4538a1110ba075449c433d815e0cf41d382568a4b100462e4223856e1b74150812708de088c14344b78b16161c3da43dd8ae2158c2b383dc87b713ec25b433792c60f6c4c141d583aa0cda22cc4fb08b114761dd8ddc863f161418f451b89f60e7c22d867f0a690fbe2c28baa86630cc40f84375877637ec1ba4369986627120c6c2c7031a0da21eac4810146387a16ec2dd0aa61554331849086db154c2aa806307aa131c1b6417b80c6122449d83ef129210c40bd440d977a2efc18781c8879f0e7c1e7439d873a27fc20689848a17264c4cc89131066314c4cb41918912142c0c84519878a119a285c1e105710f4638486b50d6e1ab41e586a684ab100c1e8850a80370d0c33a8ad104aa006c34c4247854a091a0bec17d0a1f0a940f38b83185a11240bf850e883f075428941c584d615d40e2841e8a2f075461c8e650a250ea607380a90752099a143cc7d04ad00c62bb811b050e0a240f2803083bb0b641664027804e005c0ee45158b0a162c1188a168a2716ac70c8dd68a1f0e4c15b450d888614a46a3402f805e37221e8c34307a105de0bb83588a17100c1ab8dd507a111ce201847289d306bc38c84e906ad14061a1819e809b0d0c0264337866e1bd2230c58508c113d62ab817482a3147c0a8430788ea0c1a278c3a906b204b40d38d6f08a113b61e587f289d3100c6948c630681120e134820a868f0f141a34179890605e220fc2a51b8106160c28c3c874b0e946ef4097908e214404b884e80931bf462d80d3009202646908222868b107c0cf42e98aee11e433c806b05d209ac1a2444196e60f1469488a105d10c1e1838e4f0a0e3a821f2c7250e5107e62b481f907c90fa60d486dc84870f14271835283db0ba41f8409182da194c0f68090830f061c14240bf85d202fc0bc42239cda11ba0bcc26b02f102fe2bb8c010446170c11280bf0485069e201871906ae0f446554111834e044447941b5836a088a088c4f309fa230a03bc0df00ee3394611840302210a660978e9108820a62088c11107d1139e23682b7032e1142272c2b10b4d138e67d8466838f071c52d8e89056d138619685071a21137e4c8808d1111107e163841e89bb079465044db94ea29e422b8a5c844f089c00a44d9815638aa025c04b15a10bfe17f86f4898318dc6a444bf854e3a6225ec477099207446eb44bb93ba27f41fb89c289730d0c3344417882e220c27e88a488b3131c1e443d387a6116225bc39f01f912d62058c5c896716242c587ae895b049c1b3434b86c20d2c72080bd0e6d12361ef800310a90de6246837884ef09dc50341e18b16161c49941919146177444e418f8b8607842d1416182c2063c0c885a4882f141427f89a48827104c20b44a79432018c50d830f14290b161628a628947140c43244a1894213ec281886c894321ac27f892c88b327dc27f889280eb10ec03a837d1bdd0c5e18b8458893f35bc1e844858b0a16244fa436f94521c7c18d836e88ab0e542284411900a201c284880883fb07f445284fb113901fe410807f104d0f4e28184fb11290d063f38db0863b0dd43f4431788aa13ec3c6430d890208dc62284ee84ef24bc10c889c819f0dac1b480cf01c209da185c4fb0a06203a182c9c30822245a16ec6931a26353c33083d2814712140518340859f0b3c18e830517ee0c2c5f942cf859e0b745fa830d17e10c1618b830517f91236246849f137908ae68a8d5304550956277825509d1127e16982d9133d123616a82d91321122e48e85c9111d0e76604839c868f00b41a3447f895613aa23ec5890b16247a238c7310eaa0fdc3a14347868e10a21a0c34109dd119e71a842488cb26ec6a989ea88c3162c498445d88ba13fc27e84fb10f9117622e889b0a0a267222ec5010a06220222cc4550f1d07f627f8503141102de3a580b703fa10b44f1445589fe140c3ff444d873e0c22225c2d505b2262a21bc0ef04b50c26184820103ea2e8a210c65303ea0242184ca7503d629fa0b4c309178503be05f80af04cd000e0498653061203bc001842102d22c5a210cb2b06122cb2159c2b303f62a1c5f4830f17cd0e764c28947073a25d220fc5110481105e3e487bd073a1f12209c4130ff20e6c3e842cb948a0b2c20b44198fda1fd42198808882f288c5234415814e02cc133441387320e7c3e94377955607d45f142f183d62a0212ac255043d0ace53b8bc9061e2f12028c05105e106ce4ee8da91385064e1598192815b02b405d81b28507081c10081f5173d07265388a75060629ba0d0c1c903420a0c4bb42f385e61bd218ac1f5062a0c6c1878bd6862b0ddc5ed41e3862a078a165c31b06122da202ec0e70595016602e805888230864444440d8732269202cc9d3140210cc02c405d9caa017402c43ed85b239446d643c98d26198416c848b0aae353a11fc23f1c7e361a1d2c02d02b9069e27983ec821f1db43648d19021e0444113414d82120b4469040dd88060fa40a680dd0749054621d8d46829b100c1f28151029a0f240d3813887e31b84250427f84fe1f7a1f7c00912ad0fb627b88c481b7009c06d43eb87560daa1efc00912fd0f6e0318b7682eb162c0ba40b98b1602e207ec58901f9056e136815a8583083416040db8036036a1e7c4fb0cb90f2e1df843302e9064e6d88193029d0f1e0d781508713) (q (ReplayFast.packedGroup 6 0x3460438077074d021e14a81d30912021c03b82510322053428940879bb20a54244874b0aee0d14499885913de094427a8dd680b7375c6ec855710b212ec6ee89c2807f19dc2f5826102be14ec119803f0b9a16ec02d820e80b3006c0e98059091207f40688d930a0e353433b80871c8e24dc6d38146810f21bc04381478b16144a068c01b01a1040e1fb820a81a3074c24481fd052a144c6ec86931bae17c423a80871b4e057c0688da50609034634985af0be2057c1308102810f2224085881080ff135c5dd4059810e006c0e9848903fa076402c807f0aea063c0f0848909ae00245d880d113fa38ec50740d1897a086449b407f83a612240fe81d909ae01fa043c01b0912076402c8329010d029642d817513e1021e0e9848909ae12240fe807f943a107c15c810905a2348422380b717a501660e9848903fa21bc2c58513187204241688d210a1e109a000c01b00b20002026c4c50aee068a000c01b009a01dc000404d809a1e4203bc5770689016626587ca809b14cc3dc40018036201c26484fb03a612240ec8001022e08b450b85128003006c403800100361e4426484fb009a20246c9850700b10136264858509f6145a000c00100360fd40e987e10f7209a43e582d9059a1e0a000c01b009a1f2c40384c90912074c26b81d90f2209845dd8077072603bc53d80a5027632bc02f8af303622f345cb831b00022f0202cc7910f7209840688d84809b103c00dcc570036021c244804d002e029c6c78c23004e1b4c012841500e604642558ceb03a6034c6ec86d4809b0a7462b801b00fe15c42bf84010da60404026807f0ae215fc080801b08021ac41fa814700b101fe62e840b1b1e134c00d80b116e614ac244875907a21b1a00dc5710afa134c00d85710afe15f4080871500fe1314200804d809a045c24481d907ea059c40685150ee611643c04167809a045c24481d9062e074c28a810b0a2501360e987df0eee0c7c244878b0fc609840e081250fba1f3c0ef837d08c6013203fc5710afa134c03f801a80b3074c02c414792421c5427d85710afa13142bf83f5028d040e1088e7f0a6d01fe2b8857f0afa131420083f50e2a040408181d304fe01fc3ef89cd07ae18bc330849305b21f22081c92109f6040c0a3c3c90d2a18c4132822a820724843ec87e30f561ddc1e587d682031c5415582428143074c1f640598fd61edc2418780806b0b6456e861705820caa003c89908ba1204177851f000e1b2c224401d8a060fb200dc48918ba00740ec85710dca0fd46c784c500b2074c00d8d93054a079c5c1817d0a1e002428382b7088a01fc12d8cd30a3e12a425580d901be129c1978159050a0574214813d02da0cb417988490302215a00dc01d00b2074c62e85710dca0fd46c78c57098a01fc01a853100fe0284240801b12ee275c1f689b88037028403f8dd71872155c00d83c90bc6345200dc2d1106a24544d4894d0796112c00d89b080ff122427d8503061612844438483111900d601a8063063e018616c82dc806b13140308dd70b1a00d428985570ab2180414b8231052601fc4178ddd12ad01fe1e4883b138e059c56b4061898a37646eb8d4d1872153c2ab869f006a0a5c030868f0b2a165c215850700fe208c6ee894880ff0f2416a8989134e0cfc4d64035898a30e41688dd70aae11d424481d9056e03bc12d8393089e040c03f836306d60b1c06c813b006901fe244810100fe37740bd410384ba353433b8dd708ea37641e481031d1a36844e04103872603bc12e8c3905a2099c15d80d909b60dac18d8d270201016662b80590039028624488991bb230e470e89b480b331742448d8f028e05140a081a5033207642b886e507ea0ac415a8285051200f425584af0206364c1208467051a24d444c81d304ae034c02c80a105fa042c34189b88143364456b81a0803b315c00e84b4806b334c261401d803a0e4c0778489006a363c5a38e8f03b215c40bc824301ae074c227825b0b72087c0eb8067094a04ec1a780a105ca0d92121cd8f1b260a942558438803b315c25a8489003a0adc15286dd03b2363c2b880d7088e074c12185b904af2ee41038a78848701043a3821f888e16e41a440d78a521294121401d98ae0072069cb33040e28c200ecc5d0816007415880ac803b15c401a8d8f094a12ac6c98185188236ec62e819907ea00746b4821e803b330c06980d7003a0d3c12b4185830a090a0c3c1fb040228ca01acc57006902b60c3843880e701cc05641c7972a07d452e40ad85060d54533407383f607ac1008a7c806b0ca401a83930b8215c40398c1507ba071a039c393055e12046c7847f087100d662e8481005615c401a826b09b900d662e840b090200ac6c784c50ae200d41518c51048602b41ee8072843f122422e844703b216e410f834988262f2a10fc92109121bfc31d4073888e2484628840b090212240ec84eb09de1484086801d06920104039810903a6075c02c84fb0a25075e0eb8a78815b120423f403589020adc0568035043e11fc142402b8056006401680a10815041673b810505090f3e26383ce8a6720140ea8782884f224414a8811114e21bc1e5888e86fb0d0c68784270abe159c39f837d05110fce2b583f28a5314a412145318b0a162c494452b83ce1dc20c2c057030910e673b8e32867710e419d81288a53) (ReplayFast.packedGroup 6 0xfec4f189cf111e1cf43a08993108224740e78505073200dc046812502ea05546cb868d08be1c1410b821504be0f041e18621026a066c16b85e906f60d7203ec0a5000e021c05b816f090a01f44d1868d183218fc1cc850a80fb0294043816f0aee133c03e4087800e000450689ed10a6276c21783bf125e05d40438250814b001c00689f1142610bc4ef83bf10b624dc0438b610149025e282822081070fec282839907dd015668e8a1313be020c4e2858503e61a8c34a81f100aa2d82041ca1313be01661ce841707dd015e0878577009d0036003800d00ae225c4db81cf1096249c4ea8d1d0905015e006852f000e015c02c808306522d82041c059073e364c5c18507085634747248dc680b30004266839f012e14bc02c84ff082e2d844538889068632ec11b8c4507e20b44685888e80b3133402c839f114e38dc1f7888e80b30a5471d400d899a14bc003800101061fec4fc8897039e098406683c500b215d40278927001a043c4fe8225073a0ec410c8bac80b3001c3fd800113f2225c13080cd078a14bc1af80591a61033644b84ff0a5e27a42c4850f1406349c346874b13aa0e5c1ce863f189a0cb470d404f878a013a041c00700ae0f1400084cd073e025c29780830aea028e0e2804f03d9020e297800700ae020c1af83c5000213341cf80970a3234c4136815c812f14bc26b81d903fa22740e78261143a349a041c0011002103c2204057800e143c24280b7073e133402b83fb111e01de27f8e3a80af116c60c865109fe1904408888f1122314c437404f809e06fa02ac507008f11ec365402b89fe35447234013878a34a410982e1023607e2006c3c508f60d4c1a3837f0235001e2b880011b1e317426283f502ca315c0ec801306be00346c982a500120ca4003831109560b6c0d5832f050a0adc0ae813d02860364048884703022142013c6590b1a353c2f9803e801b31742b88013000205942308c570dca0fd400689b3108e27441e9851c801b004c0138c5d02ca315c6c7800d1906050c01582b71a560a12015c00108c2131414b82a10056226422e8481015a028c0678189008e0922015c6590d3e00ac2cb89d9111638ec4ae402b94160f7c71d889e801b004c013816518ae0d7c0ec8d8f00560abc0778437089e015405688990019015600081591be2138c041400d98ba15c4009800102ca118462b86e50b5618b432c867703b20fd4013802b086e03bc157825d06be363c262813b00aa042409e823b00a200f4144836b09c6003411e846480ab363c62e8571002602b425784a503ca1b94000816508c2315c32c8677004e0fd40ec84c5029204ac20e827b0ad20ee402b829100aa0b446a78837110a073c0b64057858a35a424680cd012e20c2015cc5d0ae200040b284610dca315c1fa8d8f056e01cc14b8081094a12bc25580ad02920ffc44c81090772196468a869f1356165c4df402798ba15c4000816518ae1b941af81d9028a05046ce82b1056a00f414484e3051a01fc01380d08027363c0098d93054a12ac082401398ba102c0b28c570002004c44c80571b1e15c40158c891af6348403b402b80020764015839301ae01da015c6dd01ae111c069401398ba05940ec8c571b1e15c4240802b015a32841ee826b0026040c08680730086011c1f34103855e0e4c21c40ad8902305423f405798ba05940ec8d8f0ae2367402b82b1056a02b4252818501a716e40684045808a050c145408381a60c240418457051d034e0e381eb0402297a068c257040207ec54440cd800605b40e788768107075c1b882f0810309f40a1807280ff061c069407788c2200c3be87e909da1eca02dc39b061101662b384e280730b7c173811a804f067442a810b137d00364188911131a00344ca401b83de2fb2000c01b091200040418017004a020401381d30d861c4401c81af0db605b40848119020e2dcc38c85f50e9210ac31f81550e421d0a01cc01b00021c440e98489004e1b4c01c86e300b2033403b876480b3122401381d300721d5436980d100b500e639187550da602d4053876709ae0ed41cf8bcc800300e402c80010036122400482ab03ce364c15281af03b2074c3bc81230532093c15d823906ae022c26b8a7b01b22f34081830f031a2f1a026c08b00fd00e600080590036051c244815f00720134128415f83a612240968577068a057a0a3c01b0912022c000801b03a6016424481d9025a15dc0a3815f9bb2057a0a3c48903a6135c08181fd052a0cf4051830109020f541208c150a0e007c2138e0b057219dc7238368825b06bc20183570e320d641c3812d034e114412a8d6e807313140e98489009a051c0af847702ce09641bc8491007219920b3c0390cd9057e0d9893310b2277424189c2828f06bc20183570e32092c278410386f20bac5e0405980b2051c0db8102829b196434f8597123a09a4245407b80f61512081c01b0205051e00d80590912022c14a804d04a2163401cc4cb0c0217ec2f9882d10f6260c01c890c82071224045408784d215ac2c28155077e323462985070c86191c337860108ea33ca03bc4350432196c17f85fd0a0e3634652405980b2000400d817d00ee280c44b8585010e140c42589b70216107a043c087140501de0be814700b70a540e9805b0a062044437888f111209a4081405b83a601dc02d414782fa)))) (q (q (ReplayFast.packedGroup 6 0xfdc0f883310d460b4432b8d030ce900561a187030902067c00f88f7004206ec00a84230abe159c1e6829104c6012a00ac343033e23dc01081cd00ea23ec240801f042233ac28382370e0610f400a84ad0d3e02242f7869110cd00864338261004212040e78023098a132424d88ee804713fc0158af5182500862c2858911f60544473401787760fe40344015885639bc2c9401381c60c02006c5070a12091447a400b8f2208643dc40078716055a001c653000e0c3c04940018006002c00086cf001a004c15284150ef1004e0018025002e002c00086cf001a004c08c8679016a02cc296800b035e11e42bb8003016a02cc0538029002e308c18081490986099c52440138d9e02d4053876d07660d5a006c00b00020594001800d08e219e43ba87430db6004c28e8730801b000c00086790eea02c43b68b73001a14ac38887430db61dac1e5874880270c843b3400180061b4c000870b0b161d7c2b88c0d18ba1d3c1fa87390e36315c3ac875d03020e7c1f787608017000c00581650d85003639283e509ee1d8a005c00300021aea003c16b16f205ac56c8b1a800b0eec2798d4e80070134003800b000615d415582471b260a945c181e702c200140d78779024604bc11c824f057603641ab8479065235a41a6800d09320fc425584a9023e1084010400d88f2311c1178cc7058a052413d8d8b092e024442d882d00b620ca002c575090e12c42558023093606f41444003800e002c026800d00ae004c002801500620174077825d082e0d7c0d7829508a6324423783f50856114401380030212047c11d813d00d60c041a58337077208d41b782cb04ce030c3b480f10d2a34542ec883909be05c2013cd2b0576050c1d1400380ae0d7c228842b082e01fc14a8149083a08740e68c650602009c14a86930b5e11e42bb8499000613145b184c2804f229442d81251349000e23c8499098a0a5402b841d0d2617c432c811d015a09ec69883b9004e0cdc0018811007e216a018c05700ba06bc03f835f188e08bc71e8ce7078e0fd40ae80ef08de10ac22882d1082e0a540a4811d004e0ee42148d310062094c13d8090806315442ab884106ea20e2013c2950d2a353c31c89af07e6272200ac00b00ae01340028417000e003403f801306be11e42bb801507e212640e68c6519de047c262815d004e035464c80451921009e0d78295078e05241fa8a4900fa0ee4210881110b6009c41c40158ef206bc623822f1c7a00540a4803104f2098a00acce501c202bc00a40318ef206bc1e380810291005623781ad08a201b40ad8226800b001c005800d00ae0d7c23c8577009a0014077801507e23194642830106d6003c02f84c2802b0b7c17382af006100161af81af08f21de41508127192211bc038833b03be0c04054800506d60d8c04a841b0491001623c857705ce00e400a8249064607940028ded09720202006c00b00ae001c005804d00aa11e42bb8067001a01740778393056a11bc22883c506a6013c1bf815b07e10036003804d00aa002c00688090fda15ac046839700ce012423c8577007a020c15b8c6519de31bc02782a1183a058c04380c907020c341c484c3193601044028419076d023600383e9009a0154005806700920034404879108f215dc04682b708de0a5c2158381010631946778c6f009e058c04380e90dee114407a8d110722130c64d804104c2104407f408d800e002c026803d87d211e42bb808319de04cc043803d07ce0dfc089403d856200f2043c497030606e415f408388f20ba405f83f080cf15dc0b982e300ce013c041839301de3214180836b1b9a003c12040838aee0fa4111869706d606346e681270a460902010c82d10660c54010407f9bc61bf41f8407d998a1de2009c35f035e0d5c38c8403070e114412a801300ba0d64140877880ab08b440485850f2200340e78054809b059400540418f02000c3e4400b800e07640008041113a276c40081cf001605fc000892f04d225f44ed812d10a626f41fc820a801700040d7892f04d222740e7897d09ae022c504835f0016098402680ef05760ea453d8357179a0c944de820b10a5010600380010e2a31742928c5702020fd4230804108ba1f6c6b1831c8083001c00087150a4a1f6c0ec8d63022e000438a8c570202118462e83f51b1e010408180ad11320c72020c04100fd01c6736828680b31e443ea8117045a026417b878280ab16342fd81070f71003640384ff0f21001e0068007000225f402b800d000e21ec0e78963000225f44ba8063130a098427f865918261a4c33b869f042217c448681db1306019465d8507071e14dc0f88539098a261c17a839c801b0154003800d13fe000402b89f880ab003402a808700fa001c02c8055001a070c04340598aea22944ef81cf07f624dc42d8269041627141e280a280af15dc70784cf1bc20afc02986fa80ab015c02a807d0aee383c26784791bc2014c15f8c6504920794148405780aa01f40038001113a073c0008a0d13b610c41fd8585113a020c4cf850104ee09440a68c1300e21bfa02ac07d001a001c4ef83fb100e284c0008a0900aa015c02c407d8a1e01f2043c007000220040be8a0880fb0294043807d011a15dc70784cf08f2378462381bd058902362bb8e0f08f2378401c8cef058901f600380a5010e02dc242816f00fa) (ReplayFast.packedGroup 6 0x23ec001804f98ce055c06d849c80830004475403580363154005842d000223ac005801b0866000447d80ed0ae611e41374005806a07dc0f5800517a500d65f18203041a08245d28a81197a2f5200dc001003623944738c29006a238c27d84c9003e1e640e9840511b20fb44654035800236dc473401b8002315c473400f873e13341fe8034800b0ddc5f18cbd0035000e0208003000a013c000800f11d610b400540418196001400c80030df2016c000800f11d601040cc847d0002013c433881b09fe05d405c86ff0772042470680388083000c37c800f056e0e4c0778448801f001437c8041000600040d782b7001604541c9800f085600640208001009e219c40d81cf02aa1c8432185f7008a042406e8038801f169c007846e80a30fec00a404f8002239a002c3d918563164255800509aa14fc15b81d91b3a01ca002c04f1b6e0012027c99b1b3e000c7498449007b0e4c0c540058ada316400083d90956266c00180050f321aac3d0879d03a61e140ec876f02c200f413081550f3e2df45bf852703ea0e4c15d8a4c809b08644334019800222c2001c001022a006400181a5035612fc28680a88033000c025804117be30a41ec856d1b3e316420584ab0e4e09d402780728007012c00080030082019c61483d90ada316415b840b168e12ac29f81370f361e84027844c8007000c0258001056e045400c8051049e01341ec84090682015a028c00118b2169c2048340809b006400082b70006012c09b8cd30a7e12a405580d9003e36c402e84090af2367c026814906e604e2026c335023e08ec02687f700c60142026c00106d6013410e808e80bb00042b183cd1d02052407d829f0fee023c0264019856e000c02580df0032102473583d880330adc06f8c23008600640008115029604e405d844500af37bc02e400380020f1415b80cb00060f8c6738340800712fc327844316e61114072801f009610dc00080a90576036402b8d210292331c69680030002206a02bc3c507c20d8416381e300ae1b8202ec05d084a34b40a78c2502950176221844505760d02029ce291c12353a026c40d03920c6c0b44037835e35841e38d2d19060312011c4ff03010046013879a8017000447040058022014c3dc80230f6e001415e87aa800b004402987b900ce00b43d9800501e6002c3da4023806e019c0088053009612cc01187ab0b5618b43dc87ad1b5a312c3d982d11441008e0088053057a1ee2008c7ad00221edc01187b509e612dc3dc856d000a019c023c3fb0301008e0118068806f13fc3c340238f72008c26887b2804700443db84fb0f7215b4002806700461ea401b8dab030100de1d084b28047019c00887b709f6122400287b906a20b5402e86550d2612cc1b687ab040a0ab424f40118d5a027c3dc400b89a608a2002c0230f6600142628319006e1edc6f0804d039a002c3da400580221ed402387b70f561eb425b84c50f7201ac168800507ea1602035c0230f6628843dc406987b21ee2023c0230f660c4c3dc40238046011c3db402398ae1ee2008c0110f6e008c3dc401180221ecc023c4c700cd00462628cd505a233dc3d587b9006e1edc114802d00221eec02985070f5a0fdc1984037899a019a005c00b008e1f52005c587008e1e4400580370f05011e26a804680cf005462b801e80c7125407c405f8eda0b2202ec4fd0b5e188433080f705aa0c1a02dc00111ed014e49387b10ade15fc48d8405120a00fc62b8db718aa249449184c509f60282025cae30096156c02d843b00ba02ac6b380eb00a6021202ec05d00b6027202ec55b08762b8c073838480b710ec05e805b0ab60e0c094405b817a10ec094838f09c90166284803080af15cc02740238a22008a029c3a519b900b6267805900b6017c02e8053005a10a2029c05700b2017402d805f084600040298463075e018c1a0804680c731e41de405380b6015c6f08e0f00a6018c176405d9b7a017202fc3c50585017602d8057009a39046ef846e80b3133c023805b00b2100c23c849b0932017463282ec80bb356424d405980b2015c2364059899e01640f486cf00ae01742a2819508c60d64023405983d239b46f08c7903d21154736805f00ce06546f0805b00ae315c08f814900b1019e267805700c711cc023405f83d20e5402b84630a82139a02ece6d1956030202dcde100ae37ac1d58b27009a016c1b383eb06720e3424b835b01ca086a02dc3ab190a133c2a64057835e010426a805708d2160a02bc4d5009a152402b86d1024211aa02bc4d5080e011a02ac5050b5500460088064809b3a2c063404b836206a425f80ed01510126000850310cd011e0008c550f45011600081071161010600087a2807f0004466403389fe073c0158033182500f613081d109920be201cc81b02162352018c4310d3a07c2014c387049900960e981cf1139007e00a801f000200940318c291b6e0fd4018840500520eec45e84fb1bba204a018c0010f2900a600088b4804f10146144025800222fa011c481033e0b1c6da402194b204c4377401f800222da00ac0011181004669e8546801b0d0c006819f11ed0036297800d00220b8c46a82d1074223ec0238507002a23ac3f8833111c1003647b800d074223ea006c8ef09f600544758343001a007c66782111a36054c67088b0803f0f1446a88e10862)) (q (ReplayFast.packedGroup 5 0x30a440d8037000a06bc1a080431846001c7364005835e000438c8357002605da001c01b002e30a4020842d004a00bc0008015000600140118aa7040e08040fa8beb179e1a845f0402381c2308c63c8043179e09cc5aa4005885a30a40008c03073e23dc0118aa7099e15340e58004804708342678c068007005c61480010e0600540208025005e006c22383ad09b2000c09f80290722008c338803b0326125c1594023985200546728023059d00be6148001005e0144475402f985200040d7802d003e0fe401888d4804b005c6148001002a00941fd83f911d600d446a4025802e30a400088ef03a600542658703004a23540178035835e00c638c835701ba0d040378358805f005c614801500360004475842d0062301c5e88447075a1364017800318f232b401486708063005c61480350029009600b8c29000223bc0e98015099601241f64017803600041fa8025098a005c202840700620134474803f1176236c0e982d91b5a18bc40a866100790136262800118ae007c02688dd009f237c00788c8809b162402688ed073e013c431404d809a0f6c469404d83a610b46c382d91b5a18bc3308819007b123c2ac820a806336dc00bc02507ea006c0008015002e010401e800b004623ec01884cf11ed00c61df839f00b200c468484e111e9008e00a84c50b120004267805b0ae6008c433403d802e005401284c507ea00d626b800111de01040058867003610b40e985890002007447d809b116223d40ea881a803b140c1f782b91c16375c18184c0802f005401284c50002100c46a800b002e23bc0e9801d10cd005e00d80010806235400581af002a009426283f50b1200b402d8007002e231c01a846f072e015a01ac46300e2004e0cb803c800f11e4016800111aa1c0c00182a9054e15cc07680a9002600d42cf8dc5000e0ffa01acd6701d6231c08882d300a5009601a8c55004a005400088ef0092132c02f803518aa0174000801511de132c00088eb0e0600940ec801b001610b45e98447075a136400182a9005201ec45881b511ea01345d8405d806a006c62a801f0116016c00088ef09f6074c02e88eb00bf100c46a83ed0015017600088ef09f60e7c07e800a80af219c027c26100f100d601a8c5500160fd400d8001002a015c458804f11d6102402f88c707320c9c40d404f80060004201804f000a167421f859f0026371202bc3f50036162400081ff00ae100c01688d511ee09c427f886680af000447d801b077e0fd44758409088e017c00288c702620e640188d090a0e0ccc03288f4809f06bc000804f056e1a84375403598aa00d400d800b085a10cc00080410806) (q (ReplayFast.packedGroup 4 0x15b400087930f42162c27d80070f2e10040c08010800f00043c9826905b20b343b7400598ae007c0028001000e1e843d28585001a1e12003c01f000a0004013800711ae23e40078db711e1001e0028027003e00046db800b000e10c4027400b8b0a23b40068862800f3154262856f000a009c00f8c2907ea00040e9800b001e0f3c00388d08017161461483f511be007443240078002146c2838020800b0004002879b000230a43ca84010f0a073c000879718520fd462b8db7062e01843ce4005985200040138407007e21840e7800111b630a41fa88ad04162052001c00110ce000400280030f450016000800711d6073c00987a3000a235400a881b0072025c00588c6801b133403b4007802600043d1800d00b6000c00a804b000e133447d88ef10ce0984019802b0a1223d2006c0010f46003446a800500050036000802d11de219c281881b0026042c20f84cb00290016000881b002a004c000800511de001e0e984cb05f623d400688c705aa0a6a002c00109d223ac00a8013078a001c1f382d10009001e00380138b160062003c00110ce073c0848013118e001c02a40138002219c0e781090017003447a84f90b56001e2fb8044800b0b8c46383990e0a219a001c0171852002c00b8003035e11b40128003005a007c00b802f0002) (ReplayFast.packedGroup 2 0x18db7000a30ac1fa8001000e1e7401388af11ba233c1348817011e082a003cc57000a074c00483d9098a30ac1fa856d0002001c0138c0d001a002c46f88d309460fb2006c03f115a077440a400b89f608fc45588c90b16011a003c00503a60f642628c2b07ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19552 : (runProg 6 (evenMask 217) (s19552,get4 s19552 0) p19552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h46 h64 h94 h96 h100 h107 h115
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u28 (R u26 (R u20 Z1396 20) 26) 28)
  have u32 := (R u28 (R u26 (R u20 Z1405 20) 26) 28)
  have u12 := (R u28 (R u26 (R u20 Z1408 20) 26) 28)
  have u60 := (R u28 (R u26 (R u20 Z1409 20) 26) 28)
  have u30 := (R u94 Z1500 94)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s19552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4892 u12 12) u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5851,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2280,Z7830,Z2280,Z2280⟩,Z3596⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5265 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1386,Z6815,Z1386,Z1386⟩,(R u121 (R u115 Z2544 115) 121),Z3833⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7040,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u62 Z2789 62),(R (R Z4362 u27 27) u60 60)⟩,⟨⟨(R u7 Z722 7),(R Z5702 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1997 7),Z7313,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3121 u92 92) u122 122),(R (R Z4748 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4992 u78 78) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),Z6715,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2339,Z3675⟩,⟨⟨(R u7 Z314 7),(R Z5307 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1584 96),Z6874,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2612 u118 118) u122 122),Z3884⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5565 u93 93),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1834,Z7066,Z1834,Z1834⟩,(R u115 Z2863 115),(R (R Z4506 u60 60) u100 100)⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5747,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z2052,Z7494,Z2052,Z2052⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4810 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5027 u60 60) u78 78) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),Z6746,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2437,Z3735⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5452 u27 27) u60 60) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1692 65),Z6895,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u115 Z2664 115),(R (R Z4042 u12 12) u60 60)⟩,⟨⟨Z579,(R Z5657 u100 100),Z579,Z579⟩,⟨Z1903,Z7125,Z1903,Z1903⟩,Z2914,(R (R Z4615 u60 60) u107 107)⟩,⟨⟨(R u65 Z849 65),Z5783,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2100 57),Z7544,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3385,(R (R (R Z4840 u12 12) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5215 u27 27) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1195 20),Z6785,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R (R Z2480 u46 46) u64 64),Z3780⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5479 u27 27) u60 60) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1746,Z6933,Z1746,Z1746⟩,Z2744,(R Z4242 u86 86)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5677 u100 100) u107 107),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1951,Z7207,Z1951,Z1951⟩,(R u121 Z2957 121),Z4692⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5815 u107 107),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2177,Z7627,Z2177,Z2177⟩,Z3472,(R (R Z4866 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4903 u12 12) u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z5860 u60 60),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R (R Z2289 u100 100) u107 107),Z3620⟩,⟨⟨Z247,(R (R Z5275 u60 60) u86 86),Z247,Z247⟩,⟨(R Z1390 u92 92),Z6836,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2560,Z3866⟩,⟨⟨Z440,(R (R Z5528 u93 93) u100 100),Z440,Z440⟩,⟨Z1822,Z7049,Z1822,Z1822⟩,Z2827,(R Z4392 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5708 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2013 71),Z7363,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4772 u12 12) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4998 u78 78) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,Z6726,Z1079,Z1079⟩,(R (R Z2346 u110 110) u125 125),Z3707⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5419 u27 27) u93 93) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1589 96),Z6879,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R u115 Z2645 115),(R (R Z3990 u12 12) u27 27)⟩,⟨⟨(R Z519 u27 27),(R Z5571 u93 93),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1838,Z7073,Z1838,Z1838⟩,(R u115 Z2868 115),Z4544⟩,⟨⟨(R u96 Z794 96),(R Z5754 u107 107),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z2064,Z7505,Z2064,Z2064⟩,Z3319,(R (R Z4815 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5038 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z6759,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2449 u107 107),Z3750⟩,⟨⟨(R u7 Z339 7),(R (R Z5464 u27 27) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1700 65),Z6899,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u20 Z2679 20),(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R Z593 u92 92),(R (R Z5663 u100 100) u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1919,Z7152,Z1919,Z1919⟩,(R Z2927 u118 118),(R Z4644 u60 60)⟩,⟨⟨(R u65 Z856 65),(R Z5788 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2119 121),Z7557,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3413,(R (R Z4846 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6794,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2498,Z3805⟩,⟨⟨Z386,(R Z5488 u27 27),Z386,Z386⟩,⟨Z1758,Z6939,Z1758,Z1758⟩,(R (R Z2766 u118 118) u125 125),(R Z4328 u27 27)⟩,⟨⟨Z654,(R Z5681 u100 100),Z654,Z654⟩,⟨(R (R Z1975 u110 110) u118 118),Z7273,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4730 u60 60)⟩,⟨⟨(R Z964 u84 84),(R Z5821 u60 60),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7723,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3503,(R (R Z4870 u12 12) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4935 u60 60) u78 78) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5871 u60 60),Z1023,Z1023⟩,Z2295,Z3647⟩,⟨⟨Z269,(R (R Z5290 u60 60) u86 86),Z269,Z269⟩,⟨(R Z1469 u30 30),Z6859,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2585 u58 58),Z3875⟩,⟨⟨Z481,(R Z5536 u93 93),Z481,Z481⟩,⟨Z1826,Z7055,Z1826,Z1826⟩,(R u115 Z2852 115),(R (R Z4416 u60 60) u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5715 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2021 71),Z7392,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3231,(R (R (R Z4782 u12 12) u60 60) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5006 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1101 u30 30),Z6734,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2407,Z3713⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5429 u27 27) u60 60) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6886,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R u115 Z2652 115),(R Z4012 u12 12)⟩,⟨⟨Z540,(R Z5576 u93 93),Z540,Z540⟩,⟨Z1876,Z7078,Z1876,Z1876⟩,Z2884,(R Z4584 u60 60)⟩,⟨⟨(R u96 Z804 96),Z5761,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z2077 u100 100),Z7510,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3351,(R (R Z4819 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5044 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),Z6767,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2453 u107 107),Z3759⟩,⟨⟨(R u7 Z343 7),(R Z5469 u27 27),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,(R u115 Z2694 115),(R Z4092 u78 78)⟩,⟨⟨(R Z598 u92 92),(R Z5668 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1924,Z7160,Z1924,Z1924⟩,(R u57 Z2940 57),Z4658⟩,⟨⟨(R u20 Z877 20),(R Z5796 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2136,Z7562,Z2136,Z2136⟩,Z3427,(R Z4852 u12 12)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5248 u86 86) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z6799,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,(R Z2505 u128 128),Z3824⟩,⟨⟨(R u1 Z398 1),(R Z5498 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1762 u100 100),Z6955,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2771 u125 125),(R (R Z4336 u27 27) u107 107)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5687 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1984 7),Z7295,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121),(R (R (R Z4737 u12 12) u78 78) u93 93)⟩,⟨⟨(R u20 Z976 20),(R Z5835 u60 60),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2210,Z7799,Z2210,Z2210⟩,Z3531,(R Z4876 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4963 u27 27) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z6375,Z1032,Z1032⟩,(R Z2320 u46 46),Z3661⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5299 u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1568,Z6865,Z1568,Z1568⟩,(R (R Z2607 u118 118) u122 122),Z3879⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5550 u93 93),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1830,Z7061,Z1830,Z1830⟩,(R u115 Z2856 115),(R Z4490 u100 100)⟩,⟨⟨Z758,(R Z5736 u60 60),Z758,Z758⟩,⟨Z2041,Z7461,Z2041,Z2041⟩,(R Z3235 u64 64),(R (R Z4805 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5019 u60 60) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z6741,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2429,Z3722⟩,⟨⟨(R u71 Z329 71),(R (R Z5446 u27 27) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1663 1),Z6890,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u115 Z2660 115),(R Z4022 u12 12)⟩,⟨⟨(R Z545 u107 107),(R (R Z5586 u60 60) u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1898,Z7100,Z1898,Z1898⟩,(R Z2902 u64 64),(R Z4600 u107 107)⟩,⟨⟨(R u65 Z840 65),Z5773,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,Z7519,Z2083,Z2083⟩,Z3373,(R (R (R Z4824 u12 12) u60 60) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5052 u60 60) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),Z6775,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2472,Z3763⟩,⟨⟨(R u71 Z363 71),(R (R Z5473 u27 27) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1726,Z6927,Z1726,Z1726⟩,Z2719,(R (R Z4114 u60 60) u78 78)⟩,⟨⟨Z623,(R (R Z5672 u100 100) u107 107),Z623,Z623⟩,⟨Z1937,Z7169,Z1937,Z1937⟩,(R u57 Z2946 57),Z4680⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5804 u107 107),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z2160 u58 58),Z7607,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3456,(R Z4860 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5255 u86 86) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1379,Z6803,Z1379,Z1379⟩,(R u121 (R u115 Z2535 115) 121),Z3828⟩,⟨⟨(R u65 Z421 65),(R Z5507 u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1787,Z7012,Z1787,Z1787⟩,(R u62 Z2781 62),(R Z4344 u27 27)⟩,⟨⟨(R u7 Z713 7),(R Z5694 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1992 7),Z7302,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3105,(R (R (R Z4742 u12 12) u78 78) u107 107)⟩,⟨⟨(R u20 Z980 20),(R Z5841 u60 60),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2244,Z7813,Z2244,Z2244⟩,Z3568,(R Z4886 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4893 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z5852 u60 60),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2281,Z7843,Z2281,Z2281⟩,Z3610⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5266 u60 60) u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1387,Z6816,Z1387,Z1387⟩,(R u121 (R u115 Z2548 115) 121),Z3837⟩,⟨⟨(R u65 Z430 65),(R (R Z5524 u93 93) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1819,Z7042,Z1819,Z1819⟩,(R u62 Z2790 62),(R (R Z4364 u27 27) u60 60)⟩,⟨⟨(R u7 Z723 7),(R (R Z5703 u60 60) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2007 71),Z7340,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z4749 u12 12) u60 60) u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z6716,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R (R Z2342 u110 110) u125 125),Z3689⟩,⟨⟨(R u7 Z316 7),(R (R Z5308 u60 60) u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 Z1585 96),Z6875,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u115 Z2640 115),Z3885⟩,⟨⟨(R Z515 u12 12),(R Z5566 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1835,Z7068,Z1835,Z1835⟩,(R u115 Z2864 115),(R (R Z4508 u60 60) u100 100)⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5748 u60 60),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z2053,Z7496,Z2053,Z2053⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4811 u12 12) u27 27) u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5029 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),Z6748,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2441,Z3737⟩,⟨⟨Z334,(R Z5460 u27 27),Z334,Z334⟩,⟨(R u65 Z1694 65),Z6896,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u115 Z2665 115),(R (R Z4044 u12 12) u60 60)⟩,⟨⟨Z581,(R Z5659 u100 100),Z581,Z581⟩,⟨Z1905,Z7138,Z1905,Z1905⟩,Z2923,(R (R Z4616 u60 60) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z5784 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2102 57),Z7547,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3386,(R (R Z4841 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5216 u27 27) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z1217 96),Z6786,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2485,Z3782⟩,⟨⟨(R u71 Z368 71),(R Z5482 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1755,Z6934,Z1755,Z1755⟩,Z2757,(R (R Z4248 u60 60) u86 86)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5678 u60 60) u100 100) u107 107),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7210,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2961 121),Z4712⟩,⟨⟨(R (R Z943 u27 27) u51 51),(R (R Z5816 u60 60) u107 107),(R (R Z943 u27 27) u51 51),(R (R Z943 u27 27) u51 51)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7630,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3473,(R Z4867 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z989 20),Z5861,(R u20 Z989 20),(R u20 Z989 20)⟩,(R (R Z2290 u100 100) u107 107),Z3642⟩,⟨⟨Z264,(R (R Z5279 u86 86) u107 107),Z264,Z264⟩,⟨(R Z1391 u92 92),Z6856,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2581 u58 58),Z3868⟩,⟨⟨(R u26 Z459 26),(R (R Z5529 u93 93) u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1823,Z7050,Z1823,Z1823⟩,(R Z2846 u51 51),(R Z4400 u93 93)⟩,⟨⟨(R u71 Z740 71),Z5710,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2016 71),Z7366,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4774 u12 12) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4999 u78 78) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z6731,Z1082,Z1082⟩,Z2401,Z3708⟩,⟨⟨(R u71 Z320 71),(R (R Z5421 u27 27) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1598,Z6881,Z1598,Z1598⟩,(R u115 Z2646 115),(R (R Z3992 u12 12) u27 27)⟩,⟨⟨Z522,(R Z5573 u93 93),Z522,Z522⟩,⟨Z1844,Z7074,Z1844,Z1844⟩,(R u115 Z2869 115),Z4562⟩,⟨⟨(R u96 Z801 96),(R Z5755 u107 107),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z2070,Z7506,Z2070,Z2070⟩,Z3321,(R (R Z4816 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5040 u60 60) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z6764,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2450 u107 107),Z3754⟩,⟨⟨(R u7 Z340 7),(R Z5465 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1701 65),Z6900,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u20 Z2682 20),(R (R Z4062 u27 27) u78 78)⟩,⟨⟨(R Z595 u92 92),(R Z5664 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1920,Z7155,Z1920,Z1920⟩,(R (R Z2928 u118 118) u128 128),Z4646⟩,⟨⟨Z859,(R Z5790 u107 107),Z859,Z859⟩,⟨(R u121 Z2126 121),Z7558,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3415,(R (R (R Z4847 u12 12) u60 60) u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5229 u86 86) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1276 121),Z6795,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2501 u110 110) u128 128),Z3806⟩,⟨⟨Z387,(R (R Z5492 u27 27) u60 60),Z387,Z387⟩,⟨(R Z1759 u100 100),Z6941,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2767 u118 118) u125 125),(R Z4330 u27 27)⟩,⟨⟨Z657,(R Z5683 u100 100),Z657,Z657⟩,⟨(R (R Z1976 u110 110) u118 118),Z7287,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3030 57),(R Z4732 u60 60)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z5825,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z2194,Z7727,Z2194,Z2194⟩,Z3509,(R (R Z4873 u12 12) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4954 u27 27) u78 78) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1024,(R Z5872 u60 60),Z1024,Z1024⟩,Z2310,Z3649⟩,⟨⟨Z271,(R Z5292 u86 86),Z271,Z271⟩,⟨(R Z1470 u30 30),Z6860,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2586 u58 58),Z3876⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5540 u60 60) u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1827,Z7056,Z1827,Z1827⟩,Z2853,(R Z4474 u100 100)⟩,⟨⟨(R u71 Z748 71),(R (R Z5723 u60 60) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2022 71),Z7393,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3232 u64 64),(R (R (R Z4799 u12 12) u27 27) u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z5010 u60 60) u78 78),Z35,Z35⟩,⟨(R Z1102 u30 30),Z6737,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2413,Z3715⟩,⟨⟨(R u71 Z325 71),(R (R Z5443 u27 27) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1640 96),Z6887,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u115 Z2655 115),(R (R Z4014 u12 12) u107 107)⟩,⟨⟨(R Z541 u107 107),(R (R Z5582 u60 60) u93 93),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1879,Z7084,Z1879,Z1879⟩,Z2888,Z4586⟩,⟨⟨(R Z806 u78 78),Z5768,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z2079 u100 100),Z7515,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3353,(R (R Z4820 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5045 u60 60) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),Z6768,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2454,Z3760⟩,⟨⟨(R u7 Z344 7),(R Z5470 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1723,Z6923,Z1723,Z1723⟩,(R u115 Z2697 115),(R Z4100 u78 78)⟩,⟨⟨Z599,(R Z5669 u100 100),Z599,Z599⟩,⟨Z1925,Z7161,Z1925,Z1925⟩,(R u57 Z2942 57),(R Z4666 u60 60)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5799 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z2145,Z7564,Z2145,Z2145⟩,Z3430,(R Z4856 u12 12)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5249 u86 86) u100 100) u107 107),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z6800,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,(R (R Z2506 u110 110) u128 128),Z3825⟩,⟨⟨(R u1 Z404 1),(R Z5503 u27 27),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1764 u100 100),Z6957,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u62 Z2774 62),(R Z4338 u27 27)⟩,⟨⟨Z705,(R Z5689 u100 100),Z705,Z705⟩,⟨(R u7 Z1986 7),Z7298,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u115 Z3055 115) 121),(R (R (R Z4739 u12 12) u78 78) u100 100)⟩,⟨⟨(R u20 Z977 20),Z5836,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2212,Z7801,Z2212,Z2212⟩,Z3534,(R Z4877 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4964 u27 27) u60 60) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z6383,Z1044,Z1044⟩,Z2332,Z3663⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5300 u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1574 u27 27) u32 32),Z6866,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R (R Z2608 u118 118) u122 122),Z3880⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5552 u93 93) u107 107),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1831,Z7063,Z1831,Z1831⟩,Z2859,(R Z4492 u100 100)⟩,⟨⟨Z762,Z5739,Z762,Z762⟩,⟨Z2042,Z7463,Z2042,Z2042⟩,Z3254,(R (R Z4806 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5020 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),Z6742,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2430,Z3727⟩,⟨⟨(R u71 Z330 71),(R (R Z5447 u27 27) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1666 1),Z6892,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u115 Z2661 115),(R Z4028 u12 12)⟩,⟨⟨Z574,(R Z5653 u100 100),Z574,Z574⟩,⟨Z1899,Z7111,Z1899,Z1899⟩,(R Z2904 u64 64),(R Z4610 u107 107)⟩,⟨⟨(R u65 Z843 65),Z5776,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2086 57),Z7520,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375,(R (R Z4825 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5054 u60 60) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z6777,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2475 u46 46) u64 64),Z3775⟩,⟨⟨(R u71 Z364 71),(R (R Z5474 u27 27) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1729,Z6928,Z1729,Z1729⟩,Z2735,(R (R Z4116 u60 60) u78 78)⟩,⟨⟨Z625,(R (R Z5673 u100 100) u107 107),Z625,Z625⟩,⟨(R Z1945 u46 46),Z7170,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u57 Z2948 57) u58 58),Z4682⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5805 u60 60) u107 107),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7613,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3469,(R Z4862 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5256 u60 60) u86 86) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1381,Z6804,Z1381,Z1381⟩,(R u121 Z2538 121),Z3829⟩,⟨⟨(R u65 Z422 65),(R (R Z5508 u27 27) u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1788 u51 51),Z7037,(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R u62 Z2783 62),(R Z4346 u27 27)⟩,⟨⟨(R u7 Z714 7),(R Z5695 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1993 7),Z7303,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3118 u122 122) u128 128),(R (R Z4743 u12 12) u78 78)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z5842,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z2247,Z7823,Z2247,Z2247⟩,Z3570,(R (R Z4887 u12 12) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4899 u12 12) u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z986 20),Z5857,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2284,Z7844,Z2284,Z2284⟩,Z3611⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5271 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1388 u92 92),Z6834,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u121 Z2550 121),Z3854⟩,⟨⟨(R u65 Z431 65),(R (R Z5525 u93 93) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1820,Z7046,Z1820,Z1820⟩,(R u62 Z2792 62),(R Z4368 u27 27)⟩,⟨⟨(R u71 Z733 71),(R (R Z5705 u60 60) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2010 71),Z7346,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4769 u12 12) u27 27) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4995 u78 78) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z6723,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R (R Z2344 u110 110) u125 125),Z3691⟩,⟨⟨(R u7 Z317 7),(R (R Z5310 u60 60) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1586 96),Z6876,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u115 Z2643 115),(R (R Z3974 u12 12) u78 78)⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5569 u93 93),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1836,Z7069,Z1836,Z1836⟩,Z2865,Z4532⟩,⟨⟨(R u96 Z790 96),(R Z5750 u60 60),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z2055,Z7498,Z2055,Z2055⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4812 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5035 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),Z6756,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2443,Z3738⟩,⟨⟨(R u7 Z336 7),(R Z5461 u27 27),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1695 65),Z6897,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2666,(R Z4046 u12 12)⟩,⟨⟨Z585,(R Z5660 u100 100),Z585,Z585⟩,⟨Z1911,Z7143,Z1911,Z1911⟩,(R (R Z2925 u118 118) u128 128),(R Z4618 u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z5786 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2115 121),Z7548,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3388,(R (R Z4842 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5219 u27 27) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z1228 96),Z6788,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2487,Z3783⟩,⟨⟨(R u71 Z369 71),(R Z5485 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1756,Z6937,Z1756,Z1756⟩,Z2761,(R (R Z4316 u27 27) u93 93)⟩,⟨⟨(R Z651 u93 93),(R (R Z5679 u100 100) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1973 u118 118),Z7265,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2962 121),(R Z4716 u60 60)⟩,⟨⟨(R u115 Z958 115),Z5817,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7639,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3500,(R (R Z4868 u12 12) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4931 u78 78) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z5862 u60 60),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R (R Z2292 u100 100) u107 107),Z3644⟩,⟨⟨Z267,(R (R Z5282 u86 86) u107 107),Z267,Z267⟩,⟨(R Z1392 u92 92),Z6857,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2582 u58 58),Z3873⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5530 u60 60) u93 93) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1824,Z7051,Z1824,Z1824⟩,(R Z2848 u51 51),(R Z4408 u93 93)⟩,⟨⟨(R u71 Z742 71),Z5711,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2018 71),Z7379,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z4778 u12 12) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5000 u60 60) u78 78) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z6732,Z1088,Z1088⟩,Z2402,Z3710⟩,⟨⟨(R u71 Z321 71),(R (R Z5424 u27 27) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1605 u93 93),Z6884,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u115 Z2648 115),(R (R Z3996 u12 12) u93 93)⟩,⟨⟨Z525,(R Z5574 u93 93),Z525,Z525⟩,⟨Z1871,Z7075,Z1871,Z1871⟩,Z2875,Z4576⟩,⟨⟨Z802,(R Z5757 u107 107),Z802,Z802⟩,⟨Z2071,Z7507,Z2071,Z2071⟩,Z3328,(R (R (R Z4817 u12 12) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5041 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z6765,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2451,Z3756⟩,⟨⟨(R u7 Z341 7),(R Z5466 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1703 65),Z6918,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u20 Z2685 20),(R (R Z4064 u27 27) u78 78)⟩,⟨⟨(R Z596 u92 92),(R Z5665 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1921,Z7156,Z1921,Z1921⟩,(R (R Z2930 u118 118) u128 128),Z4650⟩,⟨⟨Z864,(R Z5793 u107 107),Z864,Z864⟩,⟨(R u121 Z2128 121),Z7559,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3422,(R (R Z4848 u12 12) u100 100)⟩⟩,⟨⟨⟨Z178,(R (R Z5232 u86 86) u93 93),Z178,Z178⟩,⟨(R u121 Z1277 121),Z6797,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2503 u110 110) u128 128),Z3809⟩,⟨⟨(R u1 Z389 1),(R Z5496 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1760 u100 100),Z6942,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2769 u118 118) u125 125),(R Z4332 u27 27)⟩,⟨⟨Z663,(R (R Z5685 u60 60) u100 100),Z663,Z663⟩,⟨Z1977,Z7293,Z1977,Z1977⟩,(R u121 Z3045 121),(R (R (R Z4734 u12 12) u78 78) u86 86)⟩,⟨⟨(R u20 Z973 20),(R Z5826 u60 60),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2198,Z7730,Z2198,Z2198⟩,Z3519,(R (R (R Z4874 u12 12) u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4959 u27 27) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,Z5975,Z1025,Z1025⟩,(R Z2316 u46 46),Z3651⟩,⟨⟨Z286,(R Z5295 u86 86),Z286,Z286⟩,⟨(R Z1472 u30 30),Z6861,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2589,Z3877⟩,⟨⟨(R Z488 u78 78),(R Z5544 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1828,Z7059,Z1828,Z1828⟩,Z2854,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z749 71),Z5726,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2023 71),Z7398,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3233 u64 64),(R (R (R Z4801 u12 12) u27 27) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5014 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z6739,Z1129,Z1129⟩,Z2423,Z3716⟩,⟨⟨(R u71 Z326 71),(R (R Z5444 u27 27) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6888,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R u115 Z2657 115),(R (R Z4016 u12 12) u107 107)⟩,⟨⟨(R Z543 u107 107),(R Z5583 u93 93),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1893,Z7088,Z1893,Z1893⟩,(R Z2899 u64 64),(R Z4590 u107 107)⟩,⟨⟨Z811,Z5770,Z811,Z811⟩,⟨(R Z2081 u100 100),Z7516,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3355,(R (R Z4822 u12 12) u93 93)⟩⟩,⟨⟨⟨Z87,(R Z5046 u78 78),Z87,Z87⟩,⟨(R u71 Z1171 71),Z6770,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2461,Z3761⟩,⟨⟨(R u71 Z361 71),(R (R Z5471 u27 27) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1724,Z6924,Z1724,Z1724⟩,Z2703,(R Z4108 u78 78)⟩,⟨⟨Z609,(R (R Z5670 u60 60) u100 100),Z609,Z609⟩,⟨Z1928,Z7167,Z1928,Z1928⟩,(R u57 Z2943 57),(R Z4668 u60 60)⟩,⟨⟨(R u26 Z882 26),(R (R Z5800 u60 60) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7585,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3443,(R (R Z4857 u12 12) u60 60)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5251 u86 86) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z6801,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,Z2507,Z3826⟩,⟨⟨(R u65 Z415 65),(R (R Z5504 u27 27) u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1765,Z6978,Z1765,Z1765⟩,(R u62 Z2777 62),(R Z4340 u27 27)⟩,⟨⟨(R u7 Z707 7),(R (R Z5691 u60 60) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1987 7),Z7299,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3057 121),(R (R Z4740 u12 12) u78 78)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R Z5837 u60 60),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2242,Z7808,Z2242,Z2242⟩,Z3563,(R (R Z4881 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4978 u78 78) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,Z6395,Z1049,Z1049⟩,Z2334,Z3665⟩,⟨⟨(R u7 Z304 7),(R (R Z5301 u60 60) u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1578 u27 27) u32 32),Z6867,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,(R Z2610 u122 122),Z3881⟩,⟨⟨Z493,(R (R (R Z5557 u60 60) u93 93) u107 107),Z493,Z493⟩,⟨Z1832,Z7064,Z1832,Z1832⟩,Z2860,(R Z4500 u100 100)⟩,⟨⟨(R Z780 u12 12),Z5740,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2044,Z7469,Z2044,Z2044⟩,Z3256,(R (R Z4807 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5021 u78 78) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),Z6744,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2431,Z3729⟩,⟨⟨(R u71 Z331 71),(R (R Z5448 u27 27) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1672 1),Z6893,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u115 Z2662 115),(R Z4036 u12 12)⟩,⟨⟨Z576,(R (R Z5654 u100 100) u107 107),Z576,Z576⟩,⟨Z1900,Z7121,Z1900,Z1900⟩,Z2910,(R (R Z4613 u60 60) u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5777 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),Z7539,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382,(R (R Z4838 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5056 u60 60) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z6779,Z1182,Z1182⟩,(R (R Z2477 u46 46) u64 64),Z3776⟩,⟨⟨(R u71 Z365 71),(R (R Z5475 u27 27) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1743,Z6929,Z1743,Z1743⟩,Z2740,(R Z4118 u78 78)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5674 u100 100) u107 107),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1948 u46 46),Z7181,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2955 121),Z4684⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5812 u60 60) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2164,Z7615,Z2164,Z2164⟩,Z3470,(R Z4864 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5262 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1384,Z6807,Z1384,Z1384⟩,(R u121 Z2541 121),Z3830⟩,⟨⟨(R u65 Z424 65),(R (R Z5521 u93 93) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1790 u51 51),Z7038,(R Z1790 u51 51),(R Z1790 u51 51)⟩,(R u62 Z2786 62),(R Z4348 u27 27)⟩,⟨⟨(R u7 Z716 7),(R (R Z5696 u60 60) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1995 7),Z7307,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z4745 u12 12) u78 78)⟩,⟨⟨(R u20 Z982 20),(R Z5848 u60 60),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2253,Z7825,Z2253,Z2253⟩,Z3589,(R Z4888 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4901 u12 12) u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z5858 u60 60),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z2287,Z7849,Z2287,Z2287⟩,Z3613⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5274 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1389 u92 92),Z6835,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u121 Z2551 121),Z3861⟩,⟨⟨Z436,(R (R Z5526 u93 93) u100 100),Z436,Z436⟩,⟨Z1821,Z7047,Z1821,Z1821⟩,Z2825,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R Z5707 u60 60) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2012 71),Z7349,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4770 u12 12) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4996 u78 78) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,Z6725,Z1077,Z1077⟩,(R (R Z2345 u110 110) u125 125),Z3696⟩,⟨⟨(R u71 Z318 71),(R (R Z5312 u60 60) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1588 96),Z6878,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u115 Z2644 115),(R (R Z3976 u12 12) u78 78)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5570 u60 60) u93 93),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1837,Z7070,Z1837,Z1837⟩,Z2866,Z4540⟩,⟨⟨Z791,(R Z5753 u107 107),Z791,Z791⟩,⟨Z2058,Z7499,Z2058,Z2058⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z4814 u12 12) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5036 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),Z6757,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2448 u107 107),Z3741⟩,⟨⟨(R u7 Z338 7),(R (R Z5462 u27 27) u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1698 65),Z6898,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2678,(R Z4048 u12 12)⟩,⟨⟨Z590,(R (R Z5661 u60 60) u100 100),Z590,Z590⟩,⟨Z1914,Z7145,Z1914,Z1914⟩,(R (R Z2926 u118 118) u128 128),(R Z4642 u60 60)⟩,⟨⟨(R u65 Z854 65),Z5787,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2117 121),Z7550,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3390,(R (R Z4843 u12 12) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5220 u27 27) u60 60) u86 86),Z141,Z141⟩,⟨(R (R Z1231 u84 84) u86 86),Z6793,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z2489,Z3801⟩,⟨⟨(R u71 Z370 71),(R (R Z5486 u27 27) u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1757,Z6938,Z1757,Z1757⟩,Z2764,(R (R Z4322 u27 27) u100 100)⟩,⟨⟨Z653,(R Z5680 u100 100),Z653,Z653⟩,⟨(R (R Z1974 u110 110) u118 118),Z7267,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2963 121),(R Z4724 u60 60)⟩,⟨⟨(R u115 Z961 115),Z5820,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7714,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3501,(R (R Z4869 u12 12) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4934 u78 78) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z993 20),(R Z5869 u60 60),(R u20 Z993 20),(R u20 Z993 20)⟩,(R (R Z2293 u100 100) u107 107),Z3645⟩,⟨⟨Z268,(R (R (R Z5283 u60 60) u86 86) u107 107),Z268,Z268⟩,⟨Z1461,Z6858,Z1461,Z1461⟩,(R Z2584 u58 58),Z3874⟩,⟨⟨Z470,(R (R Z5531 u93 93) u100 100),Z470,Z470⟩,⟨Z1825,Z7054,Z1825,Z1825⟩,(R Z2850 u51 51),(R (R Z4414 u60 60) u93 93)⟩,⟨⟨(R u71 Z745 71),Z5714,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2019 71),Z7381,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3211,(R (R Z4781 u12 12) u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5001 u78 78) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),Z6733,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2404,Z3712⟩,⟨⟨(R u71 Z322 71),(R (R Z5425 u27 27) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6885,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R u115 Z2649 115),(R (R Z4002 u12 12) u100 100)⟩,⟨⟨Z531,(R (R Z5575 u60 60) u93 93),Z531,Z531⟩,⟨Z1873,Z7077,Z1873,Z1873⟩,Z2878,Z4578⟩,⟨⟨(R u96 Z803 96),(R (R Z5759 u60 60) u107 107),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2076,Z7508,Z2076,Z2076⟩,Z3335,(R (R Z4818 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5043 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),Z6766,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2452 u107 107),Z3758⟩,⟨⟨(R u7 Z342 7),(R Z5467 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1704 65),Z6919,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u115 Z2693 115),(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R Z597 u92 92),(R Z5666 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1923,Z7159,Z1923,Z1923⟩,(R u57 Z2939 57),Z4652⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5794 u60 60) u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z2131 u107 107),Z7561,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3425,(R Z4849 u12 12)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5233 u60 60) u86 86) u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6798,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R Z2504 u110 110) u128 128),Z3823⟩,⟨⟨(R u1 Z392 1),(R (R Z5497 u27 27) u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1761 u100 100),Z6953,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4334 u27 27) u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5686 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1981 7),Z7294,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 (R u115 Z3046 115) 121),(R (R (R Z4736 u12 12) u27 27) u78 78)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R Z5833 u60 60),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2207,Z7798,Z2207,Z2207⟩,Z3528,(R (R Z4875 u12 12) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4960 u27 27) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1028,Z6115,Z1028,Z1028⟩,(R Z2318 u46 46),Z3653⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5296 u60 60) u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1553,Z6864,Z1553,Z1553⟩,Z2602,Z3878⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5549 u60 60) u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1829,Z7060,Z1829,Z1829⟩,Z2855,(R Z4486 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5730 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2030,Z7409,Z2030,Z2030⟩,(R Z3234 u64 64),(R (R Z4803 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5015 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z6740,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2426,Z3718⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5445 u27 27) u100 100) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6889,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R u115 Z2658 115),(R Z4020 u12 12)⟩,⟨⟨(R Z544 u107 107),(R (R Z5584 u60 60) u93 93),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1897,Z7092,Z1897,Z1897⟩,(R Z2900 u64 64),(R Z4594 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5772 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2082 u100 100),Z7518,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3359,(R (R Z4823 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5051 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z6772,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2463,Z3762⟩,⟨⟨(R u71 Z362 71),(R Z5472 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1725,Z6925,Z1725,Z1725⟩,(R (R Z2718 u84 84) u100 100),(R Z4112 u78 78)⟩,⟨⟨Z621,(R Z5671 u100 100),Z621,Z621⟩,⟨Z1931,Z7168,Z1931,Z1931⟩,(R u57 Z2945 57),Z4670⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5801 u107 107),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7605,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3447,(R (R Z4859 u12 12) u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5252 u86 86) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1378,Z6802,Z1378,Z1378⟩,(R u57 Z2512 57),Z3827⟩,⟨⟨(R u65 Z418 65),(R (R Z5506 u27 27) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1770,Z6988,Z1770,Z1770⟩,(R u62 Z2780 62),(R Z4342 u27 27)⟩,⟨⟨(R u7 Z710 7),(R Z5692 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1990 7),Z7300,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 (R u115 Z3059 115) 121),(R (R Z4741 u12 12) u78 78)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z5840,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2243,Z7810,Z2243,Z2243⟩,Z3566,(R Z4882 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4991 u78 78) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6713,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2336,Z3670⟩,⟨⟨(R u7 Z305 7),(R Z5302 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1579 u27 27),Z6869,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R (R Z2611 u118 118) u122 122),Z3882⟩,⟨⟨Z506,(R (R Z5564 u60 60) u93 93),Z506,Z506⟩,⟨Z1833,Z7065,Z1833,Z1833⟩,(R u115 Z2862 115),(R Z4502 u100 100)⟩,⟨⟨(R Z782 u32 32),(R Z5741 u60 60),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2047,Z7490,Z2047,Z2047⟩,Z3257,(R (R Z4809 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5022 u78 78) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),Z6745,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2435,Z3733⟩,⟨⟨(R u71 Z332 71),(R (R Z5451 u27 27) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1689 65),Z6894,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u115 Z2663 115),(R Z4038 u12 12)⟩,⟨⟨Z577,(R Z5655 u100 100),Z577,Z577⟩,⟨Z1902,Z7124,Z1902,Z1902⟩,Z2911,(R (R Z4614 u60 60) u107 107)⟩,⟨⟨(R u65 Z847 65),Z5778,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2095 57),Z7541,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384,(R (R Z4839 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5210 u27 27) u86 86) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z1194 20),Z6780,(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R (R Z2478 u46 46) u64 64),Z3778⟩,⟨⟨(R u71 Z366 71),(R (R Z5478 u27 27) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1744,Z6932,Z1744,Z1744⟩,Z2741,(R (R Z4196 u27 27) u86 86)⟩,⟨⟨(R Z647 u78 78),(R (R Z5676 u100 100) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1950 u46 46),Z7184,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2956 121),(R Z4688 u60 60)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5814 u60 60) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2171,Z7624,Z2171,Z2171⟩,Z3471,(R Z4865 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5264 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1385,Z6813,Z1385,Z1385⟩,(R u121 Z2542 121),Z3831⟩,⟨⟨(R u65 Z427 65),(R (R Z5522 u93 93) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1791 u51 51),Z7039,(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R u62 Z2787 62),(R Z4356 u27 27)⟩,⟨⟨(R u7 Z719 7),(R Z5697 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1996 7),Z7309,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4747 u12 12) u78 78)⟩,⟨⟨(R u20 Z983 20),(R Z5850 u60 60),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z2268 u12 12) u60 60),Z7828,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3591,(R Z4891 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19552 ok19552)
