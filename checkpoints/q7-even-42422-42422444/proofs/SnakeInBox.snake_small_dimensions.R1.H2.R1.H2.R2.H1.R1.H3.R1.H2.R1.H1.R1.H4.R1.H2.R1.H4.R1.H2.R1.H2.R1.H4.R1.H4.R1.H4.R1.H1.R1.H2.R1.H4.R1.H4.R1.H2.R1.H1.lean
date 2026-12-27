import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s41357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 7969903243938975268876) (lf 90117)) (node (lf 10805829783) (lf 123154631229498) (lf 10805829783) (lf 10805829783)) (node (lf 1630405) (lf 100061329932316) (lf 1630405) (lf 1630405)) (node (lf 61029808136231) (lf 1026932871938015290) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10268844169) (lf 3408231) (lf 7969714098252183502870) (lf 10268844169)) (node (lf 127005875364007) (lf 1035947770391609434) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 954863187835650102) (lf 7449862223) (lf 7449862223)) (node (lf 7315693645) (lf 1053958868151484500) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456905) (lf 918817891967762443) (lf 8781559994178788212768) (lf 11879456905)) (node (lf 11879702697) (lf 83566776254488) (lf 11879702697) (lf 11879702697)) (node (lf 52232775721031) (lf 1117024660258488432) (lf 52232775721031) (lf 52232775721031)) (node (lf 135255098540210) (lf 8855464099248444571744) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48930482233367) (lf 126455112318987) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819292319) (lf 8043735262827291246616) (lf 12819292319) (lf 12819292319)) (node (lf 105784551419033653416149022) (lf 1144042956669141036) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 7453367386077380771848) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3293511) (lf 8191029990041315360788) (lf 1597573)) (node (lf 10625756950164884619280) (lf 1053954472319729740) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1777801) (lf 116554004594716) (lf 1777801) (lf 1777801)) (node (lf 135805726941351) (lf 1144034160575987770) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 7305703369191469744150) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 1053965465221333003) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192721) (lf 126455112319034) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090855) (lf 8634112170965712289876) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161191059) (lf 1080947482513244184) (lf 7453250308979743342630) (lf 14161191059)) (node (lf 417829) (lf 1008898685709058072) (lf 417829) (lf 417829)) (node (lf 66526963769431) (lf 116553870164012) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783927) (lf 9150666049822886068324) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307817394327) (lf 112159514787884) (lf 119307817394327) (lf 119307817394327)) (node (lf 6644359235) (lf 8265123213309972791320) (lf 6644359235) (lf 6644359235)) (node (lf 1144036915530023070) (lf 8486421108292781178934) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195163) (lf 6272559594774731063308) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 8781370836397368541204) (lf 1409392645)) (node (lf 11476967587) (lf 1053958868151468043) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 1026943867054456860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040037) (lf 8265096220299510841420) (lf 2040037) (lf 2040037))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 6051252716781923729434) (lf 81605370723245044590002182)) (node (lf 59926403964941) (lf 1117018060974129252) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206673) (lf 1053958872312397908) (lf 15101206673) (lf 15101206673)) (node (lf 8855513644349823500462) (lf 1035951066443415638) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108257235091) (lf 9328836636) (lf 7453340383171314171946) (lf 117108257235091)) (node (lf 135802505322663) (lf 1053925882802307096) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930329) (lf 1144026463994478636) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529086) (lf 972858891627593748) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 32437673615379) (lf 139646432804875) (lf 32437673615379) (lf 32437673615379)) (node (lf 11953868503918561476612) (lf 8634112137980363456536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013431976446263456) (lf 1053942375477067830) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227943) (lf 6051225687487578062860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3539291) (lf 7453340371076686266388) (lf 73735)) (node (lf 125355399856260) (lf 126452897726550) (lf 125355399856260) (lf 125355399856260)) (node (lf 114362968260804) (lf 1144050653250650140) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411962059) (lf 8634103159368411021388) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 3506559) (lf 8191246166121964421146) (lf 1187857)) (node (lf 7449600047) (lf 1080992562758418538) (lf 7449600047) (lf 7449600047)) (node (lf 981901281160872082) (lf 1053965469382164576) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007735) (lf 8412724223781565628506) (lf 1007735) (lf 1007735))) (node (node (lf 84023517546408279848181766) (lf 100066832859147) (lf 7674755366246876266558) (lf 84023517546408279848181766)) (node (lf 11585104751532957909034) (lf 918817891968040984) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122060489244826) (lf 1117012562409111596) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260675) (lf 5903633718300100444168) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635348) (lf 1026920779927552054) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182341) (lf 128654135607324) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 8486529194683838267446) (lf 15772442819) (lf 15772442819)) (node (lf 3260721) (lf 6272640659568023879692) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286727) (lf 3277119) (lf 8191327223218675843084) (lf 286727)) (node (lf 12819095707) (lf 131948912001035) (lf 12819095707) (lf 12819095707)) (node (lf 1777863) (lf 1053942375476805660) (lf 1777863) (lf 1777863)) (node (lf 16040911075) (lf 1008922871206674490) (lf 16040911075) (lf 16040911075))) (node (node (lf 106507) (lf 3391851) (lf 8781388851895389683734) (lf 106507)) (node (lf 8486322024707295297670) (lf 1117012563415990362) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 1026920781873709110) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929895) (lf 8412697198885266473044) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027202705) (lf 83571944112152) (lf 7453277329477995986980) (lf 14027202705)) (node (lf 132503030800529) (lf 1035911484024258584) (lf 132503030800529) (lf 132503030800529)) (node (lf 47834326425623) (lf 918834384642424876) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 8855473106447699329120) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 131952670728304) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551833775) (lf 8634031073187070640152) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195727) (lf 918834384642457654) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 7674755336560062316552) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3244363) (lf 7010456383720266088468) (lf 1204363)) (node (lf 15100813471) (lf 1117004867103031372) (lf 15100813471) (lf 15100813471)) (node (lf 99739700883462732043010058) (lf 1035944469373550620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16711999717) (lf 1117015860944044090) (lf 16711999717) (lf 16711999717))) (node (node (lf 79174300680324) (lf 3506545) (lf 8781505945485701529622) (lf 79174300680324)) (node (lf 90068884478223274941366282) (lf 1117015861950873696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448525) (lf 139649252048954) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735783) (lf 8855491114249139077204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 1143997877296545816) (lf 8191210143922015158310) (lf 12013756563)) (node (lf 1499191) (lf 1080956279747117080) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 125351036928044) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147481) (lf 9150666050922397696102) (lf 8121147481) (lf 8121147481))) (node (node (lf 119307280490633) (lf 123151745122315) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161584323) (lf 9150566928849641881624) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 9371864823832450269238) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 7305577262904345001996) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 7010501419716539875348) (lf 4630814725)) (node (lf 12013854883) (lf 1117009264881107028) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478159274122) (lf 1117015860944044060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081577) (lf 9150539935839179931724) (lf 16712081577) (lf 16712081577))) (node (node (lf 1433745) (lf 3375485) (lf 7453205266386399789082) (lf 1433745)) (node (lf 11068532857727317475340) (lf 1144039659006836836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 119858042454102) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1144037459110920278) (lf 1974385) (lf 1974385))) (node (node (lf 116558434312338) (lf 125351036682251) (lf 7969903260431649685546) (lf 116558434312338)) (node (lf 1107989974220161190) (lf 819738698957897752) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 1080980466318344236) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310257855) (lf 909815093914058784) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85232590957989897477251082) (lf 918834388602028086) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15369543875) (lf 9150666008041444212760) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 8412697182392592056374) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 7453178237092054122508) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3375457) (lf 8191246162823429537812) (lf 1122439)) (node (lf 56628540203047) (lf 128652189450326) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713499443340) (lf 116559507521580) (lf 112713499443340) (lf 112713499443340)) (node (lf 130857656139978) (lf 8855473095452583051340) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5435957261) (lf 136348502523915) (lf 8781559990880253329434) (lf 5435957261)) (node (lf 16040468655) (lf 1144042956669141003) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 1035953269895905380) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1007699) (lf 9371954915616207143002) (lf 1007699) (lf 1007699))) (node (node (lf 100615985488019) (lf 116559507972180) (lf 7674737355146901635140) (lf 100615985488019)) (node (lf 94905178124557991190806554) (lf 1008889885857628184) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 1117015860944044076) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 7969669054559328321544) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1053942375476805643) (lf 1302559) (lf 1302559)) (node (lf 56630151012419) (lf 100059182366748) (lf 56630151012419) (lf 56630151012419)) (node (lf 55531981545509) (lf 9371972910223507357750) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424565) (lf 7969759128750899150860) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3457347) (lf 5903633724897170210836) (lf 286739)) (node (lf 14966841503) (lf 136348770959418) (lf 14966841503) (lf 14966841503)) (node (lf 1712325) (lf 116553870163996) (lf 1712325) (lf 1712325)) (node (lf 16040911047) (lf 1144030862041055290) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155211) (lf 3539307) (lf 7674593214670058078230) (lf 1155211)) (node (lf 11879653543) (lf 1144034161180262490) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 1116992774421282870) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574799) (lf 8486511196778003169364) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 1008889885857349643) (lf 8781532974780047196196) (lf 1812111379)) (node (lf 450611) (lf 1143997876691763224) (lf 450611) (lf 450611)) (node (lf 103367511432038939215151126) (lf 1008906378532012076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 9150666047623862812768) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797321) (lf 136350717239416) (lf 2214797321) (lf 2214797321)) (node (lf 1564833) (lf 981868287690981400) (lf 1564833) (lf 1564833)) (node (lf 140202833862815) (lf 1008906378532044854) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227925) (lf 8191291192222633558024) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3440973) (lf 6051252713483388846100) (lf 1597587)) (node (lf 15100813457) (lf 981901273039798279) (lf 15100813457) (lf 15100813457)) (node (lf 120410416455883) (lf 1144030862041055260) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974503) (lf 1144039658134208570) (lf 1974503) (lf 1974503))) (node (node (lf 139275) (lf 3473779) (lf 7674737329858134196246) (lf 139275)) (node (lf 95668988559498) (lf 1144037459110920203) (lf 95668988559498) (lf 95668988559498)) (node (lf 16174948559) (lf 1080976072030158924) (lf 16174948559) (lf 16174948559)) (node (lf 131407411994831) (lf 9372026969911710318676) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1946329107) (lf 2953019399) (lf 8191246172719034187814) (lf 1946329107)) (node (lf 3691307031) (lf 83566776385560) (lf 3691307031) (lf 3691307031)) (node (lf 15101272277) (lf 954875276826345516) (lf 15101272277) (lf 15101272277)) (node (lf 1007723) (lf 9372063014101892137072) (lf 1007723) (lf 1007723))) (node (node (lf 972861642219094152) (lf 126450682658827) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235342531) (lf 8634085116382599184408) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 8486457137089800208438) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522845) (lf 8191020978444014092300) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 7453232284685629177876) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1144030862041055243) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1144039658134208540) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1117004865827684428) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 3473789) (lf 7453232287984164061210) (lf 1695883)) (node (lf 3288719399) (lf 1080990363735162982) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 131952670539862) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662171696) (lf 1144039658134208598) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1237015) (lf 131950724382748) (lf 7453340386469849055280) (lf 1237015)) (node (lf 450585) (lf 8043600154838469885976) (lf 450585) (lf 450585)) (node (lf 12765696389844702937114) (lf 123151745466412) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140204243140798) (lf 7453115184498247565320) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 981871590588432522) (lf 100064618528822) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369609413) (lf 11274764316) (lf 15369609413) (lf 15369609413)) (node (lf 6913024067) (lf 9150566945342316298294) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 6051252709085342334988) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3514795) (lf 8781623037976501747732) (lf 1122313)) (node (lf 10847144912193109417990) (lf 136347495612427) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465223) (lf 125355600674860) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 9150639015030982262860) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 92369178419224) (lf 7453232291282698944544) (lf 3288604689)) (node (lf 12819226791) (lf 1117024658312331376) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 1144039660952993892) (lf 119311307530389) (lf 119311307530389)) (node (lf 679987) (lf 9150612001129799385178) (lf 679987) (lf 679987))) (node (node (lf 819742003801809030) (lf 123156577706080) (lf 8781650087062056714310) (lf 819742003801809030)) (node (lf 69823216705567) (lf 7822338305145354944536) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001999) (lf 1080989262411497516) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 7453205256490795139080) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 1116992772206690358) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 5771722780) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603340847750348836) (lf 8855491097756464660534) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3178809) (lf 8781442889593360089100) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 7305586274501646270484) (lf 1106053)) (node (lf 53328528777241) (lf 112159246434380) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613961) (lf 139646432919580) (lf 1613961) (lf 1613961)) (node (lf 131407143526599) (lf 131948912230458) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 3285391) (lf 7305676347593705472022) (lf 1155085)) (node (lf 11342749833) (lf 1026943869671735392) (lf 11342749833) (lf 11342749833)) (node (lf 53331750412365) (lf 11274993722) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 9371954912317672259668) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 82814444134824463330082835) (lf 1035911486239457304) (lf 8781587017975575740452) (lf 82814444134824463330082835)) (node (lf 3959840787) (lf 918826693161484312) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 1080963973643681836) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 8855473108646722584676) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929301) (lf 139649252155518) (lf 88520954929301) (lf 88520954929301)) (node (lf 1597507) (lf 1053925882802651160) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 1116992771199549494) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 5682263784414951669772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3211601) (lf 7453205263087864905748) (lf 872488965)) (node (lf 2885984291) (lf 1026937272601968724) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 136347495612444) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892521) (lf 1117024657037197370) (lf 1892521) (lf 1892521))) (node (node (lf 385035) (lf 3408249) (lf 8191264178321450680342) (lf 385035)) (node (lf 26941055131685) (lf 1053967666459263076) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 981901278274338900) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 1080983764853276758) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704458261) (lf 100064886702108) (lf 8781559997477323096102) (lf 5704458261)) (node (lf 105015642841255) (lf 981868287690637336) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 1035940071326973996) (lf 14564368537) (lf 14564368537)) (node (lf 25502367852) (lf 738667312957390860) (lf 25502367852) (lf 25502367852))) (node (node (lf 17044376608787) (lf 136348502523948) (lf 17044376608787) (lf 17044376608787)) (node (lf 46734412128323) (lf 8486529178191163850776) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025113761) (lf 9371900852629469298742) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 7231799293808627335180) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 7453250299084138692628) (lf 13221666949)) (node (lf 125905424130181) (lf 123154362794070) (lf 125905424130181) (lf 125905424130181)) (node (lf 12249124496039062568972) (lf 1144040757645852700) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176133265261609034) (lf 8486511192379956658252) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433759) (lf 3383707) (lf 7453277323980437848090) (lf 1433759)) (node (lf 4228243499) (lf 1117019160754192486) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1026940573083009114) (lf 14295916739) (lf 14295916739)) (node (lf 16175194289) (lf 1117021358502264918) (lf 16175194289) (lf 16175194289))) (node (node (lf 47830836371475) (lf 139647037456412) (lf 7969903263730184568880) (lf 47830836371475)) (node (lf 34638576115755) (lf 8633895965198249279512) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066907) (lf 136347495612460) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 6051198663690790535176) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 981884783653765174) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543813) (lf 119858042454044) (lf 15369543813) (lf 15369543813)) (node (lf 15369789635) (lf 8634085132875273601078) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7969714092754625363980) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188963496369373188) (lf 3457381) (lf 8191048005539336503318) (lf 1188963496369373188)) (node (lf 100617059377319) (lf 139647305891926) (lf 100617059377319) (lf 100617059377319)) (node (lf 6375989323) (lf 136350717116460) (lf 6375989323) (lf 6375989323)) (node (lf 7315742765) (lf 981901273039814740) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805715085) (lf 819738698689216523) (lf 7453367399271520305184) (lf 10805715085)) (node (lf 1369121227842879504) (lf 1144050654123114616) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 972894631594852500) (lf 1144040760464621670) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023603) (lf 9372026973210245202010) (lf 2023603) (lf 2023603))) (node (node (lf 13745439023113) (lf 125355600961636) (lf 8191327257303536304202) (lf 13745439023113)) (node (lf 11732696719070832476190) (lf 8855355973274968883224) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451415) (lf 1117019159478976556) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 7453232278088559411208) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 116553870163979) (lf 4228112407) (lf 4228112407)) (node (lf 15503777987) (lf 139646432804892) (lf 15503777987) (lf 15503777987)) (node (lf 125909249589412) (lf 9372026953419035902006) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391803) (lf 7453376395475658784780) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 8191264172823892541452) (lf 155653)) (node (lf 12819112095) (lf 126450682773515) (lf 12819112095) (lf 12819112095)) (node (lf 14564335815) (lf 1008906378532012060) (lf 14564335815) (lf 14564335815)) (node (lf 65427854647335) (lf 1117004865827602490) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11342651529) (lf 3424615) (lf 8191075027137100775446) (lf 11342651529)) (node (lf 6715398561535624495238) (lf 1053962168901124186) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027448523) (lf 100066833121334) (lf 14027448523) (lf 14027448523)) (node (lf 7315693613) (lf 1080980466318360660) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940553) (lf 954846692946640920) (lf 7453232293481722200100) (lf 14026940553)) (node (lf 16174686383) (lf 918817891967795224) (lf 16174686383) (lf 16174686383)) (node (lf 52232775720983) (lf 1144046258022760560) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 9150612004428334268512) (lf 2023543) (lf 2023543))) (node (node (lf 1677910025) (lf 126455112622182) (lf 1677910025) (lf 1677910025)) (node (lf 17114325175) (lf 8265096191712208519192) (lf 17114325175) (lf 17114325175)) (node (lf 105785658228184424664121374) (lf 1117024657037197356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 7453376393276635529224) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3342663) (lf 6051225691885624573972) (lf 1204359)) (node (lf 10625756950164750401552) (lf 1080976070084001868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 972891882010476680) (lf 981901273039798300) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143297191) (lf 1026943867054456890) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 7453277321781414592534) (lf 81000833945388945089052676)) (node (lf 58826892337187) (lf 1080987064931844192) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396644407632502292496) (lf 128654135607354) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203907735787) (lf 8855473099850629562452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403111059) (lf 1116976278524854279) (lf 7453277330577507614758) (lf 10403111059)) (node (lf 417813) (lf 1026913084218572824) (lf 417813) (lf 417813)) (node (lf 53332287348761) (lf 5771837484) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 9372026978707803340900) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507017) (lf 116557561364524) (lf 119307280507017) (lf 119307280507017)) (node (lf 97322144410151951708749891) (lf 8412697165899917639704) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843297) (lf 8633995060882726027318) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 6493920523659648335884) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 6125057704176870785044) (lf 2483134469)) (node (lf 12013838499) (lf 1053958870366240852) (lf 12013838499) (lf 12013838499)) (node (lf 8634004080183119200394) (lf 1035951066443415580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16711983273) (lf 8412670172889455689804) (lf 16711983273) (lf 16711983273))) (node (node (lf 1187979) (lf 3539321) (lf 6125039693076896153626) (lf 1187979)) (node (lf 26941055082509) (lf 1117018059967332363) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948497) (lf 1080980470076670036) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762365821102) (lf 1053965465221333078) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108257235077) (lf 123151744991239) (lf 7453367404769078444074) (lf 117108257235077)) (node (lf 135802505322647) (lf 1080947480969183256) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711884953) (lf 116554004594732) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902398014) (lf 747680009770287126) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738740763) (lf 139647305891884) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953940561512599404548) (lf 8855473066865280729112) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709555343520) (lf 1080963973643943990) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260711) (lf 6125012663782550487052) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3277151) (lf 7969849205141493235732) (lf 188423)) (node (lf 125355601207428) (lf 126450683002891) (lf 125355601207428) (lf 125355601207428)) (node (lf 936861435992506508) (lf 100066832859180) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411962027) (lf 8855464088253328293964) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 3539327) (lf 7674755346455666966554) (lf 1140957193)) (node (lf 11879702699) (lf 1117021359509012586) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 1080987067146436704) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 8486511200076538052698) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 11275427898) (lf 7969903271426765963326) (lf 84023517546408279781031942)) (node (lf 11585104751532957909018) (lf 954846689523875864) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060489179290) (lf 1026943867054456876) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293443) (lf 6124994647185017716744) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305635340) (lf 1035927978913873974) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670172895966150788) (lf 131952670539804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 8634103147273783115830) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 7453232280287582666764) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3309887) (lf 8781623033578455236620) (lf 155659)) (node (lf 14966579355) (lf 131950724382778) (lf 14966579355) (lf 14966579355)) (node (lf 14564253833) (lf 1080963973643681820) (lf 14564253833) (lf 14564253833)) (node (lf 15504007367) (lf 1035944469373550650) (lf 15504007367) (lf 15504007367))) (node (node (lf 221195) (lf 3441003) (lf 7231871356900223533078) (lf 221195)) (node (lf 97318121824421) (lf 1117012562409111563) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893198023) (lf 1035927981128466486) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574827) (lf 8486484175180238897236) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7674638256168252833928) (lf 981868287690473483) (lf 7969786163542802956324) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 1053925882802176024) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907527) (lf 954863182198259756) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147447) (lf 9150621011627589025888) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 131952670539787) (lf 2214797333) (lf 2214797333)) (node (lf 140200551833759) (lf 8855392002071987912728) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862875) (lf 954863182198292534) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326223) (lf 7969903241739952013320) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3260747) (lf 7453178241490100633620) (lf 1335435)) (node (lf 10805780625) (lf 1144026463994478603) (lf 10805780625) (lf 10805780625)) (node (lf 99740291179273090748661770) (lf 1053958868151468060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892581) (lf 1053967664244621370) (lf 1892581) (lf 1892581))) (node (node (lf 918813498284261508) (lf 3359091) (lf 7453367393773962166294) (lf 918813498284261508)) (node (lf 90068884532267570048622602) (lf 1117015860944044043) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085573325) (lf 112161461026892) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 9150639019429028773972) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161240211) (lf 1143997877564981272) (lf 8781505954281794551846) (lf 14161240211)) (node (lf 3691405351) (lf 1116985076766146584) (lf 3691405351) (lf 3691405351)) (node (lf 66526426865689) (lf 131948912001068) (lf 66526426865689) (lf 66526426865689)) (node (lf 206716307161176) (lf 9372063008604333998182) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 720660063086346376) (lf 123154631229484) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235326147) (lf 9371927857734559154200) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 954863182332723254) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 7453151215494289850380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 7453223277486374420500) (lf 9463472261)) (node (lf 15235080355) (lf 1117009263874179083) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 1144037459110920220) (lf 1679437) (lf 1679437)) (node (lf 1974441) (lf 1008918473160179788) (lf 1974441) (lf 1974441))) (node (node (lf 1695889) (lf 3391869) (lf 7969714100451206758426) (lf 1695889)) (node (lf 11068532859376786243596) (lf 1053968763756265483) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839167571) (lf 123156577386582) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 1035953265466703958) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954846693886673028) (lf 125353654517788) (lf 8191264189316566958122) (lf 954846693886673028)) (node (lf 1107989974220161174) (lf 7527091320773662916632) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 1117009263874179116) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203773386943) (lf 936838890701586468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590957989897410068490) (lf 918834388870463542) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 9372062965723380514840) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 8486484158687564480566) (lf 6778806339) (lf 6778806339)) (node (lf 3195179) (lf 7674539165976971395084) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3408225) (lf 7674755343157132083220) (lf 1237127)) (node (lf 10846928735012479320070) (lf 131950455947350) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362968211596) (lf 11274993708) (lf 114362968211596) (lf 114362968211596)) (node (lf 130857656139946) (lf 9150621000632472748108) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 2214731785) (lf 83572212072472) (lf 8191291202118238208026) (lf 2214731785)) (node (lf 11745452199) (lf 1144042957541720170) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 1053967668405420132) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1007667) (lf 8486529214475047567450) (lf 1007667) (lf 1007667))) (node (node (lf 6715326495144419672198) (lf 11275395158) (lf 8781650085962545086532) (lf 6715326495144419672198)) (node (lf 1564735) (lf 1026904284635545624) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1144037459110920236) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 8191029983444245594120) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 1053942377691824182) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 3892674588) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603340847750594628) (lf 8634112154473037873206) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3473717) (lf 7453277316283856453644) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 6051207677487115059220) (lf 548883)) (node (lf 1318945) (lf 139647037456442) (lf 1318945) (lf 1318945)) (node (lf 14027366537) (lf 123151745237020) (lf 14027366537) (lf 14027366537)) (node (lf 16040911015) (lf 119852807929914) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 3162479) (lf 7969741119849947774998) (lf 1269899)) (node (lf 11342766217) (lf 1144034161448697946) (lf 11342766217) (lf 11342766217)) (node (lf 16040714439) (lf 1144014372185554998) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574767) (lf 8634085149367948017748) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812127763) (lf 1008889888743620632) (lf 8781541981979301953572) (lf 1812127763)) (node (lf 483379) (lf 92369177640984) (lf 483379) (lf 483379)) (node (lf 103367511405016791359471638) (lf 1026920777309929516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798679) (lf 9372026976508780085344) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 136350717116427) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819243169) (lf 1008889885857857560) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612367) (lf 1026920777309962294) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 8191327221019652587528) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3457357) (lf 6272613642368306118676) (lf 1597603)) (node (lf 1008894837821472912) (lf 981901276328181844) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129206509478091) (lf 119852807929884) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175128745) (lf 1117019159478976570) (lf 16175128745) (lf 16175128745))) (node (node (lf 253969) (lf 3506547) (lf 8191246163922941165590) (lf 253969)) (node (lf 1053937981793255562) (lf 1144037459983581280) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101206733) (lf 1117004869049188428) (lf 15101206733) (lf 15101206733)) (node (lf 131407411994799) (lf 9372062998708729348180) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5704425491) (lf 2953019403) (lf 7674755353052736733222) (lf 5704425491)) (node (lf 34638307680295) (lf 918817891967926296) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 112155958018092) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007707) (lf 909801899774525448) (lf 1007707) (lf 1007707))) (node (node (lf 972865490711134344) (lf 126453166161964) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14161633475) (lf 8855446045267516456984) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 8634031089679745056822) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178785) (lf 8781316788803793485836) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 7969741118750436147220) (lf 11074117765)) (node (lf 1351717) (lf 1144030862913814612) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1053968763756265500) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564976683) (lf 8412697194487219961932) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302663) (lf 3506557) (lf 8191102050933888303130) (lf 1302663)) (node (lf 4228259887) (lf 1117019159478976519) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 136350717116502) (lf 5839151171) (lf 5839151171)) (node (lf 13577312605488510795824) (lf 1080990361923141718) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 30238650343447) (lf 136348502523932) (lf 7453367408067613327408) (lf 30238650343447)) (node (lf 991287) (lf 8264961083723387158552) (lf 991287) (lf 991287)) (node (lf 12765696388194831515674) (lf 125351037157420) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140203706269886) (lf 8190984947447971807240) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 119857371897994) (lf 100064886964278) (lf 119857371897994) (lf 119857371897994)) (node (lf 13758931077) (lf 112161460944924) (lf 13758931077) (lf 13758931077)) (node (lf 6913024035) (lf 9371927874227233570870) (lf 6913024035) (lf 6913024035)) (node (lf 3375405) (lf 6272613637970259607564) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 5903651740395191353366) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 136348770959446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 126455112319020) (lf 6376005711) (lf 6376005711)) (node (lf 7584194667) (lf 9150666036628746534988) (lf 7584194667) (lf 7584194667))) (node (node (lf 5436088337) (lf 83565836697611) (lf 7453250305681208459296) (lf 5436088337)) (node (lf 16040452263) (lf 1144046255204073483) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 1053968767917047910) (lf 117112149942421) (lf 117112149942421)) (node (lf 13651140118577370775602) (lf 9371972930014716657754) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 819742003734659206) (lf 123156577386507) (lf 7969930299621600002122) (lf 819742003734659206)) (node (lf 69823216672815) (lf 918817892639277080) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701911) (lf 1117018059967332396) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 7969714090555602108424) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1116992772475125814) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854511622) (lf 123151745122332) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789605) (lf 9150639002936354357302) (lf 15369789605) (lf 15369789605)) (node (lf 3211577) (lf 7231979437793722482700) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 7453160227091591118868) (lf 1138821)) (node (lf 53328528777233) (lf 1026932874555457612) (lf 53328528777233) (lf 53328528777233)) (node (lf 1777873) (lf 1026932871938015260) (lf 1777873) (lf 1777873)) (node (lf 131407143526567) (lf 136347495612474) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 24740957888517) (lf 3309935) (lf 7453250300183650320406) (lf 24740957888517)) (node (lf 11879653513) (lf 1035951068658057312) (lf 11879653513) (lf 11879653513)) (node (lf 62127843434573) (lf 119858042454074) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 8634103163766457532500) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 1035911484024225803) (lf 8781623046772594769956) (lf 10134659219)) (node (lf 12282388643) (lf 954855490180513816) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1116992771199516716) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 9150621013826612281444) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 100064618266668) (lf 84122774184073) (lf 84122774184073)) (node (lf 4765294659) (lf 1080947480969527320) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479582) (lf 1144014369366425654) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293463) (lf 5903624713299868942348) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 7674566191972782178324) (lf 1409359877)) (node (lf 2886000675) (lf 1035944469373550599) (lf 2886000675) (lf 2886000675)) (node (lf 129206509461699) (lf 1008926169741606940) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712081637) (lf 1144046255204073530) (lf 16712081637) (lf 16712081637))) (node (node (lf 385055) (lf 3424633) (lf 8191291199919214952470) (lf 385055)) (node (lf 26941055131661) (lf 1080989262411497479) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 1008922876038611028) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452463) (lf 1117012562409111638) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704491029) (lf 3892543499) (lf 8191327237512327004198) (lf 5704491029)) (node (lf 105015642841239) (lf 1008889885857513496) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762026649) (lf 1053954470104891436) (lf 136903762026649) (lf 136903762026649)) (node (lf 2089087) (lf 936825696562053132) (lf 2089087) (lf 2089087))) (node (node (lf 32437673631771) (lf 136347495268363) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042021443) (lf 8855464059666025971736) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709958062288) (lf 1008906378532274230) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293473) (lf 7453160222693544607756) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 7969759133148945661972) (lf 13221798021)) (node (lf 92370051022980) (lf 123151745466379) (lf 92370051022980) (lf 92370051022980)) (node (lf 12249124497688531337228) (lf 1117021358502264860) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 109412288176133265261609002) (lf 8855446073854818779212) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695903) (lf 3408255) (lf 7453340374375221149722) (lf 1695903)) (node (lf 7449468971) (lf 1144040758250029158) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1117012565630582874) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 1117024657037197398) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84022336846697872777953286) (lf 139647305891868) (lf 8191264192615101841456) (lf 84022336846697872777953286)) (node (lf 34638576115739) (lf 8855256894083166552088) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 139646433148972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7453151213295266594824) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 1008906381149601846) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 123156577386524) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 8855446061760190873654) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 7453223273088327909388) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188963496839159814) (lf 3506533) (lf 6125039690877872898070) (lf 1188963496839159814)) (node (lf 127005875314855) (lf 1008926169741606923) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449731147) (lf 139649252048940) (lf 7449731147) (lf 7449731147)) (node (lf 7584194661) (lf 1008922871206690900) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 819738704393715736) (lf 7453376406470775062560) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 92369177509912) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112082825364) (lf 1080992564704575594) (lf 117112082825364) (lf 117112082825364)) (node (lf 1859795) (lf 9372063002007264231514) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 125355600674827) (lf 8781650089261079969866) (lf 1677910037)) (node (lf 11732696719070564040734) (lf 9150503878454858579992) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451407) (lf 1144040757645852716) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 7453250292487068925960) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 9060401210) (lf 6375596055) (lf 6375596055)) (node (lf 15503843527) (lf 100059450884124) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 9372062982216054931510) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 7674737324360576057356) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3211583) (lf 8781559983183671934988) (lf 286725)) (node (lf 14966595743) (lf 128651921014842) (lf 14966595743) (lf 14966595743)) (node (lf 1712327) (lf 1026920777309929500) (lf 1712327) (lf 1712327)) (node (lf 13208400242012121219142) (lf 1144026463994478650) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 6198790635083801870468) (lf 3457383) (lf 7305649325995941199894) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 1080983766665396314) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027448519) (lf 981884785599922230) (lf 14027448519) (lf 14027448519)) (node (lf 7315497005) (lf 1117009263874195540) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 954846689523597323) (lf 7453250307880231714852) (lf 11879587985)) (node (lf 11879653521) (lf 1008889885857382424) (lf 11879653521) (lf 11879653521)) (node (lf 48934106488855) (lf 1144050656069271672) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 9371972933313251541088) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346057) (lf 128654135877738) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325167) (lf 8412670144302153367576) (lf 17114325167) (lf 17114325167)) (node (lf 105785658228184424395685918) (lf 1144046255204073516) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244303) (lf 7674737322161552801800) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3162443) (lf 6125012668180596998164) (lf 1335431)) (node (lf 10805829785) (lf 1117004866834595916) (lf 10805829785) (lf 10805829785)) (node (lf 1663051) (lf 1008922871206674460) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 1035951066443415610) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 7453340372176197894166) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 1080987063388209163) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716465226540220432) (lf 131952670539834) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192090831) (lf 9150621005030519259220) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013723795) (lf 1116976279532273688) (lf 7305766428382346068006) (lf 12013723795)) (node (lf 303125) (lf 1035920283473330200) (lf 303125) (lf 303125)) (node (lf 66526426882073) (lf 119852807700524) (lf 66526426882073) (lf 66526426882073)) (node (lf 1144050661371723958) (lf 9372063007504822370404) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 88520954912905) (lf 9328836652) (lf 88520954912905) (lf 88520954912905)) (node (lf 13356277955) (lf 8486484142194890063896) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 8855355989767643299894) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 7010429357724455305228) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 6272631656766815633428) (lf 4630618117)) (node (lf 15235063971) (lf 1080980468130512980) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478226456714) (lf 1053965465221333020) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1876137) (lf 8486457149184428113996) (lf 1876137) (lf 1876137))) (node (node (lf 1187975) (lf 3187075) (lf 6272613645666841002010) (lf 1187975)) (node (lf 59926672416781) (lf 1117018061242564708) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353681) (lf 1117009267095699540) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762097385646) (lf 1080987063388209238) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83572884127876) (lf 123151744991243) (lf 7453376411968333201450) (lf 83572884127876)) (node (lf 135801968320663) (lf 1116976278525018136) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454554264) (lf 1008922871206674476) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 140204310388959) (lf 1071939182941552662) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85231410240267290920763402) (lf 100064618299446) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940565910645915652) (lf 9150620972045170425880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859683) (lf 1116992771199778870) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 6272586616372495335436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3318163) (lf 8191237155624174780436) (lf 319495)) (node (lf 1368103) (lf 126453166162006) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 11274764332) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411765419) (lf 9150611993433217990732) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 11275395083) (lf 7969903251635556663322) (lf 2214731789)) (node (lf 11879702695) (lf 1117021358502264843) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 1117015864165466208) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 8855446081551400173658) (lf 974931) (lf 974931))) (node (node (lf 100615582834835) (lf 112161461428300) (lf 8191264200311683235902) (lf 100615582834835)) (node (lf 11585104751532957843482) (lf 83568655548440) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410617757850) (lf 1035951066443415596) (lf 120410617757850) (lf 120410617757850)) (node (lf 3318163) (lf 7305586267904576503816) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 1035927976698888203) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 136350717116444) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 8855464076158700388406) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375413) (lf 7010528436916257636364) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 8781650055176219508748) (lf 286731)) (node (lf 12819095703) (lf 136348502523962) (lf 12819095703) (lf 12819095703)) (node (lf 1630345) (lf 1116992771199516700) (lf 1630345) (lf 1630345)) (node (lf 15504007335) (lf 1053958868151468090) (lf 15504007335) (lf 15504007335))) (node (node (lf 352267) (lf 3457387) (lf 7305658333195195957270) (lf 352267)) (node (lf 11342766245) (lf 1117012563684425818) (lf 11342766245) (lf 11342766245)) (node (lf 14966972619) (lf 1053942379637981238) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 9150566961834990714964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 981868290979348504) (lf 8781442902787499622436) (lf 1204243)) (node (lf 1080961229026295952) (lf 1080947480969052184) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232641372183) (lf 100061329932332) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 9371981940512506298464) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677893641) (lf 131952670761072) (lf 1677893641) (lf 1677893641)) (node (lf 1144019320927797406) (lf 9150539907251877609496) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195679) (lf 100061329965110) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424531) (lf 8191264170624869285896) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1597579) (lf 3342667) (lf 7969687075554907602964) (lf 1597579)) (node (lf 123705863905425) (lf 116557292945492) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291233317385788735498) (lf 1080980466318344220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504023721) (lf 1080989262411497530) (lf 15504023721) (lf 15504023721))) (node (node (lf 112159850864778) (lf 3391859) (lf 7674728322658879438870) (lf 112159850864778)) (node (lf 90068884532267569981440010) (lf 1117015862219309152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595533) (lf 1008918477992099916) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735727) (lf 9371999948313946046548) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 11274518535) (lf 7674728331454972461094) (lf 7748434236364146507923)) (node (lf 4228309031) (lf 1144006674530418712) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769369) (lf 136347495383084) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712122584) (lf 9150666053121420951658) (lf 16712122584) (lf 16712122584))) (node (node (lf 7969714099905612644488) (lf 125351036813323) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13624729795) (lf 8412724187497681911832) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 8265096208204882935862) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 7674512144379207122956) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 8191093040436098662420) (lf 10000343173)) (node (lf 12013887651) (lf 1117009265149542484) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 1080989262411497500) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039977) (lf 1026932871938097228) (lf 2039977) (lf 2039977))) (node (node (lf 1302667) (lf 3416479) (lf 7453223280784909303834) (lf 1302667)) (node (lf 1433647) (lf 1053968765970890854) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 125355600674902) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 1080989262411497558) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 116558232961156) (lf 126450682527755) (lf 8781559999676346351658) (lf 116558232961156)) (node (lf 1107986125593821334) (lf 7822239225953552613400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765696389844703002698) (lf 1144030862041055276) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204243271902) (lf 909820591472197674) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120407194820755) (lf 954863185621057590) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377182403) (lf 11274649628) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 8634058111277509328950) (lf 6778806307) (lf 6778806307)) (node (lf 3244331) (lf 7969687071156861091852) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3440993) (lf 7969930269934786052116) (lf 1368199)) (node (lf 10847144907794593103878) (lf 131948912230411) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 119858042454060) (lf 1695823) (lf 1695823)) (node (lf 130857655943338) (lf 9371981929517390020684) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288473609) (lf 92369178386456) (lf 8191327230915257237530) (lf 3288473609)) (node (lf 12819226795) (lf 1117024658043895920) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 1080989266169692260) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811091) (lf 8634103167064992415834) (lf 811091) (lf 811091))) (node (node (lf 711652314142883974) (lf 11275427926) (lf 7674755370644922777670) (lf 711652314142883974)) (node (lf 69823216705591) (lf 1080947480969297944) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 1035953265466703916) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 7453178234893030866952) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1080963975187660854) (lf 2214846487) (lf 2214846487)) (node (lf 56630687948871) (lf 112155286667292) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603340847750594596) (lf 8855473083357955145782) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3506485) (lf 7674638245168773726220) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 6124994653782087483412) (lf 548899)) (node (lf 53328528793629) (lf 139646432919563) (lf 53328528793629) (lf 53328528793629)) (node (lf 1777861) (lf 128649974464540) (lf 1777861) (lf 1777861)) (node (lf 16577781959) (lf 123151745466426) (lf 16577781959) (lf 16577781959))) (node (node (lf 1400971) (lf 3244399) (lf 8191102048734865047574) (lf 1400971)) (node (lf 97318121808009) (lf 1026943869403299936) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040845519) (lf 112161460944954) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324327) (lf 8855446078252865290324) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3422740499) (lf 1026904284635267083) (lf 7674755351953225105444) (lf 3422740499)) (node (lf 3959873587) (lf 819747501359153176) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 1035927976698888236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 9372063005305799114848) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 136350717272184) (lf 5972959257) (lf 5972959257)) (node (lf 1450145) (lf 1026904284635775000) (lf 1450145) (lf 1450145)) (node (lf 140202699612319) (lf 1053942375476838454) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 8781650052977196253192) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 6493974571253223391252) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1008922873824018516) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 123151745466396) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040039) (lf 1117021358502264890) (lf 2040039) (lf 2040039))) (node (node (lf 385041) (lf 3252619) (lf 8781541974282720559126) (lf 385041)) (node (lf 128654538793098) (lf 1035953265466703883) (lf 128654538793098) (lf 128654538793098)) (node (lf 16174948557) (lf 1144026466813460556) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485263) (lf 1026940568519524438) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1946361877) (lf 9328492572) (lf 7969903258232626429990) (lf 1946361877)) (node (lf 34638307581975) (lf 954846689523761176) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493337) (lf 1008918473160097836) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007675) (lf 666609718919331852) (lf 1007675) (lf 1007675))) (node (node (lf 972865490711117960) (lf 128652189450284) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15235375299) (lf 9150593950447406153752) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 8855392018564662329398) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211553) (lf 5682272791614206427148) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3342681) (lf 8191102047635353419796) (lf 13221601413)) (node (lf 6778363941) (lf 119855827861590) (lf 6778363941) (lf 6778363941)) (node (lf 12249124497688531386436) (lf 1080990361923141660) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030076604459) (lf 9150566957436944203852) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 3539325) (lf 7010528444612839030810) (lf 1433735)) (node (lf 7449485359) (lf 1117019160485757030) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 139649252048982) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792527724592) (lf 1117019159478976598) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 47830836387863) (lf 136347495137291) (lf 7453376415266868084784) (lf 47830836387863)) (node (lf 991257) (lf 8412535036313332006936) (lf 991257) (lf 991257)) (node (lf 104576584825607806998102042) (lf 126450683002924) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148553160883421374) (lf 5534689829625983565832) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119857170497674) (lf 981884780365135879) (lf 119857170497674) (lf 119857170497674)) (node (lf 15369674949) (lf 116559507521564) (lf 15369674949) (lf 15369674949)) (node (lf 15504023779) (lf 8412724203990356328502) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 7010483400919983849484) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9739988966106397196292) (lf 3391845) (lf 7453178242589612261398) (lf 9739988966106397196292)) (node (lf 100616656707747) (lf 139647037456470) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449747535) (lf 128654135607340) (lf 7449747535) (lf 7449747535)) (node (lf 7315742821) (lf 9372026965513663807564) (lf 7315742821) (lf 7315742821))) (node (node (lf 5436219409) (lf 83572212203544) (lf 7453277327278972731424) (lf 5436219409)) (node (lf 16040583343) (lf 1144050653854679160) (lf 16040583343) (lf 16040583343)) (node (lf 118761551708356) (lf 1080990365681320038) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023651) (lf 9150639022727563657306) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 123156577738848) (lf 8191291228506517274698) (lf 1253401)) (node (lf 69823216672799) (lf 8412634115505134338072) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690001951) (lf 1144039658134208556) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293449) (lf 8191075019440519381000) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1144014369970962486) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 131948911886364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 9371999931821271629878) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277113) (lf 7453340366678639755276) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 7674521155976508391444) (lf 1204357)) (node (lf 10625473221738958618640) (lf 1035940071326973963) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564335753) (lf 1035940071326973980) (lf 14564335753) (lf 14564335753)) (node (lf 127008828350631) (lf 1053962166686400570) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42333143932933) (lf 3342703) (lf 7674611229068567592982) (lf 42333143932933)) (node (lf 792726454291169416) (lf 1035951066443415563) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192783) (lf 123156577386554) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332299202606) (lf 9150611997831264501844) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403094675) (lf 1035911486507892760) (lf 8781650068370359042084) (lf 10403094675)) (node (lf 12282388627) (lf 92369177985048) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1144014369366392876) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 8855491123045232099428) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280507029) (lf 100064886702124) (lf 119307280507029) (lf 119307280507029)) (node (lf 5033730115) (lf 1116976278525362200) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 7822338321638029361206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326231) (lf 6051198665889813790732) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3260753) (lf 7969714097152671875092) (lf 2483101701)) (node (lf 6644097059) (lf 1035944469373550603) (lf 6644097059) (lf 6644097059)) (node (lf 129207314800843) (lf 1117012562409111580) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974501) (lf 1144050653250650170) (lf 1974501) (lf 1974501))) (node (node (lf 647199) (lf 3449251) (lf 8191327228716233981974) (lf 647199)) (node (lf 59926672416811) (lf 1080989262411497483) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178579089) (lf 1026937274548125780) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017742) (lf 1144034160575987798) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704425477) (lf 116557561364508) (lf 7453277332776530870314) (lf 5704425477)) (node (lf 100617327796375) (lf 1026904284635430936) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 1080976068271767596) (lf 16711950553) (lf 16711950553)) (node (lf 69826438225983) (lf 738671711003901972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 32437539397651) (lf 136348770959404) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042086981) (lf 9150611964845915668504) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062240) (lf 1026920777310191670) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162407) (lf 7674521151578461880332) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3473755) (lf 7453277320681902964756) (lf 7231862348606289805445)) (node (lf 125355601207458) (lf 123154631229526) (lf 125355601207458) (lf 125355601207458)) (node (lf 114912724082885) (lf 1117024657037197340) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261412394) (lf 9150593979034708475980) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695919) (lf 3441023) (lf 7453376403172240179226) (lf 1695919)) (node (lf 4228243495) (lf 1144040757645852683) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1026943871617892448) (lf 14698569923) (lf 14698569923)) (node (lf 16174948529) (lf 1144046255204073558) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517438318590189256710) (lf 11275427884) (lf 8781560002974881234992) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 9150404799263056248856) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1008926169741606956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 7969660047360073564168) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1008906381418037302) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 125355600674844) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 9150593966940080570422) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 7969732107153134878732) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10268778629) (lf 3539301) (lf 7305631311597431685142) (lf 10268778629)) (node (lf 100617059360931) (lf 1008926172627337306) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 100066832891958) (lf 6375989319) (lf 6375989319)) (node (lf 7584194637) (lf 1026937269984608340) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 83566776221707) (lf 7674755349754201849888) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 83565836730392) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118761551593620) (lf 1117021361723605098) (lf 118761551593620) (lf 118761551593620)) (node (lf 1859763) (lf 8486529217773582450784) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 125355600994404) (lf 8781650092559614853200) (lf 18143619768329)) (node (lf 96114251522628260181950494) (lf 9371864807339775852568) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364418639) (lf 1080992560946429996) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 7453277314084833198088) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 119856096297018) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 918834384642424860) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808365639) (lf 112155958018106) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473723) (lf 8781541968785162420236) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3244351) (lf 8191291194421656813580) (lf 548869)) (node (lf 10671579287) (lf 128652189450298) (lf 10671579287) (lf 10671579287)) (node (lf 14027382921) (lf 1035927976698888220) (lf 14027382921) (lf 14027382921)) (node (lf 13208400242012121219110) (lf 116554004594746) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1138699) (lf 3359083) (lf 7453223278585886048278) (lf 1138699)) (node (lf 8486322024707362447494) (lf 1117012562409111559) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14966989007) (lf 1008906383364194358) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 1144030862041071700) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 954846693215076376) (lf 7969759141945038684196) (lf 14027071633)) (node (lf 16174686377) (lf 1026904284635299864) (lf 16174686377) (lf 16174686377)) (node (lf 52232641470535) (lf 100059450884140) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147495) (lf 8634112177562782056544) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 131952670539783) (lf 5972893719) (lf 5972893719)) (node (lf 17114325151) (lf 8486457120597125791768) (lf 17114325151) (lf 17114325151)) (node (lf 105785658223678075989245982) (lf 1144050653250650156) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260687) (lf 8191246156226359771144) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3195211) (lf 6272586620770541846548) (lf 1597575)) (node (lf 123705863954585) (lf 1117004865827602443) (lf 123705863954585) (lf 123705863954585)) (node (lf 58829979623499) (lf 1026937269984591900) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 1080987063388209210) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112709673787525) (lf 3482023) (lf 8191210135125922136086) (lf 112709673787525)) (node (lf 90067113590792198824411146) (lf 1117015860944044039) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078771728) (lf 136350717116474) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090799) (lf 9371981933915436531796) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 1116976279800709144) (lf 7453340380972290916390) (lf 14161207443)) (node (lf 169328146415636) (lf 1053934681982844952) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526963769429) (lf 123151745237036) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 9150639029324633423974) (lf 2039929) (lf 2039929))) (node (node (lf 119307817394325) (lf 119856096297004) (lf 119307817394325) (lf 119307817394325)) (node (lf 13624713411) (lf 8855419023669752184856) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 9150503894947532996662) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 7231790286609372577804) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 6493992585651732906004) (lf 4630683653)) (node (lf 11476983971) (lf 1117009263874179079) (lf 11476983971) (lf 11476983971)) (node (lf 8634058123378647646346) (lf 1080987063388209180) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2040049) (lf 8855392030659290234956) (lf 2040049) (lf 2040049))) (node (node (lf 1302673) (lf 3219847) (lf 7010483408616565243930) (lf 1302673)) (node (lf 11068532859376786292772) (lf 1144039658134208523) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8855446076609906966672) (lf 1144030864859971668) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372022478413690945710) (lf 1117015860944044118) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954846693886673028) (lf 123154631229468) (lf 7674755355251759988778) (lf 954846693886673028)) (node (lf 855784546461073558) (lf 1143997876691894296) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 1026937269984591916) (lf 1794139) (lf 1794139)) (node (lf 140204310388927) (lf 909811795379175450) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85232590831888008332066826) (lf 100064886734902) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 9150638986443679940632) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 1144014369366655030) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 7010456379322219577356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3342687) (lf 7969885233938512265236) (lf 581639)) (node (lf 56628540137507) (lf 128649974693899) (lf 56628540137507) (lf 56628540137507)) (node (lf 114362968260748) (lf 112161460944940) (lf 114362968260748) (lf 114362968260748)) (node (lf 129207851638955) (lf 9371972922318135263308) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 123154362793995) (lf 8191264180520473935898) (lf 3288473613)) (node (lf 12819243183) (lf 1117021359777448042) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1144037461929738336) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007715) (lf 9150593986731289870426) (lf 1007715) (lf 1007715))) (node (node (lf 100615985504407) (lf 116559507939412) (lf 8781560010671462629438) (lf 100615985504407)) (node (lf 11585104749883086422042) (lf 981868287690752024) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999919527894007962) (lf 1080987063388209196) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 7453160220494521352200) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305586188) (lf 1053942377423388726) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 47834057990211) (lf 139649252048924) (lf 47834057990211) (lf 47834057990211)) (node (lf 1876069) (lf 9150611981338590085174) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 7453250294686092181516) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 5682272796012252938260) (lf 548875)) (node (lf 14966579351) (lf 136347495383051) (lf 14966579351) (lf 14966579351)) (node (lf 14564335813) (lf 1144014369366392860) (lf 14564335813) (lf 14564335813)) (node (lf 16577847527) (lf 1117009263874179130) (lf 16577847527) (lf 16577847527))) (node (node (lf 614411) (lf 3506539) (lf 7453232285785140805654) (lf 614411)) (node (lf 97318121824393) (lf 1144034160575987719) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714443) (lf 1080963977402253366) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 8412724220483030745172) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1543675923) (lf 1008889888475185176) (lf 7453340379872779288612) (lf 1543675923)) (node (lf 1466419) (lf 1116976278524887064) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 981884780365135916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 9150639026026098540640) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 136350717116423) (lf 5972893717) (lf 5972893717)) (node (lf 1564849) (lf 9371900836136794882072) (lf 1564849) (lf 1564849)) (node (lf 140202833862863) (lf 981884780365168694) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 8781559980984648679432) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3391821) (lf 8781343814799604269076) (lf 1335443)) (node (lf 15100813465) (lf 116557561380948) (lf 15100813465) (lf 15100813465)) (node (lf 113813212455107) (lf 1117009263874179100) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712081639) (lf 1117018059967332410) (lf 16712081639) (lf 16712081639))) (node (node (lf 112159649513604) (lf 3424627) (lf 7453376400973216923670) (lf 112159649513604)) (node (lf 129204361715875) (lf 1144037459715145824) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101206735) (lf 1026932876501614668) (lf 15101206735) (lf 15101206735)) (node (lf 140203773485287) (lf 9150666041026793046100) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1220629) (lf 11275427868) (lf 7453376409769309945894) (lf 1220629)) (node (lf 4228309015) (lf 819738698689380376) (lf 4228309015) (lf 4228309015)) (node (lf 12691900407449987498008) (lf 139646432919596) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1040507) (lf 9372063010803357253738) (lf 1040507) (lf 1040507))) (node (node (lf 972865490711134356) (lf 125353654517804) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161600707) (lf 8486511163792654336024) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 8412670160794827784246) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490077) (lf 7969660049559096819724) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 7305658332095684329492) (lf 11074084997)) (node (lf 15235113123) (lf 1144030862645379156) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 1117018059967332380) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664420122792) (lf 1035940071327055948) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1433739) (lf 3441021) (lf 6272640667264605274138) (lf 1433739)) (node (lf 3288719403) (lf 1080990361923141643) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 126455112319062) (lf 5704933443) (lf 5704933443)) (node (lf 1657386792662171728) (lf 1117018059967332438) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 116558434312324) (lf 128652189450268) (lf 8191327239711350259754) (lf 116558434312324)) (node (lf 1107989974220062870) (lf 819738700836945944) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696389844703002650) (lf 119852807929900) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204243271870) (lf 5460866824533992112136) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 86871821664394) (lf 954863185889493046) (lf 86871821664394) (lf 86871821664394)) (node (lf 14295867589) (lf 100066832859164) (lf 14295867589) (lf 14295867589)) (node (lf 7181492323) (lf 8855419040162426601526) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 8191048000041778364428) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3490145) (lf 8191327227616722354196) (lf 1630343)) (node (lf 10847144912192639614982) (lf 136348502523990) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 123156577386540) (lf 5436465227) (lf 5436465227)) (node (lf 129207784521898) (lf 8855491109851092566092) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5435957257) (lf 92369177477131) (lf 7453223284083444187168) (lf 5435957257)) (node (lf 16040452267) (lf 1117024657037197323) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 1117018063188721764) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 811059) (lf 8855464095949909688410) (lf 811059) (lf 811059))) (node (node (lf 819738705199775878) (lf 119858042855514) (lf 8191327255104513048646) (lf 819738705199775878)) (node (lf 69823216705583) (lf 1116976278525132824) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 1053967664244621356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 8191047997842755108872) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 1080963973643681803) (lf 4228128799) (lf 4228128799)) (node (lf 12027664488512300269574) (lf 116553870049308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13134568224772871192612) (lf 9150620988537844842550) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522869) (lf 7969786150348663422988) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 7010438369321756573716) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 954875276826345483) (lf 53328528793625) (lf 53328528793625)) (node (lf 14564237449) (lf 136347495383068) (lf 14564237449) (lf 14564237449)) (node (lf 15503777959) (lf 125351037157434) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 3260783) (lf 7010528442413815775254) (lf 1663115)) (node (lf 11879653541) (lf 1026943867054456843) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 116559507521594) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 9150593983432754987092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570256915) (lf 1026904287253135384) (lf 7969903257133114802212) (lf 5570256915)) (node (lf 3959840803) (lf 92369177755672) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038389123694614) (lf 1053942375476805676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 8634112179761805312100) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893705) (lf 139649252122750) (lf 5972893705) (lf 5972893705)) (node (lf 12752126112) (lf 1035911484024733720) (lf 12752126112) (lf 12752126112)) (node (lf 1144037465621479630) (lf 1080963973643714614) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227927) (lf 5534689831825006821388) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7010483405318030360596) (lf 1089541)) (node (lf 2617548835) (lf 1008922874092453972) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 126450683002908) (lf 129206375243971) (lf 129206375243971)) (node (lf 16711999657) (lf 1144042956669141050) (lf 16711999657) (lf 16711999657))) (node (node (lf 647185) (lf 3375481) (lf 7674755344256643710998) (lf 647185)) (node (lf 128654337392778) (lf 1035953267949748324) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027432081) (lf 116559507538004) (lf 14027432081) (lf 14027432081)) (node (lf 140203773485231) (lf 1035947767908483158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190542357) (lf 100064618266652) (lf 8191264187117543702566) (lf 46731190542357)) (node (lf 65425170161703) (lf 83568655433752) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 1026932871938015276) (lf 16711885013) (lf 16711885013)) (node (lf 1007725) (lf 720652914447876108) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 131950724382764) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9371954879332323426328) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 9150539923744552026166) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 6272568601973985820684) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 8781397857995132813332) (lf 11074183301)) (node (lf 125905424130211) (lf 119856096297046) (lf 125905424130211) (lf 125905424130211)) (node (lf 12249124497688531386380) (lf 1117019159478976540) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 58830516477995) (lf 8412724216084984234060) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695879) (lf 3359103) (lf 7453250302382673575962) (lf 1695879)) (node (lf 3154468903) (lf 1117019159478976523) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1008926174573494362) (lf 14698586323) (lf 14698586323)) (node (lf 16175194321) (lf 1144040757645852758) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447000599) (lf 136348770959388) (lf 7674755358550294872112) (lf 47832447000599)) (node (lf 171531867439128) (lf 8486322012608304431128) (lf 171531867439128) (lf 171531867439128)) (node (lf 122610245066955) (lf 131948912230444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 5903624711100845686792) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 981884783385329718) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295801989) (lf 11274993692) (lf 14295801989) (lf 14295801989)) (node (lf 15772459235) (lf 8486511180285328752694) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 7453205258689818394636) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 7674539171474529533974) (lf 1188959098322862084)) (node (lf 127004935774371) (lf 139646433148939) (lf 127004935774371) (lf 127004935774371)) (node (lf 5302214727) (lf 131952670539820) (lf 5302214727) (lf 5302214727)) (node (lf 7315742797) (lf 9372062994310682837068) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731940489) (lf 819738704125280280) (lf 7453340377673756033056) (lf 9731940489)) (node (lf 1450033) (lf 1144050653250650123) (lf 1450033) (lf 1450033)) (node (lf 118761551708308) (lf 1117019162700349542) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023635) (lf 9150666044325327929434) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 125355600674823) (lf 8781587038866296668234) (lf 18143619768341)) (node (lf 11732412989545260630046) (lf 8486421091800106762264) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909938767) (lf 1080990361923141676) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 7453223270889304653832) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1144014370239397942) (lf 6375596059) (lf 6375596059)) (node (lf 13893165251) (lf 136347495268380) (lf 13893165251) (lf 13893165251)) (node (lf 15369543845) (lf 9150666024534118629430) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 8781532961585907662860) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 7969669061156398088212) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 1035940073810214988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1712265) (lf 1117004865827602460) (lf 1712265) (lf 1712265)) (node (lf 135805726941383) (lf 1117012562409111610) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 3375473) (lf 8781415873493153955862) (lf 42334217805837)) (node (lf 1400875) (lf 1035951068926492768) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 125355600674874) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361574202983892762670) (lf 9371972926716181774420) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013707411) (lf 1053925885017407512) (lf 7010528451209908797478) (lf 12013707411)) (node (lf 100067571941522) (lf 981877087944785944) (lf 100067571941522) (lf 100067571941522)) (node (lf 48934106603545) (lf 112155286781996) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 9150639028225121796196) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929289) (lf 3892674571) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033746499) (lf 1143997876692238360) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621381278) (lf 8412634131997808754742) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162395) (lf 6124985642184786214924) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 8191075026037589147668) (lf 4630585349)) (node (lf 11208532131) (lf 1035944471856726100) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 1144034160575987740) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175112361) (lf 954875276960628812) (lf 16175112361) (lf 16175112361))) (node (node (lf 647215) (lf 3473785) (lf 8781623039076013375510) (lf 647215)) (node (lf 24741897609229) (lf 1080989264223535204) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 1035944473802883156) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017710) (lf 1026943867054456918) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980732527781374738436) (lf 9060401180) (lf 7969786166841337839658) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 1035911484024389656) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272217) (lf 1117004865827602476) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529118) (lf 747678910258659348) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738724379) (lf 139646432804871) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021381) (lf 9371972893730832941080) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709957996704) (lf 1035927976699150390) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211559) (lf 8781325796003048243212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3490139) (lf 7969786154746709934100) (lf 1105927)) (node (lf 1026913085091496068) (lf 125353654517846) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 1144046255204073500) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288167125515646877738) (lf 8486529206778466173004) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7600842271574581133446) (lf 3473791) (lf 7674737332057157451802) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1144040758518464614) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1035951070872649824) (lf 14698569875) (lf 14698569875)) (node (lf 132507124760752) (lf 1144050653250650198) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84023517546404981246148614) (lf 100066833522742) (lf 7453367415764194721854) (lf 84023517546404981246148614)) (node (lf 32439015923739) (lf 9371765728147973521432) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489244874) (lf 1080983764853276716) (lf 122060489244874) (lf 122060489244874)) (node (lf 3252619) (lf 8191020976244990836744) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 1026920777309929483) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 126455112319004) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 9371954895824997842998) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 8781388846397831544844) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92919001391241) (lf 3359079) (lf 7453205264187376533526) (lf 92919001391241)) (node (lf 127005875298467) (lf 1035947767908483083) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 918834390816620598) (lf 7449731143) (lf 7449731143)) (node (lf 7584194605) (lf 1035944469373567060) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715081) (lf 83572212318232) (lf 8191264183819008819232) (lf 10805715081)) (node (lf 1369155862660497424) (lf 819738698689249304) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 48934106587207) (lf 1144042959487877226) (lf 48934106587207) (lf 48934106587207)) (node (lf 1728691) (lf 8634103170363527299168) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 126455112589414) (lf 2214797335) (lf 2214797335)) (node (lf 12819292335) (lf 954846689658306584) (lf 12819292335) (lf 12819292335)) (node (lf 69825364418591) (lf 1117021358502264876) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 7453340364479616499720) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 123154362794042) (lf 10805829787) (lf 10805829787)) (node (lf 14564253893) (lf 954863182198259740) (lf 14564253893) (lf 14564253893)) (node (lf 56631493189671) (lf 1008918473160097850) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506491) (lf 7674755338759085572108) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p41357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae417c53218f02030298fc771116a1f7c17f531d80c201ea98dc0c10f0223143b68076a447488c1365319900e4c4a98bc18324654c0e98180c0915b233445686f2a62b018401e8072a6270d741bb5311a54e1f7a987c17d01d60b44919530d80c201d2985c061007e01d2984c5a9094d4c1e0f49306a467018493888650f8a09ac0088005246549c603087750f3649c2931d26304e14c1e39e837aa60b03041bd93038f0e202644c8808a6031b7418652ff8b524bf6060923ba476088297dc11303e602341ae8335038a4ba493387a2a493005c06092490eb54be643287d0a5ef01ac107816ca5eb07d404592f4902f22d440b4823901a208a97ac377038a202c43287a6a5e711c496752f180a64bbe120825a8f071e0c06051a78182129c8d38780a5db4aa410e52eb80ae08fc12d52e98226056a153c35d054d4b9e268856b0a9d48560369214a5cb023415352e391b61fe646687f8a5c3499c3db52df91321f3a96ec4af0b854b6e15492d981424b5e3e888650efd30ae04880fb25212c2e5858135027230aa585cb8902762c2a96ac2e505054b4e39c88b9119a232a3b5c76b109148561729214a5a3236c42cc8cd10b122ee45e88baa59f1e2406052cd90a621c44704843919a210a965c27906914b2613d8348a58f12e436f47438e1e15cc3a152c584120e32961c35516b14b0618a836d06c54afe07c925c91af236446b9204a57b13348cd52bb81fe067c04252b98912037a95bc0f724bd486606380cd24314ad603287870f86030434c8272a5670aa4958c0c124921f2a957c8c50f914ab611d860104e54aae45a87c0a5531edc953c8b50ee14a7e032929ea54b018c060926502c51fde46c87f6a5470aa43acc7c90eb24942950c7cb24da0bea94fc03b00e51dee463877aa3371bcc39c919b11554a7694c8742a537481494cc7392336235a94bd18910e54a562f6922b8de648ac439529381fa4a4602980a8a4ff0234032823b24fe0aa43df928f918e1f2a931d2630f814a36032927ea51707ac0ed80c101461e044628778a4bf024402580a88ecf208c06087670f151d963de87c50eb21d943b6882124bd4a263c280c08ebf03043c087850eb21d7c3b6881d24bf497c03b528787364a1606083f10f0a4a0e45a881ca5031f144328820a4ff08ec136527d873e0fc293dc39f0a1a0fd293cc18324b149de0899260a4eb018c076818324e703043c087850eb21d7c3b6879724e301cc001815a85fb0bf4060526f81420be43bd926d918e1f72935c09724d3120c06f5261a4c20302933c8b50f2d49963cb9263916a1e12930c787237a056a17ec78905fa1f8e3b287e2a4bf001c1f8525d812248623c9c8c50f25496e031803d01d605f492cc0732437030490d876ca4af22643d24ceb84aa33aa92ac8190f6548be91787bca4a707cc0ad52518fb60be2927c8c50f7949360348084a497231c3d04819918a2062924c8c70f05491e04682cf01e248fa913d2270f114916032826b248708743de88c50f65490606f846d247f087491ec0c12477486c3d941d38126074a91cc11b02d548de3af877100f548d63cc88990f8548ce0ad807324631e4c917c8c50ed948b6463878ea4572364455522981e2487a131c09504c546ce04b91b2a44f09ac912c7650f89222646d88cd1111488e3e280c10eca1e22131c2ed0569097612e801f04c5075e04981d6a44308ec13541d78246075a90fc2f9243b03043ed921b918a1e0290cc0510151485e03682f1242b08fc14148a58da21da63b488a4a4271c143a0918ba3161caa908c0210066096a907c09303ad483624885a0a4171aa43a7424b879e13d2124c24904961c023b5c76b1181482610c85aea40f06fc0f052058e0a1fa23f3c8cd0fcd480e06e859ea3ef1ce42d891f71195480638e872ca3ff090c01a51fd8e221d0a8fdc5ad23f3210c8fbc8cd10d51fa63978742848b1ce412287e8915f22bc37951f5897a1b7a8f9c7ad108b22f442251f18e321d3a8f7c85f10e21ffa42bc8d910ad47b62a786f310b622f445751eb9082213646c884ca3d3478c38051e7917a1fa28f2c30b0606037a8f1c02f006217928f0c7170a46055c28851df85da0ac28eec2eb0565476e1ed8460a3b30f0400b8813118a1d5a8ebc43908c1227e397873f0d9e235c46c889ea3ab1cac8e9c5ad23a322ec45e886ca39f090415851cd80d2040414a8084a3430eb48d051cb812e122c1d68448a39306648e3c11b028947163de88c50fb5470e4628802a383032c06d8232a37f207c8dec8990f31185630586150e0146ee06880d7006946e633d91b78be246d639c8877048b22f446742438486091438051b3891a11228d8c49501bd41a624391aea04341bc810850520d146be1028598a35b15bc2d851ab81fe08040cf8232a3531c6439651a7918a20da8d2c2e90d89468604b848b0881166e04b83a72341165e2cd80db0b2d468e10285b9090e16728d0c45d090611028cfc54d233b1ce442b919b91b223228ccc2ef0569465e12382b0a32b1ccc33b84270cb921d64668874858f1ccc34282c723271ce43eb88a711a1464639984270aa5463e3119182a31b12bc26080dea31722dc8c4c8d911ad074609581d0a30f461c74a851d1d89461e29085271d05461626c84db0069460e12382eb05114606399856b09a215328bfc67d08a9) (ReplayFast.packedGroup 6 0x1e047bd87bd072d4a4e2d59346a46f178401a418981da06240ec92ed253d1ef689080ed00ca0b4c04880f9272e05d40cc9059065a4a7c3b688c50f7a09ac11b929122091f5e45387d68f034b841cb477180c248dc3e640c183de03b411d8065011a0b4c0488189253e1db43b888c5116a1e043e487b70fbe0304154822105fe0ae424e90cd2526438a9ccc18903b24d0e3d0821ca5c302341698799010a4e6411d939702ea066497088b50f9a0ab41ae8f6d20564e6c917806526854e6e076929ea6670194999539981f20b4c3cc80851ef2434403080ed06ba4e5c0ba819920a200ec039876d118a1f242bb539784024dce035816b01f24dca9cac0f901514dce00e80a9812202a23ccc79926e343649389122a66f01ac100819f02d549c689e87cb85ba1f16045823b06ba0ab43e588c7100a07d49b94799810a1e6493890d7072e022c169806b0402067c0b5801d02364aec82c87591fce039c02081dd24de0b0c3e0c29922091e2607381f501160b4c3e287bd0f82219446288b50f121dfc3d387db100e030405181c705fe0dec2bd849b0a8e1cec8a591a3228d49c69388396a633043408d925f26274c4c0ed81d91f554c4e7eb81dd20711f46046835d055a1f44432877f24be000c05052d985a64b62974c7cd116a4b863e0806505a64d0a96cc0f105f149c611d808d05a61d649368fc901ce0aec951526d865a4e2292fc08d03ea0d7498981c48f330b4c89090d1011a07d41ae879921e203c495b8fe30576076c15587d110ca1dfc3d393948f4302343dc87b51132231c3e787a1266d488693687ca8f3302340358201033e05ac08d90510eb23f8c07382bb008207743cbd2d905551d6607f925e810b1e5c042912722a2436c8a090a505a207cc11d875921ee03c495b8ff503b60cc40bf92448eb308ec08981f301160b4403287591fea0aec15487cd116a1f0419892208eb30b44032833124421f0c44c879902b605ec95f9060810b021486c9123227a428c04581f506ba0b7411d833526e1021616992b70eb249c486b909b1fce022c0fa8113066a039c0529105010a43cc0ed817f07cf07d491d92e104390216027806901fe0f9c0ba829901090f9e19a9318814b039c03282370586010c13587c50f7a219446287890ec61dfc3cd87db0182005c052816305f60f9c24d9145080e451a938c2d3011a08ec974927120e94e56050800303894ba611d808d00ca0b4c19a9395066a08ec046806505a60d7497482aca72b3f2415d82a925d34ba43e6475985a644848688fe3011a0d7407382bb0eb20aaa9c8c47d26eb44cc203912ea63348ec3cc88990f860194169826b046a08dc88293038532096a974c8b50f824882938c35d055a1f3445a87c100ca0b4c9c39220a47707d4032833525d141a62dc90688f2f1e5c9c890da80f703b403d5233806600c413091db02991e8e9ba85a924751e5e9389233224644847bc90d1211e4e1c0bc4577811a024415682392522440a0bcc11303ea03b4030835d011a0b4c0bc81cb0aee44dc3cb817d21e203e43d1479783ea018416992e926321e5a3d1c175030a4e4c89a45778aee4a940b1857b0f36202c1be45778af215dc981837c82f301843d188b50f2e4ba40be817921e24e1695f9050a46749c49c382dd270a3db486c907501da07e49879233219205e495f902aa70b0b7404581f5270a0d7411d9371855a1f2c4639370a70b4e1489e5393840a16dc11943fd80de0ff29c2c2dd03ea4e4a989c7a505594b7e35187528f4b4b7c3d25271a70a4e440fa9387272a448c8908f79211e0b4c0768183262649c4405c86510154e560fa82dd272a3df48518feb0306038c919539585ba07d49c49393a1363dec98bc0ed262d4e2616e806503ea4c4c9c49220a723449c8a88f7f214a0b440768183271f07cc9c6c33124654e2e16e81f506ba48841be93898f8222d44035387865a0cbc8475385a1a2436c7b690d920ea0b7419a80ed030607e491953838ae6353a416c80d1059473602791cca6cb01349b25381896a11829bfc8c50f3d4df6087817702b54dee10080dea6f308fc12f52b1a5620ab28ccc0952331152e2a5919aa6ef03d490f537581ea11cc06047878f0e03029b9c32d26254dc64029312a5f7019497d5319916a4c629b7c53f0b854db6084848501bd4dae0849369890e037a9b3c4bf0b854d960cd8084a6c7018492c53618d9a12929afc08d25494d7640c876c8ecf0184047876724f9471603091c4a6b74b841105327873e4c9a9acc061032201cc002826aa4c7498c060535785ae48829aac10926a14d4e40d8827918e209a9a8c09505c6037a222c0970889499603080c10f0223143b68077000a488a40ec1050465161e39e85868f0b0304932815c80eb03043c08785118a22d43b6881d00ea001c1f7534f867e0e329a6c0fb2691112604b8448a69733d467d86951a054d2603682e501bd4d1e03d92a904414cee0fa808b26754d162d184a2a6870cb491053418b46129a99fc4870b414cf619a9232a677044c99cc33525494cde156801103894cd625b80dea66701dc998d2a70f99471617f91c5244149f6237806124f94cbe03083f0a65b03043c088c5106e1292913d22701814cae030800700e91e2e3c580c0a65301840be815ca64f195421651a78b52469a992d2a710751d7e030875ea647)) (q (ReplayFast.packedGroup 6 0x494607382d1046e0b0c135924f24a145460bc82d100f60214194823b22a23f2415d92810551454611d82d122a24a063e692ab04d549c695591dca2a30ab4154835d05763fd203dc17900f6454493890d8a43305f48e7407ba56e05e4042832900f6435c8a08f7b03ea03b494090f3118a062484d905900a248640ba819d22924a4c8a392ad81fa02a290cc329118a486484d528186524a0411b91052547014c9ca5281a57e416401d80ed05a209ac060d2250eea01da03dc179256e0214194928101823dfc87b91dd244a1dd40c8807a818308ec168832923ba1efc912928f0eea0ab41ae8f6d219203b406088c5205641d490c929d82ea4c7290cc11b243205b2940c329253a3dfc8ee92250eea4afc9409060a53b0ca411d82d123ba1efc912928f0eea0ab41ae8f6d257e40ac940c18d273548ce8a890d9227a0b641ae81f50476201695182ac869f044492f4347868e1be41a74377a5020fc20bcc08506524344893912122460d7416c81791fc60aec15587cf1012477a0bcd0d1224e07d489082d906ba448c042832901224adc7bc80ed02f2423c03592ad21e20ddc94e880520a24a3c028811b055a08d411c8035220615dc05780fd24654ab686881f506ba03e416c857725471f3c4048376a53f4a9c03b407b80c201ea3d1c0f50f454a760f59398a48b03c4922529380c24a4a94dc2cf25451f4616c87d0a4670084919526f811249ba911c0652445498e0329262a5231cbc94e528b85be4ad293fc0e5251549ee07593588ecf11dc3b351c585a247123b2c0670ec9496e0f6925aa4bf0b6492f525380ca4e2a153c08d054d484e07784a2a3fb11cc984517f85a60bfa46cc08f264d161e240858691ab0b7499d48d380ce4ab2468c47924f5233e397929a919b07b49be48cb80de4db2463c1ed265123160f6930e917b11c499748b585ae49fa459c735258122be3979212914f1cbc8fe407780c201da03cc06100f11976398865c8cbf1cc432f465b8e62196a32cc7310cb1155639985548aa31ccc2a8454d8e6615320e2c08b038909ae032826a8553023415441c78116071a0e5c08b03950fc603383f081430224050442b811e10aa1f7c06707dd0fd603383f487e7019c1f941c981160722137c06504dd09ce032827284db0194136427180ca09c20b1c06302c50576031815c82bf018c0af416180c605820adc06302b510a6047842881470224051489d893e45fa156c08d055910b6047842c8e7f1cbc39f43618e6a0d822a9c7330aa5153e399854e86d31cd41b443678e6a0d9a1b2c73506c90d8e39a83628e831cbc3a042ab811a0aaa44dc06b26c9226645e88ae823322f408c4883917a220a428c8bd10a121de45e887691272334459482f919a20ba3d5c8cd0f551d7645a875c8f2322d43c84871918a4c823abc8c50ead20964628892901f23144124801901e20023f7c80f0fdd1f6640787d88f63203c3d8486f90e221ba42fc87110bd214e4388852909321c4424483590e220d23d7c8710f5d0e8e45383a2911b229c4464885914e2212419c8a7106521e645388788ec723643b1488791b2221a43fc8d910fd2036406889c90cf20344334855901a215241fc80d107d2196432889a90c7226443147f591321fd23dcc8990f711d6e463875a902b231c40a473991aa1ce2464c8d30e7122ce46587389163232439c48ab91a21ce2408c8cf0e711bce45986f28f1b22c4379476391561bca1d1c811074504663c68118802f1d8c00b47618ec2005a3aec75d002d1d6e3ad80168eaf1d5c00b522181d601ce0308072a3bf0d740fa82d906ed47760329356a39f044c03192528f7b07ac3de519781ee012c926518f80da4b528c1c73325cd1d0e3978742a27301a495d4803812a47723e4c09523bd1e7e04a91ce8883025c22040af812202ba3ccc06d231d0a0e03682828887025c2214447812e111a144c06d05110a160368284850f01b414342b1812a0ac2159c09505650ad604a82b48f2f02548cb42b7812a0ada0b5c06b02d505ce03581728157024405540ad812202b20b7c06b02dd05b6035816c83a3024c0e841cf8126073a0eac09303a91e3e03691828f130bd495c478180d211b406f82f5227211d423f9374847b0b3c04692a2810b021411e8781224d06260f581888f030e5c8a0823b21b6022c8a882d1247241843c08ff501ce0aec02081dd25b51e0686d923920c2450411d808b22a20b4404880f90eb23dfc076939702ea4a7c3b688c50f920aa415c9291221d08f604287990f024dc4169823d0f1243447e490d72192022415d823b0552488496c478983ea1e24032878f1ef63f9c87980ed0072076c0c88073a5da01ca3c7c08b05a60d74974478981160b4c8908f7921e23f8c1ae80ed03b600e415d8796847b0b4c91c92e120b2435c8908f7b1e9a3f9c088803b011607d403280ed03ba4e7c0ba929f0eda1dbc196926f118a231c3c4827125ea0b143cf88030f1e09ac1ad81c706f604fc11e870d25794e7e100817180d605c29cec237220a4cce130864504b54b8691c82d3011a4b8481590d11eda3f2401d823b01da0aec99982a8a5c3023491c82d303ea0d7497092e984764ba415653479eb607747a852e1811a3f8c82882bb0222077415587a5038948e6100806b033248e23c0c78126e11ef6045811103b207123c0c799010a) (q (ReplayFast.packedGroup 6 0x4c4c8b9c19b238d3e0611d80f11fb60b440329247043a11b43db87bb25561f8c94682ff0bf61b24347900505ea445436047a3857a002403d92b70f4606440f580f11f020144984925d0192031c07e917322eb4bb498e5173a16e45d48b9819d238d45d6078931d01e2023416880650eda1dcc3ba924f10e21ee43f191dd251a088417f83290b4e1a3c1c691750e9645da954c5ab263a4aa410f52ed81e20234168806525d93e067c081eb01e2023416880650312412c02980a901fa41ac976938a8f471e8c0ba817f03163d9c97a8f5a8f4703c40428f7700a602340f582d100ca4c247b3806b041a4e8c0ec80a91eb6032c07e8f890f463e348e3819d1f1616ac11087b726ae4aac36486cd251a3e3c2fd93a0a747024407882d100ca491c10e846d0f6e1eec95587e3251a0bfc2fd868f0d923e3c17a935901be1d2c07e8f8d08e63e229d0c74b26b14e7e93393998662473a93fc04508a611c493f4781857e1e023dec7bd272f0c4c1b04009a1a200248905373a6e611c40379154a6cb4d94238806f22894e463fb88b0a717038498e537d90e21e2c3b6882326f94e1615e90c8a6fb01dc00383eea6e711cc9b9821122b54dd62868162a6e711b423a936d81be0bd48ae536588e64d94108914aa6cb11b423a80df05ea45329acc2f50d894d5e16787bb0fc60bfa88ac66f0bae178c130477f874a0ff215ec00904760b3c03d877f01da0af488a8fd7057600e415487cd254e4ccc986533b8bf60e6423683e907fa3fe288ac39100f50af63bf807b222a0af4999c18d207205d40c1907f25eb083496042bda22a1dfc076800904760b3c03d82bd261241fc106811b263a1db4927826b065205ca7a4c5fb07f91e960e287a505590af688a877f1f0243bc0298f4901da002411d8065059e023403d903902224e6c01d876d0ede493c9578757245a09ac94682a9055a17441948715057a0d7c97a813f099e466a994c16b005e098412d86430be619bc5e352f5837602a443880c9018e03f41c692b5a1fa11d423991010e9643fa88ac77f001201ec88a92bf031a4ad296bc24304c14ad607680852546412a94dd2250eea4c7288ad11525463e04101823b059e4c24843819920964e6c3b6924f04d60ca49ca801d02e544569518f81040608ec16792bf222a412c9cd876d249e09ac19493729f0303b416782b925ad1dfe004823b011a1dfc7c092b51fae0aec073929aa56b4ad407a80e726514ad611d808d256a4bd47a852b582ea03fc95a9364a5eb0aec94d4f819f024cca88bc47121f53e0688b92f5254603d495f8f80a22f1dfc88b92f5a57e3d6c19292a31eed4a0636682fea22f0024951842125ea0ae495f904b031e445a3bfc77f01ea039c94093299ffe107c7a852818efe03d49408f71083e43f2940c009256e4a8c11d82cf1eee0ae415487cd255609ac19492811eb648e499d5281864a3dda8e4d309216d44569849087064a406a7c0c41f20d622d619291148eff002411d82cf00f64ca445a8fd71ee20aec15487cd25f24aac3bf826b06523e049ab930920fe083408d816a9f033f5c9899359207122d611d8065059e02348e48f51057622d415485fb0f9a4be493392ab0efe09ac194928124723d9c0f9811302ba4b3c1f6846d1f060ff41cc83a5002e01147c052819ea24d1c9ac8f5aa3934a04026823b011a4a6c15d91c926e14a069b29281033e4dc415d936ca6e34c247dd536d84760b3c15492f90efe4c2480d8fbb008207740505281809e03fc940536584763f6e046808525360aec7ed535980820282994c00926524afc7b89357232e021414c90eea6af066c997533ba6123d9a994d32926674adc7b852a1859e4a8415453318cf6224a997d30920fd4ca607c92b71eb60c947bb932780a602a2990d2ab10754c3e8da85eea6130cc48ee9235239d4bd611d823ca4df215c2a6513781420014154477d8efa1ee410e456d90ae15b42a64009801243c4078926f1ef244dc03080f103d60b3c0468191010a440c02980a901fa44cc98e92ed8eda1dcc3ba88710f721f8c110849d05fd4ba63db92a726394b9e0f581d90076488222fc45f01554b5e11c803d05524cc4986526f801243c407892b7226f3f8c0ed82bb059e0234937800525351e06021823901424b5c15443ab8f02084489b84732721021604682b90755002603d80851fc6039c15d82cf001241440ee804124dd48ce0c6930c8fbb0d5447a40099fc600247bc803901ce0aec16782ab85f24a7c3ef4009a466440c0d280ff00ae039c15d8203059e023417c929b0fba0024002928f24de0aac0dd921f0f0200a40a2523381ce0aec04683ab84724a6a1d4c3ab07521c020bcd30d2462473a042c0852546440a042c325270901ee042832902f201ec91952e181fe0694026924ca57707741a7407b80f60e5a8a8c8c910de16b22bdc2d101ce010c161926e80f702140bc915121ae01ec7f3834701ce0ca495d8f7b007203048a08fe7068e3dec168832904d609c411a8011046e441496a857b20b2015c99952db8c8a09822bdc0e703ea022c1688065031a15ec90d939aa5ab08040ee905903324b0608d816ca57b20d4464457b8072039c168926f058a07d403b876d0ede1dd49bf91c30ef61f8c0e3837b01460bfc38686990af6126c44f52bb81fe067c9289105256b013c940c2992499) (ReplayFast.packedGroup 6 0x1df4050478985ce08449b5449d84221f0224dc5ab09450cae16c835d256e3f8c0ed80e5044707ac9a141b987360fba0c4c009072606220ccc6a501bd062689090d10012449c1ae92b71fc602948818295009e44e41a3938718f9029611c92bb20a201ee14d92e0802f30ac881400980f6002486c819902ea005c7be81910306063487a90a30312417200bc017014a127487a40a58f120caa00bd13d0f6a3fac24d912305ae088c0ba820301fe49343de90a30372448c045801701493d3640687c6814b08ec16b8065259e4be405241b983724dcc014816c8f7b022c16b806503e6061c198915923ba1074205922522ae4bcc8aa47b58f12126e87a819509351e2695f905d031e126e21091588333002486c913d224601ec0cc8f7d2612428c24d878921e91e463b6931c8f1303ac106931d0eda493c8ee832925ce4174347c11b02e5126e89e93092146126c07080ef01c6455c7f58091080a45543ac915d0c021a3a3acc20d00d61e22347c2d7251a48940548775006e01e224dd30921460834035823b01160b5c032931d0eda1dbc92792af0ef648b48ee928d055a0ca491c905d022200ec3ab839909363fac0ee8781027e028c88484e308960ee48a9857b80b617dc1f1449b8116019404880f90af6455424d860110e245740fb87c122b515ee088808b08121014200915922ae454c9b984e710e206ec09f41998012448c89e82d700ca43640cc90f5083e455c07981eb01161034210915522b211c42d588710f66087c0ed92b71fd5127607981b8893711b423f936c88ab0e6c3ad4199801206643ac832b9fd603a40dcc41f22ad0666004913d2246436498490a305ae1d647f582230331005e14c91230476022c16b80652212010c15f8781081a106415481b922aa454c97c839b002d088e026804f20ba44240ee8780833308ec16b913903320ca48ee87bf251e029615482bf0149066616b923920ba07743c080a585324422004c07b044600240ba80a51ef606440c1818d21e6426c82c818984064b02052c39121e6065421091488013002411190d700f6029487981eb03323dec0c48fe7058b00e40ed922083130194168808b01e207ac9c7909b031241641629147057a4ab2162c11b252645240ce92f7229611cc97f4199a1e6435c0f582d106d606649cc909b041a039c34781db0af644141629245046a4c0a162d0d721e603c416881992732426c0f581db043a1edc3c887b50ef6492c032808b0f6621c43dd87e305fe0be4162845506520cac24e445583b6066c0d190592292044402087bd014604fc3fe849b09ce20cc22a449da1ae43cc0ed81eb1e9a05ac08681c504cf4e441b0419983d603c43c987b3043a076c073d2b71fcd029611180a501ce03b47f387591ef5029603d82030012088c86b808b05a202947bd938f21363f6c7f38039261a1db43b787751032493c91687e3236202f40fb914b093a06840cc914920b204440ee813f064a139c882914300b6099c13582350bee0982133c2d105fe1b24200914504ce09b4928c01507e1099e2fd8267229a491e24a93a0893b3dec168938f213649447bd8039261a1db492782d1271e426c24e826b046a4e728d8cf7b00724c343b7922d0ef61db49bf82d1271e426c101808b00ca0dac43892472362494600e816ca48f06840cc914920b204440ee81c7038a04fc05180a1099a0c8c273868506c21ff43ff883310be1154239854ca3630194168808b1ef600e4986876d10e211b4927937f271e426c101849d04d609c400885fb02da00c408d83fd20b245140ee847108fa071c8a3914b20d3151c834449d865248e482c8325093a44127edc2231fb545de1a1833b0e01099e03285fb04ce18043ad9145073245d624883fc9fb70af49ca47c185ea46c23d1c5d70cdd1276194835326510af6028805309390296004822321ae1d647f3868f014a07cc84d91390f461a3c15e91388d1f0134027849da0b208f61929104814b088c3ac8fe70012435c04582d1093a067c0d2909b20b2044c19891cf047a02943cd9105244a09ac11a825a893b107c07f924d04461d647f3807b0012435c8a3849d0d1e1e8e91c832924a21f02347c08b05a2019484d8331239e1e6c8de92250f0e09c4236936508e217ec01683fd2289127607f924d057b0a6486b8fe720b207742bd9104847b044404582d1066202943e04223801208ec11182bb01ce08f2111c2bd1f92088c34793850322065424e468fa57e40ac0c6818f093b3db421090e48447002415e8fc900f61a3c0788085219a014c24e80bd03da07c483a90e7256e3db43d180a901fa438c1118215015e112c98e8f81a64a128a111c11b25ee067487285ab25d2088a3d1c49d03e2439c0f480f1010a4334168902b27361db43ba924f0fc6477417f8329264e032407e838d21c61d2c36690e8893b03c404290cd00a6023495b8f6d093a40ac92e80fd22ea438a24ec0f105a201949cd876d0ee61dd443887b90fc602a411082ff01fa1274871468f857a3f2486492bf20560c9495190cc857b002403d82bd0f461a3c0ba817f03163eec97a8faa8d1f08ec078808d1fb607ac168806526e23e047a881891f56015c8e3819d20024c743b687730eea493c43887b90fc64a34236822105fe17ec2d386c90d1e400c9d090049f034dc411d80f11fb607ac109804f1f02)))) (q (q (ReplayFast.packedGroup 6 0x20fc253413f9f764aec80d409b8082005c16b823b011a0194004809b035207d43de84551fea00e4986876d0ede493c957877b245a477415682a9065206ec0e082bf2472028c3ab910f20c2112c1cc813f09c60ee42bd915e88ab07d43de92bf039341841928c2b221d06a6004801700820e540d4926d1fea0b1487b41a9822e43dc973925d20c1045e16b823b06ba1dc4156409b85ae08ec08b90a506ba0ab43e692a7262a4c3484380390135045e16b938e813730ac7dd4041802e0024020809b1eda045c83a81a90391087e35a874c835302f4106810100d20b9c16b8393219207c4873829b1136115406f87c1092243a486e8601251a1f1c0d4830c83930834080806905ce0e4c864821f113640ac22a81c903be4adc7e44455a05643240488fc903be24ba10fc101041a01a417382d7047602340328295219a087c06f846d0f064adc9478fc9057e0aa210fc0911f920afc19288f5033640aa08bc11703da07161c990c8822f045c1c990c9043a0cc493887b6822f4adc7e483932192077c19881172055026e04d810101f604147a88f7103b607ac08081091f1204147b880cb05ae0234032830b043a1ecc438847508e211cc7c78f831f1a18443a591a48137026c1c98f7103d60b5c9848f67041a01ac17381c51ea2076c3c081c91eee0a5c49741c583d602442bb81c883532034364869a81370b5c0e28393013606a43c0820d05ce0e8c87781eb043d0e8e0348295125e037c5f0830d0d4a19b210fc20d00d20b9c1d190ee835302640d4409b8726019416b80430136023410f907f0832107c20690ab216e49fc857421f88aa087c10e445585ae02340329399237a1e1c20f840d222e43f204dc2d70476023403281db20fe044c9cc8795251e0aa420c840d013643e422a90fa87d34e6480d41c5872607141c992b71fae07ac106806905ce06a41d1c1c90746020c49743a3805208340b5832924864772111c6a30cd906a60d49312838b0b5c0468065008607147dd9399237a1e1c20f840d1ffe11c47fc421fa73e1eda0e2c091008601a417382d7011a01942bb930920fe072491f82110389072616b808d00ca49020e2d0b908fa11cc85784072391010e0f581f320fd010600b82d70476023403280090082040407d810502123db47bf8f711ea21ef47c4835d03b61e843d282ad038a087c001928f0ef21e0c24c80a28083005c16b823b011a0194004804321b63db40e490c903de4adc7e4804120ea088c196821d0f6e1eec3d987b92556202c438827306f611b42fd873b251643a436c91a48447077c81581a9809a45ca020d2b71f92072486481ef1e8e0b5c11d808d00ca0cd40d4902b0082077c466810f0f2a1e6c8de87610ef648b494792250f0e44dc051813f04e60b041dc84cf0ba20fa41d188aa83530cd495b8fc9039243240f7811785ae02340328117219a47340d490e5083e103487190dd0b5611c497e411785ae08ec0468065057e0aa43e6928f24ce4aac3c1816104e60fb408b41c985ae08ec95b8fc9039241d40cf91cd219a0afc7be41c985ae08ec19a81f9039240ac970829523ba43343df82bf251e0aa20e4c2d7047602340328041021e056c3ca879b237a1d6c912878704e60fa408bc40d21b9010e00b82d704760234032800900863fac3de90a304463ccc7bf8f7106ba497c3e887a1055a045c160821f0f9e4a3c92b8783116215b40e4422385ae1e043de822321ee443c14a91cd100a226c83080410efa028c20c841f22be114c8b04805a1ee1ef489081a922c620143c987b3043e107c2d5916084470b5c3c0823b25764bec87a91090336473411190eea147026416b823b03b64c4c7b890f7009a0d7415687cd24ce48ec83f9319033605127f5c2d7047644f47f58f7f06ba4aec86c82ac9fd70b5c3c09123221e0a5402792e1227241848528feb2146459c8a1c2e90db20c32891c2d704760d7492f82ad021a1f349559123266e0ca48ee513d81320b5c11d81dd227a3dfc9a383ab86ba0ab41d587cea27b1f2c830804d034a4c248e390a4a2474e1c8ee5121884206ba884c223207143d6111907ea1b31f3c7ad83ab90120eaa851c2d7011a01940f9928908ea417620f91609fd7499c1928805221e0a5489c4fdb84760b5c7bec2a90f9a4aac5e8c32d23b924b6035937a900b4e6485240438086005a3dec1f503d643da2bbd2b701523dc402881d91eb5010e16b823b00863fd4039c35d03ea0cb44024043a56e49b47bf4017801243440218f79002e3f8c2bb892d21e207ac3de80e3007201ca496c009072615da3dec1db072643c22bbc0431ef2005c7f180e30072448486891270aee07143b6930c8aef434489080431ef2005c7f180e300724c340ed90f103ba4144893876d23860eae8ef832924724e1a00bc00900863de486883ab21e215dc3de803d002d1ef60f59220838b0d7416c937f255e071400882ac8aef03ec0ec925d20a107161ae81f503890eae0048043224243440c48f791856440c01e80fb05b20d742bb832b8f9a4a9c03c42a18056096a111c2d906ba088a0c4c393224d010e004912121a2062487892b71fc6076c021910306560a545e682a117a10cae8689121031243c495b8fe30012010c88182950656449c8788fe301ca43440ed81eb0202022c497892d075648fa021c0e503b607ac02182bf0f6b) (q (ReplayFast.packedGroup 6 0x28c0d2804d05823dc2026c11101c2005c0ba804d0011069620f81c4814703a408880a31ee203cc7c440a3a56e028a074c111037a06947b692bf01d106960d281bd802e05d400481bd1eda40ac8e681c8837b00241c98009002e010416b8175057a06f20d2c04100120e4c03d81bc8223005c08881a5058e064486442c7834a044400b82c7002e010408881a503221f2c87b432b8bc648da163c19126650b1630c861f0e01063e0c6819120710446020801702ea04440c78f6d1ee20714160c1bd02fe4bd47b34295866a477a0e2cf7103163d6a0e0c41d032a43920c7c0090202010400b8175031e0136026829b2499063e0c790c9031640aa0c7c175239a0b5c95b9313031e1e04825818b21dd063e7d5818b1fad044602082d70476005c0048111031e107c14a418f831e3db41c981bc831f0704815841d031e4392088c00900820b5c11d8111038a0a5614a8f6c837b0b5c0de429587260eac7bf41c580f60022088c009008208ec032801702ea04440e28f6d1eb6063c7c5810527263e341c981f708e602947bf41c58012005c0ba91cd038a072481541c58012005c02081c182ea47341c982d7038104460ba8f8920d6473445a4041802e01047bc8111032243c20c4c3b1075e1c02088c01702ea01047bc8183211e0634828811b00e708040b64041802e010403990f101e644cc20e819522690106004801702ea4734881823921a2010403990f103d606540bf9135211e102c20e811b225e44cc0338471014a449c073c20d02d9029604682d906ba4ac2039c009002e05d402091cd2206434495f8fe3014a0622020c01720a201040c590f08083002400b8175239a440c82890d1047201047f192bb031101060ba829b232d005e0048041002e01cc7bd80eb072a43ca058d22f04d901ce00b8041034a43cc07280e6802f0104004807301d6005c1ca90c8802f010403980e301d602d400b800901623f5c3e283931fe902c602080e124ba0104039801700120714173809101de03ac11d80b1016a03840328393207243f4088803b265e08343ac88cb220243ec300928d0f7e1d6c1cd90f900aa117a0e2c04100e603ac00b823b016a069487b903906ba00ec19582ac834b0e5400440738082005c00480731eda069486d92b71f9203940e241a5852a4adc7e480e5219206948e690cd057e3f6a14ac29501d33f24074841f21c50a568158c2b03930c94866407380120e3c03940a3814603940798ffe81473f5c07490fc813710740d740738136005c11d8041016a028c03990f701e6417209fc29b113501ce11d80b500e5026e04d8009002e08ec02080b500f6028a04dc0170476010405a8009013604fc14a87c503910a5614a811124be3fd407290f6852b40e40728faa827f005c11d8009008202d404d8295256e04fc0cf82bda39a07063e29061064a443a09fc1c1027e03a482e42959efe0d3c7ad413f84764bec09f41c19fea4bec7dd409b838208ec039809a838306f489e92b724da3fd20dec23b014701cc7bf409ba0c2076487b40438d561d32020c0410012026c02190d701463f9c1c990f303d60b12051c0fb057a02a2050c4cd0a99010e04d804121ae005c00482f722820b740fa832d271e06ec84d80431fce00e4986876d0ede4dfc927877b04d600440de80a1038e0b1c05141bd83b64b54879404385ba0cb402181bb846e4c54917826a813700241c780411ef6026c0048041002e435c8a081c1037644148e6804f052a3f9c1968101037a43cc0ed83e721360e8c0b38bce8377040414d81ba838301047f380170012435c174914d22820cb40fa82dd0202022c03283010376441402781bd21e6076c10e87b70f761ecc955880b10e209c434c837a837b44e4970834720b207745e741bb865a0b7411b826b0f8646f491d909b064a226c82c409ba56e3dea021cc2b2209010600b80090082026c02181bb1f9200e47a3836b05ae08ec986876d249e4abc8ee82ad05520c541b182c1272106ee02181bd037603ec04882e705ae493c8ee928d07260cc4864907503e2045c8738495092243a430090dc837b03ec04882e70f220b5c0468065249e21c48ee846d0662045c83a4043837a07dc0f581e905ce0b5c11d808d00ca010c1c98fd721fe00e4986876d249e4abc8ee928d055a0ca42fd81c1071a1d5c3a58399220218048ba90fa808706f41c980fb012207dc0f580bd03d20b9c16b804321fe01ac08b87c10922440487d86010eca4a320dec3e905ce0b5c0468065072615b4063810908aa06f401c803b1fae3ffc7d59293023640040ce92f7263a400c3b6847310e106f611d82d70ee20ab40468065261a1db43b9924f10e21ee48ee928d06520e3495a82c5043a06f499d87568adb0b9c16b931d0eda493c8ee832908aa0834032808d10e211b408b84cf805205ca122c245064d115616b9371058a11521f4c39305ce024407d82d700ca023498e876d10e211b408b879308aa126497383e8893303ec92e4455a71e41fa08bc06b041a037a04dc0410136002400b811721b63f2401c930d07731db49278bd083771db498a8c2b2199045e86d80fb065a47749128775261a00dc054409b8082005c16b808d00ca002404d80fb020a04243de81171fea43dc8b0803903b64c2497392a9261a429483091630eda046c0ce92f710e211cc8b241a98eee) (ReplayFast.packedGroup 6 0x33404b80931506158c2c5838d22923f527e9c095204e3f4c0ed81dd20653f4e8138091012a3e840ec8fd2a2c314a4839c4cd09d524f604b809320e523ae47581350276241a475c8eb027224f28afc4cb0a3e13aa8aec71702ae147c09b851123d613aa882c2a5084e44128adc5c9054a109c32f51598fde212a839c4d70ac940968128335201e41cc0ef8fb4a187182438050258122024c861902503be3f0a8abc8ab0ed21b3a7e5caf1155a03440618091012628a42638fcaa2ab1cd49c88366a2a719e415283670cb6453644687fc914b22944554fcb893e027c7e550c5915621e42f55027812202540498fc5218a077c813514b911a196a8a4c9eb06da2baa887ca9306da27621d7c477075d1f163e2865a94434a643a04a1b812e0254339867d0cf628843d18a1aa18f025c04a8222a06f40dc570867f136940de3398679136d099e39a8266a05340a433d867515c140a655c8673157d3f5604880932052443c81b81dd1fa940a681490c6a28f19f4464514586a624e28a0c80106c544f69c88362a26b025c04a86790d0644d44f551378ade153a89ac7a313c11dae3b584eaa267226446e512f9ea213a2893c6a30dbd448e39588b9222f21d444986e70bd9133e06684cea05340a40ef8fc6a21f07640ed8fa49fb307747ec510985d6091c1425103a462056a880c2e5047e0a2c14242678cf20a94133424d849a093c38050ff811a0b3c96750fd847e0a3414250fb8b3e031c26350f988ee0e7c1fa9353085943de2db859ea1eb11ec1cf860107e943ce30083f2a1e3044c3c250ef811e11e443850e985ba07f49444185830a0582873c5a50b0943963868740a1bb041486dc20301bd436608290d7840a037a868c2e30f3d433607f804f2499432633d8a3c91af235c45b50b98b9217ba857c44f089a3e9a855c769117d07460e883eea14b3ebc0c28f96a1474b442a7508f820e03e47d643a388e20e8c1f9508790de232283fc09505da037a83ac10f02263e623c2c0630f09418602d8034a0bb032c064874b0d854166167823905720aa2828c207024605ca56ec2e5051e0c3256bc85f11c22174446868b0cb21b8c39f4acf8a7e16f254ec2130b5d29fe1979092947b171c2f64a1d8996146c275494d8c0e21fc43945558996155248dc5c725291e862d7877d90de23822aac51b0e8613ac42288dc829f04740e74149829e00740a443658d161d020f1c7a10efa1ebc044894d0116078c109855506ca2a749b385c3159e12cc33e8a1c86cb1ebc0458089129a0794097885f06ca2b7404790511ee228f47ff8a7e8aab1ebc044894d0116078c0f2855515ae416454e8219123614ec09d8a3ca0b325342aa8ad70a66150451e8137123541464a6808b011222d281cc7ab10d51e863d09038a0970f3c27e503986ca2b7439788c8a057135c125500389ae13d27f5c2ef0f3d2ad62f58a6390ee222a4c0c8ab0ed21b523bcc0fd015515563bc8a63147a3fac28c8981156a023c04484fd09ee0edc1e78555143a2174340883308b140062b785ae9fff135c27b4a639fd614745314feb9fd622e41b28add1ff31c143954ff5845e170a7f6d2bd08b11d8633a87609fd73fac3d0c9810f413fae1b28add0e5e224a7f3c3cf09f53f8e42188751fb717ac37684e89faf14c427b455586ca2b74045808f0992135c53f8a630af21552501c67314053f2626b84fa9f77135c1ed84fa9f1f0f5427e49818c8a26027c5c8870fa53e2629884f49f070f6c2fc4f7f89d63d4642488c894071a2c32e4779825e022c0468a031ea21de43d44f7d8bae19a27bdc4390abd3de63d788c89eef0edc27a4f51811602247a84f718ade15427b6c7b103c93d9e2668f5b90b621142754f5183ca25327a3c49f0cfa115a799c5db0bb200d25f0c4970b592b2e26b855e93cb479436f49b18412073a497c6ad01bd22d609d81e491371f641644805841201023e8c53107aa13d23e2c88d11551f0629885ba8f7b1c043d2c129039d0d963be83650f432ad434189b086cb280c1b289b08c331fdc3d443658efa1864045808f011a1a1433c867f143a2b2c56785d70d4619a43a6874f0ad20dac21c836514fe1e463ff885f0aa11e06176879e8efb022c0468a030ef71cd4458877986261fdc1b34771a5a61caa3b7c31306cd187e04780890c3d1d86047808d0af5187e24f84568c331c6456b872106a627922bdc5c90cbd15de26685528adb0bb4962455980ca2084941922525120034136445f812203e406f4455803a096a1f4c607110a1e321bec35d06f90f9e2228449074e11aa1d8c0ef01c603b47f643af873e0eae1f883a3a6ba01da1a7c1ff03790b1e102810726d10b06031850d11a246fc0b142bd8bba19a211ec03f07e207469ae930c8097012c05541c985d21b6c24486c0838b048c99b41c1840e048c0e741bd8ab207420d2c2972601063e197815a827f14fc2e0411183f20cd40ad40e98bee0f8c20a84f680f70474026c1ff039d01060e781d30256157a00bc2b904724a82004c009002e01040268f7b072a0644879404d82020134879817f0316426c09f9058809b013403d90588147022c03282dd03ea489a026c175239a08f2020c01702ea00240208111009a03ac1ca90c9031e060c3e5907f25ea43da026c111002e03a40268f6d219203cc0e090e2809b03a4020801702ea))) (q (ReplayFast.packedGroup 6 0x268a529c29f084a19c2521c8ab111a196242ec88d10b928ce0df9152945306dc1b149d993b22c1c09c8c2693b304d409d8b84939701ac0b6802901bd271e03682850056037a4e1c733062a06fc8f649b58d5226ce38f874c935f1c1c39549ab8a6e092a4d3c5c90bd5268e39083830ea12226339856f13461bb4372865911121cfa4d1c56f0ce62b5c48644e58dda13942f7495b8bae1e8c7f58668929f10e423449398d0a027c49ac8ab1066116a486c56f0a9923ee95e889c91d71a242e78658899f0f241ec803488c714d47ff444f80aa02ba0a3c53b0e5902c60588076801300240a38a1106a6271a0a3c0090c9a258a004c4cf1272002422789ab08c626940a3872d139623ac4da4147926a025c014801b012614cc2a08147134623d4265813702ae4574807901b0ad215242b189a691d7194426780d1019e033438d871913661b1c1c689c30d2a0db485483312255118e4d584cf019e033404a88eb13b2253c152853d0e5a1c641c6895b06da118a475c9ab099e034406780cd012623ac2a381bf0a7a1cb438c89cb071a16844d788fb054a29a42bc8aea91f7025404990cf065a4352475c4cf11f623ac152890d13b327dc4e5c097012a48b2486c09701262a0c534893d0ac61594521856909921bdc8ae872d0a82247a47dc36d121a23ec04b80932292158c2b28a7914a615a426486f722ba1cb42a0892a921b24f429991a9221d23ee1b589ab005a00a488784e10e32276439685b70ea123ae4d58315099e033c066809506c21fec4228463071a1c648a4872d14ae14cc2a08a33121a04dc8af4463a23e0cc484b444f801224e447d89bd12ae3f5426780cf019a025c04880950056024c514809f089e0a9457387a308c62a340df8fc31f6a0a2419785dd1f8e19c4357838c88c72b1451480cf019a0244016801b127a452452683e3071a2be41de836d1fe5113e26780cf019a024404a80931f8a3edc0df832f151a3f948a4838c801324e418a88fb099e025c04a8463137a002449e8a8d089e28a44758ae7054a109c91d909a91d723ec23189390012113c49e8a8d137a255c51484cf019e03340488093013e06fc7da8fcb065e431c1c68fc6889f025c04883cf08d1002647d8463137a24e418a8735149a23ac0048af10cfe22ac44689cb15ce0a94227826715f20dac4ee8ad90e3e1d3c343865b0b9218ac56249dd8e2a173c8cd49cb812e025433785c50bba466c38a8ad8801300244cec097012212d423349418e3e482a475c0970126132426685651519113e18a836d04cd002647d846301a2030c004844f098d002626788fb1272118c4de8aad12820024578844f8c962652004ca29149a025c048802d00360254049849f11d62b9c00487a3158a0f8c1de844e91d70c544754941819e00ac1418639051123ae1528267065e4272227c44f066244b2231c99d08c626ac49c84cf11d624f44e5894091d7118c4a0899d08c626ac49c84cf11d6272e06880cd0126295c2cc89ca91d7133c475499d88c624e426789dd127a23ae4ce88ea93bb118c49c84cf13ba1cb429b88eb91d62692549c67722b527862e3919a93bb1c6452b8a5d0ade29e24d0c5430e59113e2278fbd089a3ee2227c44f08a242b2231c939099e034406780cd0056024c231859913421c6c38c8289071a27744d789e106da443c0df895a93c3429c198912893bb277453e8573152527762b5857915652766014801b1fa605340a2853b0366106427a49a18e5a14dc4d049d3873e49224e5c1bf135f41e419890d29343133c49c846311d626824d5c0cf00560a0c31b8288934303440668599062a024c4d589351346269c0df84cd0ad6153c83c832f22822182231c9390e6a133c04b8093127a267439685190ac615a423188eb135626844e589af139f127c8a848eb8e5a033c014801b005619342a186410506097c0a388eb22ca410c198901288c7025c048841b082a118a4e5c647136d267606880cd012e024c37b87190b3e159a49cc99d139627744f089d9127a273c4e98735226a2324424851b099613ac09d893893c3278449c5155a10e16ba8a2cf51143927860df89dd133a44d439a89d3233a460a4e5c8fb13e626744f08939133a272c813c71913ef14f439649cb93ee06fc2a380d1019a024404989d30b4215e47e7809f1faa272a4f0c93901a2033404b80290036025404989d9127a45242b185650dee1bec396854121ee051c337902691f71cd426791c3228a0d4c89a893913ba23ec4e789d30e1214743b848fb927a27640df91350e6a1ce43f78097012a0c4c1aa915511f60a9429a822f13d606bc3d1812f13c209541935243845e06ba920c4b30b853f5604b80911fa93f0e7da83311f8548ee1978266a473212427451c790921bca8a2d14523861cd48e38353226a273c458893d10ae27640df918313a548de290872aa45b1bd433752218b321d4a8e3d1c30a4e471c4249220a44f22e43955221812e024c09d84eb099213341a9856513b14726343836b0e9d471e39a88c906a644d28e1c3531339409604181b29fab12cc23349af812e02543408677135e1e8c4da4fd39fa63f541ae9024a36321e43f5517384aa3f028b3d03103b63e727b6cf6d0e7140960488093204a3f528b2c25512f9458e04b80910972119a813cfd3054a409a8a4c0970126162c2b15027819e) (q (ReplayFast.packedGroup 6 0x5129ecd1ef06cd4f5e1a88dd08af719d42bd53d5882a16ea9e9c3b508914f4627693cf909221ea9e6c72106914f2e38f8626a7931a3445741d7840e075a9e3c2530bf14f1637884eaa787171c33d90c4a7831c34346873e9d533aa43468ea0a77f0b7482153bd8d161a5475153bb827604e45884ec18af23b029dcd1e710b54c6698c81b2a76f0d5459353b58d123a9a9d9c8991116197a9d8c84911823fe28e3c5c7238d4ebe0a88510a75b045c0d753ab911a237c3a053a998ba04ec75750e58d1a43929d3c3d10bf14e961a98dd4a70f14849c353a38e5e224c45c8ff8a74319ec39c539f8ce63c8258ac35306aa2c529cec213072d4e4638c875096ff14845bf538f896e0f4c23552e386da22cc9718740a70b4e140e74f6d82763db29c6cf2d0cf63c7a9c3c68d0ae6462a9c2c1ff072d3fce0778ff281d3016c07440a583ea0292302c70d0c09425e0779096a50303d494050e980ca43a287dc48721f5439e23990e6874703bc1d142c183f60b021bec2d906f94c5e16893168ecf03bc3b351c581da471285cc6752171426e172909a91131a2c4444fb583ee3ed2879c47f21e5437617390dca1ef081487b41a5821206920c7c1f9031d187e33e861e854f0b6415351fd81e647f28bfc0f122fd236623b88d88b0f07f42c348d385b6234a468c06711a14b5602d92d4a57f11bc95f52bb84164aea93fc20b24fd3f161068fc491d719cc4754add82022b72466c06311994aa630692a8837b082c0de479785d61e5a9bfc3a709f54dee0d091c0a6e7180480d5371811602343b7536d893e16b29b2c72f11554d7639a88aaa6af095416453538a62170a44dc89b11214d3e09c915ea68f1c3c39f534387063eda99dc8a10da14cce172828680eb01d4000800f03a14cbe19890a711ed4cae1a389f0a5ff0eac1375233873600fc19892ff0eda206492783f1017e09c2917c3310306043c01d923302b602ec0598271245e4c32919c03b0f3646f4912877304e202d49195329a4624c32992c6ff069948561459214a63305c434781b4a62703f405652d985724b62984c48f05de1994360501b8756406a97fc18300f14bee11b826a8b3b1254108874b0b392bae11d8aeaa197015c0a650b9877a42e27eccfd9219619f433d8e60a1973f6478e86811cdd3f6633986770cea398a7e6cfcd1fb2432a97ac7130e121c3c79552f397762de41de8b8aa5db24a44578924a5cf16ac25352e5846e0b74135404b81ee012a96ac2970bee090412f52d389ae1582968c20b029d4b1638083a90bbe00d28c5c70523161cfa5afcb5f06a62f2a95fc39d089a10a2401c2471005498e16e832d24c51576095855d241d4af60c880eb26194aee246855b0b394ad62f084370cd14ac65e6825517b91afe04b806b068a0cf41248701076a00d235ec6bd01ba1afa4a6c5c721921a344a652a98dea1bec148824905ca0a1202ac05501513d767ae8183203d4a8628f85230a4a3a5a94fc6810bd54a5694a8a350a4228b294ac5270a3a29621f1c0d7018a01bc03480270032191432583e32527131c211500f8c02403a946c4cd09d1421e84385b2a51716d42a38598a4ff156c90750ffa5ca4be487f47b583be03943da527189c21c027e6c1df03b23f32936c1fb24bf14340ae525d81a6008c0e752498dee13da922c6fb09f548fe85586cea4770cd446246058d1a1812916c23b2445482e16b928ca3db004c1fa51eb903e4a0c8de9289001605728f0c5c90cea17b28e1c8270f7d46762e385eaa2cb0b7499e515d807249628adc79302b5454e382873ea26b10e433450f183e643c2896c9b904aa2b02894c2550d0617c21d5c015000a0eaa869c86f143a16bc0978213035525fe2a1814a92cb25942a1864d12fe23b27c3c06b00d244b24bfc02302ea00644bf8f870296429c06b80d3018a167c119806b202244a27c3c53712c9262633d915492ff19340ba90ac92f301bc03580691f0e060c85949658c9a44d44b24967899613a24b2d15321a601bc03590bd22de125c037806912e225ac28484230c8e190431a83b7131225e44bf849f0cf6171c4b285eb079e21ec91c8966a2a7434c24b806f00d219344b8896b0a36259c2118647079e262424f8964847b0e6c11e514180de01ac0348f931ed614147c350d3a1a61cb438c871b0e0619343238641132e26244bf89790d1a19ec44f513581ae034c39687190b3d3d860c38f60a25b4044896818b1eab05fc7aa512d80d640440348f579ec205ec7ab5011832206340c19010a25709cc91a8162a25301ac0348f6b02fe3dd288fc38d072d443e06980c50465434e88780d321a6035c2cf806b00d2106c85d81831f21443e86980d701aa034c88785fb0c8e106c2a186c51242167c494868d22f9443e2a1863512314356037806d00d642cc1989130a1a7150c32690cfa14e42b64af835111d942a62e3867b2335429e036806b07060d1a84ec4cb213a47ac8f0509d8272287284dc28f249a007c14150978ee6207c99583eea087060c9c6501b8eca09b2809c237201f0b7c1364ff389463fae94f883a9fa7205c4144fcb8bba19c27e3c61721f93f16178934e9f870e9c2204fb983de48fa7dbc7210e9d3ed62a481ca822707cc0898162984f0ed43804aeb85ae09ca56bc3e100ae17e2541c231097616fa534c48f0cc20ed42214a578b16) (ReplayFast.packedGroup 6 0x53aca188e8caa7f1c8ca978700aa7b38a42b98e1aaa770adca998f7caa730d34a9bc1270e0154d6a978348aa6719bc35382b0aa5f0c6ca975531841e06caa97c31d006954b61798284aa5715cc75d55298e863aeaa93caaf152215ac53a5525990a15bc64354b78dfe0d225d0c5271b152e4ea5b8ba10af22e4a5d5cbab0ad62e7aa8dc31f0e0101d603380748b3b1674a8d55238e3a548208fc11f02421c02a7cc70529f1548618e8348aa3f0c4c1888d90aa3b19f4948551b841e0d1aa8cc23b0149545e26f8560aa2719f43b84b918e0e3b5a217c42f0a3a14ac5c84e7989ba110a5ccd5130a3a14ac5cc4b818a4a2e2a217cb810a4a39e21f3c46707ce10bc8d95515aa2a14742958b36aa2b350c2928b34aa273a042928b88aa231334a7e550f9a96356428f8b44aa1b0d44595550b8e1a3b52a84c2551af1541e12a8c78aa0b172432c5503884e3942a80c53f26cd53fe12a8d82a9fb4a3445854fb8e1e4b3439f54b1a9620b2aa7cc70f0e223712851c70f0af21344851873ea48314f492054f781961682a7ac5410e5953ce94c90e48e83236c3a054f1a4564322a77c58f0ea553b6259936ea9d713342688e84a9971a24a6544bb897612ac06f54e986aa2eb28c8cbad0a4a3afa42ec85d2321539e1a98dbca9cb1484a724b5586a62d526e4c3531b9153962968b94a9c7148473e54e1825e13da2a8c65910ba15429c0c3cf2701537e28e8ec8a8cb0edca3254dd8a4a2edaa6dc3cb09f54b369668510a9b31bc42a754d7825e533aa6ac35528fd05de45c88b71182210c426886f02ed534e079932ca6ef0b4c9bb54d18a42149c6a154cf876e13f2649c3531925533634186751afd532e341889311624fbc45088870da20ae4a5a50ff859e43faa64c3531b81531e295851d17251bce38b83110de5531612a8c7aa9874f3c85c4f1d89a23c742a7526fa4de21ca2c0c78710c61602a60c70f09a215e485187e8a97f21dc86454bd86a22eaaa5dc3110e2e22623d0c7a10fd1421e24f90869adf35bc33986790cea35c275cc56f0ae63ae2a5ccef923063b729c1c56f270552de2b7857317214eae9d594b58b92196aa59c731236a269aa58c7d910f9452e45585c9229552be2a191a8a95b47c424a93909e3b3c7428854ab891e309c224533589524cd2a54c85d0cb1398601984e09137226c73054a783120ff2a52c0cb0b3d528e06e82ef244105be093816ea94322a42d6549f8e3e1d3aa4ec0db098d05de8af851102ee16ba946c8570a9d47ee8fd928ca93715cc9e048a990de22a2a4cc3d108c1525e44988db0e7d525639787311e5d524e2468442a2c304e48b054918eae204c1e1548f8dca44ba89bc4cd226d523633f8770a9171c443a0548986a63202a43c353190d5216243843108c1520e246859ea9030d4c4ed547f86a62cbaa3ec16d068d51ee2e786890cb551e61b58396a8ef084ca3ac2f7072d51ce5a285231ab151c624a91aea8df032c2cc546d8e661cc477a53e1a7c211a2a35c35316a522262138888a8d30d545a34b5f86aa2d7a69dcd3b0cee19e43398d3ca4ef018c93b5459a8b219e43398d829ce339c433b86791a7d39c66bf86851ce1519e33c86731a31373e1a98dcea5931c8c96453478af24d1aa32c4c909e9518e34686cea8c30d4c6e9545f86aa2d42a2ec5730a42462aa2dc24304b52d4e1aa8b5288af127c04f8456a8b33cb433f8d7ea8af027c79c545584aa46da737c573241135f62e390c910e621e48c4887f117e4f043028501135d34ee69d8e6f0d0a35f2a29c21922a934ee33e867f1a753c76428885a9adf3c7433f867b1add3c7678e86831af9514610c81e0a89f1b9c455544d89a21532a1fc255287d3ad62b78eb4a897135c4d5544984aa31baa23d1e7288b1bbc19345df8e46177c38054078af215bc7634ab58b922ad4a034b5586aa2d52a21c353191151062bc8ebea87f20448f38877064e17bca1ec3b7025e13ea962c723258950ee097851909ed50e6196888b1106181aa1bc4d700b650d602b84faa3a7474c7fc52398d06224a43dd23910f550ce266943189963aea9f4d3e90e5550be09c84eaa85b04bc193542b8d2a1c3439f542986a63442a13c3bd1fc50c8e191919a9f7303cc7dc54258a4e3752a11c25527dd508643b8a3ca137040484d541f897e04faa0ec5730e7d506e18887150ec55066391834ca82f505c46453c5a3ce21149e28326911f1ebc447541790924d3aa0ac3070dbd504e25c85bea8230d4c689538f897216ea053c0a7271d503e38c874ca81b014c057540b845e16f2613c3b3184d502628e85271d7d226e33a889aa80f173c34a865888b3027c22c5405891e037a730ce610d061a0469d4e619ade1a14730489b8cf219dc69b457b913615eaa01d193059150068d88326a08321ec43e87ef1092410419353ff890616ea820c6f109d940be817904103b63eca9fec483091e1b7a9fdc48308853d467a884eea7f304ec7bf53f79e06146c76753f58ae645529f9c3ad0916110a9f8c51d18693b0e28e8ec2a7df1cc42e4867527db46d42f64a438e62172433a8a428c3318649b853eb88ba120c27a84d909ae11229f4c8b910b246029f3c0cb08914f961a98bcea7c70d4c64753e18892120c235537f812e00d40a2937ea7bf16bc8e8d1d10e553ad62b98eb4a7bb0d4c6f253db823a))))) (q (q (q (ReplayFast.packedGroup 6 0x210c9a789249ec71c0c3f4873f066a18044f8872315a923a601d899712e22bd44bc80d701a6167c5378a49296a23a4381806900be008c00c854502ea105455787e90e7e3d8c43590659086405650e8f658276254a7b1c2e10b5a16bc23a80f303de1e1c43887b90eda087409d814d1ebe4c2c8324aaf80d601a446d88e11086434a4b8c03b004600644b2871912e2150c0a58a9b1553443c7c34aa38076549c2b9856f14a925c638c871d14b201ac034802300320d444b88a9b925215cc4844a95893e28924cbc6f70076035c06980c500de01ac03489970e321c8453789f106a226444928539263206c41258213025e28944a98a95153621ac32584c70b6216cc281850121612a6e3d581e7013e26e254ac49f0c962bb24cbc7030dee00ec06b80d300da01ac2cf899712ca2bd45378a9513e20d1c1b58743141a236c46e88e106261fe4428886f06c606dc54d8a250496146429c8561124a2a24268851102fe16ba54dc703252219f43408aed0c7a2b0254ac3290e4a18e44c8499792f219344b58573132d25e657a857314dd1fc62b989790ae601bc036806b21aa42cc89889f1068e0d5c1b587f10e8628343c9924f11b6473c8ee87f90edd29664e8857313e927fe036806b065e0cb484a49e38b8e1a048da929e93b70d4c4f1403b807629624b8c14d036100ee01d8a9b0c7225c2487c53929e9239e036806b0aff1bf437a834c807715fc4ed806d00d60d1c1b5803b2b322aa44b880d701a6429c557859f11ce192c55148e78bf6035c06a806f0d921a349e486c50a0614148b848c38e6a0c4c3b1457fab320d4c554457d882a13ea01dd5991552243cacc8aa900da01ac2be835313b60d1c1c1836b155e27fc189872f1186146401d959915521c24037806d0e56235c45788b70a0e1a1c300876315361714a82457dab322aa41a9806f00d601a47b281750076239c06b80d300da017c4ed8347152a06ac80c838307262abc2cf90a1216603b4168939b0afa15fc90d4a9580da01ac4ed834702ea230c03781a720fa01bc03580691eca03ac4ed803b11ce035c069805f07062abc2cf90b303e215f411087b70f664a9c9558871262a477416890852132434485048c3ab322aa44b880d700de01b403588c30c9618e45518a9b06a6276c1a3838326b22abc34690b49187566455488c3121f0d544874a35804600640a648c380d601a40d8812f0366566455494812b322aa4384897100da01ac034834707060dac1c98aaf13fe0a741898253064e1f943f7918911861fa42808ff88077566455480d701a601bc036806b211a00ec8498501212a167c1a9958e807701b4035803b202a566c0ba806f211a01a47b189710a72069c51a907b01d64c743bb883f0c72191420d841515362a54848908b07da0ef4909403bab3601ac034812f036214e451a806d1ec600ec037908d12e218e4322841b082a2a6c54a909121160fb41de8ff2ab37243cacc83551551566632689708ed71dac39555979086259aacac5432401563e85389daaa0b1c8c31354f587aa400aa5ad2951492146c554536f84220e3298bc2ef049a0aca983c6232a592536386894ca5030b54940437d83ea0df2930c331262d48fe33a9504a3d719d4a5a49a78cea269a710c72f1c4138de3978e36a12f1c74a7a49dd8e6227722a5c7330a9537ae17093069b67018c93049eb80c647aa463c32d25c90dde3008377201d07460be9097237a231c009800303a124be49789eb1bd64d4c6d94deb925e27acaba8dcd1b8237ac265936f269e15a46ca884110ae153c0df8c089bd727ac49785be93d727ac2598da293d712fcac78df10cfa370424b936f0d0e409c6f9852513d637ac91f89ae93d71c7c35d84af13d6279c260918d0b22564eabb8750ab2314c42de558fab1e503c2da91a8ab1f37cc1aa936eab1b1c7c35d874eab1713440df854ea6df4dbc24b8b59125e27ac4f38d950e6a12fc29f84b3095e37c46d1958b0cfa0e5c17b8980ab170e1cabb810326314dbe5ac892f26dd562609781aaab0f1c64a7a55858b2216faabec107257124beabe892f07221d42497c92f0b6e55f43965583846255daac0c53509ed55fe25f86deaafb1c64497cdf3045e4b0a355c6ab125d55ee218855ea3e7133409b84eb23e6481aabcc2e921b155de1c3838501bd502e29a940aaaeb162c2df48d791ae3fe2ab9c355163555c62b788a6aadf19ac3cb8626aadb5564186556b8122025c23455698126025c2b2556782ca0d3237cc6f70df204b2ab2cfe90ac9558e37e86f50695542e382950aaac3188438055558ad216f2a95c4d709b6483a97ad4072a563b9a5c8d2f5172151ce2b99150a27f51cc6b4510b87b611aa71bc7350e6238da710c7330e6a3882883c3cd09b213ea7f7c6a10cd53fa604b955485870b0c89f8fef057e442a161d10705720b0c7f451079fba0aec883555f890e167aaaec2e30569556e2cf8562aab30b8c174866aaaaf0b8c1585503854a0d827aec20702d9063612082b682f73d740c6817b1ed1115601784549d773aeca818ed8aaab0e9c01a55538a4e2d8aaa8c3551659553e1d9844081cf0d340738348aa9b1bec2fc54f7818e53daa85d2f52a15552e1788284a907520c2b2554985ea1b1a878c50d21e1551e2eb8f7d0cde0904a99554586ba2c5aaa1c32d22755506a498564a863) (q (ReplayFast.packedGroup 6 0x17c4cb4513a14e29247b289f1143a0c4442589910fde144c193486982f652bc03d45fd8a7646a20bdc07b219e429c47b817b06a21934492417b8c9a27c20a5c0ed00ed03563b9930c80f705ec0a5807b01aa0d54384803b0a3201b4035806910d20d1c2fe8929072206aa2fec36b0bfa00ea434c35300d601a452c88f703561fc610993de81ab05ec0a580d500f517f628c857311ad03561aa87090076146406a892900be14e452740d586a604bc39785fd11ee257c0d380d513da266c33f8539228a273206ac0d501a60c1c88f45fd8ae61464036806b068e0dac46b417b829601ec28c8a7506a625ac4e8864b139229ac1b593c90c7229820a5c07b029629bc0bd8023003214dc4bf417b829629bc03d85fd0a8624220a5c14b02f617f60ba8aa8829705ec0ba807b0076008c00c814b0bfa14dc4bc45fd82f604bc013803b12ca17f43d5c35113e117f657a806d00d60d1c1a6836b061e1d0c46d87e7064e2644289c645225905ee03d80d701a6167c013803b00da01ac0bd85130bfa259457a87ab13e20d1c1a6836b0dfe1d0c50688db24ba1fe42b08f4512a606fc54447ab825e1eac29c8a488f572bd44ff85548bfb05ec03d803b0a8625e2289c17b00f6146406b80d30b3e00ec036806b00d206ac109851315ea25e42d7886923121d0c1b589ff2655144e2a1807a82f71eac01d407b81ae034c2cf8027007601ac034807b0362144c2fe817b0f57249454d896482f7148c0bd45fd8e5a29ba289c06b00d206c428989090a5a05ea289c06b00d206c4037806d0a4205ec4948a9b228245bc89d90bd204217f491745098cfa23ea03dca350a1229d4013803b00f614842918af5028e24a203dca350a1229d406b80d30b3e009c01d806d00d61eac8a0913b217a144c198892913ea0d3492e89590dfe01ec50990ed037e2a423d5c937154514260118019029a24dc55189650a1229bc52a812f00da01ac034835306aa2744484834703660dac4fd893f0426481490387ab11b5142649b8aa312ca035c069859f0076008c2848a8912a6483c3f889db0a0a25c487649db80d641e44b8c1bf1419144e291818321791426387803b0a4201b489d806b217a01bc8b785090a2617f406a80d3004600640128145241e05d487691cf0f36489457582b1229d24de26b80d701a6167c4b843e3862a28a210ec66b053e1dba0bbc47f046e0dda013c3e3126e009c4ed802713ce0f8c1aa806d00d623dc3918919068e23b41b593c90c96248201cc4250cd1009e4f3821d126e2b6c01d83e3004e05dc1a9803882ef009c38189c906d6235c53a8a4f00bf2124460872a807327d44e6817713a1009e0ba80d701a6167c37b80c500de01b4035806900be009c01180190a72092c89d90bd1f2645bc22080ab241e45e480490ed011e0e7c23b803901c607cc986876d10321e4c43883f104d2473a4f3c93715b600ec1f187030dee01b403585190a424a5453a824b14320d4c4b589d1068e192c1b5951d14d5276e1aa8928843b49744ed41778e4e1c942fd87030e56132c45c88b7118205dc4219189109a21bc50e8967240a454c28785ad0b5e04ec1cd81ef08fe03cc10e925507e1276e06b80d3126e167c4ebc6f70ac12726036806b068d24de56d83e30076035c0698f3f126e166492e871f0e42276c45c86f71392159421c89d711260d4c4f386791335275e39a8731140927264ed88c110de16b41a989c9093e27b4325895e938b0954864493787c600ec79f90150e3e1c844ed88b910b20d4c4e889d7138a24dc7b1c1bf23053cfe390803b0a423cfa56dc03b07c615a456d87211ec615ac1a989d7202b1bdc4b84f638e423cfa47bc35306aa23da7a2c31306c5276e4d789da95b73d14551856907c61bdc01d85210ae60d4c1aa89f515361c8c56d807b0a72293c42488c1135d293e01d8a4f143a04ec4ac407b80d601a403d4f45954615a41f186f7007601ac0348a7506a627441aa896b15363d1403dc1b1036601ec2b04f4580da01ac1a3836b0e4629841f185192792192c5354f438a723ffa79fc35313a12abe32886c0952b27b424f89c8932f287409d893692e349742b048e98996143a2fec6012315144e4ff920506624b321f1c03b132e25c453788e90e4227c428983e30e8a17f41988f448bfb1c7c56a872113e20c443818a49099601b401180191eca28740a6884120ae3cfc2fe87628a27265c4b888e90e4227c453794b514921c0c01d806f00da01ac289908d152a1d2419791248a27132c7b28a1d108221341988512952b0f8c4cb8971149201bc036802300323d940a6904e87c7265c4b88a6f00762abc2b58a8911d21c844f8871f15aa2924a5a87030dee01b4035850d07c63d147a185c70b9e2b04571841b082a18f48eb9091152a2bb27a1c06d00d63d0c18884cb0ec6210480a4f458e3e2b5439089f11492132c03586010bfe26443258aed1ec61d1c7a294bb0c8a204433d8ac09ec7292403580230032254c0a6813b065a405a1f1cad501ae0354036806b2126180485f89910c960f8c7bd86c0955f265c4b88a6f296a00ec474872113e22924265870320ca213c288886b213a16bc557833100da008c00c814d20a92abe109892500d601a4ac448e98076265c4b88af512f2035c069859f149229bca5a806f00da01ac474913b217a45bc7b188db155e) (ReplayFast.packedGroup 6 0x411a7e5c097012a3f2a56fd16720452b467e890c103ba40c2566c0d1019a24f4299859893a711dc4e94a9f89a2153a540c3d12ad50a8600d82a0943f033c061830c91132b4454f8acd15be2a044448a1eaa4f025c04a866eaa3b4a0c1f8550f806600c418f54bb8cee1cc426884272976222c32c524587b649147c155058e6219dc44954b780621374a5ac5651eaa157aa59c095012e1e8aa57d109255219aaa40c67b0da151262d481f1044150865da849f16f54ffe2b4918aa7fb2d3409d8afea6234c4494053b186aa2e7a9d5c48f0abd4e762ad91ae84df08dc137539ba89233725d8cbb1175d4dde1929375a8422042915d22b0bd54da601d8c4aa6c304c43ad53599032204a862c5c721894d4e33a94b2a66f312409d8e96a65713145d5531b9d2214b45c352db84aa2ef2966c5270a562eba962c139185d4a560b5802f0511228e4518f04a4df14ac5ca526989822eae11685c297272e4c5d58bb6987703d461d45518cee109c2a85255862648be1528366a43f1774335521d8bba1abc33551d5842216625d8cbb10c6a2ed289dc3b30aae11225d8d46b227645045d8513ba2762cea8d5c349069a0834a9c816ca2f30e0c1a4513ba276508c5d6517189ae13dc8b7c56525a2157a7f1cfe3244d453e02880aea28b1cd43b851418d5e4d0a89dc62d164144ce1ed84f4a2631254abc512d892a123415e5125aa5e4b1280bd01726293ede4f683831f6e0e5c11586aaa23f15bc8a9510f8e1215ac8ea50ed89961c3c3a185730a364b327e9c42b1fa60f0a86ac4cd0b920ef494f842724dd434e02c84f4a19f0db418a83609fdf17747f750bf8db24c2285ec11d0242158285ac68d0e1a227a350c6a10579428604a82ef2af9427e76a8bc50a3e3a9284ec6f7296d426623f9372a12b1af436084950ea1424e17782b2a1233ebc81681db207942367d38f9f1f5211fc11b839b06ed422e56282551379421606f802b050541f63dc87e09ed305fc0c881951ed141ee01787c8a0f300bc0a250658822170a82bc11f0289093612682b0a0ab12347e1504f8c260a12810c24d0f91405e98882f89f2710447c9501586d64e72804c5c50cdd3fa629a81b49f7f049c0b94f9384264d4a7b2c09f16893d7618a83629eab082c0e74f3f841e05c2623c18b042640447aa4c45867e0e5a61dc2d5243a4a0261acfa31f3a02147d04c1383da4d6c0ad4af5811a0b3c15c921e95c74cdc00e913895b7091c17582829553048c7ae4aa389160eb41fe4a9b8ab20fc454ac00f002a488a548d2a9220217e2544c3a7292529d624084750b5929be240869e94d710e42b24a618b16158252cc2f3050d29561068170949f16249ff855e949304bc0da4a358ad616ba514c46f0949289602d8260943312fc3e04a13899614749d884ea940b19ec4ffd1230dc61b849f643b58df615842b283b5292527ee89987e893eb123422049db93b62cec2938b3493e3352c6b485291689276e296852b1a892536a8a950e9287427c15f8fbe9147388c1b68dd4910b09ec1a3403b910a2f6c4f88bdb114631241a9835518062c144a682530076236c43a90c90c8a310201dc28d04a6251c01d90e527820dac2b4834702ca070461a85791afa30ec62085610ac6095c12c83b30069228e3268bda910b2f6c4ed8c41114627d444282f7188e19ec397894311421b44346894c92874cc4623488593b631045ed864d114627d46238885053a1934624835513f52216624867b0e0a25145ed894304ca27fc13d8c430b8e22124ffcc4906a6300a4fdc083160927d6183864d18921c144a3803b06a60d546018b050c66310c4f689f5053a01fc4fd836b06fe304c06f86a5188a1a5433a93ab054a2fca4fdc34723560e5a4fac30713da18cc62185c7128e00ec132827904ea0a4c4fa8c4513f60dac19f86a501be08ac0d987c90a3219ac34388ae8d4b4ff4352866893f70e5c11580df0f2e237e352866a91472f6c3268c4906a6300c4518c13062627c437e8c350dea0d241b585c511be253631c8c4291bf1c1439790e52792236c46e88ad110613fc30248a397b619344ed8c4906a6300c2e28c410e0a25144a1826504f6310c3258c470cf622164a6868d04aa181c442888311be228c9e090e528c61b4423981fd26ed27d638286950c0e220443a91e104aa2fca4f8c64b188d27b611289e787020e5a4edc64517b527260fe8373139127468729297219127361a98c8a939303d4239921e9373016c7f4499ba3de153a4cbc1ff0126041c934497f81ea4d824bcc061263525c619891dc92d711f40dc496588e2256628281b892a7040c034821126d124de04a82eb01bd0ad623b839f07dd093e15a82b1049e19a2434c12324fd212e0fd93748a27175c335402790d2212c4c8864b10d2212c4c8806d00d200640128027126d017e24f91f6804f21a44258aed13221914434884b00f626444dc867f00320314289805f01520bdc01d802712a6035c0698ac1225a445c45086d10daa1a1c24f874d144a16641e7894e92a72b8c4dc864528462b0249fc06d00d200640128937a5b60a72425c07b10d2144c02f817b00760d4c42548fb8d4619aa425c7090a42429c4af806f00d601a429c864b0366084c39588c110de16cc24b8a95079e108a289ca6f06a6429c4e8405f90d201ec01d94b5214e144c3848353139a))) (q (ReplayFast.packedGroup 6 0x11d47d88fb301021272981c1a125ed41861d49060a52b01b498a930d1f3a00dc11f803f006a0ea47d3483d82ea4bda24dc0f3073e019c237808f00d2126c7d195a5252a20a441d928903de07c40f681eb1f4a3ec47cb8f99024620f4973905d9f5e068c97b483d812611bc36486cd1f66127482e8651085a151c0eb449b81e60e7c23780690202106485793031f62569c41e81ef03da07ac7d28f971f32068c0498faf093a126c7d9883b25060fc430090512b9b0cfc7cf483dab4e05d420c90af2b9603cc23785ab093620f43dc8220ab4f4c0c7d88419215e3e9c080829b01e611bc210924d1f5e007424d883b2506259497b8f96a607106485780f308de16a4251883b2506573415a5295ab4a4aac94a81ef03da07ac7d28f971f324144194833f1f3e4bec1358f9d046a013c9815295ab4a019c047846f01e621c441b842101e611bc7d792950935569616682cf05a20b547d08f9f1f66091c149904ea52b106485751ed80ce3e8c07a803d00ee1db492791ed1f3e0b4411b95b904d63ecc1948495091e3ec47d590ef03f607dc7cb90511f3147b67d180f5007a01dc3bb883f0eea1f8c3b6881908da47b42fd933d1f6612542478fb11f56023c15a850d0a023e5c7d781a1252a2aa419f8f991f4a07d4ad2533d9f4603d416a95b70d9a442417d931f85723e828f6c46d01ea49f47d5848f1f661b3400bc017094d0ebe01e83aea39b05cc7cb418788fa4cf47d8415fa2723e7c21084191f5e3e9c16881870662107c7d68965103e20848de922502be00441355139a1363ecc17986130526442414290fd08423e8400f8f9d1f5e44e415c8f970a0a31aa84dc6872ba657447cb909b1f464c7c0ba91cd1f3e0a4cae986872ba23e5c84d8fa3263e05d48e68f9f08fe03fc20c8fa70372207c94191bd107647b4194832f15b63e947d092171f3a0ae463551ed80d2057c0b0907503d207e40fd80931f4a3ec4178895301be3eb424695a712fd473616a847f0c020cc413887c30f8e46f441191ed02bd426eae9847f08323e9c0dc881f237a426c0ba91cd065e56d28e6c16103f256d284dc4191f4e11fcae984211f5e06e440f91bd239a3e74aea909b06520e4c7d2818703f20582aeac3e521194c7e07f84191f4e0e6caea841f249a4c7c7d655d581fe10647d395d308fe01a4010804f1f3a57547cf84211f5e107c0dc8fad10364a0c36680f5251e20ec25284a7089641ac2d28fb1040a1234a4989370ca241647d055d5ab621804410922520255746ae88fb2aba7574c7cb95d1aba210641cd8fa6aba303fc100819f02da007420f924d1f5a4c7c14d8fa2ab9f573cae98f9704025742ae9c5052b95574607f819f155205c44e58f9906520ba417a82ef05e6107c7d18fa51f423e7c7d680f50476028aae7c4951f62573628095cb88423ebaae4c0ef00ed56d61c98fa4a63f56d498f8f4e9fdb1994401401788fe22f493e83f31fda3eac2ba80171f61571e246913aab8b059c1a555c382fe473a2aec32907020e4c7cd855d03da05fc83a815aa45b023491655c1883e3eb2940d5bf0fbe4a02adfc60108fe4a0c95583f1002b005480755b981ea0b7c84c533d88ee11c47d58fad012e254a058c001001a02c2930d2611f2d225698e8f4e90d33e5c852933c87330e447d281f503f23e644348f96802f11c4adc8895104a4a0c41b83f112fe0e6400a839b0896005c7d355b9891a025c03681e905aa1b3407a84710d361a74328873b2b720fc4941883b12fe129c22585a329264aec0188f9903ea07ac0f98fa51f363e5c178833f01be08ac0b555b9873246cc2ad8f9903ea07ac996cfa507223e6a7a6c73b0b3d005e246809705aa1b3423890552926156c2ab86511f3203a40fa81eb03e63e747d28f9b1f2e005c7cf86010d363d34136401780d607a436680f505e20cfc06f80ff1e9e4c7c00b8adb1f413fb61cf8fab07363e9c003800f07320b5436680f508e2019c3c592cf265a20fc40692f908963fb434d86011f3e56e47d890550aae03a47ce95bda0b256ee3cb8fa0ab7303d436684a705aa16947d7841712f23d3a7f6c39f07363cd433b8fecab6f3e8c98fc2d501ea42647cf86cd051a3e7401e931f00ed56d614982991f3e05dc7ce55b39f6221a47cc55b18c020e6c23f83f4a18711d407786cd03524c72307c60f218556be0a784f6ab5b037c3558043090e1b7a70ec7311c3956ae59e90818d0a2dd27b9c6830d0235027b0c681166527c64f88f73030642024f8c1971ec1276e4ed89f0ab534eec5c74befab5204d409c8beeab532cd409d8afc9c3b1ccc39a8e1ca0d7569c83584511f59569e229844d1f55569616989789fd703bc7f58a28a60f124c983862300660ff2ad1c1ed0a0a0582973c47125cd043e0878db2ab43163c021559f80a20532acec839104e10aaacdc059029928a62268a28ab33120492d558f8f0a27ac00983eeab13089c2de5011961204e46144f5b9a2209546ea4f57899a3d6c2a64c47a022311c7ab5579845e0e5a52ec7350e62281a51bca370a3a149c52e4a37945e148451b45b3893e16caaadc59913454246265851d09d540be09d902e9f9b3f3484853678a624d9aa54c3db2ad53e3e2988f8e92270d5448949fd8e661cd44fe5167803600ac13050c1884e19dca54854ca08f034406680970126556a7e8c2bf0576) (q (ReplayFast.packedGroup 6 0x17ec23f815907e6026cade8f96813705d407f8f9b02a207b44f580f301363eb20acc02f2b7a3e5c0ac850d04223ec289dc66b227505667ce8f970a0a3ebc2868fb1046a00ac01280df090e12347d68fab2bb60e7c033803d24fa1d9c40d81590eb5580e30982471f4208fc7ce803300560094afc8fa90a1a14147d88faf092a12743a58211268243dca9a810aabff188cafcc49307f9573e16d8fb3059e3e8c3099340ab7b08340b95449820a24b297dc0ef28910ec6179849705260a4414686131e9e3e8c1d88f9d007a2b747d495c90eda1dcc95787b925f6036c8f684951f363ec4a24c19128914bee7d182f30d821944ade4add807a184c24b840115ba3e9c32895c90eda4abc40790591f424c247d5906b25cf11bc1ce842aa11b0a447d14add85e6124c360475d81fe3e6c07983e5084210647d78fa7211a0a4c11c92e70d921b3456e8fa2847301241cd80f308e2019c41d883f250625940dc83f11f2e14042fd8fb12212083c7d0808d04720b6c3ae878b021a57b40b9455da5520d0419c870108323e9c1cd82f1030e03fc7cd849b1f560fc440f91bd0ab944e6309952ca19b0e7c1f8509b89363eaa571c28f072d0a661978f9682bf102c7d440ff81fe10347d4909b219a3ecc7d2815f1f460a6c8a1415fab4a44e47cf829902be11c4ae0415f88323e9c89c8f9f21363eccad295cf0372057c4108f97244a2b8a14cd09b1f660a647ce841f08320cb497d8fad1f4e1f1c238839b1046573c1f750cda19a57fc101829b05323e7c7ce95f91f460b4497d87c71046426c7d982f5030e573c0dc960188323e9a866d09b1f660bd40c395cf2bfe3e7c20c8fa70372208491283931f460b440af8f9715c72b8c0cf8329219a4bec7ce55ff881a3ea489c83931f45100e2018facabfb1e7c7ce55fb88163ebaafcc3291f3e0cc47cb819f02e157de06e80d90e761cf47d8859f0b4616e42da8f9b1f5e0604110469b85d63e8404682e51f460bcc7d98063059a037406c80f508ea1b343c58783101a492c34d869d0caa1cec39e8fab1f6216842a3855b1f3241d4afac35d039557ce0fc8063066a44ac94492a525560044139512b8016003489555f185e24a047cf55ef859a0b941738f9f1f4a08ec19a811384e648d408955ed83da07bcaf4cf972bc70cfc7d25537824a54da92dc06124b621c47cb81eb03de3e647d2833f20a109b611c82d704d94d060848fad2bce03840808f4f020a3e6caf18f9f011a032c06493411f5257a4144925b05b23e94af5c3390682529a9a0c1051f3604047a7817d03da023403081091f5a038406580c703a2143498a8fb10eda1ddc9538871107e4a6c16d8fa51f66491c3a586c92682167aaf4c03301960ff2af3c46f08e257967d58aa31f51578e0f682d7208557860ba817d2bbf05ac7cb55dd8a1a47320e2c1fb03ee07c47cb8f991f3607148f68f4eabb710847a7416190321e4caed8329067e3e5c0c18160abb71e643c78fa90bf60fca8d3c473234d57668218f9eabaf194415955c3812e3eac20f8fad081a126c7d453558bf61b6436252e980d2040406f527f86520cfcae18f9680e33ec403885011f5e06847cd81f1249e01f4194817500c2038493f8fa5067e3e7c98e87730f724ba4438800d04d54ba60f880e10196031c06293552bae3eb293fc1f100fa05940ba806101c2031c207927f1f4604247d685a925d20882207c08b2b4d01c67d8807d103208ac7cd8071036a05d407083ef000e0e6c9868fa70ee61ee4aec840f1f5957660f881752baf16a411055d580e204140d5807d036a05d40848fad01c257441ff8fa924fa208c3bb931caba717dc9bc55d182123eb40828f9b01c2032c0638fa7215e4c2c3b68777101e20fc95f84a30a8e168c2d485991f6149fe0f782d310e13fb619f8fa505e60cf41a2807d02ca059c0358329012e123c06f80e124fe3ebc0d08f9b2ba23fb47d055d183de023416c87871012477cad3c1cf1f314e2633282b2a537023416c9288a4ff0384247809700e20bcc0ba8519036a04147d182d3252a1dd43f182ff0d92184c98486c121fa201e3288c3480fb059c0358175065211b403e8f4f100e574493f8fa908ee11fc94d8fab1f663e7c04b82f301bd49fe9c48a69880a3eb2403c07d1e9e02dc05f81750652201c7d6847108de11d47d48fab1f660ffc5518fa70bf6188c9858f9f0eda493c138480780fa3d3c236816700d6100c7d4927f08fa11dc23f8fb11f563ecc2da8807012e167c2cc8f9f0e42155c19e82f30e02037c53486610c3612f484a407d834601f293dc4051f51201e03880bd017e11b424b816702ea0ca493f8fa52b4e3e6c0da85b50b3e1cec1bd8807254e4aac93d55a780d6423c94d535585a20b5c7d193551f4154d6244874b0b6a167a93fc16700d611b423b847d08fe3eac7d88fb3012e1d2c24e859f0b6a574203ec19f00fa3eb493f8fa5080e3ea423f818705ea3eca03ec06b08e211bc23a8fa91f563ecc04b83ad1546569c391862300fa54d2ae8d5d1010206d2ae8d08f271311c423784751f523eac7d98611154549fe93f8103036949fe93f81b4a53702dc05f846d08ee11fc7d58fb3012e037c1778fa104764a6c135527f82ca059c035832908da101c7d4847708fa11fc7d58fb11f66025c06f82f305de3e7c7d0938924fe3e62ad3c09708e6) (ReplayFast.packedGroup 6 0x26c7cf8deb011600040058f99040e08247cb8fa502fa4ca40884f81a63a1db43c993989bd709a47cd83fb1f5a03bc0e88fa901363e7c6f58fb30c2210047d390f305ba0b5c1688fa51f423e8c108925f217e3ec4985906b0b523e02879c3fb1f5a03bc0d6809b1f3e07a49324deb87f63eb407781d11f52026c7cf806503d2581c16f9289254e1616985904e84d30fec7d680ef01363e7c0f480ff0402080c7a78f97277e3e92077c0ef01e61f7a0d6c1d11f5206b42068f4e835b161404d8f9f05ba09a47d2925f2a8a06b22c2c1d11f5216146f5904f88023e9a6f5c03f239d16160e884091f5107461fd8fad01363e7c0f4847103a23e5c1068207041e08047d28f991f623e6c16e808b01e6413c7a785850a023ebc20a8fa7007e25e22c2c09b1f3e07447cb820d1f4a0b740f482071f32022c1fd8fad04023e6c079820f1f6201948d386c908e21e1c4319289250616a406d80d91bd61612827c3fb1f5a11c40e88f97040e3e6404581e901363e7c03282011f3603cc1068fa505ba1e1c43192892506083c7d880db01b2469c36484211f5e14048738deb87e643cc39d85fb0d8a3eca0e8c3fb1f5a11c404d8f9f03d237ac7d7904f1f3603cc0e8850d1f6208441058fa51f3241d416e8335011636cc0be95da83a30fec7d6904f1f3611c407981d11e9e37acae5504f87f63eb4238809b1f3e03fc0ff820504063d3c7cc8fb11f4a03bc28688d49bd70fec7d6847101363e7c2828deb1f3603fc0ff82031e9e3e647d280ef11a937ae1fd8fad03d203cc2d5818126b6060404d8f9f2b46413c6f543fb87f6107c7a743fb87f63e941088fb124be08347cb820920ea080c7cd80eb082210147d38fa9007e4ca493643fb81363e7c0f482dd07f63e5c103820f04023e647d88f9b011603ac8b293230f664b92991c09b1f3e01940f4887108fa49ea972c2210b4e4b6620d8faea2cb56641fdd60701363e7c19a82dd03d245941fd8f9b01d6410a8b2c79b244a026c7cf833503d203648b292e501da3e740d28fa2a4bf080c1068f9b02fa3e5a8e7d60901363e7c03281e924b2022c7cc8207041221a47d24deb866a3e92069d3891f55026e069809b1f3603fc10096051e9d026e069809b042637ac7a7828f02fe3e5c10683969bd70644069c09b211a034c4b2c0f101da1f7e7cd80ff1e9d034e04d80d30fbe4a9c4b28c9985263d3a069c0d3013632647d4828d1f3a185c3c78fa1059e4c8a64ccc991bd61e4c04d904f1f4a0a347a781851f39413e0f4820d041208447cb907524be3ec26f5c76d12ca3d3c64cc2930135259604d8291051a3e8c7ce80ed2629034e04d828d01363e74069908c87f708040ff8f97239e3e62069c0d31e9e00f419480ed261a1db43c981ad030a3e920d6c203041a08247cd83fb1f2d061607682d3202e0ae4add40d3813603fc14789e68137031c04d820d041e08047d28fb11f36034c7a78c9902ce493400f9613209e268c7d9873d1659034e04d82011f360644069809b04023e6c0758061041e3ec41068fa503d2031c06c930d0ee61dd495387b90fea1f8c0c2828315b608fc7d08f9d25b24a6c7d1848108e60c347d986db1f59061604d82011f36083c7d881e90652059c58e8357044215cc4d1955081a7026c06c80d3019a00f401f8f9d1f4e08fc14282830e460cf40b4906081373e5c0d68fb312ca026c0c249659f2e03fc7cd961119320ca44b28f96850f185c14241859f2e07a47a796071bd603ac1438faf2c2a0614aa2d1bd0ee64c720d6c1ad209d4eb60c18f4ea20705fc7cd41ad9f2e031c00f81ad2c1e32620d6cf971e9e440c7a78f97042605f41438faf035a5512881c1831bd5434623989789bd73e6c1018fa5040a3ec40ff8f9901b24344141904f06523ecc8e7879b101637aa868cf9b04063e940ff8f99048e3e841ae8225162d0a1e7a780eb02fa0a1c7d9904f047e091c7ce8fa1007a4c343b687750f261f8c86893ad1f4943460f482092c0641d40ae42879e9e05f407581e9050e026c8818001000600f46d98f9d05aa0b6c7d190d11f41440e0be809b01d607a4b0b930d0016440ab0bd60700c207a4075809b02f249647cc82e104123e92b0acf4f01b23ebcb0485030a0a3ec47d4820b040a4c1c7cc8f9b1f6603ac7e3809b02f200f47ce4c99818e03641418adb003e10349268fa9193203fc8904c999f420834103820f03463e947cc8fb11f5e0d742808c98ac270654ae556118302572ab07c329249a05d44b2c0ff1f36108420c840d083e3ebc7d38fa91f5a568c8df8964a09f036482755459e9e07a411f8f9d007a55147d28203041a08241088f9b1f2e41d47d880eb0a064c34918815caa8b091c7d0960f1f3607fcaa28f98ac1f091c7d08f4f047e3e7401e80eb261a1dd43f193ada5b24eb47d141598f3a208c0ac560d840206547cd560b8a0225ac2c2881f90c6207ab04cfaf214a064c1008f9aac0f06447cd82012c0b060c7cb55999f2e08040c88f9a850f11fc23a84031f51056628683f281371a1c19480c701b20a0c56d8287047e3e847ce808d05b656640ac809b1e9d56661978fa4a75b031c8a143fba4323e6213bc213242a0e5a0acc20304223e6cacc8fb0813709dc178802b003e03fc926809b1f52102c1fd93ac8137007c13b924d048e3e847d982db011a09fc11f82f1005e)))) (q (q (ReplayFast.packedGroup 6 0x42322aed5d708590c2630d82931e9e3ecc23f85fb01161d7a11cc02f0506326401480230136037c0708127024a00bc144861b1f6611fc14185fb02463e6404580b50ebe00a4011809b01be07dc0f58fb11f36423c86c95b682b3026c425815b02c63ec4282859f1f5e16dc88140b5859a15747d9802f20f602d43098288816b15747d983091f5208e483d80bf021a026c194831d016a17ec35786b10c36049c26f8f970b423ec40ac884a816b0ca483d80bb016a0b34086802f050a0a447d182d31f4a0cfc7cb8c990306304a2aec23920f60b34017868705aa3e8c2ae82bd22770a4414243af9f520a2414192150bf60a6c7ce83af1e9d157616a8fa320f60b34017855d05220a0a2aec23905b63e8433382d51f460b847d283091f5241ec05f80bb016a0b34086802f06520c7419f83410e023e5c0958f99227617ec8b28f4f083e15747d65165830608f40ad8fa7237a4b543b993151f3944ee1429101051e3e747a7803d030605e2184d07b005e0c247d28fc51f660b6c3e48fa09f8b00c4aff4309a0f600c417095ff1f6508e683d82391f660b6c4018fa0847341ec166810d005e0c242498495091e3ea47d88fab1f8a0a2419482391f2e143442591bf056908e6017907b059a3f141448127068a0cfc7d2931704713f1618486b90bf6123c7d584951f62124c7d4907b059a0434017809b05663e8416c8fa5071a3f1419482c11f2d0c2683d82cd004600a4017809b01be0acc7d082cf1f46184c36083090509186e30d9560a0f73e7c16e8fa505ae41ec7d050f3a6123e82251c06f0b4a03bc0fd81f703e207f47cb8f991f363e940498123032e4c2c3bb883f09460eb424590dd1f46026c1fe816d0c2205d48618fb28b03018403785a50a3211cc077809b251221c495388372616484c2518175214a112c04b83ad091646842a383fd0b0205c4305801d09be54fa2c0c0610b4a03bc04d92890b024a9c281930b1f2e43a60ba816ca1cf11d424b8fab20d6128c32a839d2b393fce01983fd15463eac2488fb108da102420684011f5e3d3c7d390af0b4a00fc7f9411385be14343008112a17f018c03295cd1f2d41d623a847f08f63eb47d48fab012e232a6f5cf9b01c205f40f68329013627ac609d54502b527ae08681cf20e908e616c8fa0802707e4953806301de4a6c7d0876d1032002c009887105ba0b4c7cf8fa313d63d3c11c85fb0c4622f47d449eb851e184c884486783f2018c077817d10aa219c3b692a710321e4c0ad800b002620f47d993071f5211c445e929b0bf644247d0486781de4c3242ac1f900c603bc0008007000600f40ad8f9d0f3a499c88088230bf622f47d486231f6620f623a82e12511028e032823b011a03bc19680a323ba3e6495590e925363ec40fc8f97024620f498e43b99f420ee47d241a585c606923a0c5fb0c023e7c11cc291221107a62d481f11f5211c40f485fb0c023e7c14d842122023ebc7ce960b04721a348fe41e98b5207c410985691f520e6c238849707e24a0c41d91fd08423ebc2e085012c161a4c52d81e88c133e9c7d4839b08e2019c04b80ef013612343048fb30e823e6c42a806902024ba49a4935105ce3e7c7d08fa50c0207bca8e929a90ab025c24686091f661d047cd8fa91f4e026c7a788550bf618047cf910105ca4d2495482911f3a01748849333050a3e84017934122761afc7cb485588e203bc0c8823c8e833ea423880ef013603fc0828f4f26923e7c30082df203518262468fa91f4e026c17492e91e9e1b643048f9b020a51249a4815f1f2e48cc7cf46098db2026c24682e925d23d3c23880ef0e8217ec11e817502fa3e5c03592f71e7e007401881270c1254fa3a0c03f08e203bc98492471f423e9404681ef05b225e2251c0ef092e3eac835846f094514be17492b887f74a6c7d0419381d6064c986426988fe019c16d808d04d207f40e8c1d11f4909a6077847f00ce0b6c04688710eda09a41fd86011f3e44047ce803d00ed0fee04682db08fe03bc3af426981de17ec3af41e981de019c07f84191f363e9c0f8928683a303bc1c98f9b03e248f497d415f82be3e7c0d6c2e505220c320afc15f1e9e17ec23880ef00ce026c3008fb3092a0ba436092470ca23e940d6935101be3e84049823b014a3e620d6c2dd00d63e5c0fc904282bf026c07f8f9b2b86126c7d5848d26924ba47cf82e90c023eca088c9eb07dd02e69128aea81370fec7d680ef03a23ea404d8f9f017211cc7d8820f0422082c1028f971f4a3e647cd833502223d3c0be9219237a1dcc2c2415da6163e9a088c1d11f5257ec04d8f9f07f63eb405c84731f6208447d2820f1f2e0cd41028f9b041641d407785ab0302304a05cc3fb1f5a03bc04d8f9f03d23cd40d682691f3604447a780b91bd63e94106820904223e5c83a8fb10b5205fc0af8faf0a061e140ae82df0f3a20fc42a886723fa128c29790e70cfa224c382874082bf04447a781d102bd37ae1fd8fad01de06b40888f4f017209a47cd81d11f52026c7cf806503d20b743c387b91bd63e5c1078fb10b520884205960d1f5d37ae04d8f9f00ca0fec7d680ef017207a416e9289255607447d4833504e600442058db3040f06047d740b987f63eb407781d11f52026c7cf808b01723e64103820904163e5c7d28fb12be6140cafd411184d23e6c1fd8fad01de) (q (ReplayFast.packedGroup 6 0x3e9219bc09b024a049c0528fa506860d7c7d585fb058a0cdc7d4435f8cc203b43804343854e00a4011809b002a037c07080a51f4a08e47cf8127024a048c05a80312a921b0c2fd82c50d923ea419b8fab10c6110c22584bd26de3eb41948471094a4c8413843378052008c04d801501be038411c8f9f02463e6405a8477153607ac7cd80ff20363d3a153c0290046026c00a80df01c202947d282391f3e01940918f990116049c09280b5006200bc3a3874b0e023ec40fb82a71f5611e487785490f161f6c416833305663e8491685fb0d821b248f282ff1f450cce32885dd112d0a9e330886281db1d1c1a1838c802b08e47cf80ed002a3e84236806502463e6404580b506663ea4248848b09263ec47d58fb303ee152432a878b105a0a9a199c2391f3e03b400a8fa1047611b403281231f32022c05a810d1e6a0ccc7d98495091e3ec47d581f70a920e7c3c392890f16488c92b9283105a17fc3018fb5056a10b41af85070ca6466a199c23b08da048c7cc80b5201e18043e3922d104607dc19b8fb1073e12347d540ed814a3e941998f4f01da03ac7d1854b87263e6a199c0ef2b81005623682391f3e048c7cc80b5002a07dc0f58fb11f36125424880ff1f663ea49b98f4e802b11b411c8f9f00ca048c7cc808b016a4b3c944878b244a4a0c41681711f660ccc2458fa90c02005419bc46d07e10cce0918f99011602d423682391f3e01943c5882d02e200bc1598fab1f6611b404580b500ca1e2c41692892506194415385491f6212447d4860121990a9e236842d073e0e748278fa882e311b40178493092a123c7d48fb11f5615241cf855c814b08e47cf806502463e6404580b5021a00bc0fa8171038e1a5c92b80a508da124c24a848f0f163ea47d88fab105a15247da839f06ba160c21640a582e2049c092860f0052008c04d80df0d2e495c0b881c702463e640fa82391f3e049c092810d006200bc2628865014a3eac40f82b323663e842a395f4814b00c40b888652bf23ea40e381231f32022c05a81f504723e7c0328125024e00a4011809b01be13143c5882d259e4be434b880924ae0434017839f0fc20acc3638fa10e761d1411d835d06fa0a9c38080a503960cdc19985c50cf2152a3f0c06501361944216854714de1c0433187e094df1d142d0486582e2071c0918f99011602d40fa82391f3e01940188125024e00a4011809b01be13143c5882d0d2e495c086802f1f6221947d585491f6a0d747d082b30ca2225e216839f0f8521967cc881f10c71584224481f80ca194433287e1aa323e82262c4c51f6211f43e1d5f91f51131604d95f91f5211c47d684c508ee3eaa262c81f097a1314a4986a30b3d1a5e0b881c702463e640fa82391f3e01940458127024a02d43c3869708e211bc7d48fab058a2a8a34bc125024e05c40918f9903ea022c05a82391f3e01940e387870052008c04d846d0d2e3ec43f087c3005e3eb49b58fa305fe1b245348fa908ee3eac40f85fb241620ae9c48fa0903f1b0436286610e8a1c0234bc47308fa161e5348fa8838f008c014809b01c203bc06f84891f5905c60918f9903ea08e47cf80b5021a008c014802f01363ecc0b880e101de037c7d68485090e120c7d48fb11f56180439e85490b0e14047d781c7112e20ac53788d90b0719441598fa0838f03bc7d684871f62120c7d58549016e495c43181c70b06168c10d937b1f35161e87a881f0b0d05c67d9817102463e6404580b503ea08e47cf80650f9e1e2c41692cf10ca48945478fb10d2e18047d48aa3080a3eac2008fad0a924afc7d346978e7a08e47cf80b5005e29bc32882b31f422bac1948696951f08e47cf806502463e6404580b503ea1f3c9449283259e489401891751f5218041968273a4a209ca3e7c47f08f657920b8cfb304723e7c0328123004600a404d85fb0f9e1c7c39181710d2e2a3c236848108ea3ec47d6918d0b3d2a3e32885fb1f663e640fa808b016a4b3c3c388650f721a7c39e8fb1225a05d40fa80230052026c06f859f0b4608b41108f9a8d2f048c7cc82391f3e02d401782b31f420cb434b47cf8bf63ecc0918f9903ea08e47cf8065024e049405a802f0e0217741598fa104760d743e782ad0caa3eac9168031004600a404d846d08ea110c99a8fac8f9f022c05a810d0f9e4a3c92b8783039611fc23d85471f52472c7d5469783ea0194045835d15d636543e192ab10124a2434b837c875f4b3c40591de84730ebc7d48239067e3e941a281231f32049c011802901362a3c07080ef01be3eb42418489090e3eac2b38fb31f621d542a4873d1d7a140496c4a8f875e3ea403381231f3208e419f8fa503ea049409383450e020ca404580b5151e3ecc6098fad08e24b3c405802f23be3e8433190929827048c7cc823906520cfc7d283af1f522a3c7d980230052026cabe848901be04246224a8f80ce07d404580b5005e11fc967880b23be1ac61588fa08c4b0a4c7a7861d852256da1d7c1231f3208e419f8fa503ea049409383450e020ca404580b500621874afc8aa307fa3ecc7d5846d090a12447d68fb10ace1d5407785490e7a2a3c9824239824e0494017828904723ea4184c61d0c4a1c0211cc127024a00bc144861b1f660a0c0918f99016a0f9411c82931e9e1ac418481f71f6212342438fab1f5a0ebcadb46b181da) (ReplayFast.packedGroup 6 0xa404d846d08e2037c7d68103211e3d3c91d8f9a80cb25940898fb3024e3e7c00a8f9703e602947d4810d0062026c06e82f505de3e947d0833506ba019418481cb08fa11dc2a38fb11f56112435b85a08227049c7cf80151f2e07cc0528fa9016a180423f833302263e8c4b282c1066a081c7d24113866603740528fa9024e3e7c30080151f2e07cc086809b05c60b9c7d08fa5047657bc1ae83350226141446982c11f623ebc3df80ef24963eb494581ca866702947d481271f3e180400a8f9706660cc40964333802a3e5c0938f9f06620b060528fa908fe00547cb81f3016a022c031878b10464b3c91281271f3e1804139412d814a3ea400a8f97021a008c014809b01c203bc06f8fad090e120c7d882c11f55049e0178127025a25947d182e5227504b60938333002a3e5c09682eb05e23e847d2832f061104b619b8fb3011600547cb81f3016a018c0db812706661e1c8de80a51f520434017809b05120a14194831d0c4a4a94425812d1f5a14147d884df1f5e121c2da8598866f022c00a8f9703e602d403181b7024e0ccc3c391bd0df202947d4810d005e0bcc1448329063a212c7d8849502b21d2c1a54333814a3ea400a8f97004600a4017809b08da11fc2388fb31f5a0bccabe828901be040c6f58f4e824f06dc0528fa9002a008c014802f0136049c1788333066e3e8c1a1828306520c7409684df069e11b423f847d01be3ecc7d8874b29ed0d3e00a8f9703e6022c05a810d1b6649d40bf87de8687049c1788333002a3e5c0f9808b014a3ea403180b50c263ecc149847f051a3d3c4388f9d0eda060c98a4337805e0cdc148918e866f022c00a8f9703e602d409382f10666018c0528fa9066e3eb42388787237a49fc2a54337824e0bc4199808b014a3ea400a8f97016a008c014809b02121e2406f8fb108da43c420f8393188d0cce2fd80a51f5200547cb810d004600a4017809b01c203bc4b280df1f5a3e8c24384830522463c7d88fab06520b02093c015036e1be4017812712ca3e8c148918f063a0d2a093c0151f2e17ec7d286131f66048c03180a51f5211fc0f980b501164b3c40588710f66049c01786b1061300547cb808b03e602d403183ae824f07cc175869b1f423eb4afb837c814b049c05286171f3d0b162428fac853300541988f96840f0b9c1768fa31f42259491640a5802a3e5c19880a482bb00547cb80230052026c3c481091f4a4d2419a8f9e824f00c41fe80a5065200547cb802f01ba0a241988f9e814b00547cb80b5021a02942368491091612147d88fab1f5a07ec04780ef254a140c06ac4091f5d029600a80d5237a1dcc2068f4f02ba3e7c0528fa3040e25942c240a5813602941729075024d05762068f4f01aa46f43b9879b244a02d40a5815d1f4602dc052415d802a102420090a502b908e611c80768297052c11cc00504d5035600a8f9701aa02cc05e81fb03e63ec47cc8129025608e47cf8a69014a3e8c05a803101360ff42fd82c504e23ecc3e386cd107e2034253869d0b463d3206ac0151f2e04340ad80d52759081e20490a481ab03fc20582071f35029600a8f9700c602d401880d505ca0b9c1718f9f1f4a3e840fc808d014a0d0c9444295a46a2baa06ac0151f2e02d408680230052026c06f92e901c204147a78f9b02fa07b40ad8db3237a000406a4239802a3e5c01881fb03da07cc7d88f9b1f320d3c0948308824f3f147d94123802a0a62052d2ab1e922baa032c7a710160a5200ac03104723ecc09387c3002a08e47d982f31f3e0bd47d282ef1f422f4400a82391f660bcc7cf806502463e6417a8fa505de3e841ae823b05d23e8c4b280a501ba022c05a810d00621efc955928f24964a2415681cb08ee1944199412784723ecc09381250c1d08e600a82391f460b9c17182e51f4a3e847cf83370f7e0d7c2fd832d15d50d7e19b87bf002a08e47d182e51f3e0b9c7d282e31f420d7c7d4832d11a50d7e00a82391f460b947cf8065014a048c7cc808b016a0cdc3e78783068703bc534433782463e6400a82391f460b9c7d282e31f420d741728f9f0476029406e80b5021a00c4947924b055a072c32886550667151c2248faa8473005406e8127024a00c411c8f9f06663ea4184c30907f90cce08681231f32005411c8f9f05e23e941758fa106ba02944b2808b016a0ccc7a7806108fe1e1c92b81cb0a8e202417b837918761cec39e8fad072e468c7d84333802a08e47cf82f101fe51d2153c40d1f5108e611c847508fe161a11cc06512ca029400a81231f32022c0938125016a00c496787e3244a08e47d282a71e9e03fc7cd917f0d9a5702153c0a502463e6404580b5002a037401882a71f52180493142a787fa17ec932423981ba0bb47d0823b201e0a9a052c01501ba03240918f99024e049405a8031004600a405981f703d607d47d88f9b1f4a127407f82f11f663d3c7cf823921323ea200ac127024a00c400a80a5054f3ea411cc61507f902960528fb30052008c04d801501be038411c8f9f02463e6405a860108fe0a9c7cd81eb15350a9e07080ed81fe42647a740a58052008c04d801501be03840528fa504723e7c03281231f32022c0938125016a00c415383430ca20d7c7d5833701da13143808663071a3e84194823b23ba1efc955928f104e4a2415681c3066503b604d80a501da))) (q (ReplayFast.packedGroup 6 0x48c7d880651f3200547cb80b5021a156c7d5808f01d205547d982f51f4a07e499c415581d201947cc81231f62156c7d5854700ea001c7cf80a51f5200547cb80b50c0257cc87c8fa50caa0bb47d040e981ba01d40918fb1002a3e5c08680b301de25947d68fa302ba0ba417181631f663e843ca882701d101d60038f9f02463ec40528fa9002a3e5c04d85051f5e01d40778965024e3eb47d180dd0b6a057417482e30b323ecc7d0860115d6470c0744075814a3ea400a8f970a0a3ebc0038f9f02463ec405a807503da07e47cd8fa501fe05c47a790991f6501d600a8f97000e3e7c19882731f4a02947d480151f2e14147d781231f6202d4086807502aa3ecc0698171220636ca139c0a51f5200547cb85051f5e001c7cf8063016a0cd403a81551f66034c94492a72556071e11c95da82ab01d40038f9f014a3ea400a8f9700c602d4300815525124a0c955827282ab02947d480071f3e180434381231f6201947cc8031004600a404d808d011e078c7d08fab091a156c22480df29ee199c9e54075800e3e7c0918fb100ca3e640528fa90062026c06e8075011a023c7d08fab05de156c2248fb30b42199c30093cb03c501d60038f9f002a3e5c03180b525124aac03a8fb305de47747d04075814a3ea405a860104e1001e0918fb1000e0bac7d082f31f66023405a82e51f46259400a8f9700c60bc47d281f90f1620b407488710f664b3c40580dd021a026c03a8f9b040e07e42cc85a10b461cec110815706f503a60328f99014a3ea42a3855b11b23eaa03ac00705d63e8404680b505ca3e8c4b280151f2e018c1788fa503f21e2c41682f31f6603740918fb100ca3e640528fa900ea14147d785b7025a46bc7d5854711b101d607f8f4f000e0b947d18965002a3e5c1788fa503f20bac7d0808d0192048c7d880b5021a1e140ba93932149001e0918fb100ca3e640958129002a3e5c05a810d004600a4017809b024e001c03a8fb30c36034c24a828901be0ca495281ed03f23e6c7d2874b0462167a03ac00700ea048c7d88127014a3ea40748f4f02aa17ec1f988230eee00547cb815983064c720aac0e91e9e02947d4802f0c3a0a12003c07502463ec40328f99014a3ea400a8f97016a00bc2828faf000e05540ac8fb301d23d3c0be8f9b0b6e04b47d587670c4a17ec1424159802a3e5c003815502ae048c7d8812700ca3e640958129014a3ea403180b5021a00bc30d80d3092a0a243c391bd02b21d2c390834a800f001c7a780e980ca3e640958031003a008c014802f05260a0c142860d2a7d001e0528fa9002a3e5c03a81231f62049c05a810d005e03a400381ed03f24cb20b8c4950e9643da096c48d273903a60918fb100ca3e64018809b011e00047d5930d091a156c22087770b32112c41f9344800f018c6d9878b26c60ca44118007051217ec45e407582463ec409380651f3204ac0528fa9002a3e5c03180b50062008c014809b1f5a0b1c2438f9b01be07b40818f4f02fa01d42828faf0b6a16642a3855b1f56023c1cf878326c6209c01f803d08523e9c7ce844b01d101d60528fa9016a01d2093c0230052026c07080ef01be121c7d64123805e049c7cf812305e204b4194828302e22594846417180ca3e642b48123025a0ca401781271f3e0bc4144812b0252186c0b88fa1011a3ecc2fd8283002a3e5c0fd80a51f52143403180b5021a008c3c2878b0c4a208c7d688d11f5605fc4cb8f9a82e326cc2b6412d824e3e7c09182f1002a3e5c0fd80a51f5214340328f99025604a405a810d005e212c3ce8823025a4a94046808f001e3e847d583f50bf6200c144866706821c02096c02f12ca04b40e38fa28247049c7cf802f1f4a048c0b889651f460b9409681c78bf644ea0b8cfa5014a3ea408680151f2e048c425879d1046499c0938f9f03f614340328f990252018c05a802f254a4a6c0078fa107ea0bac2fd80d305123ecc1a587210e7a29da093c299024e3e8c0528fa902e23ecc30081c7002a3e5c0fd850d016a0434096912b2549071e0528fa9002a3e5c08682e305ce3e847d28335052a212a0b8c1271f4600547cb81fb014a3ea428680b5021a0ba40e380d3254a05c419a81cbab6a3e6a069c02f011a023c0698fa082e3049c7d182e9038e00547cb81fb014a3ea428680b5021a081a093c0151f2e07ec0528fa90a1a02d40868965024e3d3c07f8f9b02e23ecc0e5820782fe1e120e5c02f011a023c7d08fab030f1994849417192ca00547cb81fb014a3ea428680b50c02044a093c965002a3e5c05a81fb2085044e2ac8a9507e9019603281131f66049c7cf80151f2e07cc05a802901360ba40e3817125d2410c7a7417182263ecc00a8f9703e6022c0528fa900c602d4236848f092a1e2c7d58fb110460e7c28683ee80cb00547cb81271f3e0cc47d18065024e3e7c0528fa9002a3e5c0118029013605c47d281cb08da11c40c380df211e3d3c4628f9a83973e8c0b88fa512ca044c7d980151f2e07cc04580a51f5202d408680230052026c952850d0a0a3ec47d78495093a1d2ca9a90f70842042a0b8c06512ca044c7d981271f3e00547cb81f3011602947d48063016a008c014802f0136072c3c192cf11aa0c24413880b0a1a3e847d881710566037c32886651f560e7c216854729ee1cec1bd41cb814a3ea400a8f970046) (q (ReplayFast.packedGroup 6 0x3ec42e08501199508e620f8fad01fe10347d48f9b09363eac11a81951f46106430442359f3607c40f595b2832b065415341c781fe3e6c00385a90b5641747d84195ac02108407f8f9b09363eac23880672b4a03bc7d785ab032a071c1108f9f0f6e1eec3d995bf0fc621c454d82ff1f6602342fd86c921e5071ead280ff1f363ebc149849b1f560e6c238806701de06540888f97038e3e743ae8fb30c26296488495ed15ea3e82088c1ed0a0a04420e3c00700d2025c027823f006a0ecc04d86bf02e504ae7d48f9f05a2019c077846d000e026c9408fb3091e12547d58fb1011e0e7c09592cf10e24a24912876d25060fbcaee85010652071c7d7412b800e026c0f881fb1f363e5c07f80b91e9e0ad44108823244a1ddc98e823902ea04aa0e2c2f71f66123c7d584951f620e7c047823500ce03bc236800701363cd4132823f048e3e747d082cf05720714967928921fe4be4941905907de0fc432b95dd0a16141c28683e91f2e0d64af141c581ba026c0e2827383f607f4af4412385223fcc14340e98136124409182e502c603a2091c4911f460ff41d28fa7007e0eb47d5849101de01dc7f586cd1f660bcc091420785ee40520e4cfa3032257b41948965000e026c04a90151f4a0cfc1a083391f2e4a543b6879313d6056a0cbd0fd1f39058e0828f9b0322058c148933282c744047ce803d020a3e6c0848fad00c20384af6930d05224a9c88495e71f424a6c9a095e882bb001c04d85051f2e0cfc0b9415585a22594003809b254e4aac98e814b02ea4294095c32902d502c6168896500c217ec058887108ea18447d941299f2e07e443441238eee20fc3b6880f08de10047d390af007e3fac1ce897f08561b245578fb28227175c2fc40ed807a0b544b2909900ee3e7c3b6806d255e026c16a905921323e8449b8f9e81a70bcc30989c680eb01d47d189650dae122404d841f080a106c2088f4f1f523ebc7d38197263a044c3b692af1032493c069810702463e7c0948fa1012a428449680ed1f2e02f44ac4129800e026c8ee812792e20ca48e64123813601b4309893721fa1b047d08f9d0ca24162069c41f1e9e01d436b8489024e3e7c09180d2824f106c20f81b51f3601d47d18f4f12ca3ebc0cb931d0eda493c08980070136049c7cb816b065247747d082d10322259419481bb2bf9049e19888c482473e8c7cd81910192259430990fd0d823e743288c350f1e37ac0c295e88227259417a82ef05e63e947d08f9f065a4774927876d083e3d3c0cb931c81db01a403592611e9d034e7d18965013601b41798613138e24dc14688070d8101d606986111f52184c7cf841f1e9e17ec20d84111f5e3e9c01f839b0136065c91980791f2e1db4035881900ca01d41f840d38836034a074c291138d034e24486d7234a034c034806b00da3d3c7cb81b1214a4cbc7cf40d389121b5c8d291a903921944084809b00ca4d4404994b31f423e6432782911f3e1f2c7d2874b1346002205cc007013614040b681a11f5d02d61728283067e3e5c0c180b51f520a142fd809b0c263ecc83a823d01d6152a05ac2e5050d02ce957809b05e202d47d0865501663ea430b8fc71f3a41647d18291050a00ac7f988cb1f5902d623d80b91f460a4405a91088173023c0038965016a1e3c19f90bf1f2e21c40f980b793623e6205ac8190bf6185c8668fa881670bc41b5839f00ce20944078819255e11ec04788d90caa02cc4b2905910e23e7487e828d242e17ec19f869f07ea3e5c0f994c0816711ec407839f11b2151c40c8fa3016617ec1f840b385221e4c003809b2666483c1c98f9924fe3e6a052c39f08f620641f886011f3e17ec033880f255e023c003809b014a3e8446c86550a8e02cc7d182e505220a1411a82ad06ba483c7cc40b392ca21c40fc81f51f2e075c7cc40a5873e11ec40c83f10c023e7c2fd8067011e0bac3a0910921fa3e8cadb8f9d12ca3eb4438925b1f36125c847880f00da026c0fe8fb1090e24dc7d0906911b10196084852e802b3d3c05b80bd017e019403a809b002a0ba49b54075812e3eac23b927a80cb01b4aec40159f363d3c7d1801508da026c06f80651f3e01d46f58f4f02fa02dc05f82771f3a184c80b878f263d01d67cd8f4f002a01d404d846d0e96167a03ac09b2319019605b80bd017e410a00ac2f305ea3e7c91d8fa4800f00c40528fa900ca3e64094812b000e11b423f847d08ee11c47d98fb11f563eb42ad844908821984380874509664aea003c0b302463ec405c8fb301a6049c03a80151f2e02d408680071f3607b41034007816602e47d980d302463ec40938075000e3e7c0528fa9002a3e5c03180b5004600a407f91311e9e3e8c9be80e91042208c91287770296054c98e40e9814a3ea405c8fb302463ec407f8f4f002a3e5c05a806300ea02cc09380d326fa0ad41cc8faa817302cc0918fb1014a3ea40038f9f0c02049c03a80151f2e02d408981ed01da3e6a059c075000e3e7c0528fa9002a3e5c05a80e9016605547d986012be63e9417382ed1f463e84af8920b1f5a1f1c41190f52b623eac2cd8fa68167037403a80071f3e048c7d880a51f5200547cb810d016603bc4b28fad1f46057417482e302c63ecc7d0879b0c0202e20aac075000e3e7c00a8f97016a043417a82ef1f4a3e840fc833526bd03a603a80071f3e) (ReplayFast.packedGroup 6 0x28a03bc0171f3e08ec0468471001e3d3c01282d112ca0184003809b00ee21c4944876d25564c741358175066a028e0b68f9680ef003c7a78025002e3e7c1688965000e026c0fc8f9700ee09ac927876d21d24c7203bc017065a3e7a00bc01705e63ecc01280771f5a1b3423a82eb1f4202341788fa5059a033c0368965001e3d3c003809b01463e7411f80a51f5202cc7d880e90bf60a040b98f9703f21a6a059c00f1e9e018400381fd21a221c401b883701fd029617b800f1e9e56dc05293112b91029611f806d001e3d3c0038037007e00d47d383c926f101de00b802505d63e8404682f11f4a0bcc7d982cd12ca003c7a7840508223ea47d3847f007e01dc4bc876d03fa07d40f780a51f623e647cd8fab0b7204b2051c03d05720aaa00bc06d0136005c7d6926b1f5602cc0518fa88167005c53440a3802e3eb40368025001e3d3c04d80a31f62121c49b80df1f4201d47d9865501da3e7414690fd1f962612051c477011e005c7d6802512ca003c7a780751f660b54051875f12f217ec01e81968147003c7a78007013609cc0fe81fb1f4a3e5c059816b0eda4a7200bc02505ee003c7a780a31f5202e42fd86131f6656dc00b800f1e9e572401b803f007a035c7d340178d9a11c40078f4f12ca1db43bb8819107e005a05cc0a31f52009417b800f1e9e026c87e8f9d007a57243ba87e3267a02e414281c5138d02e60518fa9004a0bdc87e8f9d001e3d3c01e95c90eea1f8c99e8fb312ca0ec436480c11f4202e43c740c1859e044205cc06d004a0bdc0078f4f013624dc0e491ed1f35028e0128965001e3d3c30b8fc701d23e747d8803d08e6028c7d986cd03520352051c025001e3d3c7e38f9d0c2e026c2498add0c96271a012cfa3004a02e47d680a31f3e0b9430b8122814702e47d68fa3004a01bc093800f1e9e026c0608f9d01de3e84905924f0eda057c0698fab012e037c17482e71f663e9423a80a281a703047ce80ef1f423e8c093920b249e1db40af80d301723eb4012806f001e3d3c04d842508de028c7d282e701be260c30586110ce23ecc32a898482bf0b5c04680b91f5a3e8c012800f1e9e01842368491014607447d840ef81a602e47d68fa3004a01bc0078f4f01364d440af92d509161b247d38fab007e3faa060c0b91f5a3e8c012806f024e026c06040d381723eb47d1802500de049c04d829705223e747cf80c181821db4927826d20263e847d9849326a103060078f4f007a572205ccfa3080a00967d4802500ea3ecc05c8f9f08223e9c1cd80c08173009403a8fb30172003c04d806d05220b944e3908526924d447e58093012e3e847cc8fab0caa281c1ae8fa5067e0e4c0d58c47123d030623f837702ee08ec7ce81a51f41009605c8fa9024e026c7d680251f5603047d0809526a24d247cf806b1f2e003c7a7927d10461ddc07780d30ece0b747d283931f0e4c72069c1ed03f2072a060cfa9024e003c7a78fad004a3eac93e8821244a03049058f9e81830a7c7d48127001e3d3c7d680251f5649f440d88270172026c14892a901a64d243388fb301260b6c32a88d91f321d9c0e18a06804b3eb405c809b012e4d247cf8fa9024e03047d982e901be00944158471001e3d3c07782d72035065694d92ab15d5057e171830c81830b7c0078f4f01de426205cc1271f5202e48a1846d1f52003c7a7812701823eb4077876507563ecc8078f9f02be3eac2468fb104d256ea0afc46d1f52049c0078f4f01823eb407783ab0eca3ecc8078f9f017249f49418823035a20ec3bb86c92b92129401b803d215e035eae98f9c8183049c05c80dd260102e606e80d701a2003c7a7809b052e0a447ce8f9f007a03047d990130f8e493c411876d257a3e6cae48fad26d6120c7d88fab11a243d405c8f968183003c7a7803d000e026c03a84951f5a3ec407783a32bba0ca40604127824e057c7d4412794d206547cf812709263ecc16f81e88347125c8358feb073a5724344876d101e10aa093c06f001e3d3c0e382971f3a00f40ca8f9f046e001c04d93511f420b5cae4876d249e049c135415f832a3e7c0e381a31f5a0c1c0078f4f052e3e7401e815f2b923ec43b68773249e1ee446392fb039508d6af08f9a835316940d495c8838f06547cf809b046a1b6436e83031f663eb416f86011f5201bc20484011f5e3e9c0f4935101be3e840e3809721ce0e4c2d58f9a83d312442458fb11f56023c0f44235832a3e7c8a1830d1f660b9c17186011f52071e7d08fa5001e3d3c2028fad08ea071a0f4c4011f4e10247d7800f1e9e128c2c041c78772028a0d1c0751f66180493d419585220b940ca93011f5906562fd829122123e8404d81a31f660b944e381951f52003c7a792a904d23ec40af848d0cde3eac32a91011f3a0a4463a863d19d5068e1489142832b0b9409182c4818309bc01e80c08303092414240ff806a0e941d680ff1f4d044615c82fa81ff28a47d5400f854e068c7d195a5032a3e5c20f8fad01fe3e6c07795cb08e207b40c085050222003cac74111830204420d1c0ff1f36570c0d181c71f65068e20f8fad01fe3e6c04d840d0346426c7d441c788323e9c20f8fad01fe3e6c2068fa903d2126c7d886091f55068e24782e925d1065607f8f9b000e026c0b681a31f5e103420f8fa91f5a071c24d8fab046a06547d1829b0472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc05d800d1f2e003c7a7800b1f5200543b6816102ba14347d781711f610056002800f1e9e00347cb80e102b1002e00082d31f4a0b3c7d082d51f660b447cf80050196188caf58798800300347cb800501c2003c7a78001017a002c00a908e801700040078017000a042c005927a802f000405e800d1f2e0014070800f1e9e04247d68015abb2002c7d4800f1e9e11cc23a8fb11f66188c074400b801a3e5c002800f08e211fc23e8fad211e3ecc00a8fb0800701dc05a8fa6800300347cb800f1e9e060c001800d1f2e07cc7cc8001000e26c2001c00100163e7c00b800d1f2e0014070800f1e9e018492c8003007a36cc7ce832900e1005e003808b016d002e0078f4f001a3e5c0c1800100161db43c9800d1f2e001c9cc80b680170014070800f112900060068f97000a03840078f4f00c23e940fc80011f4604147cd817d00163e7c19a81bb004a3e72000c00501c2003c7a78061001a3e5c7d281f900024a2495588710eda002c7cf83350295002e00b800f1e9e002c01e8f9d00e308fc00280c9051a0a0a005c00d1f2e3e940fc800f1e9e018400280e124f2000600b8fa5001a3e5c00280c5001e3d3c003808d011e00040058fa11f5601c47ce824113723e9c03e876d0f26060c0c7407d800a03840078f4f000e026c060930d211e08d2038cfa5001e3d3c0068f970306003c7a7800b001a3e5c0fc800501c20cbc03e40179f4a005c0388f9e80fb056c918931480e301c40458f99000e026c0e74071865200347cb81f9000a03840078f4f00c24a249338071001a3e5c002800f1e9e001c04d908f1f364864ad34071801a3e5c0fc800f1e9e0ca403892751f4501de11f906080e300140078f4f001a3e5c194810502c63e6c13d8866804b49cc002800d1f2e03840078f4f011a002c7d0815b25aa46f47d387732615005e0068265068d003600280e101920314061800f1e9e001c04d817302da05d403e80171f5200947d1800d1f3e0cfc1a2833d1f4a01c47ce823f20c23e9c11e85fb21f901c60ba800f030a3d3a006c0251f46005c7d48007013605cc0b6807d02ea0ca400280e10196003c7a7806105a201dc30080a31f66042c11680a5263a05543b6924f00e209ac2cf800d0e964a247d281f52b4d01de0128fa305a2003c7a780171f52001c04d817302da01f400280e12035009600b8fa9000e026c0b9816d00fa05d4194800501c2003c7a780251f4a0cfc7cf931d0eda493c03892ff000a032c06486011f661d2c9aa4025800a04147cd80171f52001c04d817302da01f40ba832901c2032c064800f1e9e01840f780251f3e0b740dd8f9d00ee17ec3008fb30db24d5414b80b11f4e57449858fab254e4c241fd40b18bee193c20a91a880ef0014070800f1e9e0b740dd8f9d020a3e6c0f78061047a3e9c96a81951f41009600281051f3607bc0078f4f02123eb4003809b02e605b40ba80e100c2058c2fd95d51f564e2c7f692a71f66103c41e40178812001c04d816d000a003c00b908f0369005e003809b02da00140078025002e3e8a012c00f092e001c04d816d000a0bdc115810a802f04140da4005801e3d3c003809b004a01dc7d480b91f5a034c002849109263ec47d981f103f63e6c7cb8017014a3ebc2d290c2802f034c03b8fa9000a12447d881fb1f2e001c04d90e8800b034c05c8fad00ee3ea403780171f3e00940078f4f013600147cb81f903e607ec7d28f991f6241fc049849d1f423ecc36680b101664712058c0771f52005c7cf80d3000a3e5c0fc8fa5013601bc83f8fa101aa1db49278970800b02e47d680b100ee3ea40378025002e3e7c168800f1e9e001c04d817302da0ca40ba80d50eda493c8ee826b04e23e8400285fb012a2a8c3bf80df1f563e9c17781a31f6503560078f4f004a259498e40d381723eb405880771f5201bc01280171f3e0b440078f4f12ca026c0698fa101aa3e9c01f80c112f21db4047800d249e3eac135848b20fe0cb47d240d580ee10047d440d38162009400b8f9f05a2003c7a7896500c20234944800f1e9e009400b8f9f01723eb495380c11f4e01dc7d483ff02a9030601f95c8817301dc93d40b180ee3ea453480c11f62009400b8f9f05a225940078f4f017202c40948fa500ee3ea4037847508de3ecc7d580970939030601280171f3e0b444b2800f1e9e02e405881291f4a01dc7d4806f013611cc24084791f5a3ecc7d582f524d502c603b8fa907fe3e9c201800f1e9e00fc05e80771f52009400b8f9f08de57247d5876d01622a8a05cc007013605b4003809b00fa05ca059c329000e026c0ba81532bbd02960d0816c8147180403a407780ee3eb401280171f3e0b440078f4f12ca426403ac0751f6501de1f28025002e3e7c168800f1e9e259404d95b9025611c47d9901b0bf601dc7d0809505de037c0358f970146029404788e51f56192c98440a580c221c4944897926fa1db49558005263a055c13540a383f202947d24077802e3e7c0078f4f004a0b442388965203617ecadc8fb307ca04ac003823b00ee3e9417a80a3014a3e5c08b8093012e3e647d581f703d60e7c7d88f9b0e964c0caa481550ca21f3441482ad038610b2052c2f5013607cc7cc809324ba037a051c0171f3e08ec0468471001e3d3c01282d112ca0184003809b10e24a249be876d25564c74135817502ae) (ReplayFast.packedGroup 6 0x3b342b98f228b4b1cd41a645878a3a2e022c2d4411e09160e2f085e307451606000905b0576417a2b6c0ed02762c322aec55d0ada2d7428e8b4e8adb147c2958dc48abb2d346d585251b6d156e7e880008ab31d3c898875083ab07546a2454b990e32442938c8084e309cc13841bd837a4b4427b405588ce015423045498a9239943428d728a931a0c3408d3e8a5f53346b986791e3d142e21c82bc8a0f136c0a24503a2661bec7c144c5879e070a253c7132151128e29c904a893714e481544938cf6065a245c4cd037e1cd40068f7f0b4e05aa242c49f0da91206293907288ef0f440894473891e1102237d3bb2b5204d4618446d806200840a6444d8d660af221ac99b1eb906b60df81ac85f32fec09d8d8a8443306409d8e1081e303c417c907d044110ae2158135258910ae5c6813b161d10a63468152881f1e948f481ce881b32bc33d8cb088173c442948eae8807107423544019e163c3ca158f1487ff17e408983b487f70fec608813916010fee09d813516c50fd61e8800e87e710042fc43f1982a04ec70643e59bca19d46f843b9a2b20c9a1d9c2090f49049609295bc87630db43a143af86da229a1d5d4f90e2e37ea1d2d2f51df50e8e0a0814300690e660b29124820f1a04a134005820e00121c6c70f28390df621a94b686f719ec85a4379845e3fa219fc0d9067d0dde22692e6859714e41654111898204420dcc4710371029610080a486c702449a6435f8a0225aa1acc73b2a150ce63938338869f1a0ca1f434d8e0e544a1a2c31d2a710d0e39894ca86831a0c9ab433f870a528a19ec67515690ce63828b90866f0d4ca8643338636177a198c05723fd01660a2814900b2400a184c225072d0bfe03181f9259d0bee37b932485eb12cca4c42998b8e147414c42f1877a149c7f142eba91e055a11cc23906cd0b962e381c9279e04a2171c5c70ba6524216fc68d22ad0b7645887f71eb90b6e2b4874d0d0e054a16bc57305a30db494840438b26010a14cc29912cd0b3e26493af01650b3633e89ce816b081405a42cb82860f5c27c41538cfa054a162c5c50bd50b067df868f09ed0ad61e384f4856709e413d86c0855b06fca7e42ab8a6253d2153c497027d0a6e33f8810800b12240024299a79e17aa14ac2310b850a3609d84ee85131bfc18d81cf2ac90a1e12a8a3c850717b48d8823484ef3be40df8c5e84e709cc79486951e5909ce345868d1e4d09c67958f310d123cba071c08900c2038c8ae41f183e207bc46b426f8b2a158c2af82090dee1d52020c0410ac509b613580df0b2a564a135c593043d09a604f91930595091e35782bc847b3a1c2958b9e847719bc33482ef0d8908e604692b2846f1154865423586260c9a0fdd2f7272107de1a5834d05e206020fac2f1051107b69039039146907ae213885d0cb107a61b68d2c83ab075429381e90a3635620f4c51b0c9a31aa0eec5a527810756634864d29a2352a0e8cc6b0c9a35620e5c68304aa21d43f394450bd9004e00986fb14d5072628d8016838f03bc2f291e3038b007c0a241c389ae10e48b784fa801f175c0098113129e0904029800e83771c7c2c786b90e9906b690281a991b61fe442c94d906c506960e781d50416157a0d1d011027604d45c3419981f202b20cbc735112506563519342831f067c1a341858e3e1d420c1d1a10846120c220417d811e274a03ac2a500e905e640886e70bd505de571834682e3196c8a6836082d73de4903416380a21de20b0c11d03fe483a0afc0f901570144055415da5ea3c520adc03305620adc17792b482b310e411141578a4e1dc20aad4b10bd9054e24f86ce829719d48a5412d8d461d3a095c6a7033104a61de929e824f0f7427d41238dca1b847bf411788d6119c1d38448822308b409f40ff826e3dfa077c03100420512076c139026a30b2060d2a1018214ac2968e7a81d3025c03682f32809035e966931a81ab025c24690d681a7018c033901881834a840608ec6818b12cc23540c1a54214a474240bf8ad63b7205eceb70ae63b8a05dcee51d723be205cc0b9176a2e3428d8b9c817302e4a638b828173149c5bf40b7816e420c0c18f74816f06440bf8f6a816b47042cf40b38dee1bfc1a540b184660e5a051d5a12656037a04dcf6913e101f6189867504aa4954152935703ba0c9a03bc685013e500a03ac67328f501c637785c507b63e0c27d8253285900f63438512806f19fc39c4025854a433a00bc4cb077a13a200ac2110b3d004e21c866e801f02a406480fd23ae0aca006c7332a21002e97a873e800f1bf437a8348800b0bd486d40038d7a1b14247866e8003000c19480151f3e00347cb8001000a001c90a8f9d2b9e3e841828ada800f003c0058001000e0012001c00f001600040028003000f3e8c08582d500e9000e00a8f9f000200347cb8005018a030c0078f4f000e058c0098fa5002e3e84ae782db1f3a3ecc90a823f0516188419c8002802f004c7d280151f3e00347cb800f1e9e002c7cd817d000a0384003824713623e640bc8037007a3e74145825a802700140848fad002a3e7c0068f97001e3d3c0058f9b02fa000405f80bb01c20b8442a8fb3261a1db4009915a802b000400382dd1f4a02dc0068f97000a003c7a7800b1f3605f40708f808017000400281051f460b4c7d282cf1f420b547d982d11f3e)) (q (ReplayFast.packedGroup 6 0x2396472926f1cf926c65838b75013e2cf24d3c9a71cfe14945c349a78a5614745cb499b8a5a14845cb43b58a723ffc1da9002932f0a7c03b4991927e01524c2cfff25a642f40e0804d036525fe1179500918b1cd4462497986aa2c924b8c0b3030116162c28ee092b3256496941c7838e415a127c24f0cd925ae29a8ff492cb14e40d7495f89ae45ba4acc48d09ae4b442b2493f818e5292140c72306920d2c14081691395009e39380271645130e26b8700896312c426180de926f565c46d492da9c63a3a494ccb70a4232ea492c167068d248649084f709ea0f2c1d1492189b21e541d183dd09f9247e11381b29233434c27b423d847a14742928b8e92132424764852d173d242629094dc91a3135c46842958b221e6414a80de9207268c24a934284d31a1413440ff899603fa47bc305072d207e29f883f0f32207a476c5c30b7a16343cc48e786aa2e12472c5250a3a2e121dac3c707450446a7b8110823b14c48158fff00b2047408f85dd0769236618e956691ab13648ba439f873e11fa35dc6bb0d72037a469c35517292346a1b92d6919719f484348c78e5e2882462c7311c5522f61aa8bba82cb059401a48b384f222ca1dcc4cb02760ee427548b38f2e000e001866a91531a2c0a948a7876e225e24f893883530db4ab8856f037e06a20f0cf9303c1225625c85c290e31464aaa486786da46243fb88a70ad2219c7ae48698ade4a42433c1b725a521960ec88b290c706fc45887f71165212e152884a84471a8c111812c90bb0c2c8fa48558b921a0c3fd87fd10ee1f5c44685ef0682114432f40438e42268c02185950f361f1a425c42709a206fc9ec8552907f1644ac446c3854a47aa111c6c3044520f610c8988906f095411a482b860a0c0406f482987064d0c0328396904b1adc35a822b01bd208e84a874e904321cc44391ea903f2eac06f4005800a1d3240dcfff0b16205685e8058901f008c1a3480d824e00d2405c49f22ad202609387b6900f4424337480587261562401c38300121efa3f3c5910d821d4a3f1c75128e21d3a3f0c439048d1f6e18587da8fbf1b6c3a947db8f361aaca77465781f602b200cc0190cad182e00c860a8c13006430444dd80321372002c0190009160e00c8582866300641984559803215621d1c01907450e6600c839885130064144426d803209b206ac01901a9028e00c80a2825700640954065803201923e7c0192b591f3600c953e8f97006479947c780323eda3e1c0192b251efe00c95768f770064ac147b980322792355c0190d5512ee00c84ba8f6f0064a9747b380324cd23d5c01926fd133e00c84ce8f4f00649a8479d8032437222fc01908bd0b1e00c82c6893b006424e479b8032479206fc01901bd1e6600c918c806b006401a4795803246123c9c58b1ef50bb62c58a611cf2158a0acc6a30872056489a824f0dea0bb409647898b8e1c4ca78478780321c7c0dd959285e30ef417886e30dca21ec94f4107820e489a3c2c4cd02720ee4a1743e789724e3c2e183e701f24e5402a802123651e0e2ee956e8eff0a7c3354779837e153c9dc82348d870bb4127821f2041088e11186c311f5194e21386528eef00bc7304775837e027c0f2421f8dee553c30d821e8edb095409d82828ecf084c8fb4765813e06fc8b9475f8bba1abc33843e187c22b5c27d475d815e113c02884fa8e8302bc227805302251cfe21c88050ac51cf649e83b506570064195401782524f3c00b46c38bc227d201ec29f00791ace35789b28d2f1d3c37a91348c4f51d436844dfa156054a0bdc8a902a501be21c8f7b0ac6137c0e7406d8b1616f2035c733233d01a61e584f4804f0d546774023aa6e05b200cc027003205ec900864d2159006600c8023004e051439e873f0032008c013814500da01ac47b90a705f6239c034851909ee1a5a034c06d00d61acc1a3836b00d20c1c013806f0d861c8c313868725d91cfe00c8023004e0514013892500d201b40358f8707260d1c3d5473d80d20e547c346f98e3e1b762c5874c87830e6c1e046b3804e1b744c846a78dc21ba43b5407b89963dfa034c06906aa0d4c49f807a804f1acc013407b92be23b485386b300f501a64c8806d00d20a7432586a70c72094c5768ac115aa19ec51e887926ba283236ec35511d90b6e16d936c8d9f215c7b146c3924a248449493c912311afe29e92008d6714fc0358069045e06ca34bc6971212147448146b18a8e1102353c6450c82264234fc73310211a761db90028d3719e44ee42f18d020bc234bc52b0a4a28b2347c12f212105ee2a1853d02f5199e33986890d9d174689a86fb1ef50b8e2e882e28ccb135c7f3466190e621f43fb87d90fde01f232dc59325a50936334866f05de093232cc3551675195e08f84f306611956a688d510a3a3512329c9a714c648fa0efc1df15bd18960df877a83bf2b440ef81d91f81188e04f80008c433fec8b6845122d1187604592768c37155c246954e8c2f06fca6046158f2a20541e146138a6213f2305d18509f503061cd847e8173030405c447f80ce11fc94246098e02137626f84dd0069180e3a785a08c0314742938cca8bff170c10285ba8bbf175c226823a800b1d442de80050b75174e8ba84228b7308d471445b58432305a116c22d021516ae39787351c7916a68c38f111db6146c75745a79e02) (q (ReplayFast.packedGroup 6 0x40464e386aa9ee704ac33542d59ee640420adc2d5245100d6195815b0069199e4508666844f037c11388ec87131c841c492ca947f28fc28e8a64a0871c243838ecaa07317147f1501b8b8e181a80cc4950475405e95684609d3319ec3418d769c2b3a642304ba19742364268cc6831a3134ae33d8fed0d06149c6a44d299a5219ec3418d2a9a5334a433f8e2c93e327c428e85271c293e8620d841523ad3986780867f1ac5384e399873516ce149470942238d46088c3a647938b161e4c39f8e609a5f3e8469750138d021a0c69a50119cce1a146ba500f8e5e1ccc77d4b97896a2e5a094c3bd27a204a27fdc05101893fce5e38bc90d162f2a1d2c3a51b0619ec6b94fed8d0619ec6b34fa98a7e49a22f1c5e31f513faea9893189f433e8433d8b3c9f8b38bc1528d729323557c4c84bf58cf61a0c5fa4fa986563ea404a8f92831306248dd94a69e272f143468bca9d7352e47894ead9d563ae47074ea99d5a4ef47544f519f8a3f9c79044e591563d44897887909c910de2f0815b82b610da7f4c0c901961b127d4c6bd0656198c0678fa89d5b3ac49da8eac9f8f1cbca4b43f79f8e1dc21d6c3ad07ee08ea7f3c67b0d0239ca7f1c66f05de19a27e3c72f22463f1a7e8c68321013f2e5a38b351676155459b4fc78d4e3a7a7e2c67d0cf639927e1c6a71e693f067958f0b0ae63b527dbd5330cd110fe018843f29692e6ea198f7e85334bcc5cd8bc317160a645dd43fd87fa108a70fc7330e6a387a7dacf0f0ae63b627d9c37d208e00d27d8c35900153a8678385271d413ebe51b8a4d155a146c5394fad8562000a7d5c52b16e1241e2968527120d3ea62f08f9323761b1221bc4370cdd3e9ea4185608a532f1475285291e15102e2058bc89f4b0ef47574fa38e6a0a6a731c41708d534f639a8e309a6f34f433f867d0cf634da69ecd3d1ae21a147314d3d8d021a0c69e4d2f9f422d0a1d2c67f0d063c820aed2f502ba0e942b58ede892736146ba84931a5d3e8633f868317753e7e1528c169f3b0374065830c9f373f0c11d4f9997ca32446728cdb194e06a468248df91be11027cbc0bf072d0416082956c85df0bbc1584f938cd619b404b832a9f0f08c435540e581ca4bf27c0cad50ee102fe06480d9046502ee05f80ba9d8b2e74763821918713ae61528d4a81773b147898579017502fe75c80bf01753de6a5086d49eeb0ba43604f6989963d3e39a8f7e8dbb1cc43398f34889349141ed910727c2014c05480cb01fa11248ed42ed938e1c842c586dd0082123c22182ed0062073a715c3cf1c553d3626b8e7d074e15927a4c37d0f6d3cd60918770976f1c24290877097632ec45db4f338b8a4f1a793c25305913b96a5492451f0605040a187ca9dc350946d74edd8c723202764c1b509f206c41008fbe82f322e445d887502f1390629c83d50bf21bec27c41078a3a041a71fce410a4238fa760c53f0c560f4417a84b3018a2a8c95b84229d6b1344a0d4e999546108a743c7310b9217aca3287629d0314fc0d74e7d89ae55049694e7b8cf219dc5994653877a194a73cc3db2005398637b87508adb342c8398d0e81db15b40768b8a9c771a240a94e2b89663e2423095c70f810bc629382f087571c241d54e118a42443a1dac93d0769381e33d919c867712e42354125867604926f5c4d929b50ab639a82ac8f8b1cc43e242eb8a4e0baa0b5c73502d527ee39789fa85130c74144417d80ce05f20aac68302a907ae33b81ea82971cc40a54de3aa5656ba6ddc291295d36ae4d3909e88af1a1422b43e587ca19ec3398de28c1b183414e49e593ca149c2908c2096cb36ac28e852b16c936ae5b185251c0d35ee4af844301b6053c4ac4cfb897616fa56ec731125e2b725a5c355169533aea72919099331a2c1c64b7196e2149471f4c3b8a62400c81584d7149e45c41e38442986f13442bc82ac85a315a4168420da63208340d94c358e16320a618c22b035530b629f8ff4984b08bca7645878b0e3a0c2958b9a970330945c08dac984b149c2908daa9833376c2938db4982b04bc7e44c138e6a1cc46ca4c118a7e020c53b4bfb827642425e8c4cb27f12eae384870b1b792e7e384870b1b85046e0da811b03652e5e1e7846a87af0f5c02b84fc8c171e5415a8145006a0f1c30542b58a7213dc29c82b50745161675a858497231c2c3838de09707149c2908e80970314746dd49eb93d6149ca6f4b7f844e04fa5adc7350e62328a496d40912592b563838ad4817b02f42b78ec096030d4c5754aed9b2214846c64a2d845228b2575caeb1a2619d468b4aeb8cf21a0c6f14939877a24e2571c6ed0bdd2b7e29c900295bb1cbc3988df495b708bc9b34ad58e121c2c6df427784ee38ea568c35306aa2d6a560c1490001137626e81cd0ac92ad61c595c4903f144c3d186b50881001640f858f000907de37e81f682ef05dc0d54a9589b62a52557d29907192a6e09d8c36952b096412b8034951f1e5452c4a77845e06d2537c19b05f529a606c80c70619298e3838d7a925331dc33c8cfa898f032406e84c68c0318044944a5987465602516c58d0b7d28a6293851d1c952836884952d0cd5281e39a8e10924b0e0449249f19c0e148470449eb9d32148474349e5a7e230924e9d4850b3d12b625e84ad01bd273e8f1811e938f1c841c585910ea126e670b852516d5) (ReplayFast.packedGroup 6 0x41407acd3b01e90a3e14781b2874f45c47ff9003074e35ea20cc4d708312c3671b8770919f1c849a182e9104502f607a88cf01792c162cf844315952a462fc8a91000d2c0e100834694c753dc2df4a21a25e3f224d3c31b0509233e33c93b68dbb14d4a05896b22e24cfa05ec3550179063e0c7829c8ccf548497b83468c134e8c531877087131bd437e83830712208a274c22f053a31140d5410582260f5408240bb8672288405d88ce831f063c1cb44199bc63e9a1ecc20f25a50416322810485a755cc295852716410416169860102090ea6884909c820b044c1ec82eb0792106431584150c7a0b4c1db85d7075255640828f9d061a4594063814909d23e6c87989a289d31d04a5987b70bae13a401781cf02da3f346238b09161a2c0c3338b0489d31b7430443a982260f64a5982eb07921edc315863d0bae269c1c884e916e600bc5b8872107512dc631e862b16e12dce50693cd20f913a64d3839102260f64a5982eb07921edc315863d09d200bc5b89343221e41aa274c11307b252cc17583c90f6e18f41db85d70c121c0c2744b7182260edc19c84e9a11e13a24d3c1130c7a0bac8b283970706554484793a28dbb1c847d645878f2e09f400140f5a7465542042c0f501090b4e08983d505a513be5b88fab0a3a2dca169c2eb09de18f4089862b08221b7444e8c2d0ad2161c16993428b0f161c11e89a72a2a0ce4346867f1f8d13be08983d50c8a044c17584ef26860b4c44e44ef8c7a044c1db841508223fd4ab995510e5e3fe445c884311262fb407684ee913b105483246678cce26ba417c7330e6a363a36ec41127a9199e45f8769117220bc44e42eb8c8a199c1a98c8106a6191431e82eb27c62f3c646813b0dba1474641516d845e507a175c64527c6044c1db86670c8a1c9c1a98b15190231fc5e7867d027645a4a43854b0d4e0baa8b4c22f22cb106420a81b522bb046cacd46678c8a44c41ea863d022618aca43835327c631fc6458c8d2a0a127c333515b86a6320a3efc7db2b0a16443ef51598b7a0e5c10885a09f0f08a47c3514b8dbe170c2ff812b846204aa89fc41f1fd544ee80185a0a2630f54aa68f88a25f03bc6bd4ca98e6a32a2723c22f0a7e020c723512b9fd616f2892c569092e16ea723c83f26312fb6723867d0cfe0a345f64b5f8e4e2d7a244c489092a16ea887c225221d448e4018396a21f08ac87b42d3845208c487b40f185a603c27f4c439226a08ec7f4848900a9227644e8153220710943438f7c9cf7331c28e8cd49be32c9c5898b25165201d458b40bd9cf62d0205dc0bd0d1a02ea68bd4671a2e19fc6f851018d021a0c68450838d021a0c6334e6f8a4639ba657cc710d0a32ba7bfc0c7293928be7d790831efe1dc43848a2e8f671ecc23550ff8e0e333a301c72122f1100e20b8402856f180c15b438b8e4203641c58822a1fb429c89f50f98d5e144a87bd4b321b5100e8cb8402a1eb12d421150f3818e51ba878c1992626170a877cba9084e2dea874d0a51656334c2918ce4a1cf2f94659809f18f120867328ef1084e3c7a2e9c82123c104fe2e9813ea12331ac8488c68a1bb38a4707851b1c35436e35b86b501bd11fe18a922e87430e8423f50d9854a099c8e487c4a1af21ac45082da99471c7c35786b30e9e328c8ea50d38a5a554a856cc7118ce31a40838c6a9c8f42b472386851a9142b633f867d1a611036856840d19d9434633a89e0a19b0e14ac64e698a562da25eece690d023c625e9cbdd17b62f541788bd2881b19f42064c33853e308e21287a2984330cc61084d11845430e6a58d590a3635a261ac709186938ee33f867b18e1329666e8bb71999328e246824687d3171c1f441eb8b9206fc26881ea9943329464e8ca3194238ec64a50bf8f32170a84cd0991cb942f69fb8e9c986713342658c3293c70ef44f150b589a242a2857c6810cf63692856c68108190d3672b8efd069a3c027ddcfbb1b8a1c4c6f74fbb8e2a1c5c76a4e81845e3a02224cfbb08913b0e6ac809f1ca13a4e7618e92993f1cd464f508fa11e31dc3428cb0a1570f5408950a7a14e14b42908b36a14f2cec2928d50a14b42942968521163942966658525164113a6395877111721cd4374884309d2325a850c65726261b7a84fc60119ca334c28d8cc4a1371cd485450998a363942692c7330e6a3492636cc6f18da31ac7b18c64a12715ac03547e781b2036c1c387e6a09f413c69f867d1b0505ee0bd85b2a11f19fc33e8c66a11b0cfc3cf50879d2e0ef472e4e619fda39825b3c7330e6a2d9a842d38d0cea4e7a55ac721156907362ca81cd2a2d420e5398a4d1f5e01ea1d4c3a90bf14206a5f88109e273c4c5e442278a7e3ea4113507fa2de110ca4980db029e158246fc8df1f6d41f67d680dd1f3541ee7678e9d143a3c0a7d2cfa51ce5001629f80049f8b3f1478f50759daa3a9428d8f0aa0e719bc33486b70f3d41ae390834b25ee1d427ebc5232411058e37b8fd682bf057c0b185c2a0d31cd43988e34a0c335fc9a98d72a0bb4664131874ea0b3080c3a850579f9210547ff4755a0ae16fa301c2b10f92036406e86b70c061d5282bc41b0b790826335866d0bc211020e9c1d30412082c3a8504f8d0a19fc739443b88761ad4334426f84de0102230d3e100a24ab4054846101964f4a1d4c3a924e127d63a289f50cd1)))) (q (q (ReplayFast.packedGroup 6 0xde41c187211346271c2c581d32686240cabc84db0d0e0bdc18080df13fa13a44528abe89d327f405d8d37114a26dc5118a0b12a21d945424379823a041c1bc813f845e020c29f81b3023606d40b3959b08da053400d84e906fe1e6431c813e83d7195c0f54379845e25aca058535037a121c04181b306f2046c0b381430dba168404b861b0e7a45dc274c53f045e020c0d981672af20c0485f41eba29e012c274411d820e02ec0f5811d1a6e18144d1858b0ad20d5457d8b1d162e2c7c26882ac8c0b34dc01395510e5e0d545898b191652095414d91b923ce21dc1de8b512ae504760f58107017604741c189c71206136c3028355122e23661c480de8c0b0d544d1858b0e422d9c1c184db0532240c4e386050712037c4e5891d11ea23fc05985c706260d3a302cd3711b1136e11888f6823b07ac05d8d3714ca136c1aa811d168e2c445be8bbf04aa027c79c881123ce21dc5a8411d820e0d5453281eb017634dc3978605172a2c1c5dd88b1115646243b48b3717721c8c08e8b6b16cb30dc5d14b37a8c64f0424b85690f811816397810706aa29940f580bb1a6e4e8c45888110a32462443f91e710ee2d4457e8b370c0a1c8c1628b31186e2ce2302ca91167e171c280d3c10a0218125a8c25522524fb41db86ef285a184a548cbc3050e2d0a532c1eb017634dc1aa8a9114ca2c3647293a294cb07ac05d8d3706aa2994548c46f171e08f47e14a65817634dc397863911b3204443b8a6511b22ccc5bb89c516f129965c58b35138a2e1a46cc3bd13c644a459f41eb820e02ec46c89a30b164d0c0ca86870c96009c1aa93b7163a2c5c58f8b1903d62bea46cc0bb0c96009c3e595510e5e18c41aa8b251626171c42ac25527d9203eab9851d0a562c721c4c3830e42268c14c93430d6e09e41c4880e853309ec442952125ed041e42a822f020e14d44b5913f2815041e14c80bb28860d4c61a8c7f1906041c640485585322c5240dc36b05ee55e214cc6390532215405d87270c9d04a637481288533215405d829911b2146453285191a6e2d54548881b06aa0d4c5978b5716a209542e3873327d92a465aa8d3716be0d54397881110ee0d4c597828716ad0b167ff900300b20edc162811e91b30a6442a80bb0a622364532c22f2816298e0418fea91b334dc9d18b5f10362b541aa8b670ee10a6614c88ed119f1c9c2aec3530ab916de1a98b4c8533215405d88ed0b6e2d541aa8d3702922b5414c8a050ee20c947a045b791da215405d83551a6e236420d842115aa1dc43998a630b6e233c1a98b5094c755d45b348ed845e020c29f912a91b34e8c5af48cf846208a48a4804110c6436c24780e91eea0a72431c3910ea50c1618283010012037a3d5c033006200843d548558c9625fc58a483f86260ee230ec353220110fe26b843e89bb007426e443b8bc210ea034c4d900d10a0618e82808a3f1cd443142d78e1e0b5a051c83f014503fe28f80fe89bb033426e45df84aa21520f9c1f30c39037606e85de902b20547ff47cb86aa07f20ffc1ff25a5182611583968bb33bf478c81531cbd154626890c089df1a0433d8e7489b7113c9898199229e02b47e48a62895f0e548a5442f96ea306c7378e4c882735ac6a082f11a990a9e2b482a6845b1304040822c87ff420c65742edaa1e309a0fed5ab1fa23d82078c1fd01e100e6343803885d71c243838a648587393c2908e5884ef286c51142638e6a1cc4706419b8996230a0c4c1490e622c2c7a04105a48e186c33440f5843e19a205ec531217d02ee3158645020a0b0c1ea82eb017a0624510838301ea18f41b580ba83130b0c17580f5031102ee19c8e371a76098c45088b90e5622c405d8857110e066c13b8ed70a423c3213bcca118f601d467f419b84ee3ae20c4c5390c8a18f41ea8e410bf2050c0a086fd0dea176c2ec81f70f9646ec0c4819b01864a4a161c645058507de37d81f6858703d430082eb017a18f40828383058502f617683d5017a14641ff42639c6e098a1ffd54d09e90d964118f751f2d0bb632280f50c0202f631582ed01ea041417580bd2686240c31e8f751f2e1b0205ec64505da041405e42ed820a0bac176862b26861c8431e9095019e0bcc003834911b217e418d84ce85db18ac31e81050585098e69d889281eb0414175826306fe0e0c1c080f507aa3e3c3228c3b1f1218ac37b86fb0dfe136426d84470dba051400f82852355044650f830d11da044207ac2eb020a03d428c826306fe0e0c1c082ed0c7a0dac3228d3b1c6e1ca4ab99551112614ac46d8b2906ca4eda176c22f1fea16f485f84af012616848b483fe84c744c4315810505d618f417688cf05d6041407a863d0a320bb4131864508250bb607a810505d61c9cabc86092686268c17686870ad22e642178dab09de2d942e790c10aa206fc61046098c8a03d4abc81050c7a104e69d8e372ae622c429588871be103d689880f5020a0bac31e84132686240c174862b0d81104e082862b058734ec19c8b0c84c708bc3158ff51522104c8ae8a7681eb098c17580f50706268c2db839681eb18f408282630a7e191407a4263820a0bac131863d0c560e0cabc814905da4d0c390873b0652208c82e81d301920bcc05682c317de416c831902d24a6414a131c10516e238dc131863d1a7618ac87882c30c112dc631e95790c8a) (q (ReplayFast.packedGroup 6 0x148422780bb1a6e4d0c343890313460e0c4088893110622842ec870704f20bdc3688ecc84f31a1c0c7839704ca09e43cb82b30456181c06a900888c74d0c34383831e022a646b18efd1c461cd49ae88a5111a0bdc03a89ed072e209477f434da6861a1c2318d37069a124c39a86e11c5a380426f872a89271dc44498707114217621a6c34d0e6a388a231c9a30ad20e0c18381950f8e0e5c44d88c51532084c8aa4413817604740838413085310a49d2444f8e6a385a214c52129cd104e05d811d1722192c69b87710e6a0d4c6c94215820e02ec08e8ceb007610a44d18569020e02ec08e844f29d2104c1aa8bbb042a2daa227c03b134615a41c18107017604741838195072e226c462821322aa53a2214c11d01762d52209c35516e90b161a98b80823b18e408e412986a62d2208ec11d0076041c05d864b1a6e04a429082c5082634cc12a81d30e6a37f2209d3430d0e34dc20982551a464d743b481531aad104e88b88a102a6386439a93ed0b8e3b4a180c1d30e6a3622162c12901760474290864b1a6e0b0c1a98d0c858709541a9826f9b1a1cd49f685c71b7d04a605d864b1a6e041c0948d351cb209f46ff4129820e047432580bb04de0b0c69b8519058a35945f98d271ace1c1c39a8313215204a486284c91eee3512162c03b26861a1c4d185690706047428c810704aa1ca488b82c50e6a4fb48db86ed0b8e0edc1de8c431d22400c1568ee2858b22844408e271c4a1b442e3860705ee09940c742c3817634dc0838179a85209541a98dd702f23642137c0bb0c9634dc08e85190076041c137872126861a1c16185270a5a0b145bb8b3316c209f62e3825504f90b16180849f02a6455c450873516ce21d41628b6286032a445b682d590f24d72161c0bb020e00ec3258d370e76196412a8355176205e45b4427d8e6a4fb2137cd3728d614b4a3f825184aa0d4c5a48b5702f31cd49ba415b86a62d2a08ec63902b6047401d80bb0c9634dc4ff825502f234e44d788b9032e347a0bccd3713fe09541788251134615a413787350dc234940bc8d2084df1dc416687071aed09464ff825504a21cd41a98d0684a30d4c3b887071a2907ae2c9843d04dd056e31c81070c96056c69a8e5b04aa28120adc64b020e404c0ea8d671aca1694693411d8076041c05d864b1a6e04740ad89a30ad207ac4ff825506aa2d0c59882158e6a0b320adc7cb02b507ae4ff835504aa2cca0adc9ff04aa535208ec9ff04aa196201dc1070076047405d82d501763c147188735176e3b4208ec0bb007604740838e570e5e192c69b8bb71c99047631c864b0e0a1cbc08380bb0076047469b88930ee2228446d815b0a423b3424f94631d95056e39787050ee2056c77e8f010d1a43949e08353114a0dac6ea82f7031e09d41da858482b753a42968bb91776127ca3140f186aa2cf201dc6390c9600ec27780f11cda171c6a0825527da1cd470240f182b603c4290864b007613bc28c811d03d61ccc128849f04fa356c10a8ebc85130954a2b427d8e662fe461f8255200610447a542518e66317c6c28ef9042b095404f9003089e3ce20f5ced7102221dc51e82551ab503c6325803b09de041c0ad8519023a3c342e38c4b1ad6095404f93ed1e721ccc22790031dd100ee32580bb1a6e041c0ad803b01e218e4290872f03a6095469941d3a7da171c16140f18c7203c432580bb1a6e1cbc408887723ce2324437815b0076148428c811d0106074c6aa872f112622842148d5683a71cbc12a912927da28f41db86ef20060c9c09781b51da63adc109849f235903c601d864b017634dc1aa86390e5e204443b88931142232441a8a91093e22a40a994630d0e2cfc5848bc104aa115c03b93ed084a0a7c2e286708077192c083803b1cb634d412a8e4b1afa18e472c403b820e00ec32580bb1a6e0d541a9872f102221dc0f582151ace074c3978893114223243d788b123121a34a3193c326ee43949e088a508a603c40f342158106204443b8255284609a403b93ed147a0bdc14f85c50c720a747838dd704f2000a0f5c35517662cec12a90c90c722eba0adc1eb01760b540ad8d4103ab09544ff415b83d602ec16a81070c9627fc12a8d851ad62fe44df89c103aa0854249886b114212140a98a7502b507ae32580bb1a6e4e8a0bcc72b02f20edc56f41d5919616cc37091d0823b02ec0ea811d020e24b20eac11d0c9602ec69b93a318a23a7c09d8fc28253171c4f1813b02510476083811d03aa1cbc4f541d58c9602ec69b811d020e22ac43c81d503d634c412a8a3d0c7239120f5c0bb1a6e149c69a863904aa28f472c41d5817634dc08388ab10f207ac31c81d504aa28f474885211cfd07ae29383bd13c644a40e9c6391ac90476083864b017634dc4ff93a304aa104a083c107023a074c0f5825107064d0cabc82e91f520c32128c1eb03a604741178107060225aca058535090e09448ac8a690b41094629a84d7127a118c80183a70b1a10fc52c89190512160c85f827d055e0942180c1eb03a602ec2068301199a33c465e851d27450c060e980bb03d610341bc8e7b03a6047405d8729215a095429f81eb081a08bc397830110224fb48f386ef064e04bc2738e81036a2f540e0804b03bd0de69d194c513fd0c061ff872f0e0a515485641eb92fe04720e9c11d020e02ec3258d3703d6) (ReplayFast.packedGroup 6 0x56c10a84c518260bc210ac215105e094210ac21518264b0c33a82f0842b052401c8b5f02b61c9c0ac8ad10a8a0a5433d87710e6a0fec7a0415782b608540ab8c251c56233a0abc039042a119c33a8157105e056c61282f18ee20a563848355169d09463b886e506aa16dc9fc8afe842b056c612815b0072085428c8009095e070c5af829506aa0944597421582b630940048157105e00e40ad8b5f162a0c0c31c81c31f01055e0ad82f10072055c233867515ba056c10a8c2502b508565af858b22922a0c3c38f8082af056c3c98c9311da2d7a01cc3530a96055c1f28039042a1c143978811119222c43b8887710be14642b78dcd181237646ca8f631b8115be9f783211d0d0f9601c85e70cea0d4c646864b07c900e61a9815b02ae08542a5856f27461814004872f1192217c40891e71126236c28c85e70946092c097858315da132411a8f5b04aa00e4687456f8a9619ec341856f0c3a376c2908dc28c3b192c631456f8d06152c0ab81c31ff222dc8c48d0f1a2215bc88f8c6323a61a1c24b94148c0b152c2f58b53274614b62968521169d17ae3418355165d152e10a815b1c560d4c0ad854b0a320024257815703863094a2f872f06aa2bfc5a48c37169d152e1a9821502b638ac0ad854b02b60024382872f0256070c3b842158bd6181410a861ba912149ca43421582ae17ac7fc8353118221bc45c885910861cbc91c82148bd717ac302c61d0c0a186c32583530bce0f94338461b86a6192c30d461d8c3a192c3028d2b06a619c639781571192217c42488ab10f21ce43f7840d10d608545d0912904aa08d451e84e709dd181632586048cb306fc89b461d8012056c09583530c370d540ad872f03861ce43f78c25169a2d245978aff06260954303c13b064d18167fc88b902ae0d4c0e1840c82570c1c25c86df22961a1c095851928f222ba2f5c15b0a97309458a41578a960d4c0ad85eb02ae1464815415782ae070c9d145eb82ae070c5c093a28a970d4c0ab815b03864e8c178c5192056309446741c38cf634620abc15b0c962c540ab81c306a6179c575872f0e0a056c39387710a3240ac2a541c389720bc41178ff50d0e16fc28c93fe82af0d4c0ad864b01f2521c382872f18c61a0c0ab91b502b6070c64045a5a05614c4137411d8e6604722c7c5c72835070e26b8439038652d41db802f207217aa14ac6b3219a06ec14a44af897212bc44a4467925e37d2181c4b90606449c11483930fb50c0ea0984b90d46449cac2858f10ba0c0c06f440d9126445c12a8d24860340549ef42f1897228b48b1885d0dbe0154218879a8073447c01c890c84df10e426b83cf159629ac10589d2842b2fa46888d0b1a1e149c240913703b2400207cc4b90872119c8eb805501f222720adc5e702b505e63d781e4825708a4095415b82b605e410a8353050e18e408382531b4a28148578300842b05e4137415b82f2041c12986050b4a05e4083840d042a0d4c6d2815b1b520916866879f2439056e1a9815b1a12041c129872f0e0a48e445088db05e2091437793ec85e325aca0584970ad21b5440d87e8848b0d4c083825305e2091210ac5a5042918161a98bfd1b4634246c485d98cc247822d2c107081a18cc12e440d82f2041c129815b06a6368430e8d890e0e171c51e828310e604bc20682f084df192c14341798bb2041c12e86050b4a041c1a986390d02094c4ff81790a4209ba2d2ce47020e094c325835506a62b445978a050a3216945a4460586a6041c1298d1d0c9637e450285191b361696340873506260a6c8dc93ed23ce0edc1de85c70b4917663978681020e094c1a989ff236e4fb44088519076e0ef437785c723ce1696193812f09fa13be76e8db089db08bca05853514c5046e08d90ca81eb1bec07a44e98e5e34f226fc5790aa1124e01f807888c70ef4276444f89ae0ccc1da440d91861324ac043ff8bba1f321a6c09f06810bc65fe813b1b390b5635786f8842b0d4c857411d8b8e3ad2083c2150176047408382d5081a0b6e64f8ca485ab047405d821512fa0b54013810707fe3294397873319e2010c66c42d5842a047405d9442842b0b54227811d020e0d3410a80bb09260b6c6338cb104aa118c50242db8176041c08e8215069a113c16a849305b60bc49a186af16b50bc605d8107023a08541a6844f05aa124c26f82db0e6a0bc42908cd485e327fc12a8c6485b71c8c4498bb705e2228443589ff06f2095416d8c7689bf1cbc9d18bb705e3146463588c9106a224c450881110ee479c5db82f104aa508c89493ed076e17143778327025e33440a9868709fa2f4c660845714a601da249d39b195a338c5ed8a0527de146467084932282339a249c72f236e0edc1de8cbb2006327466b8c371995118e2908caa889f047405d83fe869b0474083834c882715a43b3434d850e0d3439a835318f90d36a438681176e456a16ac6310429077646d88a103ba518a161c72f10210a1e1a98c7e842b047408380bb0e4e0d3416183ff042a193c9a186a316b620445db8877050d085610a82d519390b0e08e81070c3a521c1a98c6304aa27fc29082c2869b047408380bb07fe0de41a68521050e21e4455872f19a90a1e6358287199d0d3610a8ce710f24d9213cc5691f8d08569cd8a3d19bd047631c81070176047401d821508260d343258d3708c6))) (q (ReplayFast.packedGroup 6 0x28a471f40e38bce038c0b0825d042b3094083416181c6179c0b08c2512fe34da0b0c0e3044e085428c826d045e16f47fa848702c10856071821504db0e0c48189c7105655e2113c0e3022e08bc11385190b7a3fd42c4858d105655e41bf84bb12a6046e083811b14ed089e0718a57042b4e8c071861d022f08bc4b5940b0a6a121c08b8161138e20a20b0c22f22b216844928167051d045ea05896b090e1634415957906fe089a071c0e3022e058434186a5008631ec3008ff91172210c341821484cb07648c14215842a4242021c04303a5058607181170c02058210acc6902762f320e9c3831206268c8d7859904ca08520b0c60501c6045c2f389ff27364ac463287350ee22edc37293f91a85045e07181170d060a5407181170d4a1a0c0ba81d304ca31ec7fc8161117221646364265a686268c3e390f32285045e2f380e304ba041c08b85190e52248418d81d304da0994397828b052b31bc2908c6a851709542f8812f05f10996132876484db240c4d18ab50b310996251812f1c42092612a82f883af0c6c39082490c05045e07181d303ae038c0e985e704ba041c1bc93431206268c3e38195235e166436d811702ce12644b241d786f20e0c48189a3235e08542cc41d38bce038c12e86d481c7038c0e981d70c9634aa0ebc0e30d0619ec0ba826d04ca0a540eb42658d0619ec39b93430706240c4d18687235e16641cb8925156a0c1c132827b061e355c6af8e990e1213441f4426d83a6038c341867b0bce063c0eb8ff91172210c32586830cf62fd46ab8bfb1a91063e390804326860e0c6b786b7031e09b20e9c0e303a6192c341867b1fda14846ab41d381c605d40e986e105160a567fc88b910b21a0c0b08295060e0c046ae8d511a4e15e4ac543018e0a4e0c18088d6852b1a0c33d85e71fda34a46ab8f631abd0a2e341867b03af192c6c241d38bce069c0d6c539083105865f98beb12662fc4498867081c7038c0b081ad0e761cbc32a89e513e20954458873911561fdc3f7887926e218e4273844b03a506b60d685190caa27ac4f882551206268c041873505f246bc52441ad8caa27ac4f289f104aa4d0c1c189031346165441583970456436c35d83ad0cc20a520b0d3a302c1063e11588f682c3038c0b0861d26860e0c48189a30d0e46bc2b48599072e24940b38ab505ee0c1c13d828b02ee0c74083959f2b3611ac24b840d10d6228445c85ad290226bc784416181c6187402193430706240c4d1859510560e5c11590db0566063c12989fe81c71b3c0eb873d0df21cec2cb872f112622c446d885701c64da46ae8d27186e3542071c51902ea14849c18bf11a46353c0d69153010606fc1568f7106de0dc40b08f6f099211ec071824b0b063f3a37cc72f0df11cf639d851908311b5624d810683af179c36a86e10e7a1d920b0c1d7036605840d847659ad614846ad473d9c421be628c86ef84aa181ca6b82f88dab14640d38419876a09d449284188d9f4e8c36786d50dc34d0c1c18903134646bc2cc8397124a059c55a830704ea0a2c1598177063a041c0a180348dab1b3c71086051ad62edc6ad46cf8bce1b3c0d3c7210706240c4d188d10b2a041c415837d034e063c13a89208d9f18146b58d5b176e27fc39882531b02169408346b98866093a352c6830cf631da338cff9118221bc45b91890e0a1d0c2b9838d06de4f7c2d68a751f7118764ff8605064a356c6a686a700f5186e39a8bb6839721d40e5943d2251181e34194548c0b1a0c0ea45f18ee246dc28c94ce8bd710e48eb84a904761bec5358f7b0416557a2dbc4b523ad0ff606584b707f9160ea06810687834d641e0427f88de03b44e881a282cb1c8c3db8349069609fc0b241a7872e069c0d080b310120d2a2b7cbe319a22fec661456d820611aa2a5c4f514de13f2296c355165112b61aa892a87471cac38493b080e709ec3918397110a5484039433389ae0df419983a3101908463519127025a1d3410884ac8a03220446d85008a4f1dc44ff83250d4d141e1bf80de89cf17c451e85ed046a172c2e684e7008e04c451d91d883a727fc4f5872f03a64fb48db85c7077a3a445db8e7e89df00bc18d827501cd12be125850720950fe633d8bdc87cb406433443ad97063a4a17cc811288e4fb2178c5932af50a5651e91e11d4109461fc83ac842b29a41cb41c38b261ae44d9415ba1a639a47044157870e0e143df87cf0dea1a9201cc35302ae085412883e5038600e414a852105f100e60ad803905e21ca428c8481105e20448f38aed0626128c1258ca3025e132411a89e104aa3452240c43922e10f960ab82510c362e8432587350626306433d88ab102221e48f385e707ca149c6858255147a13ba1f2cc031b5a3d6c30342f19bbe14846e342518386094441789ff0ee21c2412a8d0c84a309440ad849b04290a562f38dd91b22300c7ad85d91a21070e341861d038509460ab8251052a20bc4ff8811108a0954192856c852b1a0c6888d071a162fa4687813b090221043678d0c84a3056c128829505e2304c3b8870905f33704a118d0c85e310e41238ad51f021cd437482f90ed6362a14ac5e715d619ec39b815b087205646e182471b2e36d45cf8c0b17f6132c6f68313238d094601c8c0f1b3636e439a813b1e6a1a0c68e421582ae2d4c29685eb02ae085441782f0842b) (q (ReplayFast.packedGroup 6 0xc3c02c851902f61cd423d417b9c5238e40bd8e0288f70a0417c91550bd20d3c6b443b387b20d1cab188b28717548ca3e427b84f650641d9888487132aa47d3429984f61c8c4428299213a2aa42b040cb90460e2c1c44055819610cc2558054851714c414540a5814a0d2a0bfc8c922aa214c0bf851488bb1c7437d86ff23550f6655483d904bd11463458fc68833530c231440d8cf6067201ac035012e0244014801b0056024c06b85e7081a425c1178a1112ae422c13089bd03be0c4c341812f029a257c141832728162a3437687e50ad206fc946440d8c9a035c01a840d0c962bc2206c03501ae284431c8ad914e61c4c33d85c70e6a0c4c0c18a8d127a29347d782d283071c4c85a4035806a04fc0c143bf84aa1762113c68310a9060e01a864d0c72089c0c183070f8d0eee76d85a929fe317441f8e388307035c13e85e7074a0eec2e381831ad231243b68e288307060c39a86eb1a5a386c86e8c1704aa0ee20c1c5c70bce0e940c143bb9daa0c8c83a8bd118ad09f62f383a51d4a352c13e8e0e844f192c01a86390c9a035c0ba832906ae1fcc06b8226830720449f688450305089e2f383a50b56204443b82271e2235a44e28f0a844f179c1d285ab102221141ff8183044e0eec1df881110ee0be42f68a3d026617340f18ad30eb50ffe2f383a51d663a947578e851d2e352c2e3949b04aa4a5c2f643e98b8e0a0a1f2c72f140d0f2e6a48eb10d0609541d6c72f27d90e8e3979472873324dc1c64227844e146c83a8edf0b8e1cbc98742df8e5e0b7a0cec7130d1a06721a4c05325590c8e39a8e3283070954192818285a7132c191807a85674a5c703422789ca1b9c374887b0bdd06b62e380d71d5e16a476d84cb0e26259c42088c31c7106762b98fc682cf22ac4088879108a06747038166833b3f6c7574183943a35620b3cfdb1d4900d608b803480f3059c48f40358c960e640a180d702ea0ca41ab87f50ee600d403c819d0e424d0c1c189031346060c159834907163d242cc419d86de05d431c86bd04e2020c24d83cf02ba165c8b584931f29060e13d8885213a067411384f4806b0e640a0814301ae01e40d68437006a1edc0c141ad86de179c1d28141028606b429c808304960f3c3058e150dee1bfc13a84a9096e0d244928506835b05040a1836f044e0ccc2d58437067a057445887b707fe10948c48857259213242a6836b1df654a47734079873205040a180790c160c6c0c1c2750c0501e61cc8143015e0dbc06b85e7074a05d419483570fea1dcc31c8539010606b4807815d0b2e22c442b82d300f20dbc1d14079825e1364279818305f20a0402480791ea611447c643a3a01e14e42f383a506f213d21ccc64b09460dbc06b85391ffe387c31c8fe709fa0de61db828086df14ec900422782860f2c27987b70732089a19ed01708d10b4e7288e5d1c06307c7b18e548247179c0919060859f1c8411142818c0e43146bc425f89ae3e9a11ecd370c92152210acfb51e5d058e7bd843907c9048e834860681c714e437740d781ae038c2f3801b005609847ea810681c7035c07187dd0d06058c09189071225058e06b80e30fba1a0c2f3801b0056098406880cd005224f40a2810702c64e8caad84ac82c7146482540e381ae006c01585e701c6097c10a80e3047a035c4ae86830c02058a11ec0e301ae24f406b895d0d060344066859912da268c095837881c7038c2f380d7003600ac0e5c2610429038e06b80e30cf61a0c32589b681c7035c0718a37039507f639782488397035c0b1c093019a025c014801b0056058c30289a482c7179c13081070e121cac45c88b7109a10342b280411f6615a41c182ce81c7035c06880cd127a27f42cc80e31346146409586ef134904ae4fe8521140229f44a38c371565038e49e89fd01a203342cc89a327462acc5db8a7881af038c0b18683051e058c341867501ae038c2f3815b28d20d540fe8d2f02562d020b1c0e302c6072c40781630396038c06b815b047a1cbc45588790e4e545412a8a3d0c7236aa11ec16301c608f40e5416381c6072c28c8163050214641478e130ddd0a0606b85e704ba041c0718a5709ae293c8018fff22e21204aa883b708ba016421293b70b860cf41188391050225e20b1c0e301ae072c2f3851902c60a2e1e784af1ff6412a0b1c519020e0f5c130802f09de05140b141d589ae3ffc48c828a8397072c1bc80e3051e095406b93430706240c4e38a050a5a1e6c7c3839683974e8c07180d702b60754a34415ba6860e0c48189c709b6404446c40d781c6035c341828f0bce0d543258d2e81af038c39381cb06de0b4c4ed815b04aa1cd406b436f8396038c09143018e6a514a14ac7f1072d048e1aa8605166a2fbc091852681af0be49bb863901ad072e07181cb052a429c28c835516ce1bba14ac2950396268c2b480e306aa2d9c302877115fa2ce459886e505590a5614a80e30e4e43f41aa851904aa2424397860705f24fb41db812f26ee171427c86f70dfe46ac1808baf04f64292180c521133609ec58e429581c618149d194688397038c2f384d703961c849a183831346165446881070cca4b048b7834b068e3d2405380e8851f0d5458941cb89ae072c28c89191ffe038c2f3828b80b200bc130902b020d089e13d941883974e8c0719469074622e426b81ca82c3) (ReplayFast.packedGroup 6 0x4a440bf8fc70942085c17080c10c0d00d6aca92010a7a00d4003896306261cd405b896912da132c3238635131a129c4c140b792ea480447880c30036493406880cf019a24f4566896f12da272c2b58233016d00d638e89f700690806189878483ff1ccc39a8b5b19363e8464a41df943a47e473741d198d631ec63b949b18e5071612a8c76835b1cbc6544035a402150c01a41958e3a00bc1428344806b191c01a41838e3a25c41a340e78e3a02cc2078fa6806b001c0738a690306480421080350bce1c740c881490c6a049c6238afb162e2c4c1df8b2683071c7405f91c1103a0e4ca248a6906960d1c31789a681cf191c0c18035032205241cb838306d6279c900871d000e179c31a8421024e311c0738b1b16422c74596827f0aa9064629b9200830702fc90080070c6a02961c880a4806b191c01a40a58e3a02941428b0307150296017831b0149039e12a8b12806b18d4003803526860e0c02e952d2a4607ec1a3405d805e0c6c8354035a402179c003853702921054210825d006a007c00e805d01ce3e7453491a52aae0d8c0b6857f0cd5039e38e819501ce1bf40424035800e00d405acf9d14d246941c78dbb071500d600380350656021638e80850636161c0734085832a3eb406c8182806b0c74003871d005e06548d5857f03821714a91838106d6117490085370a323e9c71080b5006a03b40d194f308dd00d6a918391063a1c748d5857f038200bc3e492010a6e0524210841b0ca2001c2f3825d006a02147ac8191206102169cd92b1043240ec81a808520650656142954b1f2d00d62f3825d2a4611741b583811f4e3f2c2cb8b9304aa4132003c0d70bce00d4003801b005219344938a1112ae051409a8091003602540158093211626f413081df208a408c2ad835d072641220c5cbc7077e2c3a003c64b000d01ce0df8f44800f193406b8035000e056c0398639085604bc2f383a50b560de4309407381ae001c3268195006a179c1d2815b0b5620448f380730bce0e9417c8255129a062a0cac639006a001c326815b01ae179c1d285ab102221dc8f3853105022d441db8195200635820cac5ab17ee361c6968c371ab1062e03d81d083070dfc1c540078c96001a0b3c23516dd01ce70788371a95001e03980070c7200d40c1803501ae193421585e7210a052435e949504e2204443b816720e2102c29489c513b5059e01a864d0a8902d62f38d2f1fda2fd410c85e70cf61a0c6978bf51a520f2c8f98d5e80e7062c03981670c9602d20b3d3430706047c47b90da816b035c01a80070c9a15142158149017201cc81e81671d8a3d0405a8fe700f5059e5c68e97043230ba05ac035000e193406b85450856052405c8073207a3b147a0818b016a24fc0b38381071e005424e955f20be44b4a42907120da1b341db81ad1e51059e32680b90bce0a641d2807b07fd02d621c8f7b0ac61bdc37f8aa90e7e0d2a039c64b006a470405f8213000e193405c85450292035c2158f41031601cc39093431346047c40284ef0d5e15a413e845f05620eec2c089891ad101ce01a91c1017e084c003864d017215140a480d70856062c05a906f00e618e47f38f4102ce1b147e08fa5210e41c4465868d1ced01ce2e88395072201cc362418b800e00d406b864d0a8a02e42f3814908563d040c58597268606541d286af173609f20c5c9a302ba41ba0b4d4012191049e01191e302d9001e3268006819706440c58f5e800f192c003405981de37aa003c007006a035c02c8639006a035c09387210706032a093c5e7210a41a413888c91022224c437887711b605a426b866522de10945218f0f178e3b6410a8fd718b5016683480590c72049c0c1c72102f74d0c1c1890306c9049e2f390851126236c09340598bce135c5108f4d038209ec02c8721023e103a02cca211e9a070413d912f074e179c842906904e2224c1e3841711b605ec58291c1188e01645da838d173905a61388fb11e5e3cc476f8efb1e5647841908182824f09c40ae84011f622f2c7988edf1cee148c16640599b0e3cbc79883431e55001e01a80d700b2192c0ff8381098a387c2f380070e42268c21b83a50ad2083c059834b0f6e0f74093891900a204bc28c846b092e20448a891e702d1001e31c8381079e001c459956304020a4462241699ad209542dc400781b2001c84e83471f5a13ec0b481c483ff192c2628e1f03fe0dac1c18639047a236c470889310de19ec7888bc91e623b6c7378c5c847b05741ac8f1518c22f2c7988edf0a4620f20ffc4c5076607fc26283cf0bce0e9470f823c83ff1c8c2ee80231109016601a805904be0e040ff830713ce080405983472ac609d43cb8fb70f56237a0ffc63907b24d0c4d1859d040a07fa1ecc0db01b21b141278441006617847d6425f81ae00d402c8e1f0c720ecc0ae825f06d6192c7f3889311b60d6478a8c6117963b7c291945286b30d643f4425f8766192c12f43b39206556a12fc63904bd08f611e88b3213a0d1c96084fa84bf3f9c70f823d116642741a3816d258200bc83e84fa847b1becab192c106f213ea02cc03500b205ee08f838107b20d1c0bd81ff8522279a0bdc0b503fd047e2ca89a280b301641c1825f029e415a02cc03501ae192c2f3823d0c72135c1d987212686268c34390db0ad223dc1099057025e4b04ab1834b023e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3a0ccc5d7022610e48394181a56e066413d41778a720f5428184a30c5601a422a83d725d60cf40f8854b27d63852076c5cf2181008e07680cb0046001c08fc63d19dd03b60bb80cb004603b40e98181023e33920c0c3a5209e0fd4a2c411f8196008c003811f0c5633ba08fc0ed02ee032c011800719de074c08f819f121e04c40c08eaf1db616a49d48f691c71067e390890313460e0c9a188231eea0bcc26383972a4242741a3819f296a06845518a89084506064d1856926861a1c39083830bae443c35b90db016e20a41cb81810102075c12682f72a422a8c26784230da214644508f79032e127c701411f934615a49a1872112060e0c1e8800f20d2208c7ba889305e60e5c43583470426067c0d085b1092e3852076c0cb0046339401181770196047c1d2904f28b218ac1e885eb0bae044c908845501da07c40fd8f310cfe361a0fdc3a528b2044c12981fb0b523bdc13e8e3883f719fc10b41f18a72128c27a89210286152c84e82fb04823e4c1fe87591c29047e01180cb000e33bc31580230196047a0bbc0070046032c6778ce5034e063c0bb41a78e424d0c1c189a300ba199c315952c831f340433f8c7882ef001c677862b023f34146808cd3033a33da065c64b0c8a05dc003811f06aa2eb47808e61031e069c711892d0e6a032a0c7c0070c723bf4782868d0e0e020c9d18fc70a3224b42b489850b0905de3258645023e001c0bb8639208505de0f889a30ad24d0c34389030706047c011800703f6069c496872b031e4f7c45c88bf0426210c3b4839705ee20ac368820f0cfe05dc6a9868f1a8d069e0d386e083f70d546758b6b03f645120f8c64503e107769d1889303b907c632581f08533127c16f41f1823e001c31c8299000e07c47918ed10cfe13a45db41f1800e410c158867f0d0a169c55e8abb1d9a3c6429088d723164f7c8e982e10d3207c4a6942b18e5e410c3b88893176e3b340ee8eca853335c46ba8d53270e35b208fc11f0046001c3228f02823f192c32282b10046001c7908ecf074a001c1c189a3120615a47178c4f0e6a065c458886b10ae3d8c778811f10560e5c10985af0b62148c28d849f05322ef2158c6450046001c79083a5000e3b3c7928639033a3c6a14cce6509363a72142ccbb19962fec5ed418f800e3b347168c4d0e120d5439a872b0ee22eec45c818f10b23d8c7774281887252d20d6c1ad0ee109fe615839681c7038c297427d9d5e31749d48f670cb108fe6a58d5917ee20fc6964187a332198c0c3953a843b01a42818a95226507ee1d283551a5d07de5df83551e4907b62eb9134832b15cc0c1c5ad0efa4f0207fc72f0e663bca076c23f1419039e26b85d7098610fc1f087b681af2fbc33f80ec804718d401140cb9d1e310475f8e6117a102161308a252869008e32380230c9a48042a18084816f42742ab8806810b0e0c9a1871d02f61adc0c181fb005e0a14a904023a402150c32680230c820212052c9290cfe19cc63a40859c6e480428c871d000e35bc29b842113b2052405280b7010a0e040938c47170a02d603d8b94810b029438e839714d2049c07340238c9a190490085190e3a001c29b84210292029405a839713ce0dfc05b802303ee0654042402380461bec1c440b793b2165c05b80cb01ad029690080bf0149032e065903e816f16145c98c51026a02da06bcb85175a2c1c5b58d2f09162e8a05bcc511c623c147798bbf1da208640f64035876e4c3a005c0ff1989001e01a800701ae265405b800b0492087213dd14f036909264e3822f105230b2119c0990675087605b800b12fe001c05b803501ae179c1d295070b5605d419482f927da46dc2e585cd008e08ca098ca6913d9048e471874281c70c4c387872f037e13448518f630d0e216c43088991002171410e400b826202dc01a800701ae010c0058f151ad21cbc071868318923a5c09d824881c735a43418f150e5e038a005c043001616ac091427598b604ec7554123aa0e048c341821797ee34b46ac8d4b0626085a091d50705f24fb42e386311d4a04ec62b400b808616aca8385390016361c34193ed0c62171c795400baa0e4fbc2d585e7001614bc0918e3518b63b6417c83b7186e04bc7e48ef48017541c2f3800b0a9212d45cb8631079e097e95b8e1480170be49f69117236e04bc2e286e311b60edc7ff84f925ea002c948868706d618c41d4866a847b04bc251423386ae263c4c98be526c21fca10bc51b0771085609d8cc48403352c09d8bf68263035c01a8007016e05d419495070bce0e941ab898f132631e46538be50fe61cd430382f927da011c09885cb0b9a1d6a05bc0b7006a001c06b8be5165604d463c82550d06329c14185c70c6233da0c5c18b16dd07f634181fc816f00d400380d71a0219ec59585e704ba31e412a80b7198a04e40a48f3d05f102de00380d7006a080405b8b2b17ca04d463c825519a6085452b89a319b615a465384d10ef1085663c8d050e5e340433d86ee816f00d400390e9016d080610a8007006a035c10b8cc51a0219ec595851918f20954669823314ae336c1008ca68467341439780ff17c9085e29882158a3202da0bfc197267502de01a800701ae3394680867b165602dc4d18569194e0c045f240b7806a001c06b8c7919ca340466989931656341438785730e5e19ec206915127ea) (q (ReplayFast.packedGroup 6 0x3346fb81591bf61cbc21c86a11bde171c3418255261e0edc2db40f1819a03e46fb40cd8d920fd460680f11bba37dc6f3867b019a37ec08b8dc50992135c6db813b0a363d3c6cc40cd9bce19ec0788ddd0872033407f8f7b01fa15a41db811b053e29ac0db811082371e8c3378de70bba37bc15993c0822f37dc07e83b71ef610e41238def022e1d1408d87a31bce4f0c39a8d98823729ac7bd820b0cc61ef208bc4391bee29ac0db81ed0cda379c14f867b022103f65358f7b041615a40db843913e6521400791d7129e379c24b80fd0cf6037c2268def06f637ec35b866d053e04463bd8d9881ff135c6db8dc50ae6146c1c6839911c20edc4378be123ad03c607f84390d4203c46fb40ff8f2603e47f486fb0bae3dec6f380f91bee19ec3c98dfb019a53e413c40f19a3619fc0788c910c5a379c408825523ce30945ae8135046a3662078c72f0e6637ec16a8dd081bb1e8c06e879e81a3132c38685730a360e341cc94fb11b62374470884310a221bc50e850f0b5e011c46683eb0c29033e343869503da37ca066c6870d161a346f9850b1bdd025e5a282a516dd02463bb824280ab080c10293908077309c9fd402ba48a02ea014d2db1689006e2be84f6801700bc00e8260800f03fc003862b01fe002c31e80068017002c07f8007296600a406880cf019a025c36093430056425c11786dd003625b41758999206e015451f851d01e22912015c00b01fe001ca5980cf01a21b049a1802900560244a598faf00762a0408d403b94ba00ec1758770807700ec56c4091a9662974a54893d0236222401d896d05d604ac3b8403b94e62bc457c819d155900aeaca80fe800f00a4005800712f900a631c800b022200aca59802901a2033c9a183830d820c1cabc4029801600aca598111045e193406680970dba18fc01d801b8052006c0a680d1019e1b1c048809315f22934139902f12ad00ae088800b0c9a006c015800703962b12088c6450c9a002c0038ab7158a002c0038a99019a297c29089af117222dc421918902222b241d9894b127a2fec51c41118052006c04a838d0d2a1a1c7c98ab881ff002c08880ff022d046e50d82770cee2b8208bc8f106aa265207fc64101fd044632280ff800e002c48b8355158a19344be40f18d1a0b7c1538fc6817b18ac551863d04a257e47be40b5a8422f22059d54b2a5a47c2052d1210355010e3978bb728ba148436591d2804f19cc9fc40238a6a2a3c3ca83cd09e9002e02180270016008c612810712fe097412480b3046e04fc616405586721cac45c93a311261cd41f282210d4d010e01180a5004d00ee1178c250a7e020c08d40278046009c0ad9343070602f44d14027800e002c01d80270c7a00ec005828f0a5a19fcaa88007004e008c0f8872f0e0a1dc428c889311b60b7c89293c08077192c011800b008602d4322803b281a094c393800703ee34dc382805511ce05244ec800107ee14ac4d840b58016010c3228727000e07dc07f8d37016a4e8a065c9b1000102d600388d3137214945b28b0680871914003800b0e4e07dc39788bd01e219fc02188e713b223941aa80b48087002c021802300ab14c40ea40438c8a002c0118007117a001c078867f0e4e07dc58684b30a621f0471585ff00aa1682005c0230086002c9a183831346092405ec72100ba44e4333400b801618ac065400b8016008c4bf8023001608bc0658043026202cc05e853f0302044408b8f9d234a0c349a487a706fe42742898c2d159e168409f846d20fd04fe29f841f14ed045e29f822f2af20dfc85f41118a7e0324088822c817b008c0658ec1001502ce098896b2816121c48785a08017032c0218117016618f40c78b2b19a63414397800b17c902ce01180b326ce02cc0118043027e0dfc1c080bc827f0e5c5348f9d113a1d54298913a8167008c11882290196010c059837f01be0f547c785310f324b840a789590f82483421140b384520f547c78f89258202ca08bc6bf0045032e0118043000e1afc67740438c96191402140b783ae2d12021c64d0046001c79083a50086029608b813e808719340038ecf0046056c0fb8bbd0e5e505c4588e9d231214c431c8f1b278215a42bc88151de1008e06580a5000e008c31e8cdc8047008c06581a7014a02dc300804302ea001c31e8cf1197a33344bd89770e0a51742b98a1311ae474c9ef813b05c211d47dc40b78a7218f412e8107096a0f3c2518b97256e126487a8e150c221b7a052c0230196029467180b7050a31bc64e88451f4502de06580a503f6069c098890f02ee0ecc8478e211996327466b8bdb186e339a052c1fb034e008c06581dd035a074c05b908f07a2066405240b7934615a49a186870e420e0c300813103a202ec1298237042e18ac0cf85d721ee443c05b8081072e1c040da82f7061e07fc66883b917c507fe4528f79093e07fa10bccb70c36325a0e8c62b07a206645ad8bb721fe1dc20d6c0cb0046077430081fb035a18ac19c872b117222dc42191890c56074433f856e835b032c01181dd0c024e8c66a87090359077601181fb034e032c098890f02ee18ac1d98e21211e2edc6688cd503ba333a0fdc0cb000e33b400380cb004631c433f82da834f008c0658007004e069c0fd863d0a5907ee85295510e0a1cbca46828e83e318ac4bc41d796f6052421580ad0c46) (ReplayFast.packedGroup 6 0x2cac11082b38c8e0712110c73504422c8c12a80cf0c6a2c92130c22101f22c8a110c64104410716159826119c633441b28cc30a36001c647831117c60ee40e2837486cb0acc1b28c7706e604bc2fe8d0303fa0dd63208cec86cb001c1b28c8e86e7001c1018d01191e0dcc1a88b290a7649240a34373856609846618ce31316261c1bc8d030e5e001c64783110e2218d43208cd119ea33b4265851b0ae6171c4fd88ad002e0dcc1ba884f10d6085c2d694d30b5d0de600391a9191e150c1b2c35116510d8e00394c886b3001c6494357aa4e3dca1a5c68508b10a9e38382a6843b52a410e434595aa3eea19cc02f09b90cde1078fbe81cb0224072432b8e624eca082c6fb02090ca6ab587b286471bd44fa43218e6630da18ec72f155d0c6e33e8484861f17742f14301800e4f72175c5c7077a48aa130c261165208bc15982d58a82425c2e1913f0b790ace1018d00851304d4a28426186a2001c6474249800e5222118c49f130108a6399829a82f3001c322948682ab1cd405b4109800e521a074c67f1191032e36191c92a0502b6056864d1c5102de0568e290c9a3272056c00706a63642054c13b035902664e486d0812f3b0c61c406d885600e44ec4031a292162c04b806d045e08a43dd82310082037c9c887510ea603a435b82e90dee2984026802f003a00c40548443013216ec05683d108d502b61308e63053a045a04cc0970b1601b4114804122921eec3a9823101be1adc3a886f714c2013401884b3088501b604b858b2aea01b43a984c1100501b6aba84c100da025c891406daaea01b404b858b1346452436d82e902120c34032878710061f0c3f393910dee1e4c53080ad159e4144ac8841d0c8a052462380b70072276406540978b16036c04b95750906010204bc0db0b160104247886280a3001c6e84035851214e429b830104922e742988bb505aa2ef40148035178e025c1e7938100a210945d4918110b618c443b8a3d034d025e12483010a6e14e401a8bc705aa00a45de8b4505122c3c5bd8285012e1b9c2e381a7132e3fba04bc3ad1796106c0aa82f7224d00d629c853706020b540148bbd051214c45ce8bb50e62172404b803502f1025e29c853706020b540148bbd168a0a241248b972702026421280970af505e63288b0f050a0acc7e4812f01de059c73e87ed036e05e2159c65117520acc268909285ab18f4124428984920c0429b8539168a1a0c31e8bbc84930c0429c85370a620b54187831b0ad22b2c5de8bc9168a00a41248665087204bc5e381670e62479c14d4249968a2c3c565842509ae2f2433d8bb516f602d43ae8457049220cc1db88ab05d60a2218dc30f09ae0c0429c853717920b542988bb50a320c6c5e384c516f602d4142875d059a106c79d431b968a2f245de867b176a1cc414d915123ce02d4332812f0052059a187c3010a7214dc5e482d5177a19ec5878531176a2e745d484d10ad60ab45b742d58a6e14e416a43079f0602ea180c5370a720b5413942fb800e2d6217cc50307b617cc27e8ad702410bae26b85611f9250dc9ed42e1877a171c703801710ea1402028c94f09ae3f240288a6a85b70f547c7853100ae048216ac645022d0ace8778bc68563001c00442a78e1a1c4c76f428f8d0a2042142cb7b1eca2c3a140cc6304aa322213ed4c519e109ee31c81a682e30a9418a87150b9e1a2403a943902e109e6003946b176903360668dd084ef379c12a8d1a84e7001c01c8b5484a318ac0d3424d8e1e15cc265851b0e5e4fd403d83a311923f1c94881ef01e6214c23a82e1021e1442124c685013e116c418883310ee513c2f7423d88562b0208bc007162a045a116c351000e0d546064221800e2c5419b8b5c842f1c4c1f688e883e31abc866871f03e1081623b80ba8407001c9f141ffa7c202a49f3833c81e31c2470880f1092e10948ed41fb800e2b42028c05127b507de14f921c83e3175487c87830f3e0fca0f6cc25125907a633f867b000e50420eec03300420982075c0eb269506b66a280071b5a07c40f681e91d2a32ec0d6864303ba3a3a0f8c7351c1107b61a98e9683d332ec3248e97197603e431f8e8e83bb095406741d7839604c20ead43b1989064e1898a3281d71a343458cf280c3018490d8192807f0184075921b007e064a0e9d09f010602e20dcc1b9008a114c1e041218292051409084f483a319ec45841cb800e00e4a2141ad997618dc74841a7834e192c67b41a7835a315c0d38f0b1af2001c6f78f290cfe072c735809f093e0c441a88bc519ee191478d950903a20c9c0978323126a020c29c83b71d9107466bc8f290cfe1fbc1918738839706b40038def03963c6c19183112a1235e4794867f1022479c1a88327047a2f120e5c1ad000e37bc56c835119ee2f1429c821c835b3a9462b81a7000e37bc1888ed520ea0ee467b95090c8a3c6a0d3c0071bde0d445e288ed19ed067e213900483331a1c3bf90ce830f0a7c61185528303303409d8db682ef0d4c669401f803e41e20a6c5470b2d04fe1d28fc68263541c677412b8d1a1c448c4887f21ca0cb480d411ba0aa166c2dd4117aa1a3242088c1e91a3503fe84c8e4881fb001c39240f9800e00e2078c52127d1033e33d9080819b03c46ee80cd1bee05646fd84390d4237bc07c8de703da1e8c0c380cf005e03fc14040f99a36))) (q (ReplayFast.packedGroup 6 0x4ec6008c0b0206034460141038232191c90081650276302c600813915fe051c11781790c82040a0bcc2e124822ff20b2c147027e0464397920102ca089c68541658c8236ba0a3c13f0c6a48046d8813b180d04fe39686f729c104668d4872d025e480437b8c0f027613dc6dc40d18ae6146c3468183093e1034068410382763012074c79d0ab10076087801d01d2502c11785190232040c10790248207043c00e80e9281625ac243822f0a32045409f839710060e0c0818fea827f03a400e810f0232502c4b58487000e0c1208cc10f003a03a428c813f028e04644f6414792d608bc08a9343070620a4abc86db143d04fe074810f003a502c4b5822f0a3244fa08cc0c701b22b6c1864115a81625ac99f86dd27d60e9a087c10f003a03a400388ed22b5043e00e80e90a3a001c476824881f7001c162401d800e03ec290801c80d301a422483db0286400c0ff40fb800e03ec1a98645190503ee003803929cd00761a9801c81d303a428c827306ca17dc1ba84fc81d31c9c003855c8183016423040aba04e045a04ec0c90422105407d833a80c3164482c958480a31aac06f874f05ce1b7a025c73501d1005e2e38016807f1a0c141401d803a37743268c86803b00e40bc8dd4802315cc387873b0e5e168c3648043003a19f424f845100a21a343488693059a0c8494881971162232416b91f70a36148c1b8884f0fee1ebc41a821b0c3e02ac00881b706b6076c0f9813f1e8e13242698425085a159c416878b14622a1c0c889d4802315cc00e867d093e168c387845100a21a44349872f059a4a4416b91f70a460dc445887f7119220d410d861f0e761b2434687af0156012c0cb884f0a36146419080111e8e116c0f28425076e00fc060839d025e043c28b8147085a13240e0882d09f2159c518878a802315cc00e867d093e168c387845100a21a44349872f059a4a4416b91f70a460dc445887f7119220d410d861f0e761b2434687af0156012c0cb884f1022027404f87b500c2004408a8119027e13fc0a381c11ede101c8704147a166101c7b5413f8a2e0e843b141198e5e15cc349868d0e1e1bc418b8517018205f4284411589aa0c6408c404b8096027c0ed90eb038242ec008c2ff1b664be4008811505520d9a025c44b08b6401c01f804b1f2102ae22590fb127e02ac2cf848d092204fc0ed845b076e00fc060862100963e1209fc13f028e0704871839f21bd051e85b839f216104fe2828db321be04340e740ab8896082c10780ab20ee018c0878db303ca004408a809f047102ae0ec81db03e640740558fbc80a315cc387889e803b0c3c00e805104a2010c36490850752236c64c83211de9007609f80510432010c36485730e1e1cec39785a306fa411c0f1867b26624a447e382d710d60dac3458e6f0672007438d814705f500767f98df3066600740b243398e5e078c998886b1cde15cc387867b1f8e1a2c16b805100860c3c572824d1d550c3e31a813e83c704fc0288251008615cc38786350d923c7c8428450827f078c1d18043034e0864a25813e83c70e8c0f1805104a215cc387830f072a3c5a187c6c90ae61c3c39d872f0cf64cc47e382d710d63aa4737824c827f0e8c02181a700a209442b9813f10d6236c73783af19320dbc1d98f1680a30e8c12882190ae601441dd830f027e21ac46d8e6f075e0dbc1d98bb92b2a3782187c6c90e76168c21c85eb1fd20f4c37d830f1ef60ce44c843bb8c6a01421d9c1e30cf60c841268e8a86df0ecc33d8321174a0dbc6e543b39bc20dbc5dc413f87460944397885926623d8c775405184320e8c02181a704a21b242b9870f027e0ea446d83af075a19ec1908050875b001c6f343a980861cbc42c93311ec63bc209fc50b0d0e04fa1d1c2510432010c36485fb0d1a526c20688db11c21fe4421885910de3d8c73783a907460eb474e8ef1006a12021d6c3ad1d122e8c4d586f7028d0eb639d85a51fd22e1437a89a08747526c46d88430ff2103434688e110de0ea442c8f6304a2086402183a30ce606721d1ce9b1dda512c78f42518c8209421cac67308a1094610c862b07a2179c02186c90e76168c0d3868d2936236c47087f9108621644378f630752094435e85eb0717191466d42518c56010c0d3949b11c221bc73788db10b23d8c3fc85730e1e001c128836d219e0a7c289839507163ab21cacef50ce64a421c5c0351cf109466e88b5d121e36da10cc39504a215cc397838b04320eb41d742198ae61cbc1d98523043226241d143b38c6a3684aca8b76875b236c99883a38c6a397a1cac64104a3010c1ca838b04a10e560218a270e5e1b247328f51081a4cc416b8321034e21ac6d38e551cde2dec126844f1c91010e2b9804287171a34a4d840d11b6237447087f91086216445d886f1ec60e5473783a9071639545bd8e65121e39221c5c68d081a526c46d87f91086238443783a910b23d8ca4d88e110de23741d186411ca60e2c21743a98ae6146c26580d109d621942d743a38c82390a1cac70f246d0e2e43b85fd0a76400c1db8e070716399c3218cb487171b24a4d88db0c82380469b8196844f171c113437580ae0dd21c4c5d70c523fa2132c26514690e06094837f8c9a0882094cb6f000e04a21bcc4d704960e9a1bac12109f90d9628180ba84c30db4a45409b813608865898b1704c2) (q (ReplayFast.packedGroup 6 0x2ef4493803723ce059c097811704b2095c3ca85f709f500de01b8b7b01ce2f2433e83810e6a204201bc0590fde0e0439a80e7179200dc5a2405980b200a45de83db0132094c4938167025e045c54a84fa813300a45de90ab00522ef42eb93a700522ef414287410479023624f867d02260edc284910322ad00a6094800716ba2c3c0468bcb01ce2f2433d873500521acc2b4809916f62d141428103037e2ea40188bb5016a0b3449a85190d3a0542081c71f0d5e1d3c1b58f5d0ffa1f5c0fb834c813302345e580290e3e1abc3a7836b0d6615a4587921d0fc20af414f8ba9084a4e5c0df87908053001c5ae81a701ce179c39a8311179200a40b4812f085602242f38029219221dc5a2828f16f50236046807101ce2f2439d872f0cf6248c99888a111b6040c2ee81a71e264f0487282df044e0262081c0e717921cbc99888db274220041c0819904c1039e3258116811f00c405c408d800e2d72044c035209501c6003808d00e2001c01c864501110236038835312c1022e31e81ca8113277c1a98070810f2004091407180e205e44aa810315ca021c561863d15de023452586730e62022c0448f6c811b25544dd810315ca021c561863d15de19cc045808f0112023450792550ffa1f5c419888d01ce0b24799865e810f040c57280871375040e4aa89bb011602240468a0f26e21ff43ff87d710661ebc1a088b51586292c31e80e715de044c33f8f26810f022404687611f160d02038c08700e2040c545808f026a4604538413580e2021c081886110024dc4507410380c60654081813502c614dc4824135811e022c2bb88611002216c422916126e223f2081c19502c6242a043c0710116023c53d8a5b09a2154c43080b710024dc2038c087020604d40318071142a1cbc0bd817d0a6e27e20bec08b01123db449d417b8cfe267a038c13500e2022c044808d26e21ffc3d788b50ef619fc499407180c601c40d6853b02f901c609a800700e2018c9b887fd1066187c0bd853b04de058c480417ba6e21fdc39a81350d92022c0468a170ef607441c4867f135901c6047808d02f64dc43fe888d00e229045018a5080e34dc43fe88330c3e2004471888d0ff6479c047808d09ae06445748a2b0ce61d8432f8071158d0646047808d140627a41d88a6682f7023c0468ab115424dc48a68a02826b191c5798aa5141204d400389ee826b022c046831506da0da440088e30e8629b2081c955010e2bdc397808b011226ec081873911923db43d887d9106a292c0f280e71829040e4dd867f0d062bbc31e8ac2810f022c0448191010e283c9b887fd0ffe1f5c41987af12aa22d40f28a4b025e3f244dd80e7876e023c044808d06822b0c1a583db144d021e0ca819d026a040c0d781950e32021c0458089011a4dc43fe87ff0fae1ebc1a088b50512245448288f90c52039c31d817a835f0d440ca8089011a23f49b887fd0fae0d0447786431229040e49d8089011a4dc43fe87d70682040a09ac933011604d42fe88f3133e18641444135835e018c09a813b0a8624120d7c08b011207943d487f726e206540cec16311f906562a1806283232aac4d4894500c614640c88195011602240d6813b116a4f143d641958bfa05f20c8c255152e190c4b9417d9222058e1a8816306aa05d40be827b022d05f60b180070c6a1934645416382c605f40c1c53700c505f60ba814902c6001c320864d0c8e322463e8c8106e61cd433d9417190505e629e806282c705d408b864502c5059632d87be82c708b41aa8175026a001c6f381170c9637dc13b867b0b8e001c1418d9881370a7404d405b8cd611cc337404f80b6013c21141518a32018c05c40c3818e0324061830b0962449a0a3c7351c1d04fea7c83ab1dbd04f626b933e82731ccc75a41338cfa1a046f2412ba7fa04d409c8bfe82330e4410640638c8e018c32681c4815309540b44063a402018c05481190c9a19041408c890b8e19ec1418c7c823319043268119015246a40958cf1199a38ec0ce412b8c82193418880a900c646a4068827d02d10466320864d015246a41a88221027a339c66e80d18e5e04ac0e840a98c8219340318635235202a467c81fd19d102a631a8c7280c704fc03186352352046409f814700c618d409980a9035a03447518c290022382a068c13f015218d40318649197d02a6323813b027e04cc39780d1028e018c31a8c550152307424f867d0ae6146c8a84133827a0542068c151027e018c31a80d1184a02a2068d1a90c6a018c09f81190b46034208ccc5902763a9a054c0a91885034609f812f02a2051c03180d10e5a1c0c37a86f70c6a46a4900857302ca05e409d84cb0a36315408c86870d16314c0b1866b0266165c3c7954321d905e631a8063027e193465f41658c9232fc09d8bde82a304fc03186350345051e031872d025e1bdc31a814709ee39fa0a3c6351536018e3268063235204fc66383250e5e191c3208cc3019e32f2031c64d0276018c8d48be680c7018c09c864d044204f611782d480c7193409d8bd700c61934159413382a206bc0d882130f420cd453f8293221219aa08cc573071a53ec470815110de2a740d7406381a21cb438191a9027604cc09e831126d21a34265872f0a3615cca4d8399032a53ec46d849f00c622b42e382e3020719044a440d1a4020464323814702ca) (ReplayFast.packedGroup 6 0x3c00c80410ea209ac1c3806f020e097400588d11006432c0e7827300fe08ac2b08fbf0355010600c8041001e1bdc7bd81070ac2002c12e804d052e0e5a020c0190dee3dec083800f070e02944eb40199346002401c800f118a00c400c889b020e077400580650082023c2b34041801e268c01c88c50886070c0204065839e031c06d87c308861bdca5a4019803226d44d18039001e2c0400e88c51f0100664d18039001e23146b78065003243340204065934600e400788c51366010600e8f80803300c400789a3007223146b7808f00320e1c020843100ca1b02052c00b039d023e26b892d17561dc2032c3870ac21e94307401f801e09ca00cc1850ea21b0437b80a4801f18f40038019001e07c4032400f8c8a003c04785190205003e00c808f003e0f4431e862b001e019439083832686208c17983470342240c7ba8396811f007c00c80fb003a191431e811f02ee0e141c38383072204640479165256e0ca469d412b9172210c9f28727025302d45fd824880cb0074032811f8e6a1cc413183f10d4d03ee1028031003217dc00780fb0c8a18ac31e8103800e0a1c101811f06a619f44d78c7d032e22e2032c06501ef0d4c68b406580ca035e37187030e121c2c1b18d8d035e3432047c01d186a1dc200fc01900621c9c2a280190e4e023c00f80f703e218f40d180d70e0e1dc439a83fa81ef062404d401f80321c9c04781491e82007c07b81f10c7a001c0b181fb1f0219fca3f40f78292063482d80bf06a6001c0b18b2e817f1c9c1a9800702c62d64152812881372fbc58586790ee2001c385812a803f02ec1e880bb00321c9c04780310bf21bec37a85db0baa0bc400f809b0ea202fc0038f3e817f17e437a874f0baa044c393956315aa058c13c800d0c7e040a04dc38307220e3c0fa880314aa026c07b856c803f00c42a24019803208641b24019a86e243c49e84d7006208647ff900322660f342fa8019003e45bc0a2912f102a096c0e6843d0e8a1d244158513072e02fc3cf42298e8e003210cc1630069084639d80e70e661dc20cdc7130335056e136815a841b200c006420b80ae516a0ffc7490019016e02d8d3a83fb484422a84e083ef01fc618407180e209320f9c0710ead078e03882fc802b12543a58014830f1fdc42b81bf030e1dba0edc0071f3107563439156838306543274087810e4e5a0cec007021237720bfc53300c5039e0bf80e7033a070477b91a90a86058c5d341c181ce06740d8c6470c96336a0d7c679062643620cec1910c7a001c0cc40ab984a192c0554199807237220c8c0071b9d039e05980e70c8a336c0c5c00706a63212073c0e70396336a073c0e71de2001c6e440e7800e00e46b082551c3e033c13d40b38c9a058c073806280bb0e0c31a87190ea20174059866682ff05fc77d8063000e374c0bf8efb0a8652f20bfc00728c105ae0e58c9082a352ec69f410f9cca3b3c7788f211ec6217c8a340a58b264eac3a9408b8b2616543cd4065821e1dc2006c00d014a05440bb8cdb00ca33942b580b4801b05440bb8ca7014a387c045806519ca05fc1098cdb17ca063c0df82ad02d600348aa84c903a905fe0a880a502ee329c04581c500ca0e5c17b8a691f3a4884343818f02fd01960a8808b02ee045c0528007045e0e5c05a8009194e29a40c5856919b632445f28c7909a21c5c0df89c3153e10d42e28861065e200478e847f0ede146467e829f1fea0194335418b8ea601942df41778116054408b80a5040605dc117817d816a1c240038353190a318c5e78c7d105e134433f877110e20ab20bbc08b040605440528007021202d461a85210e5622ec1a98c850452318a08fc0071399022e045800702a2045c004817719ca25040d38345016a02946538cdb19222f94268856b1386171c08f417b8d06246a0bbc22f0fbe0e5a0b3c7510e9e125436b86d906120e5c115805082a3191c09a94ad27220294ac3859914d20c2209ac163044102960b180a52352039e2a18220814b029404580a5000e002408b8031026a18f4098825d01ce1a8c09692df0186428437b86f50b2616541ab879b01be449c157841b056a427c8738fdc81cf02d4003803119ca039c67e80a5001204d46598ca7026209745f2815102ce1d4c2c985950f361b7c850841b1fba0de404f823e82cf1a1c2e98cee82a30a9463c4135994e00c467280b5022e126c0ac863d19fa039c098823f17ca0c4c1df83b91d39029605a8031014a33940e28ca70e6a048c659813519fa039c33988931156228444681510c9e061438f85690e9e455434382130c4d054667e8ca70c56069c03a8c78826b1f841fa864e824719f424f915704621a1c17b875308260e5a052c0b50062001c08482030a421c2439588bf11821da443780a5050e16cca3b831a814b00c408b81cb121e02d438481090a42001c091874f0ea61bd42b48595274e4f7c22a8237042605cc052412383960f4400780310c5602d438481090a42040c37b86f50e8a0bc49d385611eea11549c241038ea2208c2b482e90529039e28c851b06f2331205ac177000e320a04cd0cd0386037a02cc163005100de38892e2805300dc5a28bbd0052062a01bc029178e18f45e48673168a0e04003811716ba18b40b881a680530e0404c8253005210ac11a91e70e6a039c5e4829b168900a604c82530052)))) (q (q (ReplayFast.packedGroup 6 0x334c827806e80bf017c02bc6e70e6e015a042c0cd1be5017e036805f0e320154390808508ee094c6698c9106220ee45f2408580ca01b4364871900aa334ca2c806f89964fe45f240279b8a37cc60684cb004d01b638c8cc480cb071431e805f8e3233bc38c871f034e1c0c02e8311016a329c6628735026231e4265817a80bb1c643908c9080af015438c8703016a329c662873505a5015638c805721861c6402a85a900ae017485e867b0e3e069c12a90c910f24d7486e405d8e32191484f40578e420b1202ac7190c96427a00dc16101fd005637f87a52a1e5502004c0090e3e1abc1c8874e801f19f402f4009801e193400786450016058c014822f045608940d3800f0c9600540048957183e305c62e8c4921b61cd40f587bf024500260058163005208bc115822500aa00245088e2f1c06386c86d82e503d6383c06f83b509ae0b2c01782af1f2500260b1800b005208bc112822b0c963d4402a873500120e4402681231cca089c69f40098e6a192c00380090e6a002c7a887391022200443b836b00160c9409d8f45147a06dc56281651d390026097864b0016002486d874f0dee006c9d482010246089c732405580163c0c0568735044e35a200ac00b0c963d4400382130e76387c073801506d6015c39c88111162200443b805500e638bc1928a3c80af1ce445887b100aa481c6cc8e2f023a386a02acc4f1872047460640158016058c014822f04560894003800921b60052026cf211c7253fc1f4402b8e6653f200ec2551c5d003e00e800f0c9e030c00690c70726055a00ec00f003a1a8c01581c100b900ae02a801d0012436c1158134803b4d0c8f883930012503c1c282c7224e003c0e08134801f0074115800e803b007487b910f00aa045a00ec01d005607ac106402b9efa144c19f80d510c50076117800f8c82045a005c00f0c8a003c036804d274e001c007800b00da0194026802b0039014e393817d040500762ea8ad5003a04ac395402b860e3b9401583db01810136032800f00da013422a80530892015c0a2820b09e201a2029d21100ca003c036804d0016024412d83df00a64f82032c007001e175c03693a700ca002c0268091001e019412085130d6e07c40368257009a090c1ed806f09e201fc194838702ed01fe1a4825e80df13f42518089083605bc2018c47254611aa032c06d001e52cc037806507b61e5402b805309fa106c88540658016003c02685d70c8a0192037c00f0bae0134380831f0c8a1152036c04d001e002c05d800700da175c839821f05da090c15b881e80db003c003863d001634ec06b806c80cb115404881fd2a35016e29a811b09e90136007804d0176016c322921080b7003c026863d0e061bd40058065103e016c036c01d1c3a1dc2032c00f009a02ec005879f031a0904177838500310136007804d0dea01941e885f925460312032c721009a003c00486f500ca01b42fc827f018901b61e8800e80cb0e141c3874919f501360268645001d0136007804d0016081484685130e8e05da026c04d0c7a003a026c7210e3e002c70e801d01ee3e0200cc3230ea500563a78753244210ec191400f800e005400580390032003c083825d048a2e443258d3708520842007c1cb00160064139864b0106003c29c824b02321bdc3f18feb0ea1003e139803903da003c0f48300803309cc61281071c8e097200ac0150c96072a00ac01d1ade001c007c00b00722eac108400b801e00642ca800b002a24f402686a30e8a1aa435588d1020e135c00d80a70936071a026c00b0032005449e808b009a146400e90030822449a026c00f268600e401893a50032003c9a1803917561cac460886f0016005449e808b0ad216b424b86de802b0054005800f009a1a8c354801d023e226c00e8092809b003c0058031003216542c98569268600e45d58009125a4e9439588c110de16b424b87b8802b002c0078159003a047c00a934300722eac5808770802b002c00c800f0b2a05644ce808b06fa00c436487450d560054354919901c212f48ba8167003a047c39381490a8a026c093905b203e417c831906d01a6419c16c81f908e202fc0f140418e9e21743df400b801e072c158806f025e006400787270082001c005837d003e1994036401f800e164c2ca882b00fe08ac0328397009a06aa005c00f020e002c037812f003216540b981f7003d010600c85930b2a20ac01887bf016200642ca80990b261efc415800f072e084c0428065003a001c01c8040810b01bc09780190ad2003c0188d371e86001c01c8bab018d01be00c85950b2615a4007803100de041c047882b003e50340ee800b012a34dc12280a50f7e037c86d839726861d3c109803917561bdc37a866b055e0214063c92d1f024f7c0aa40a580fe08ac085839710521d24ade8105066206aa04ac019001e01bc0838593011e007c0058f5503ba50342ca882b003a3f6473e90cb023e025403f822b02160e5c0d588292b79025600c85950132024e0038f80811f01bc083800f22cd01be00780310e4e01bc0498095127a55a451b8013023e13248148a2e80df03e400c801f00ca0074007800700832eac020872a80cb164c2ca882b0872019411587bf21b61a5a032c397070a1d2c127404d8e920cdc0b98125005e002c380860d0bc9010600788c5117235bc44940199346) (q (ReplayFast.packedGroup 6 0x109456591710ad2146416640818e6a451c41a84571ae501fe39a810e80d7313c6b98f211d3a168c09d8e2f0096212483d406992821d443a781a70ad21a1c0764043806200e2016c183005a0864034402d808600b41394069805a0be2021c059005b14e4047802d000e01a4021806b043a0422035c0b701f200e475f8c41001606fc78288a32981010e003808f00d203e4035800b03960d4c325804280d701a401680390a72087407880b480d300b41e784a302860cf4212853909ea132401c80690102192c1d2807f00d50206034802d079e128c0a1833d084a14e427a84c9025e00e4098807f0a9a216c8f38235194d01fe1e784a302860cf429c84f50dfe1bdc047802d000e15a40ae874d0ea252ac35a81190102200a034c3cf0946050c19e956b0a7213d437d86f7011e00b4003862b00d208747c1843300fe4bbc88584b7083e144c0ed87c3221e3faa047cc250515022e1398058808737a46f28dd5008636f2019c5b5016d00b610c902a804700cc0168022811303bc883406fa816083c29a924280c71e7c001406186a200a201cc00700c200e40318c3d1ba20c440378ef10cf60224073872f1ac209540458ee70586336c8f393d7064e00a401a812f0106128c76488a71ca9022e03180610112336c9eb84ed00510226031806100de3bc461e8e8d007204ec33d8dd10622039c16191e7064e09546b0406f80c20e2c031c1990c8a062a029cf8f07aa14c41b283d7024208bc476805280730184031806f1dee00e47774085877a2b8c231406f83620664031c06100c606c477b40638c7a0642030c0630a6e14f40ca80e70c9a2f641108cc919ae018465c406d81f253fa032c92d2179018609b81de80af0184005805704ea33f40058f0f0bce41a476c8a1d108a192c842881080c301840b18b8880c3002c0ca8eaa80af46a40b1854306fd015635a86b880a31a8c25c92c700c20144074809d0b85009e050944d1d05006600580190c8a009a00cc055004e015c00b80310032044c1e4841508220c8c00485c08033005c02b8055004e00c411485130f02484400c4057804e015400b86f50c8a0f449d380c525464bc43aa87450cd5009e02a8017004e015c02ed0c70605015e02a80270dea1a8c3348017006212fc8938057082a415496f83930b81015e0138055002e12fc351864b0e3e1bd43348aa30e32015c211853f022d015e25f91270c961c640808117097e449c37a88fb00ae10ec3d3859116fd015e018832322d9009e00b80310e76039c399871928621c7c0d380270e421c0c0b1802911da30947a8805d062233bc1758cb280ab005c38c87210016015402b871f0c9e23b402c40578e321c84005871f034e01540488017006250c438180ab1ce2015c78f8de710420c447e2832a80af005c38c8721001600c402a80ab2862009c39d805704ee119c6d381810831015e38f80ab0e32002c0d38091006251b4a0d88730c9604c467e90b91965015600b863d004e00c438c87210e3e069ca18946d00aa3cb46fb8edb0b9e506c420934f005223b46804055802e00c438c946d00aa015c03280170e3200c4a18871f034e1c8468d85cf0e060c443c6888d11d6109417a40658e3235fa02bc71900ae01546bf40578e32005c018805528621c7c0d387210e061a242e7803128da1cec68d83110f1a22344758ebb02a2039a02ac01700621c6438f81a70e421cec02a84671ba21a2438c871f034e173c3908c0d0326366202ac3110e321c7c0d38017006250c4322869b19f9009e38c800b002e1c8466281631c8e00a200bc00b0e32015c037801700da009c02a8065010a022438c8673012a1c6438f81a70622132c4ee40898c8a3c7a042c06500aa009c037801700da1c6438f81a70e06021476c84cb20d20222042c7310e321c7c0d3870301120d0c2658d5880cb0154037801700da015c38c871f034e3aac3228e9d0686352a02ac0570e32023c02b806f002e0194036871920d20152032c06d0e321c7c0d385cf0122017e31f8f2c80ab009c037801700da015438c805f1db2132c379884904ea13aa02fc02700de005c03680570e321c7c0d3805f0cf2360c31f852e80bf0c444ee84cb014d009e037801700da151c02b87190e3e069c02a87210e0636dc6e2808509961cc40138df71b320c4c31f90d11bcd009e38c87310e42009a00bc0570e321c8400b8db71bba369c38c872101261c643908dc50e3e069c2e381c91082066c6cc40178e321c7c0d3805500be06b47638e5d00ca005c781405f80be026c38c871f034e01543818065014a132c7a88311015a132c1728e2f0e6a022a056ce651ce6426c70140a58e321c7c0d38e9d1a96051c113409b80ae1c6402a8e8501361c6405280a78c963b6a052c719014a0a3461c40a58e32394424f867d108e20cc04b845a813739441de80958c8a3b3a049c6451bcd02462e385cf1e3d01be02b864500de1c64a18871f034e1c84048805f1e2237dc76d8f211dee171c39986f310924ea450e409180de015c38c808f8c963aba037c71900ae1c7c0d3806f1d1a1ccc3228e9d044e352a037c6c90e3250c438f81a700aa01bc0328ef1074a1ccc045d3f9189d01be39d806f01cd022618890a880df1ccc33d93f9044e2fda036c6f50dee44d43a28f7a80cb191402b405f8c96015e03680650d921c6402a805f00ae) (ReplayFast.packedGroup 6 0x159401c416b887200e20aac58d007105162ca8038825b164c01c40858d02021205ec00702d502262eb80bc804702240108022824719e40b840eb8e7603aa06ed54701b903d639a82dc819718b40b340a3855600e2034c25500cb1914009405d857a059a02dc031064d01561e8862b1c2901468018038802f191c325801680830c4c065403186260c4405f401780a200c402d8041005a005a020d0c70d46014409684b5224e0b9c02a804080b70054028802d0c62059c2e78019014a06bc04c4051813a18f40eb80130d0218c40b385c70bda21e49ae80a4806300c4028805b07ce409c31e806880b7409c032863d000e022c723809c80a31a8c0328031204e014402e82cf021e088c01880f5204e1bd4334805b06a200a2028d0c70032568402880190062088a032c0310896019400c95a101461a8c07a812d20420822051c0310072409c00a842700ca055400c81230e9a15a42a6885b10ee18f400990d501464782091d027006200e400a80650d0e109c31e8013247e222c43b91e10ca6028e12a80ee80cb00c401c90270c7a004c0c286870d5a1aa43518167002a171c50c85310ad21d2c3a290c10aa201942648123139e24640518144830b061450c864b03fd06163a79367072655fa0c1c255021501ae2258425084e00e44af806a80ff00b404e400b801601fa0c0c00b266d004e005801280cb002c0324033801600ca026c00b00990076005801c82fb002ca9e417b80160852014c00b005104fe005813e82ef002c13b40978016025a0b9c00b047905be0058ce48223002c08841678016069a0b2c00b031d058600590e682bb002c100415b8016541a0acc00b2751055e00590dc82ab002ca1841518016413a0a4c00b1ea1051e0058eac8287002c1d24137801616aa099c00b085504c600582708257002ca754129801639c2093c00b280d04960058aa68247002c539412180163a1208fc00b1db504760058dc48237002c70d411980163b1a08bc00b1c91043e0058da68217002c69f410980163942083c00b1ce504160058e5c8207002c5f241018016307a07fc00b189103ee0058c5c81f3002c5fb40f7801636da078c00b1a0903be0058d4a81db002c6c140e9801635a2073c00b1b0d038e0058f1081c3002c6ee40df80163cc206dc00b1ced035e0058e3c81ab002c76f40d380163c52066c00b1d65031e0058e028187002c69640c1801638e205fc00b1b3102ee0058e0e8163002c50840ad8016346a055c00b1bed029e0058c16814b002c65340a18016318204ec00b1965026e0058d588133002c63c409180163242030c00b1871017e0058c0c80b3002c6624057801630ba025c00b1d5d007e0058a46802b002c003801f011633f471a8d7f0a5e004c12a88ed0016316c18980151e5e5254787873911621fbc00383271be609d40d48060803f002c02b8275000e007c02540578c7a002c04a8c5b1c6a00547978f2d19fa015c78780111db1015e00384ec8097002c6f98311002a3cbc6bf94590586479c67e832704aa191400940158016005471a401f8c7e33f200ac00b002a007c31e8f2c803f002c76c8c5b003e3c3c02b80391ec6217c0258d7e80af015c0058ed9003e3c3c00a8eab04ea287467e88491afe012c02f40578016058c014890f0029007e0058059001633f40058ae702b6391a00ac00b0026005412a8d7e802b002c04d8ae7002a056c723808a802b002c71a809b0c96002c00a80390e6a316c0098f0f1e5a074442b8f631db1005600587351afe316c009805701362b9c26b8015036e02842b292d301223cb404c829b07061efc3a491e701160bb411a8e7d025e007a048c09b0c66002c009805709ae0c4c39a8d7f034e02441a740998016316c0098057002a028404d8ae7036e4b4c2ca882b0e6a3cb406781a70116182404c40158016004c02b84d706261cd46bf809b15ce02741b5864b1e5a033c14d834f034e479c003808b0b8a1c7c0c282350e9e130c2ca812f0d760054a87801e813b0c4c39a809d227902860db81bf0cb600e204ec00b0a5d026e0058cfc812b002c02c405389ae00e2005c35300a6072c32580f9000e014c0058de90e0a1cbc6f28095013600b4770948d1a25026e0038053039603e40058095274a37946f4872f1b3e04cc24f88ab0ed218e4a318de0812b001c02981cb11da09ca029c6450c7a025400583590e5e026c3938053102221140944053838a001c631809500160d64382872f026a026c393802d121e14e41b28053050e00e4a928253033a21a4007820704d1026e322800718c619fc31e8202812b001c1a980f9180a19145e740939f9200e2047c55f0071021e96980388103179c2e285dd07f217b203fc2011d5a04ec7cf827480d73d347e440698a7e022a009c013000e0204045406190ce00e2009c0611e0638bc7928ecf002600e462780e30641004e0098ecf00c23c0c7178f250a920b5c1d640139e063b3c1d68e2f00c23c941b683b105ae021c46d852f053e1fe41f1801280cb13dc7ff84c90dee01a401c406180ca3c0c0308c2501150196030808f005a01aa030c007189e33bc7178ecf00c2313c7178e9d0276023c7a8873500ca001c03f808a80cb3a74018806500f501fe39a810f11da3c0a030cde7011e01fc78184ed00c1023e3258cee810323b4677407f9e42399439a807f0102))) (q (ReplayFast.packedGroup 6 0x7c05c8153000200242d180330e6a008c449886b001e006c24f801f0a3200d42b485b10426001c0e98fea806b0004004802302a600cc39a85a3001e006c24f801903aa1d3200fc001006a015c00f80090046054c01987350b46003c00d849f11621fdc40891e711561da400c82cd119615a42ba85710436268c3a6875101ee1a1c1b586d3272e03d40ec8af5046900d6004802302a600cc39a85a30002003c00d88930032146c86b401b822e006c0e0807a8047003c00b80010096132c00485a30b5200cc39a815327f203ea007c0330002002400b81210212047c04d849f016a018439a893900c9000600480330e6a054c00b80010212047c8a3935d102222c441a88790fae479c3fb8061012e026c7a38425001e004c1a089c500fa0a7c0b3875f0029003e8a3886f106a014403b808e8003000426880090ad600cc04a873502a6005c0cb8811055a21ac8f380fb020203e49b6800f0206146410980830c8a06d4009812f106d0006029809502ea005c00081c7000e058429c84f50c8a18e41db81b0800300cc04a81750012054c00b80010202008c04e4001a6ba20cc029875d02ea000407d81c50047071c39a87390f6205d40f38007042602c2000c05302ea071c7a38001084a05040d281708013005c004810701c6010c0198313023e134407680fb013e06fc42581ab00de079400a86af0f52061c01f40098012008c01a8043000e00540198017062602fc04e8099001a06a4152836b232a4534a8140358066001c0118009002a054c0b7810501d2547c07082a5008200d407f809f00ea0b243ea87d323ce1fdc44382350ede19740c081b700d501d604f8015054a0c9403a955d0cae3f9419682911fc101d61cb862d0426059c0f3888f00e90106004801500660daca8187fd111a01d406540358d0e1a24046874e8047002400a8033002e001c0118167007e038409180e88047002400a801300661c7c011810501d20a942ef8041112203fc3ec834c80471c7c82e8007002a010c0dd8189017e004c019809d0132056c12e9104801300cc00b8009004600d404c809d007e1abc0c640358086058c0148007002e13b401f8019031d008e0048023006a0262011c009004600d600381631c8e00a2011c033000e010c0b18029004600640c7809d034e02d2011c5351fea502c24380228013001c0b1816f019e00a4019800901d2547c0828735010601940148255010a00d408c8feb09a21acc3c48166819f00a400480e92a3e0414322801304aa02c4042c1ad03020212058c083006a3fac0d99051010d008e021802321561ac44ad4081938a004a028c07702ee115a019c0a5000e058c01480331c8e02da019c0b10d0e005c060815300a21a7c43b80c70066451c41a80c3014e115c2128427002a01dc009801d019e020433440b18066054c063801710160302028c033002e010c06080c3016e029406380a7112e058c014805100c9023e0298191011d00ce00b80c1018e1ccc02180b7093e030c398801500664c4c3a0940d003a3d2a019c0a702f61cc400a8009002e03040638733008602dc24f80b1014a3cec79b8f7f006600a4414808308364c62028c3b7077a02ec29c8050838f04bc0e1c0350341054e00b815082671ce43f7800702a5033606a80cd02662872042c3bd064e41043f688490109070608b813b020104ce09980cc837b1abc0b34183802609540884153864e0c4404840a982a2059c00980a911561da40c181530d1a089c07340a98e5e1bac07380a901bd06c6009816702a206c40368e0710f209549ae80c28363059c00985c702a217bc43e87ef00b5069e02184d1002e01bc01f81a7037e027c0c387a903c906ae00b81ab038906362258313268601bc0218017002600fc12a871f293e06ec193836b0fd61f9444687f715260d8400a829f031a1d7a0d4c0430d0e0c4c0d481671366527c0f8856906d6005421381ab016a0264a2691ef2a0506ae9a180be83531a1c34480150a260a7c225815100864d0c31281a7817e040a046c71f02cd01de455808d1066094c22b8c3300ed068e053813b0175032606485bc82e71a340b340d1891e1ac2064d2dd03150176343868d084a0172062c8c701bd018e01f8063009a30b404a4063807e175c06883d100c60314064932681a300fc3a080d102d330b416d816102e5034601f87410bae08ec0378455242206740b080010146432a026c411022500fe01f8c2502f100fe0a4816700de01340d181670026171c0378007007e001c0bc806f062203440b482551c8e039a0c1c1070306001c0b48311021d068e0a48167002601bc0eb8a3d10fa1fbc0eb8327062202f20bbc427002902fe4768178815b047404d80d5004a046a01fc01302ee02b401f80be8333039c33f80de82ff017c03980be82f705ec061417982f202520bdc09f018d04ce09d80a080df05ec037812f02f23044099417b80de05e409ec17b020501be0bf8199025e05fc0d1809512d65604037813c834716440978007034614d41609242834705fc04a41118222039a0d0c05309ed067624186b0824f049c069856b01a900be0b58fe302e2023c0178f548333502c04a419580a6023a0c9c16b00710646029856926da14640de84f5151205c20c7c1bb048e063617686b08317151c2d041898a8e11120c2c547088d00e62b1803882e3) (q (ReplayFast.packedGroup 6 0x3c3468005000619140168149001a00042b481270ae6021c0db8037004d005e012817d06f5003e00180050c8a00b400080d3000a00b400080df0026059c073822701521ccc09781630385003600081670212046408f829901a9000e007863d000a003c1ea802d0022000c34381310bae42ac28980891efa48449778ad70126067410c804e8007004400280170d7a000c298848900c5000e00780050022005c35e90ab2422175c1ea802d00324bbc88a800301a203640068093029e021a00cc005005a004400786bd215648442eb83d515ae024c06880dc802f00140b38011054e003c00b801b003242ac9788512803700b4298815f1f1d0066002802d02a2006400d80530eb90066002802d004202ba00bc005005a054400783d50022005c8558019080a102400e801f09b213d200fd3f3000a059c15391750036065200ec7d111aa16ea00bc005005a004400785f3002e005400e87d10dee1bfc029809d02c205a401d819e803b059c008845505424844002802d02a2003c1ea82a70036014c04980fd0661006e00a8185024e05348bd8fc7084e036a00bd211000a0f5401685131efa4bbc56b8f8f0126049c0a6819d22fa45ac8068453002d0066002802d02a200440078167215600542e7801901ce026c08584df00a61f4418e80e88033059c002800f215600542e7801100320054002802d02a21f1200cc3d50bce138c14f82a300323f7c7fb8ffd00920ae4033839b078a3fc44098a691f3a20640f9810d0036403423e835f07de402c286853902da250a00cc3d50bce138c15f82bb2222444c886804500ce0e6c5348f9d078a204c40c81f3021a006488d835f223a006e2cf818b0145006627185310a72106c2cf816d22324474844850d0371005e03f8004802300140168000801f193c0b3800f000a075c00b80130b8e17b443980b5017a0264078831102721cbc029834e801f004c3418098801b0364901400b800e02fa002c0050016030a002c00500160292002c0050016029c05d800d001e1bac08d81570771003e005801f03460a6c8f3800700b50036005800c800b003c0038004801f008c00040058016030c00580d70016029400282c323ce01bc0058031064e0036322801c80170254006822f0626001439a87390fde002c008832704a6001c00788931142007c364801906d60e5c17b8183185a23b43158497009a03c407586d280331cd400288b10fee0254006822f06261ce43f7800b00220c9c12980070032540c12a8015002622740894019817e0262006c00500160044003800f003e034c00680e0802301bc0c0400f800202540078c25000a1cd446487af11621fdc42b809502ea002c0d6812501fe13349038625037e01cc015855303de0b647b6847901c9003e18980050e6a1ce43f783270016010c0b7806901d1002e0058094801b0db400d400b801605d400287350e721fbc4648849062600e4066800d001e018405a813b00d20c9a006c01f00ae0044090400b8032001439a801f1192212445887f7115621e401a803900520dac005874f002600cc0069423053e059c90e8014805300041898267005205ac00a403981de057450e809a801b001439a88ab10f222c400f89c50b8e03bc0cd809a80170dac0068001006a168c540800b025a1cd400281450ad2224c435882b072e084c8aa85b10a32074c24b8054806b002c2b480190e6a001400f88b10fee215c45588790256153c2a682ad084a03e4081802906d60d743a7806500671a1c0a589c5037a0052014c313272e099c14f80150ebe1e8c04081668017002c00986450e6a0014464884900b2040c09d8a1d0169002e39a800511621fdc00c875106d64e5c14f8f45036e268c000800b002a48740c981670256163c0bf400b8e6a001445887f700321d441b58f45036e4e5c3a686871156223432885c9035e48fc005814701f210942458038804f001c0704025816e127c063401f804a192c00f4025803e18f400f801701e21cbc00281d7027a04ca00fc0c10096007c0718735000a23244248159143a047a00fc01f0047058c6128028803f001400080df0e5e1ce43f780c1003e004c03681590469007e0028001003e030400380ab01be1c44397873910020db4867803d0189007e00a80050002037c3978739100203b400080df000e02ac01280c080371c4400d8173118d006e38887351162231c3fb86870d16433c00a829f243d003e16b8070800b00140a8800f0d0a192c04e4005800a050c00280130d06003e32580988013001c05540058c7a002400280150cf203b2002c0090bae18f4025811f0996006c1e885f9000a06642bc800f0d0e4d1c46d88590a9a109406e400f801218f408f801b000a06642bc85d70cd2109401380090c7a012c08f800f10b62114037915f1d8200a2002c5d707a217e400c80050cd61e043a74005812a006400794b30d6e0012007c00f0037175c0b5866f0c8a0f449d392f108d1003e31e80090b52038c025811f0996175c32885e7089615ac322862b07a24e9c0b38713001e085c28783eb0036259c8fd8841092e215c2a684250cde4bc4232401b8ad6132c00d886b1086216450e854d008e3f4a00dc5af0b5a03cc252883b1072205c41383c306ee011c7ab400f909e2144421885910da287413280fa80131b240b2867b00c9000600485a30002) (ReplayFast.packedGroup 4 0x1660044001800b000218c40e280030016000400680150bba1b24002800900a6000c0178151000e04d4052813f012203c4168940a801b001400480030ca205e429a940b02aa0452004c00d0186002407380070222185c07c400d800a00b40078003000a003404e400f800a000c00686850012040c0788321014900360bc8535045e13b4064808300f10026001809b0012046c002863d0026095403782350fda1ebc03081bf0eea07940f082330211002606a80070136047c33f811d0236147c0304003801a04dc0048001000a00b4001862b029222c442b8017001e030200bc00d000a00b400480010c56052409b889311b6001c093801709a20ab40508009000a0004315800d024e00b40a48007026e224c46d801709a20ab41d7805e802f03541d7811c801f049c05b811b01ae0c7402e944c80070014016800d000e04a400a8127026e1ce445880031002215c213944d01590036000862b001200140168151000e04dc00087390fde00c40458539034204bc193863903ad002631880008007036c0848105021e0b5c063400180061914000864b007d0006000864b00050006002802d000619140a4800d001e000407180c105ae0022000c005005a000400780030c8a05240b38013054e1a3400b8fc702ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41357 : (runProg 6 (evenMask 217) (s41357,get4 s41357 0) p41357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h46 h64 h94 h96 h100 h107 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s41357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7023,(R u1 Z4 1)⟩,⟨(R u71 Z736 71),(R Z4396 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z4957 u78 78) u107 107),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2632,(R Z5536 u93 93),Z2632,Z2632⟩⟩,⟨⟨(R u100 Z185 100),Z3786,Z7198,(R u100 Z185 100)⟩,⟨Z961,Z4632,Z961,Z961⟩,⟨(R u7 Z1997 7),(R Z5092 u20 20),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2789 62),(R Z5757 u107 107),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4007,Z7478,(R u71 Z366 71)⟩,⟨(R u96 Z1213 96),(R (R Z4737 u78 78) u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2194,(R Z5190 u20 20),Z2194,Z2194⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5840,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z553,(R Z4171 u20 20),Z553,Z553⟩,⟨(R u96 Z1585 96),Z4860,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2423,(R Z5309 u86 86),Z2423,Z2423⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3649,Z7050,(R u65 Z23 65)⟩,⟨(R Z783 u32 32),Z4540,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5012 u78 78) u107 107),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2657,(R Z5565 u93 93),Z2657,Z2657⟩⟩,⟨⟨Z268,Z3827,Z7241,Z268⟩,⟨Z1025,Z4659,Z1025,Z1025⟩,⟨Z2050,(R (R Z5110 u20 20) u93 93),Z2050,Z2050⟩,⟨Z2852,Z5779,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z422 65),Z4038,Z7572,(R u65 Z422 65)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z4761 u20 20),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2248,(R (R Z5225 u86 86) u93 93),Z2248,Z2248⟩,⟨(R u121 Z3057 121),Z5860,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z579,(R Z4212 u86 86),Z579,Z579⟩,⟨(R u1 Z1675 1),Z4876,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2453 u107 107),Z5459,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3443,Z6889,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7081,(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z4575,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,(R Z5036 u78 78),Z1919,Z1919⟩,⟨(R u116 (R u100 Z2706 100) 116),Z5710,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3863,Z7293,(R u7 Z317 7)⟩,⟨Z1086,Z4686,Z1086,Z1086⟩,⟨(R u100 Z2074 100),(R Z5153 u20 20),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2874,(R Z5797 u107 107),Z2874,Z2874⟩⟩,⟨⟨Z470,(R (R Z4088 u78 78) u107 107),Z7654,Z470⟩,⟨Z1385,(R Z4780 u86 86),Z1385,Z1385⟩,⟨Z2287,(R Z5267 u86 86),Z2287,Z2287⟩,⟨(R Z3233 u64 64),Z6155,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z611,(R Z4251 u86 86),Z611,Z611⟩,⟨(R Z1734 u36 36),Z4894,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2505 u128 128),(R Z5477 u107 107),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3501,Z6918,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,Z7139,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4602 u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5056 u78 78),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2757,Z5739,Z2757,Z2757⟩⟩,⟨⟨Z334,Z3885,Z7380,Z334⟩,⟨(R u7 Z1149 7),Z4712,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u107 107),(R Z5174 u20 20),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2938 57),Z5817,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z518,(R Z4131 u20 20),Z7782,Z518⟩,⟨(R Z1469 u30 30),(R Z4815 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5290 u86 86),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3323,Z6749,Z3323,Z3323⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4348,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1758,(R (R Z4917 u20 20) u78 78),Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z5494,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3548,Z6959,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3610,Z7031,(R u1 Z10 1)⟩,⟨(R u71 Z745 71),(R Z4411 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z4962 u78 78),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2640 116),(R Z5544 u93 93),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,Z7214,(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z4642,Z969,Z969⟩,⟨(R u71 Z2013 71),(R Z5096 u20 20),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2826,Z5762,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z370 71),(R Z4014 u107 107),Z7516,(R u71 Z370 71)⟩,⟨Z1227,(R Z4746 u78 78),Z1227,Z1227⟩,⟨Z2204,(R Z5211 u86 86),Z2204,Z2204⟩,⟨(R u57 Z3021 57),Z5844,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z557,(R Z4178 u20 20),Z557,Z557⟩,⟨Z1597,Z4864,Z1597,Z1597⟩,⟨Z2429,(R Z5420 u93 93),Z2429,Z2429⟩,⟨Z3388,Z6869,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,Z7059,(R u65 Z28 65)⟩,⟨(R u96 Z794 96),Z4548,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1893,(R Z5016 u78 78),Z1893,Z1893⟩,⟨(R u116 Z2694 116),(R Z5570 u93 93),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3831,Z7264,(R (R Z294 u78 78) u86 86)⟩,⟨Z1046,Z4666,Z1046,Z1046⟩,⟨(R u100 Z2057 100),(R (R Z5114 u20 20) u93 93),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2856,Z5783,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z430 65),Z4046,Z7602,(R u65 Z430 65)⟩,⟨Z1341,(R Z4765 u20 20),Z1341,Z1341⟩,⟨Z2255,(R (R Z5229 u86 86) u93 93),Z2255,Z2255⟩,⟨(R u28 Z3081 28),Z5866,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z587,(R Z4227 u86 86),Z587,Z587⟩,⟨(R u65 Z1694 65),Z4881,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z5463,Z2463,Z2463⟩,⟨Z3451,Z6894,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7086,(R u1 Z45 1)⟩,⟨(R u65 Z851 65),Z4582,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1923,(R Z5040 u78 78),Z1923,Z1923⟩,⟨(R u116 Z2710 116),Z5715,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3873,Z7301,(R u71 Z321 71)⟩,⟨(R Z1101 u30 30),Z4692,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R (R Z5157 u20 20) u107 107),Z2083,Z2083⟩,⟨Z2878,(R Z5801 u107 107),Z2878,Z2878⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4099 u78 78),Z7674,(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1389 u92 92),(R Z4799 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,(R Z5274 u86 86),Z2310,Z2310⟩,⟨Z3256,Z6327,Z3256,Z3256⟩⟩,⟨⟨Z623,Z4326,Z623,Z623⟩,⟨(R u100 Z1741 100),Z4901,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z5482,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,Z6926,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3758,Z7155,(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R Z4608 u107 107),Z935,Z935⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5063 u20 20) u86 86),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5744,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z3967,Z7387,(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z4719,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5178 u20 20),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2943 57),Z5822,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z531,(R Z4152 u20 20),Z7798,Z531⟩,⟨Z1473,(R Z4819 u93 93),Z1473,Z1473⟩,⟨Z2401,(R Z5296 u86 86),Z2401,Z2401⟩,⟨Z3335,Z6760,Z3335,Z3335⟩⟩,⟨⟨Z705,Z4355,Z705,Z705⟩,⟨Z1777,(R (R Z4922 u78 78) u86 86),Z1777,Z1777⟩,⟨Z2570,Z5498,Z2570,Z2570⟩,⟨Z3566,Z6978,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3627,Z7038,(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R Z4416 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z4969 u78 78) u93 93),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2645 116),(R Z5550 u93 93),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3809,Z7222,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 Z1003 116),Z4646,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u71 Z2021 71),(R Z5100 u20 20),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2833,Z5769,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z392 1),Z4023,Z7545,(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4750 u78 78),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2212,(R Z5215 u86 86),Z2212,Z2212⟩,⟨(R u57 Z3031 57),Z5850,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4182 u20 20),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z4868 u107 107),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2437,(R Z5424 u93 93),Z2437,Z2437⟩,⟨Z3415,Z6875,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7068,(R u65 Z32 65)⟩,⟨(R u96 Z804 96),Z4557,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1899,(R Z5020 u78 78),Z1899,Z1899⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z5576 u93 93),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3839,Z7273,(R u7 Z302 7)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4671,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u100 Z2062 100),(R Z5145 u20 20),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2863,Z5787,Z2863,Z2863⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4053 u78 78) u86 86),Z7615,(R u26 Z446 26)⟩,⟨(R u28 Z1349 28),(R (R Z4770 u86 86) u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2279 100),(R Z5258 u86 86),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5872,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4235 u86 86),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1701 65),Z4885,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5468,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3458,Z6898,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z7101,(R u65 Z66 65)⟩,⟨Z859,Z4587,Z859,Z859⟩,⟨Z1931,(R Z5046 u78 78),Z1931,Z1931⟩,⟨Z2719,(R Z5723 u107 107),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),Z3877,Z7326,(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z4700,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R (R Z5162 u20 20) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z5806 u107 107),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4112 u78 78),Z7699,Z493⟩,⟨(R u28 (R u26 Z1397 26) 28),Z4805,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R Z2319 u46 46),(R (R Z5278 u86 86) u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6725,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4334 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1750 100),(R (R (R Z4907 u20 20) u78 78) u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2521 57),Z5486,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z6932,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7169,Z141⟩,⟨(R Z942 u20 20),(R Z4615 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1984 7),(R (R Z5067 u20 20) u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),Z5748,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3980 u20 20),Z7417,(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z4724,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R Z5182 u20 20),Z2166,Z2166⟩,⟨(R u57 Z2947 57),Z5826,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4162 u20 20),Z7831,(R Z544 u107 107)⟩,⟨Z1569,Z4849,Z1569,Z1569⟩,⟨Z2406,(R Z5300 u86 86),Z2406,Z2406⟩,⟨Z3353,Z6787,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),Z4362,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u36 36),(R (R (R Z4928 u78 78) u86 86) u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2586 u52 52) u58 58),Z5503,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3581,Z6991,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7046,(R u65 Z19 65)⟩,⟨Z771,(R Z4518 u107 107),Z771,Z771⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z4978 u78 78) u93 93),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2651,(R (R Z5556 u93 93) u107 107),Z2651,Z2651⟩⟩,⟨⟨Z247,Z3823,Z7231,Z247⟩,⟨(R u116 Z1012 116),Z4652,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2032,(R (R (R Z5106 u20 20) u93 93) u107 107),Z2032,Z2032⟩,⟨Z2842,Z5773,Z2842,Z2842⟩⟩,⟨⟨Z410,Z4030,Z7560,Z410⟩,⟨(R u57 Z1254 57),(R Z4757 u20 20),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R Z5219 u86 86),Z2242,Z2242⟩,⟨(R u121 Z3045 121),Z5854,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z573,(R Z4188 u20 20),Z573,Z573⟩,⟨Z1659,(R Z4872 u107 107),Z1659,Z1659⟩,⟨(R Z2449 u107 107),(R Z5429 u93 93),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3427,Z6885,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z7076,(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z4568,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,(R (R Z5027 u78 78) u107 107),Z1905,Z1905⟩,⟨(R u116 (R u100 Z2702 100) 116),(R Z5584 u93 93),(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3859,Z7280,(R u7 Z309 7)⟩,⟨Z1077,Z4680,Z1077,Z1077⟩,⟨Z2070,(R Z5149 u20 20),Z2070,Z2070⟩,⟨Z2868,(R Z5793 u107 107),Z2868,Z2868⟩⟩,⟨⟨(R u26 Z456 26),(R Z4064 u78 78),Z7622,(R u26 Z456 26)⟩,⟨Z1378,(R Z4776 u86 86),Z1378,Z1378⟩,⟨(R u100 Z2283 100),(R Z5263 u86 86),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6047,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z600,(R Z4246 u86 86),Z600,Z600⟩,⟨Z1717,Z4889,Z1717,Z1717⟩,⟨Z2489,Z5472,Z2489,Z2489⟩,⟨Z3472,Z6909,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7112,(R u65 Z70 65)⟩,⟨Z906,(R Z4594 u107 107),Z906,Z906⟩,⟨(R Z1949 u46 46),(R Z5050 u78 78),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2740,Z5733,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z330 71),Z3881,Z7347,(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z4704,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z5166 u20 20),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2911 116),(R Z5812 u107 107),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z506,(R Z4118 u78 78),Z7719,Z506⟩,⟨Z1458,Z4809,Z1458,Z1458⟩,⟨Z2334,(R (R Z5283 u86 86) u107 107),Z2334,Z2334⟩,⟨Z3318,Z6734,Z3318,Z3318⟩⟩,⟨⟨Z653,Z4340,Z653,Z653⟩,⟨(R u100 Z1754 100),(R (R Z4913 u20 20) u78 78),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2541 121),Z5490,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z6942,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3780,Z7185,(R (R Z165 u20 20) u36 36)⟩,⟨Z948,(R Z4620 u107 107),Z948,Z948⟩,⟨(R u7 Z1992 7),(R (R Z5071 u20 20) u86 86),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2781 62),(R Z5753 u107 107),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z362 71),Z3991,Z7462,(R u71 Z362 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4732,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2186 u122 122),(R Z5186 u20 20),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2957 121),Z5836,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z548,(R Z4166 u20 20),Z7837,Z548⟩,⟨(R Z1577 u32 32),Z4856,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2413,(R Z5305 u86 86),Z2413,Z2413⟩,⟨Z3372,Z6812,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4383 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1794 100),(R (R Z4936 u78 78) u86 86),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5507,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3591,Z7016,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,Z7024,(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R Z4403 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1849 100),(R Z4959 u78 78),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2633,(R Z5540 u93 93),Z2633,Z2633⟩⟩,⟨⟨(R u100 Z187 100),Z3787,Z7199,(R u100 Z187 100)⟩,⟨Z964,Z4636,Z964,Z964⟩,⟨(R u71 Z2007 71),(R (R Z5093 u20 20) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2790 62),(R Z5758 u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4010,Z7495,(R u71 Z367 71)⟩,⟨(R u96 Z1217 96),(R Z4740 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2196,(R Z5191 u20 20),Z2196,Z2196⟩,⟨Z3018,Z5841,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z554 28),(R Z4172 u20 20),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1586 96),Z4861,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2425,(R Z5310 u86 86),Z2425,Z2425⟩,⟨Z3384,Z6863,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,Z7054,(R u65 Z25 65)⟩,⟨(R Z784 u32 32),Z4544,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1866 100),(R Z5013 u78 78),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2658,(R Z5566 u93 93),Z2658,Z2658⟩⟩,⟨⟨Z269,Z3828,Z7242,Z269⟩,⟨Z1030,Z4662,Z1030,Z1030⟩,⟨(R Z2052 u36 36),(R (R Z5111 u20 20) u93 93),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2853,Z5780,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z424 65),Z4041,Z7582,(R u65 Z424 65)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z4762 u20 20),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2249,(R (R (R Z5226 u86 86) u93 93) u107 107),Z2249,Z2249⟩,⟨(R u121 Z3059 121),Z5861,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z581,(R Z4216 u86 86),Z581,Z581⟩,⟨Z1680,Z4877,Z1680,Z1680⟩,⟨Z2454,Z5460,Z2454,Z2454⟩,⟨Z3445,Z6890,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7082,(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4576,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1920,(R Z5037 u78 78),Z1920,Z1920⟩,⟨(R u116 Z2707 116),Z5711,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3864,Z7294,(R u71 Z318 71)⟩,⟨Z1088,Z4687,Z1088,Z1088⟩,⟨(R u100 Z2075 100),(R Z5154 u20 20),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2875,(R Z5798 u107 107),Z2875,Z2875⟩⟩,⟨⟨Z481,(R Z4093 u78 78),Z7661,Z481⟩,⟨Z1386,(R Z4781 u86 86),Z1386,Z1386⟩,⟨(R u100 Z2288 100),(R (R Z5268 u86 86) u107 107),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3234 u64 64),Z6183,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z615,(R Z4252 u86 86),Z615,Z615⟩,⟨(R Z1735 u36 36),Z4895,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5478 u107 107),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3503,Z6919,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,Z7141,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4603 u107 107),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z1972 u110 110),(R (R Z5058 u20 20) u86 86),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2758,Z5740,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),Z3886,Z7383,(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z4714,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z5175 u20 20),Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z5818,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,(R (R Z4136 u20 20) u93 93),Z7783,Z519⟩,⟨(R Z1470 u30 30),(R Z4816 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5292 u86 86),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3325,Z6751,Z3325,Z3325⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4350,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1763,(R (R Z4918 u20 20) u78 78),Z1763,Z1763⟩,⟨(R u121 Z2551 121),Z5495,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z6965,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,Z7033,(R u1 Z12 1)⟩,⟨(R u71 Z746 71),(R Z4412 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1853 100),(R Z4963 u78 78),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2642 116),(R Z5546 u93 93),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,Z7219,(R u7 (R u1 Z205 1) 7)⟩,⟨Z997,Z4643,Z997,Z997⟩,⟨(R u71 Z2016 71),(R Z5097 u20 20),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2827,Z5763,Z2827,Z2827⟩⟩,⟨⟨Z386,Z4019,Z7518,Z386⟩,⟨(R u96 Z1228 96),(R Z4747 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2206,(R Z5212 u86 86),Z2206,Z2206⟩,⟨(R u57 Z3022 57),Z5845,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4179 u20 20),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1598,Z4865,Z1598,Z1598⟩,⟨Z2430,(R Z5421 u93 93),Z2430,Z2430⟩,⟨Z3390,Z6870,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,Z7062,(R u65 Z29 65)⟩,⟨(R u96 Z801 96),Z4551,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1894,(R Z5017 u78 78),Z1894,Z1894⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z5573 u93 93),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R Z295 u78 78),Z3833,Z7266,(R Z295 u78 78)⟩,⟨Z1047,Z4667,Z1047,Z1047⟩,⟨Z2058,(R (R Z5139 u20 20) u107 107),Z2058,Z2058⟩,⟨Z2859,Z5784,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),Z4048,Z7604,(R u65 Z431 65)⟩,⟨(R u28 Z1343 28),(R Z4766 u20 20),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2258,(R (R Z5232 u86 86) u93 93),Z2258,Z2258⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z5868,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4228 u86 86),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1695 65),Z4882,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,(R Z5464 u107 107),Z2472,Z2472⟩,⟨Z3452,Z6895,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,Z7089,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),Z4583,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z5041 u78 78),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2711 100) 116),(R Z5718 u107 107),(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3874,Z7303,(R u71 Z322 71)⟩,⟨(R Z1102 u30 30),Z4695,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2086 57),(R (R Z5158 u20 20) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2881,(R Z5802 u107 107),Z2881,Z2881⟩⟩,⟨⟨(R Z490 u90 90),(R Z4100 u78 78),Z7675,(R Z490 u90 90)⟩,⟨(R Z1390 u92 92),Z4802,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,(R Z5275 u86 86),Z2313,Z2313⟩,⟨Z3257,Z6383,Z3257,Z3257⟩⟩,⟨⟨Z625,Z4328,Z625,Z625⟩,⟨Z1743,Z4903,Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z5483,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3519,Z6927,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,Z7158,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),(R Z4610 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z5064 u20 20) u86 86) u107 107),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5745,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3976 u78 78),Z7389,(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z4720,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5179 u20 20),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2944 57),Z5823,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z540,(R (R Z4154 u20 20) u107 107),Z7816,Z540⟩,⟨Z1553,(R Z4820 u93 93),Z1553,Z1553⟩,⟨Z2402,(R Z5297 u86 86),Z2402,Z2402⟩,⟨Z3337,Z6761,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),Z4356,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,(R (R (R Z4923 u78 78) u86 86) u93 93),Z1779,Z1779⟩,⟨(R (R Z2581 u52 52) u58 58),Z5499,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3568,Z6986,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,Z7039,(R u1 Z16 1)⟩,⟨Z758,(R Z4418 u93 93),Z758,Z758⟩,⟨(R u100 Z1857 100),(R (R Z4972 u78 78) u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2646 116),(R (R Z5551 u93 93) u107 107),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3818,Z7223,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 Z1006 116),Z4648,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u71 Z2022 71),(R Z5101 u20 20),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2834,Z5770,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z398 1),Z4024,Z7551,(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z4751 u20 20) u86 86),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2213,(R Z5216 u86 86),Z2213,Z2213⟩,⟨(R u57 Z3032 57),Z5851,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,(R Z4183 u20 20),Z564,Z564⟩,⟨(R u96 Z1640 96),(R Z4869 u107 107),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2441,(R Z5425 u93 93),Z2441,Z2441⟩,⟨Z3422,Z6878,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7070,(R u65 Z33 65)⟩,⟨(R Z806 u78 78),Z4560,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1900,(R (R Z5021 u78 78) u107 107),Z1900,Z1900⟩,⟨(R u116 Z2699 116),(R Z5579 u93 93),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3840,Z7275,(R u7 Z304 7)⟩,⟨(R Z1072 u86 86),Z4672,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u100 Z2067 100),(R Z5146 u20 20),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2864,Z5788,Z2864,Z2864⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4055 u78 78) u86 86),Z7618,(R u26 Z450 26)⟩,⟨Z1352,(R Z4773 u86 86),Z1352,Z1352⟩,⟨Z2280,(R (R Z5259 u86 86) u107 107),Z2280,Z2280⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6007,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4236 u86 86),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1703 65),Z4886,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5469,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3469,Z6900,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,Z7103,(R u65 Z67 65)⟩,⟨Z864,Z4588,Z864,Z864⟩,⟨Z1937,(R Z5047 u78 78),Z1937,Z1937⟩,⟨Z2729,Z5726,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z327 71),Z3878,Z7329,(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z4701,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),(R (R Z5163 u20 20) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2902 u64 64),(R Z5808 u107 107),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z499,(R Z4114 u78 78),Z7706,Z499⟩,⟨(R u28 (R u26 Z1398 26) 28),Z4806,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R Z2320 u46 46),(R (R Z5279 u86 86) u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6728,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4336 u107 107),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u100 Z1751 100),(R (R Z4910 u20 20) u78 78),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2522 57),Z5487,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3527,Z6934,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3775,Z7173,(R Z162 u20 20)⟩,⟨Z943,(R Z4616 u107 107),Z943,Z943⟩,⟨(R u7 Z1986 7),(R (R Z5068 u20 20) u86 86),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2774 62),Z5750,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z3983 u86 86),Z7428,(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z4727,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z5183 u20 20),Z2171,Z2171⟩,⟨(R (R u57 Z2948 57) u58 58),Z5827,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4163 u20 20),Z7833,(R Z545 u107 107)⟩,⟨Z1571,(R Z4850 u107 107),Z1571,Z1571⟩,⟨Z2407,(R Z5301 u86 86),Z2407,Z2407⟩,⟨Z3355,Z6789,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z4364,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u36 36),(R (R Z4930 u78 78) u86 86),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2590 116),Z5504,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3582,Z7001,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7047,(R u65 Z20 65)⟩,⟨Z773,Z4532,Z773,Z773⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5006 u78 78),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2652,(R (R Z5557 u93 93) u107 107),Z2652,Z2652⟩⟩,⟨⟨Z264,Z3824,Z7232,Z264⟩,⟨(R u116 Z1015 116),Z4654,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2033,(R (R Z5107 u20 20) u93 93),Z2033,Z2033⟩,⟨Z2848,Z5775,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),Z4031,Z7563,(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z4758 u20 20),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,(R Z5220 u86 86),Z2243,Z2243⟩,⟨(R u121 Z3046 121),Z5855,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z574,(R Z4194 u86 86),Z574,Z574⟩,⟨(R u1 Z1663 1),(R Z4873 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u107 107),(R Z5430 u93 93),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3428,Z6886,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,Z7077,(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z4569,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1909,(R Z5029 u78 78),Z1909,Z1909⟩,⟨(R u116 Z2703 116),(R Z5585 u93 93),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3860,Z7284,(R u7 Z314 7)⟩,⟨Z1079,Z4681,Z1079,Z1079⟩,⟨Z2071,(R Z5150 u20 20),Z2071,Z2071⟩,⟨Z2869,(R Z5794 u107 107),Z2869,Z2869⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4067 u78 78) u93 93),Z7627,(R u26 Z459 26)⟩,⟨Z1379,(R Z4777 u86 86),Z1379,Z1379⟩,⟨Z2284,(R Z5264 u86 86),Z2284,Z2284⟩,⟨Z3211,Z6083,Z3211,Z3211⟩⟩,⟨⟨Z602,(R Z4247 u86 86),Z602,Z602⟩,⟨Z1720,Z4891,Z1720,Z1720⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5474 u107 107),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3473,Z6911,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,Z7114,(R u65 Z71 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4595 u107 107),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1950 u46 46),(R Z5052 u78 78),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2741,Z5735,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z331 71),Z3882,Z7364,(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z4706,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5170 u20 20),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2914,(R Z5814 u107 107),Z2914,Z2914⟩⟩,⟨⟨Z514,(R Z4120 u78 78),Z7720,Z514⟩,⟨Z1459,Z4810,Z1459,Z1459⟩,⟨Z2336,(R (R Z5284 u86 86) u107 107),Z2336,Z2336⟩,⟨Z3319,Z6742,Z3319,Z3319⟩⟩,⟨⟨Z654,Z4342,Z654,Z654⟩,⟨Z1755,(R (R Z4914 u20 20) u78 78),Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z5491,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z6953,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3782,Z7189,(R (R Z166 u20 20) u36 36)⟩,⟨Z952,Z4623,Z952,Z952⟩,⟨(R u7 Z1993 7),(R (R Z5072 u20 20) u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2783 62),(R Z5754 u107 107),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z363 71),Z3992,Z7468,(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R (R Z4733 u20 20) u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5187 u20 20),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z5837,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4167 u20 20),Z7841,(R u28 Z549 28)⟩,⟨(R Z1578 u32 32),Z4857,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2415,(R Z5306 u86 86),Z2415,Z2415⟩,⟨Z3373,Z6823,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4386 u93 93) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1797 100),(R (R Z4952 u78 78) u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2613,Z5508,Z2613,Z2613⟩,⟨Z3593,Z7017,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,Z7026,(R u1 Z6 1)⟩,⟨(R u71 Z740 71),(R Z4406 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z4960 u78 78),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2634 u52 52),(R Z5541 u93 93),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z188,Z3789,Z7208,Z188⟩,⟨Z966,Z4640,Z966,Z966⟩,⟨(R u71 Z2010 71),(R Z5094 u20 20),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2792 62),(R Z5759 u107 107),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4011,Z7506,(R u71 Z368 71)⟩,⟨(R u96 Z1225 96),(R Z4744 u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2198,(R Z5192 u20 20),Z2198,Z2198⟩,⟨(R u57 Z3019 57),Z5842,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z555,(R Z4176 u20 20),Z555,Z555⟩,⟨(R u96 Z1588 96),Z4862,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2426,(R Z5311 u86 86),Z2426,Z2426⟩,⟨Z3385,Z6864,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,Z7055,(R u65 Z26 65)⟩,⟨(R u96 Z790 96),Z4546,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1871,(R Z5014 u78 78),Z1871,Z1871⟩,⟨Z2659,(R Z5567 u93 93),Z2659,Z2659⟩⟩,⟨⟨Z270,Z3829,Z7259,Z270⟩,⟨Z1032,Z4663,Z1032,Z1032⟩,⟨(R Z2053 u36 36),(R (R Z5112 u20 20) u93 93),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2854,Z5781,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z427 65),Z4042,Z7598,(R u65 Z427 65)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z4763 u20 20),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2252,(R (R Z5227 u86 86) u93 93),Z2252,Z2252⟩,⟨(R Z3069 u107 107),Z5862,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z583,(R (R Z4220 u86 86) u107 107),Z583,Z583⟩,⟨(R u65 Z1689 65),Z4878,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z5461,Z2459,Z2459⟩,⟨Z3446,Z6892,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7083,(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4580,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1921,(R Z5038 u78 78),Z1921,Z1921⟩,⟨(R u116 (R u100 Z2708 100) 116),Z5712,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3866,Z7295,(R u71 Z319 71)⟩,⟨Z1092,Z4688,Z1092,Z1092⟩,⟨Z2076,(R Z5155 u20 20),Z2076,Z2076⟩,⟨Z2876,(R Z5799 u107 107),Z2876,Z2876⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4095 u78 78),Z7667,(R (R Z487 u78 78) u90 90)⟩,⟨Z1387,(R Z4782 u86 86),Z1387,Z1387⟩,⟨(R Z2291 u107 107),(R Z5270 u86 86),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3254,Z6231,Z3254,Z3254⟩⟩,⟨⟨Z620,(R Z4314 u93 93),Z620,Z620⟩,⟨(R Z1736 u36 36),Z4896,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2507,(R Z5479 u107 107),Z2507,Z2507⟩,⟨Z3505,Z6920,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,Z7149,(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z4604 u107 107),Z917,Z917⟩,⟨(R Z1973 u118 118),(R (R (R Z5059 u20 20) u86 86) u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2761,Z5741,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),(R Z3903 u20 20),Z7384,(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z4715,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,(R Z5176 u20 20),Z2145,Z2145⟩,⟨(R u57 Z2940 57),Z5820,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z522,(R Z4146 u20 20),Z7784,Z522⟩,⟨(R Z1471 u30 30),(R (R Z4817 u93 93) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5293 u86 86),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3326,Z6757,Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4351,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1765,(R (R Z4919 u20 20) u78 78),Z1765,Z1765⟩,⟨Z2556,Z5496,Z2556,Z2556⟩,⟨Z3563,Z6973,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z7035,(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R Z4414 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z4964 u78 78),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2643 116),(R Z5547 u93 93),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,Z7220,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 Z1000 116),Z4644,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2018 71),(R Z5098 u20 20),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,Z5766,Z2830,Z2830⟩⟩,⟨⟨Z387,Z4020,Z7521,Z387⟩,⟨(R Z1231 u86 86),(R Z4748 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2207,(R (R Z5213 u86 86) u107 107),Z2207,Z2207⟩,⟨(R u57 Z3029 57),Z5846,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4180 u20 20),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1605 u93 93),Z4866,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2431,(R (R Z5422 u93 93) u107 107),Z2431,Z2431⟩,⟨Z3405,Z6871,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,Z7064,(R u65 Z30 65)⟩,⟨Z802,(R Z4554 u107 107),Z802,Z802⟩,⟨Z1897,(R Z5018 u78 78),Z1897,Z1897⟩,⟨(R u116 Z2696 116),(R Z5574 u93 93),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3835,Z7267,(R (R Z297 u78 78) u86 86)⟩,⟨Z1049,Z4668,Z1049,Z1049⟩,⟨Z2059,(R Z5141 u20 20),Z2059,Z2059⟩,⟨Z2860,Z5785,Z2860,Z2860⟩⟩,⟨⟨Z436,(R (R Z4049 u20 20) u78 78),Z7607,Z436⟩,⟨(R u28 Z1346 28),(R Z4767 u20 20),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2261,(R (R Z5233 u86 86) u93 93),Z2261,Z2261⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z5869,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z594,(R Z4231 u86 86),Z594,Z594⟩,⟨(R u65 Z1698 65),Z4883,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5466,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3454,Z6896,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z7092,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),Z4584,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R Z5044 u78 78),Z1925,Z1925⟩,⟨(R u116 (R u100 Z2712 100) 116),(R Z5719 u107 107),(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3875,Z7314,(R u71 Z324 71)⟩,⟨Z1129,Z4696,Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R (R Z5159 u20 20) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,(R Z5804 u107 107),Z2888,Z2888⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4103 u78 78),Z7677,(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1391 u92 92),Z4803,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2316 u46 46),(R Z5276 u86 86),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6471,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z638,Z4330,Z638,Z638⟩,⟨Z1746,(R (R (R Z4904 u20 20) u78 78) u86 86),Z1746,Z1746⟩,⟨(R u57 Z2516 57),Z5484,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3521,Z6928,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3760,Z7163,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),(R Z4611 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R (R Z5065 u20 20) u86 86),Z1977,Z1977⟩,⟨(R (R Z2769 u118 118) u125 125),Z5746,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3978 u20 20),Z7392,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z4722,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5180 u20 20),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z5824,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4156 u20 20) u107 107),Z7818,(R Z541 u107 107)⟩,⟨Z1566,(R Z4823 u93 93),Z1566,Z1566⟩,⟨Z2403,(R Z5298 u86 86),Z2403,Z2403⟩,⟨Z3351,Z6773,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),Z4358,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1782,(R (R Z4926 u78 78) u86 86),Z1782,Z1782⟩,⟨(R (R Z2582 u52 52) u58 58),Z5500,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3569,Z6987,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,Z7040,(R u1 Z17 1)⟩,⟨Z762,(R Z4419 u93 93),Z762,Z762⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z4975 u78 78) u93 93),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2647 116),(R (R Z5552 u93 93) u107 107),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3821,Z7224,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1008,Z4650,Z1008,Z1008⟩,⟨(R u71 Z2023 71),(R (R Z5104 u20 20) u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2836,Z5771,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z401 1),Z4027,Z7552,(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),(R Z4753 u20 20),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2214,(R Z5217 u86 86),Z2214,Z2214⟩,⟨(R u57 Z3033 57),Z5852,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4184 u20 20),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z4870 u107 107),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2443,(R Z5427 u93 93),Z2443,Z2443⟩,⟨Z3424,Z6882,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7071,(R u65 Z34 65)⟩,⟨Z811,Z4562,Z811,Z811⟩,⟨Z1902,(R (R Z5022 u78 78) u107 107),Z1902,Z1902⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z5582 u93 93),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3854,Z7277,(R u7 Z305 7)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4675,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u100 Z2068 100),(R Z5147 u20 20),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2865,(R Z5790 u107 107),Z2865,Z2865⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4056 u78 78) u86 86),Z7619,(R u26 Z452 26)⟩,⟨Z1358,(R Z4774 u86 86),Z1358,Z1358⟩,⟨Z2281,(R Z5261 u86 86),Z2281,Z2281⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6031,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4240 u86 86),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1704 65),Z4887,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z5470,Z2485,Z2485⟩,⟨Z3470,Z6901,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3732,Z7104,(R u65 Z68 65)⟩,⟨(R u26 Z882 26),(R Z4590 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1945 u46 46),(R Z5048 u78 78),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2735,Z5730,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),Z3879,Z7334,(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z4702,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R (R Z5164 u20 20) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z5809 u107 107),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z500,(R Z4115 u78 78),Z7712,Z500⟩,⟨(R u28 (R u26 Z1410 26) 28),Z4807,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2321,(R (R Z5280 u86 86) u107 107),Z2321,Z2321⟩,⟨(R Z3263 u125 125),Z6731,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4337,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1752 100),(R (R Z4911 u20 20) u78 78),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2535 121),Z5488,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z6937,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3776,Z7182,(R Z163 u36 36)⟩,⟨Z945,(R Z4618 u107 107),Z945,Z945⟩,⟨(R u7 Z1987 7),(R (R Z5069 u20 20) u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2777 62),Z5751,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3984 u86 86),Z7438,(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),Z4730,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5184 u20 20),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2955 121),Z5833,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,(R Z4164 u20 20),Z7834,Z546⟩,⟨Z1572,Z4853,Z1572,Z1572⟩,⟨Z2408,(R Z5302 u86 86),Z2408,Z2408⟩,⟨Z3357,Z6790,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z4366,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R (R Z4934 u78 78) u86 86),Z1791,Z1791⟩,⟨Z2596,Z5505,Z2596,Z2596⟩,⟨Z3585,Z7003,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7048,(R u65 Z21 65)⟩,⟨(R Z779 u32 32),Z4535,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1862 100),(R Z5007 u78 78),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2655,(R Z5562 u93 93),Z2655,Z2655⟩⟩,⟨⟨Z265,Z3825,Z7233,Z265⟩,⟨(R Z1017 u92 92),Z4655,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2038,(R (R Z5108 u20 20) u93 93),Z2038,Z2038⟩,⟨Z2850,Z5777,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z418 65),Z4032,Z7565,(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z4759 u20 20) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z5221 u86 86),Z2245,Z2245⟩,⟨(R u121 Z3048 121),Z5857,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z576,(R Z4196 u86 86),Z576,Z576⟩,⟨(R u1 Z1666 1),(R Z4874 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,Z5454,Z2451,Z2451⟩,⟨Z3430,Z6887,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,Z7078,(R u1 Z38 1)⟩,⟨(R u1 Z827 1),Z4571,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1911,(R Z5034 u78 78),Z1911,Z1911⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z5586 u93 93),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3861,Z7287,(R u7 Z315 7)⟩,⟨Z1080,Z4683,Z1080,Z1080⟩,⟨Z2072,(R Z5151 u20 20),Z2072,Z2072⟩,⟨Z2872,(R Z5795 u107 107),Z2872,Z2872⟩⟩,⟨⟨(R u26 Z460 26),(R Z4084 u78 78),Z7637,(R u26 Z460 26)⟩,⟨Z1381,(R Z4778 u86 86),Z1381,Z1381⟩,⟨(R u100 Z2285 100),(R Z5265 u86 86),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3231,Z6115,Z3231,Z3231⟩⟩,⟨⟨Z605,(R Z4248 u86 86),Z605,Z605⟩,⟨Z1729,Z4892,Z1729,Z1729⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5475 u107 107),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3498,Z6912,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3738,Z7122,Z87⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4596 u107 107),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1951,(R Z5054 u78 78),Z1951,Z1951⟩,⟨Z2743,Z5736,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z332 71),Z3883,Z7377,(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z4707,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5172 u20 20),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z2923 116),(R Z5815 u107 107),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z515,(R (R Z4124 u20 20) u86 86),Z7722,Z515⟩,⟨Z1461,Z4811,Z1461,Z1461⟩,⟨Z2339,(R Z5285 u86 86),Z2339,Z2339⟩,⟨Z3321,Z6744,Z3321,Z3321⟩⟩,⟨⟨Z657,Z4344,Z657,Z657⟩,⟨Z1756,(R (R Z4915 u20 20) u78 78),Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z5492,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,Z6955,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3783,Z7195,(R u100 Z182 100)⟩,⟨Z954,Z4624,Z954,Z954⟩,⟨(R u7 Z1995 7),(R (R Z5088 u20 20) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2786 62),(R Z5755 u107 107),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z3995 u93 93),Z7474,(R u71 Z364 71)⟩,⟨(R Z1206 u32 32),(R (R Z4734 u78 78) u86 86),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5188 u20 20),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2962 121),Z5838,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z551,(R Z4168 u20 20),Z7847,Z551⟩,⟨Z1579,Z4858,Z1579,Z1579⟩,⟨Z2418,(R Z5307 u86 86),Z2418,Z2418⟩,⟨Z3376,Z6833,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R Z4392 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),(R Z4955 u78 78),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2625,(R (R Z5533 u93 93) u107 107),Z2625,Z2625⟩,⟨Z3594,Z7021,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3609,Z7028,(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R Z4408 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1851 100),(R Z4961 u78 78),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2635 u52 52),(R (R Z5542 u93 93) u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z194,Z3801,Z7209,Z194⟩,⟨Z968,Z4641,Z968,Z968⟩,⟨(R u71 Z2012 71),(R Z5095 u20 20),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,(R Z5760 u107 107),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4012,Z7508,(R u71 Z369 71)⟩,⟨(R u96 Z1226 96),(R Z4745 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2200,(R (R Z5208 u86 86) u93 93),Z2200,Z2200⟩,⟨(R u57 Z3020 57),Z5843,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4177 u20 20),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1589 96),Z4863,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2427,(R Z5312 u86 86),Z2427,Z2427⟩,⟨Z3386,Z6866,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,Z7056,(R u65 Z27 65)⟩,⟨Z791,Z4547,Z791,Z791⟩,⟨Z1879,(R Z5015 u78 78),Z1879,Z1879⟩,⟨Z2665,(R Z5569 u93 93),Z2665,Z2665⟩⟩,⟨⟨Z286,Z3830,Z7262,Z286⟩,⟨Z1044,Z4665,Z1044,Z1044⟩,⟨(R Z2055 u36 36),(R (R Z5113 u20 20) u93 93),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2855,Z5782,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z428 65),Z4044,Z7599,(R u65 Z428 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z4764 u20 20),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2254,(R (R Z5228 u86 86) u93 93),Z2254,Z2254⟩,⟨Z3071,Z5864,Z3071,Z3071⟩⟩,⟨⟨Z585,(R Z4224 u86 86),Z585,Z585⟩,⟨(R u65 Z1692 65),Z4880,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z5462,Z2461,Z2461⟩,⟨Z3447,Z6893,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z7084,(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z4581,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1922,(R Z5039 u78 78),Z1922,Z1922⟩,⟨(R u116 (R u100 Z2709 100) 116),Z5714,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3868,Z7298,(R u71 Z320 71)⟩,⟨(R Z1098 u30 30),Z4691,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2080,(R Z5156 u20 20),Z2080,Z2080⟩,⟨Z2877,(R Z5800 u107 107),Z2877,Z2877⟩⟩,⟨⟨(R Z488 u78 78),(R Z4096 u78 78),Z7673,(R Z488 u78 78)⟩,⟨(R Z1388 u92 92),(R Z4783 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,(R Z5271 u86 86),Z2295,Z2295⟩,⟨Z3255,Z6271,Z3255,Z3255⟩⟩,⟨⟨Z621,(R Z4316 u93 93),Z621,Z621⟩,⟨(R u100 Z1740 100),Z4899,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),(R Z5480 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,Z6923,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,Z7154,(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,(R Z4607 u107 107),Z932,Z932⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5062 u20 20) u86 86),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2764,Z5742,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),Z3947,Z7385,(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z4716,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R Z5177 u20 20),Z2151,Z2151⟩,⟨(R u57 Z2942 57),Z5821,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z525,(R Z4150 u20 20),Z7786,Z525⟩,⟨(R Z1472 u30 30),(R Z4818 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2347 u125 125),(R Z5295 u86 86),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3328,Z6758,Z3328,Z3328⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4354,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1776,(R (R Z4920 u20 20) u78 78),Z1776,Z1776⟩,⟨Z2560,Z5497,Z2560,Z2560⟩,⟨Z3564,Z6976,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z7037,(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R Z4415 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1855 100),(R Z4965 u78 78),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 Z2644 116),(R Z5549 u93 93),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3808,Z7221,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1002,Z4645,Z1002,Z1002⟩,⟨(R u71 Z2019 71),(R Z5099 u20 20),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,Z5768,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z389 1),Z4022,Z7533,(R u1 Z389 1)⟩,⟨Z1235,(R Z4749 u78 78),Z1235,Z1235⟩,⟨Z2210,(R Z5214 u86 86),Z2210,Z2210⟩,⟨(R u57 Z3030 57),Z5848,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4181 u20 20),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z4867,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2435,(R Z5423 u93 93),Z2435,Z2435⟩,⟨Z3413,Z6873,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7067,(R u65 Z31 65)⟩,⟨(R u96 Z803 96),(R Z4556 u107 107),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1898,(R Z5019 u78 78),Z1898,Z1898⟩,⟨(R u116 Z2697 116),(R Z5575 u93 93),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3837,Z7272,(R (R Z298 u78 78) u86 86)⟩,⟨Z1062,Z4670,Z1062,Z1062⟩,⟨(R u100 Z2061 100),(R Z5142 u20 20),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2862,Z5786,Z2862,Z2862⟩⟩,⟨⟨Z440,(R (R Z4052 u20 20) u78 78),Z7612,Z440⟩,⟨(R u28 Z1347 28),(R Z4769 u86 86),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2267 u36 36),(R (R Z5234 u86 86) u93 93),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5871,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4232 u86 86),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1700 65),Z4884,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5467,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3456,Z6897,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,Z7100,(R u65 Z64 65)⟩,⟨(R u65 Z856 65),Z4586,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z5045 u78 78),Z1928,Z1928⟩,⟨(R u116 Z2714 116),(R Z5720 u107 107),(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3876,Z7320,(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z4699,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),(R (R Z5160 u20 20) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z5805 u107 107),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4108 u78 78),Z7682,(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1392 u92 92),(R Z4804 u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2318 u46 46),(R (R Z5277 u86 86) u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6713,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4332,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u100 Z1749 100),(R (R Z4906 u20 20) u78 78),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2518 57),Z5485,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z6929,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,Z7167,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u20 20),(R Z4614 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1981 7),(R (R Z5066 u20 20) u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5747,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3979 u20 20),Z7405,(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z4723,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5181 u20 20),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z5825,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4160 u20 20),Z7827,(R Z543 u107 107)⟩,⟨Z1568,(R Z4824 u93 93),Z1568,Z1568⟩,⟨Z2404,(R Z5299 u86 86),Z2404,Z2404⟩,⟨Z3352,Z6776,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),Z4359,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u36 36),(R (R Z4927 u78 78) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2585 u58 58),Z5501,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3570,Z6988,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7044,(R u1 Z18 1)⟩,⟨Z765,Z4515,Z765,Z765⟩,⟨(R u100 Z1859 100),(R (R Z4977 u78 78) u93 93),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2649 116),(R (R Z5553 u93 93) u107 107),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3822,Z7229,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 Z1009 116),Z4651,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2030,(R (R Z5105 u20 20) u93 93),Z2030,Z2030⟩,⟨Z2839,Z5772,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z405 1),Z4028,Z7553,(R u1 Z405 1)⟩,⟨(R u57 Z1253 57),(R (R Z4754 u20 20) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2215,(R Z5218 u86 86),Z2215,Z2215⟩,⟨(R u57 Z3034 57),Z5853,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4186 u20 20),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z4871 u107 107),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R Z2448 u107 107),(R Z5428 u93 93),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3425,Z6884,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7073,Z35⟩,⟨(R u1 Z814 1),Z4564,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,(R (R Z5024 u78 78) u107 107),Z1903,Z1903⟩,⟨(R u116 Z2701 116),(R Z5583 u93 93),(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3858,Z7278,(R u7 Z306 7)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4676,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u100 Z2069 100),(R (R Z5148 u20 20) u107 107),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2866,(R Z5791 u107 107),Z2866,Z2866⟩⟩,⟨⟨Z453,(R Z4062 u78 78),Z7620,Z453⟩,⟨Z1359,(R (R Z4775 u86 86) u107 107),Z1359,Z1359⟩,⟨(R u100 Z2282 100),(R Z5262 u86 86),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 Z3181 62),Z6043,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z599,(R Z4244 u86 86),Z599,Z599⟩,⟨Z1712,Z4888,Z1712,Z1712⟩,⟨Z2487,Z5471,Z2487,Z2487⟩,⟨Z3471,Z6905,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,Z7106,(R u65 Z69 65)⟩,⟨Z894,(R Z4592 u107 107),Z894,Z894⟩,⟨(R Z1948 u46 46),(R Z5049 u78 78),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2738,Z5732,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z329 71),Z3880,Z7337,(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z4703,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z5165 u20 20),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z2910 116),(R Z5810 u107 107),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z503,(R Z4116 u78 78),Z7718,Z503⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z4808,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2332,(R (R Z5282 u86 86) u107 107),Z2332,Z2332⟩,⟨Z3317,Z6733,Z3317,Z3317⟩⟩,⟨⟨(R Z651 u93 93),Z4338,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u100 Z1753 100),(R (R (R Z4912 u20 20) u78 78) u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2538 121),Z5489,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z6940,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3778,Z7183,(R (R Z164 u20 20) u36 36)⟩,⟨Z947,(R Z4619 u107 107),Z947,Z947⟩,⟨(R u7 Z1990 7),(R (R Z5070 u20 20) u86 86),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2780 62),Z5752,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z361 71),Z3990,Z7455,(R u71 Z361 71)⟩,⟨Z1182,Z4731,Z1182,Z1182⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5185 u20 20),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2956 121),Z5835,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,(R Z4165 u20 20),Z7836,Z547⟩,⟨(R Z1574 u32 32),Z4854,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2412,(R Z5304 u86 86),Z2412,Z2412⟩,⟨Z3359,Z6800,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z4368,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1792 100),(R (R Z4935 u78 78) u86 86),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u116 Z2602 116),Z5506,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3589,Z7015,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7049,(R u65 Z22 65)⟩,⟨Z780,Z4536,Z780,Z780⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5010 u78 78),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2656,(R Z5564 u93 93),Z2656,Z2656⟩⟩,⟨⟨Z267,Z3826,Z7237,Z267⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨Z2044,(R (R Z5109 u20 20) u93 93),Z2044,Z2044⟩,⟨Z2851,Z5778,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z421 65),Z4036,Z7569,(R u65 Z421 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z4760 u20 20),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2246,(R (R Z5224 u86 86) u93 93),Z2246,Z2246⟩,⟨(R u121 Z3055 121),Z5858,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z577,(R (R Z4199 u86 86) u93 93),Z577,Z577⟩,⟨(R u1 Z1672 1),(R Z4875 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u107 107),Z5458,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3441,Z6888,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,Z7079,(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4572,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,(R Z5035 u78 78),Z1914,Z1914⟩,⟨(R u116 Z2705 116),(R Z5708 u107 107),(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3862,Z7289,(R u7 Z316 7)⟩,⟨Z1082,Z4684,Z1082,Z1082⟩,⟨(R u100 Z2073 100),(R Z5152 u20 20),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2873,(R Z5796 u107 107),Z2873,Z2873⟩⟩,⟨⟨Z462,(R (R Z4086 u78 78) u107 107),Z7639,Z462⟩,⟨Z1384,(R Z4779 u86 86),Z1384,Z1384⟩,⟨(R u100 Z2286 100),(R Z5266 u86 86),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3232 u64 64),Z6119,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z609,(R Z4249 u86 86),Z609,Z609⟩,⟨Z1732,Z4893,Z1732,Z1732⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5476 u107 107),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3500,Z6916,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7124,Z88⟩,⟨(R Z913 u86 86),(R Z4600 u107 107),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1963,(R Z5055 u78 78),Z1963,Z1963⟩,⟨Z2744,Z5738,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z333 71),Z3884,Z7378,(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z4708,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5173 u20 20),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z5816 u107 107),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z517,(R Z4130 u20 20),Z7770,Z517⟩,⟨Z1464,Z4812,Z1464,Z1464⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5289 u86 86),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3322,Z6745,Z3322,Z3322⟩⟩,⟨⟨Z663,Z4347,Z663,Z663⟩,⟨Z1757,(R (R Z4916 u20 20) u78 78),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z5493,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z6958,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z184,Z3784,Z7196,Z184⟩,⟨Z958,Z4631,Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z5091 u20 20),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2787 62),(R Z5756 u107 107),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z3996 u93 93),Z7476,(R u71 Z365 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z4736 u78 78),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2191,(R Z5189 u20 20),Z2191,Z2191⟩,⟨(R u121 Z2963 121),Z5839,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4170 u20 20),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1584 96),(R Z4859 u107 107),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2420,(R Z5308 u86 86),Z2420,Z2420⟩,⟨Z3378,Z6850,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z4394 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1846 100),(R Z4956 u78 78),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2629,(R Z5535 u93 93),Z2629,Z2629⟩,⟨Z3595,Z7022,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41357 ok41357)
