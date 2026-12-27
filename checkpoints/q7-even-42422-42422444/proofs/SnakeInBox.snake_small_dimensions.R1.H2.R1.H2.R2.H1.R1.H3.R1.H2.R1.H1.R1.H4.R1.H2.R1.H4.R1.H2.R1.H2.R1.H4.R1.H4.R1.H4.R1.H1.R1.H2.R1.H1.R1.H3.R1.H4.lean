import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38546 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 8412634117704157593628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 12080513076) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1044949470611832912) (lf 1908841) (lf 1908841))) (node (node (lf 1695919) (lf 10469212171) (lf 1695919) (lf 1695919)) (node (lf 33538393350187) (lf 92365419773992) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192777) (lf 8634058113476532584506) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143398363182) (lf 7969732107153134878732) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117659959279767) (lf 8412526029114077249560) (lf 117659959279767) (lf 117659959279767)) (node (lf 12550856883) (lf 8633895976193365557292) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 963882477960216652) (lf 66526426882133) (lf 66526426882133)) (node (lf 892989) (lf 8191327236412815376420) (lf 892989) (lf 892989))) (node (node (lf 2214846491) (lf 10201464856) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 8412535051706494795828) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 8634112172065223917654) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 8781623070961850581072) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613989) (lf 3228009) (lf 1613989) (lf 1613989)) (node (lf 22542605918217) (lf 981870488727535644) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 7822338321638029361206) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 8559964864919107715080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715081) (lf 6443040775) (lf 10805715081) (lf 10805715081)) (node (lf 96768634470540) (lf 954855486422417448) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698586323) (lf 1026932871938015304) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488510992432) (lf 7969669061156398088212) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893705) (lf 954846689523990552) (lf 5972893705) (lf 5972893705)) (node (lf 4228309031) (lf 1026915279751938092) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769369) (lf 8634112166567665778764) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 7969786166841337839658) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 6641602571436743295004) (lf 14966579355) (lf 14966579355)) (node (lf 1450145) (lf 954862082686779444) (lf 1450145) (lf 1450145)) (node (lf 15504023779) (lf 14630715482) (lf 15504023779) (lf 15504023779)) (lf 3277119))) (node (node (node (lf 106507) (lf 3441009) (lf 106507) (lf 106507)) (node (lf 57727649128457) (lf 10469900316) (lf 57727649128457) (lf 57727649128457)) (node (lf 114362968260804) (lf 963870382258569270) (lf 114362968260804) (lf 114362968260804)) (node (lf 61030076604459) (lf 7674728314962298044424) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46731190542357) (lf 8633778871607937433624) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 11275075624) (lf 12819243183) (lf 12819243183)) (node (lf 118761551593620) (lf 1053959967663112264) (lf 118761551593620) (lf 118761551593620)) (node (lf 2023635) (lf 8560262109091584475156) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 7896161310237346398232) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 116559775957036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 981901273442500692) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 8781623053369664536624) (lf 3326231) (lf 3326231))) (node (node (lf 88521223381137) (lf 7822230220953321111580) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295867589) (lf 112162266251316) (lf 14295867589) (lf 14295867589)) (node (lf 127558718603460) (lf 125352379547748) (lf 127558718603460) (lf 127558718603460)) (lf 3162443))) (node (node (node (lf 918828892453732493) (lf 3219847) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1044931881915957384) (lf 8043591156435308150824) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14027448523) (lf 128655075131446) (lf 14027448523) (lf 14027448523)) (node (lf 7315742765) (lf 5682263784414951669772) (lf 7315742765) (lf 7315742765))) (node (node (lf 1237015) (lf 6715389545532692463640) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795094032) (lf 6862999537914772619308) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415303) (lf 126451354222664) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 8191327230915257237530) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 1035911484024815640) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 1026915281094344748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241755165) (lf 126458065109076) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 8560226106682844512324) (lf 3211559) (lf 3211559))) (node (node (lf 10773348923201055662114) (lf 100066027552796) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 126458200178887) (lf 1026919677798645812) (lf 126458200178887) (lf 126458200178887)) (node (lf 128108608643271) (lf 936825696159399948) (lf 128108608643271) (lf 128108608643271)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 8043735265026314502172) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 102266795671606) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 1044953869060997208) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 92367030124551) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350181) (lf 92366493515816) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298454544) (lf 12483035194) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131407344877774) (lf 7674638245168773726220) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 18143619768329) (lf 98966247473176) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074917) (lf 7527109346167288709164) (lf 4094074917) (lf 4094074917)) (node (lf 53332287348761) (lf 981896877006602316) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 8781695104366632828964) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 6862945485923151052828) (lf 2080595991) (lf 2080595991)) (node (lf 1432179319744348190) (lf 837768491569725492) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332287299617) (lf 117655798153302) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 8781650096957661364312) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 1053928081825988636) (lf 57727649128487) (lf 57727649128487)) (node (lf 128657491869899) (lf 8486421108292781178934) (lf 128657491869899) (lf 128657491869899)) (node (lf 108807456308923179341512744) (lf 6125057697579801018376) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027071633) (lf 14362001415) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 954855488033030184) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 13690830920) (lf 46734814781461) (lf 46734814781461)) (node (lf 958547) (lf 7969741118750436147220) (lf 958547) (lf 958547))) (node (node (lf 88520954929289) (lf 1026904284635660312) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841255) (lf 7822338316140471222316) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311374647448) (lf 1053954470507790412) (lf 119311374647448) (lf 119311374647448)) (node (lf 3211535) (lf 8560262121186212380714) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104918) (lf 7822194192156302082076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 1035926877187407924) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 15435874400) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 774711499716657192) (lf 92919941079177) (lf 92919941079177)) (node (lf 114362968211596) (lf 8634058111277509328950) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407411962059) (lf 7969885227341442498568) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10182981059645553180693) (lf 756688305114120216) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 16040452267) (lf 1026913082071089192) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 119854821228616) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 8191075027137100775446) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 954846691940007960) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691323417) (lf 981879283209945132) (lf 3691323417) (lf 3691323417)) (node (lf 122060489244826) (lf 119860995244116) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375389) (lf 7969903271426765963326) (lf 3375389) (lf 3375389))) (node (node (lf 725166411895472272) (lf 8486313007608072929308) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1630279) (lf 8412670159695316156468) (lf 1630279) (lf 1630279)) (node (lf 127558718357668) (lf 128658296356966) (lf 127558718357668) (lf 127558718357668)) (lf 3375437))) (node (node (node (lf 647185) (lf 3441021) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 810740299420041256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 963872580610621498) (lf 13893198023) (lf 13893198023)) (node (lf 7315693645) (lf 6272559594774731063308) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517438318590189256710) (lf 774702705234247704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686313) (lf 810742497369554988) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 128650914381896) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147497) (lf 8191327234213792120864) (lf 8121147497) (lf 8121147497))) (node (node (lf 33537050976269) (lf 10201333784) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911276699) (lf 1053936878321745964) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 14227996756) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326247) (lf 7969903275824812474438) (lf 3326247) (lf 3326247))) (node (node (lf 125905692598437) (lf 837755300114546716) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 12080382004) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608413863) (lf 999883787524096026) (lf 128108608413863) (lf 128108608413863)) (lf 3539285)))) (node (node (node (node (lf 1220745) (lf 3424613) (lf 1220745) (lf 1220745)) (node (lf 100067236446375) (lf 8634031075386093895708) (lf 100067236446375) (lf 100067236446375)) (node (lf 1663051) (lf 981884780365283382) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 5534689829625983565832) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473609) (lf 98964099989515) (lf 3288473609) (lf 3288473609)) (node (lf 90673421238059478307651620) (lf 8043699242826365239336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027440272) (lf 126456320278586) (lf 14027440272) (lf 14027440272)) (node (lf 131407076245678) (lf 7674737324360576057356) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 48929945346057) (lf 819738701508034584) (lf 48929945346057) (lf 48929945346057)) (node (lf 93091568025196665124454420) (lf 8633913990591875072044) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332425) (lf 112157703012428) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 7674728331454972461094) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 8043537106642709839900) (lf 6375596055) (lf 6375596055)) (node (lf 12819325087) (lf 837768493180338228) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738332016672) (lf 14630518874) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211577))) (node (node (node (lf 9740061028098951421958) (lf 3162479) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288670245) (lf 1026906484464451612) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 112162400469046) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608659625) (lf 7231871349203642138632) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812111379) (lf 6198808653873847435288) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 963862686750916648) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 1026937269984591944) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007715) (lf 8781442893991406600212) (lf 1007715) (lf 1007715))) (node (node (lf 119307280490633) (lf 83570937364504) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322663) (lf 8633995055385167888428) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564360344) (lf 13691125836) (lf 14564360344) (lf 14564360344)) (node (lf 3326223) (lf 8560172052492199690288) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777233) (lf 8633850931400998748188) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042021443) (lf 7822338320538517733428) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162274341) (lf 917600) (lf 59930162274341) (lf 59930162274341)) (lf 3211591))) (node (node (node (lf 9887797121270329483274) (lf 3252619) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 128104447402121) (lf 774711502401011752) (lf 128104447402121) (lf 128104447402121)) (node (lf 6376005711) (lf 1035927976699232310) (lf 6376005711) (lf 6376005711)) (node (lf 130857656139978) (lf 8191291192222633558024) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12147957909) (lf 756688306724732952) (lf 12147957909) (lf 12147957909)) (node (lf 8781505959783715651750) (lf 126455112319016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 8053850184) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958549) (lf 7969849206241004863510) (lf 958549) (lf 958549))) (node (node (lf 102265185861787) (lf 963853891194765336) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120606761) (lf 119858310889516) (lf 8120606761) (lf 8120606761)) (node (lf 6241869909) (lf 116555749523540) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 8560262132181328658494) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 963869282746941492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616103) (lf 128650914431082) (lf 61029942616103) (lf 61029942616103)) (lf 3490125))) (node (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 7896026211044618059816) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 102262635036730) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929895) (lf 7305577262904345001996) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 100615985504407) (lf 774702706844860440) (lf 100615985504407) (lf 100615985504407)) (node (lf 797232803100295312) (lf 810742498443296812) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8191327264458147414166) (lf 983112) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007707) (lf 7969759141945038684196) (lf 1007707) (lf 1007707))) (node (node (lf 88521223397517) (lf 125354526933016) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155389082) (lf 11543642156) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913148743045081579550) (lf 119861129461846) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309867) (lf 8191327255104513048646) (lf 3309867) (lf 3309867))) (node (node (lf 12148121765) (lf 963856087936204828) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 125356405981236) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 936853184352747582) (lf 131407143297191) (lf 131407143297191)) (lf 3359067)))) (node (node (node (node (lf 1351821) (lf 3359079) (lf 1351821) (lf 1351821)) (node (lf 126456052433063) (lf 963856090218020892) (lf 126456052433063) (lf 126456052433063)) (node (lf 99740291233317385788735498) (lf 1053942375476953142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227497) (lf 5903633718300100444168) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5436219409) (lf 954863182198259719) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 918826690477129768) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 12483166266) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 8560262104693537964044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972893717) (lf 8633913979596758794264) (lf 5972893717) (lf 5972893717)) (node (lf 99517749035156) (lf 954857684640268332) (lf 99517749035156) (lf 99517749035156)) (node (lf 48933972287513) (lf 8634103159368411021388) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 8191291208715307974694) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 8633832917002489233436) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 837768494254080052) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 126458467762266) (lf 7181475939) (lf 7181475939)) (lf 3359035))) (node (node (node (lf 79791760605869320014209030) (lf 3309935) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7046766629) (lf 126454307012636) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 954863184077553718) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542568) (lf 7969786148149640167432) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 29139004465171) (lf 7822122132363240767512) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 981877085797302312) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 14227767368) (lf 118761551708356) (lf 118761551708356)) (node (lf 811059) (lf 7969930269934786052116) (lf 811059) (lf 811059))) (node (node (lf 972865490711134356) (lf 8412634115505134338072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220161190) (lf 954857685445673004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357961242) (lf 8634040113371674230868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 8191291214212866113584) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164750401552) (lf 6715425576528734748700) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55531042086981) (lf 8412634130898297126964) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 126459138850916) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663))) (node (node (node (lf 11611119757) (lf 3449251) (lf 11611119757) (lf 11611119757)) (node (lf 128104984289417) (lf 810740296735686696) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449731147) (lf 12214599734) (lf 7449731147) (lf 7449731147)) (node (lf 1071985919098699946) (lf 8781623031379431981064) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14295474325) (lf 756688307798474776) (lf 14295474325) (lf 14295474325)) (node (lf 62125695672337) (lf 92367030714408) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 125351842578504) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 7969930271034297679894) (lf 8121147479) (lf 8121147479))) (node (node (lf 119859250970779) (lf 8634058094784834912280) (lf 119859250970779) (lf 119859250970779)) (node (lf 1405189058061467672) (lf 94566053838892) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6510321741) (lf 1026937271326900308) (lf 6510321741) (lf 6510321741)) (node (lf 3326241) (lf 8560181070686570725444) (lf 3326241) (lf 3326241))) (node (node (lf 29140078370853) (lf 819740900531290140) (lf 29140078370853) (lf 29140078370853)) (node (lf 14362984647) (lf 981883681256456244) (lf 14362984647) (lf 14362984647)) (node (lf 61029808136231) (lf 972852294557827080) (lf 61029808136231) (lf 61029808136231)) (lf 3260753))) (node (node (node (lf 1433745) (lf 83569326358539) (lf 1433745) (lf 1433745)) (node (lf 128655344107691) (lf 837761897721184296) (lf 128655344107691) (lf 128655344107691)) (node (lf 62128917192783) (lf 8634031091878768312378) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 8191020978444014092300) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 100066162573463) (lf 7822230218754297856024) (lf 100066162573463) (lf 100066162573463)) (node (lf 3691405347) (lf 7527091331768779194412) (lf 3691405347) (lf 3691405347)) (node (lf 9076798001593970114710) (lf 954875279242330188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007677) (lf 7969885242734605287460) (lf 1007677) (lf 1007677))) (node (node (lf 87971467575436) (lf 1053925883205468184) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094124061) (lf 7822239241346715402292) (lf 4094124061) (lf 4094124061)) (node (lf 1004422578034032798) (lf 117655261151318) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178801) (lf 7969930299621600002122) (lf 3178801) (lf 3178801))) (node (node (lf 1026919682631073957) (lf 10469572636) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729796874309) (lf 1053941276368257076) (lf 57729796874309) (lf 57729796874309)) (node (lf 8781695141208057757862) (lf 972886379418288198) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490139))))) (node (node (node (node (node (lf 286731) (lf 3375457) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 918820093407363100) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 12080578612) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243941) (lf 1044949471014486096) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113261375897744) (lf 92363808899083) (lf 113261375897744) (lf 113261375897744)) (node (lf 26941055131661) (lf 1026913080728682536) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 981886981401952314) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503516619794991923246) (lf 8560027917512914272268) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253401) (lf 8486313005409049673752) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 819749697698054188) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 963882478497087564) (lf 48934106603545) (lf 48934106603545)) (node (lf 761917) (lf 8560262117887677497380) (lf 761917) (lf 761917))) (node (node (lf 2214846487) (lf 10201530392) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 819754095744565300) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 126458199326806) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326257) (lf 8560289163674697580624) (lf 3326257) (lf 3326257)))) (node (node (node (lf 882795696851353736) (lf 3309929) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 57727112241189) (lf 119857237147676) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593524939) (lf 8043699250522946633782) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528037642281) (lf 8559982879317617229832) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456905) (lf 6443040779) (lf 11879456905) (lf 11879456905)) (node (lf 95119165653132) (lf 8412670153098246389800) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698602707) (lf 1053954470104891464) (lf 14698602707) (lf 14698602707)) (node (lf 13577312604388730732592) (lf 7969687075554907602964) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84628054144109948558278664) (lf 963853888912949272) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4228309015) (lf 94565516771372) (lf 4228309015) (lf 4228309015)) (node (lf 66526426767385) (lf 1035940071998275660) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 8560081977201117233194) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 6862963500321660567580) (lf 12819095703) (lf 12819095703)) (node (lf 12752126112) (lf 963869282075738164) (lf 12752126112) (lf 12752126112)) (node (lf 15772459235) (lf 125352379449440) (lf 15772459235) (lf 15772459235)) (lf 3309887))) (node (node (node (lf 221195) (lf 3457393) (lf 221195) (lf 221195)) (node (lf 7046766601) (lf 10469965852) (lf 7046766601) (lf 7046766601)) (node (lf 936861435992506508) (lf 963870383869182006) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 109412288176133265261609034) (lf 7969876220142187741192) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 46732801155093) (lf 702645112806801432) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 8486529186987256873000) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 117655797940296) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 8781623037976501747732) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 954846690329395224) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421737) (lf 963864884700430380) (lf 3691421737) (lf 3691421737)) (node (lf 122610245001371) (lf 8634058127770183745620) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 8560289146082511536176) (lf 3490073) (lf 3490073))) (node (node (lf 10805813401) (lf 8043591149838238384156) (lf 10805813401) (lf 10805813401)) (node (lf 15369609413) (lf 7896161325630509187124) (lf 15369609413) (lf 15369609413)) (node (lf 127558718603428) (lf 15301738596) (lf 127558718603428) (lf 127558718603428)) (lf 3195211))) (node (node (node (lf 139275) (lf 3375485) (lf 139275) (lf 139275)) (node (lf 1044931881915941000) (lf 810740298346299432) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027448519) (lf 12214730806) (lf 14027448519) (lf 14027448519)) (node (lf 7584194661) (lf 5903624713299868942348) (lf 7584194661) (lf 7584194661))) (node (node (lf 47830836387863) (lf 774702703623634968) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124826914660876304) (lf 810742495758942252) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 126451891093576) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 7674728328156437577760) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025429) (lf 1053925882802733080) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 125355869110316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1053958869091172436) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8191327254005001420868) (lf 3227943) (lf 3227943))) (node (node (lf 10773348927599102173218) (lf 837755299040804892) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 44535120453701) (lf 1035926877187604532) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 936825696562053132) (lf 128108608643239) (lf 128108608643239)) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 954848889352650780) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 918834384642572342) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243913) (lf 5460866824533992112136) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473613) (lf 92367030124555) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 92367030386728) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027440332) (lf 1026922977138868282) (lf 14027440332) (lf 14027440332)) (node (lf 131407344877742) (lf 7969786150348663422988) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2214797335) (lf 819738699897421848) (lf 2214797335) (lf 2214797335)) (node (lf 4094074901) (lf 837764095133827116) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882121) (lf 119860458373196) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 7969786164642314584102) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 756690504137375772) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 7527109350565335220276) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738600517712) (lf 14362214486) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 8781695132953935151192) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3441003) (lf 581639) (lf 581639)) (node (lf 2751782921) (lf 85769423945756) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 8633995060882726027318) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 7969732104954111623176) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027202705) (lf 15435874315) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 116559507521576) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 963886874261880904) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007735) (lf 8781397857995132813332) (lf 1007735) (lf 1007735))) (node (node (lf 119307817394327) (lf 1035911484024619032) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642841239) (lf 8043699245025388494892) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311374647448) (lf 1053954471044661324) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244303) (lf 7969849220534656024624) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 774704904257503260) (lf 1318945) (lf 1318945)) (node (lf 6644359235) (lf 98963563282484) (lf 6644359235) (lf 6644359235)) (node (lf 57731139264549) (lf 128650914381920) (lf 57731139264549) (lf 57731139264549)) (lf 3195205))) (node (node (node (lf 42334217805837) (lf 3391859) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402149) (lf 7822194198753371848744) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 981884781841825846) (lf 1695823) (lf 1695823)) (node (lf 131407411962027) (lf 8560181037701221892104) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10537345173) (lf 7822176175558769311768) (lf 10537345173) (lf 10537345173)) (node (lf 12819226791) (lf 125355600674856) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 14630469704) (lf 47834326425623) (lf 47834326425623)) (node (lf 135255098540210) (lf 7969732112650693017622) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120623145) (lf 8486484153190006341676) (lf 8120623145) (lf 8120623145)) (node (lf 122060489179290) (lf 1026937269984690260) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391773) (lf 7969930293024530235454) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 8633886960198017777692) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 954862084565925940) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 126451891175526) (lf 1892455) (lf 1892455)) (lf 3391821))) (node (node (node (lf 385035) (lf 3473789) (lf 385035) (lf 385035)) (node (lf 102816082665643) (lf 810740299956912168) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 102261024423994) (lf 14966972619) (lf 14966972619)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517546404981246148614) (lf 8412490000317058220056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318390276241) (lf 8412526040109193527340) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976533143) (lf 15704342600) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032793) (lf 8560262115688654241824) (lf 8121032793) (lf 8121032793))) (node (node (lf 85837127663781805736280084) (lf 8634103130781108699160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911211163) (lf 1053936878858616876) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001951) (lf 14228062292) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408169) (lf 7969930297422576746566) (lf 3408169) (lf 3408169))) (node (node (lf 12148088997) (lf 837755300651417628) (lf 12148088997) (lf 12148088997)) (node (lf 48933703852103) (lf 8634103146174271488052) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 1044925281758674980) (lf 131407143526567) (lf 131407143526567)) (lf 3359063)))) (node (node (node (node (lf 1351817) (lf 3457381) (lf 1351817) (lf 1351817)) (node (lf 126455515512999) (lf 954848890426392604) (lf 126455515512999) (lf 126455515512999)) (node (lf 58829979623499) (lf 100062001168438) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273269289) (lf 5903624711100845686792) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5435957257) (lf 12080021511) (lf 5435957257) (lf 5435957257)) (node (lf 90673421238057828838834188) (lf 918826689403387944) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027423888) (lf 1053944575440011322) (lf 14027423888) (lf 14027423888)) (node (lf 1076488969238724782) (lf 7969885229540465754124) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5972893719) (lf 8412535036313332006936) (lf 5972893719) (lf 5972893719)) (node (lf 99517816152213) (lf 837764096207568940) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 112158239883340) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 7969876236634862157862) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 756690505747988508) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 8412553066105004310580) (lf 12819292335) (lf 12819292335)) (node (lf 12986944727638820388896) (lf 1026940569861783642) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227961))) (node (node (node (lf 9740205143287027277830) (lf 3244399) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26940786647049) (lf 1026906485001322524) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 8043735279319965663286) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249700) (lf 7674593206973476683784) (lf 15638249700) (lf 15638249700))) (node (node (lf 1812127763) (lf 6346382606463792283672) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 963862687287787560) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 1053958868151468104) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007699) (lf 7969849205141493235732) (lf 1007699) (lf 1007699))) (node (node (lf 119307817394313) (lf 10201137176) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802505322647) (lf 918828889500385324) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 13691191372) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 7969885249331675054128) (lf 3195157) (lf 3195157))) (node (node (lf 10625473221738958618640) (lf 774704905331245084) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 46734412161093) (lf 7896125296833490157620) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 983136) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227975))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121808009) (lf 774711502937882664) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449747535) (lf 1053942375477149750) (lf 7449747535) (lf 7449747535)) (node (lf 130857656139946) (lf 8560226073697495678984) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14295441557) (lf 8412471985918548705304) (lf 14295441557) (lf 14295441557)) (node (lf 1450033) (lf 1053934679298490408) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 786504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958517) (lf 8560145016600784257046) (lf 958517) (lf 958517))) (node (node (lf 119857371906203) (lf 117657945423896) (lf 119857371906203) (lf 119857371906203)) (node (lf 8120606745) (lf 1035922479141093420) (lf 8120606745) (lf 8120606745)) (node (lf 6241869901) (lf 116556286394452) (lf 6241869901) (lf 6241869901)) (node (lf 3244321) (lf 8781623061066245931070) (lf 3244321) (lf 3244321))) (node (node (lf 29140078338083) (lf 6863008536317934354460) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768226848774) (lf 963869283820683316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427989127239) (lf 15704391786) (lf 65427989127239) (lf 65427989127239)) (lf 3178833))) (node (node (node (lf 647215) (lf 756688302966505483) (lf 647215) (lf 647215)) (node (lf 102266259734699) (lf 8412535045109425029160) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040845519) (lf 12482838586) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929839) (lf 7453151215494289850380) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118208171548823) (lf 94568200896536) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 810742498980167724) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 8043735291414593568844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 8560054952304818077732) (lf 1007675) (lf 1007675))) (node (node (lf 86322065875085) (lf 1035911484695953432) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816283967642) (lf 11543707692) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245099727) (lf 1026938369496318038) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391789) (lf 8560262136579375169606) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 981870486714122268) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 1035926877858742324) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 936856482887630916) (lf 135805189808295) (lf 135805189808295)) (lf 3391835)))) (node (node (node (node (lf 1613965) (lf 3408231) (lf 1613965) (lf 1613965)) (node (lf 1384489) (lf 117658213859356) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 100063074910262) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738633) (lf 6124994647185017716744) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 12214255623) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 918826691014000680) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 12483231802) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695761) (lf 8781623033578455236620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214797321) (lf 837753101628162072) (lf 2214797321) (lf 2214797321)) (node (lf 12148048020) (lf 963864884029227052) (lf 12148048020) (lf 12148048020)) (node (lf 66526426865689) (lf 1026932872743518284) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 8560226090190170095654) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 756690506821730332) (lf 14966595743) (lf 14966595743)) (node (lf 12819243169) (lf 837768494790950964) (lf 12819243169) (lf 12819243169)) (node (lf 6778806339) (lf 1053962167626055770) (lf 6778806339) (lf 6778806339)) (lf 3522875))) (node (node (node (lf 11342651529) (lf 3342703) (lf 11342651529) (lf 11342651529)) (node (lf 57727112224777) (lf 1053928082765594652) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 954863184614424630) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638249640) (lf 8560081958509419560968) (lf 15638249640) (lf 15638249640))) (node (node (lf 46731190509587) (lf 8043483061248158040088) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708308) (lf 981902372551442504) (lf 118761551708308) (lf 118761551708308)) (node (lf 679987) (lf 8191291198819703324692) (lf 679987) (lf 679987))) (node (node (lf 972861642219094152) (lf 918817894384107544) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220161174) (lf 8634031084182186917932) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357895706) (lf 963886876006727764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 8560226095687728234544) (lf 3227927) (lf 3227927))) (node (node (lf 88521357631641) (lf 6862999529118679597084) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953940561512800755778) (lf 8633995059783214399540) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 107598678076773038304034852) (lf 1053967664647323748) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408201))) (node (node (node (lf 13758603405) (lf 3473785) (lf 13758603405) (lf 13758603405)) (node (lf 792726454291169416) (lf 7527082322370501181480) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 8486529194683838267446) (lf 6375989319) (lf 6375989319)) (node (lf 7584194667) (lf 8560289124092278980616) (lf 7584194667) (lf 7584194667))) (node (node (lf 117110136348821) (lf 756688308335345688) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 11275206696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 125352379449416) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 8560226081394077073430) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 981868289704280088) (lf 1286173) (lf 1286173)) (node (lf 1405189057927249944) (lf 11543511084) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 6510321693) (lf 125358553464916) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 7674755369545411149892) (lf 3195173) (lf 3195173))) (node (node (lf 55528357437477) (lf 8633895967397272535068) (lf 55528357437477) (lf 55528357437477)) (node (lf 15436726471) (lf 981883682330198068) (lf 15436726471) (lf 15436726471)) (node (lf 108203214782563847118798918) (lf 666609718516678668) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293521))) (node (node (node (lf 1695889) (lf 10200743943) (lf 1695889) (lf 1695889)) (node (lf 128655344124075) (lf 102265856147496) (lf 128655344124075) (lf 128655344124075)) (node (lf 53331750395977) (lf 954865383637680186) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 8559955859918876213260) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117658348617879) (lf 7896017195049270280216) (lf 117658348617879) (lf 117658348617879)) (node (lf 3691405331) (lf 7822239236948668891180) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 116561923440716) (lf 1777753) (lf 1777753)) (node (lf 958557) (lf 7969903257133114802212) (lf 958557) (lf 958557))) (node (node (lf 86321998758028) (lf 1053925883742339096) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094074925) (lf 7896026217641687826484) (lf 4094074925) (lf 4094074925)) (node (lf 122610177982622) (lf 117655798022230) (lf 122610177982622) (lf 122610177982622)) (node (lf 3211569) (lf 8191291228506517274698) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1053941276905127988) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076843046387410583718) (lf 1044943973456347206) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162463))))) (node (node (node (node (node (lf 548875) (lf 3408225) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 918820093944234012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 8633913996089433210934) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 1071971068376105040) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 92366493253639) (lf 1187857) (lf 1187857)) (node (lf 33538124898341) (lf 1035920280117641256) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553901283135817486237712) (lf 119859250413626) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411994831) (lf 7969759128750899150860) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619768341) (lf 810731503327019032) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187621) (lf 819749698234925100) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348809) (lf 117661435084876) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020074998952721350716) (lf 8781623046772594769956) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 4228128799) (lf 6346436651858344083484) (lf 4228128799) (lf 4228128799)) (node (lf 1432179320012849198) (lf 819754096281436212) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332689952801) (lf 1053959968602800214) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 8781695128555888640080) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3342697) (lf 73735) (lf 73735)) (node (lf 3288670247) (lf 1026906483659112476) (lf 3288670247) (lf 3288670247)) (node (lf 128656686547147) (lf 918834385984782390) (lf 128656686547147) (lf 128656686547147)) (node (lf 62129453998121) (lf 7969714090555602108424) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14026940553) (lf 589831) (lf 14026940553) (lf 14026940553)) (node (lf 96768634421388) (lf 8486457129393218813992) (lf 96768634421388) (lf 96768634421388)) (node (lf 119861130461395) (lf 112157702848584) (lf 119861130461395) (lf 119861130461395)) (node (lf 974965) (lf 7969714097152671875092) (lf 974965) (lf 974965))) (node (node (lf 88520954929301) (lf 981868287690866712) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691307031) (lf 94566053642284) (lf 3691307031) (lf 3691307031)) (node (lf 119311441764505) (lf 1035940072535146572) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244301) (lf 7969930282029413957674) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 774704902646890524) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 981883680853655604) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 15301640288) (lf 15772475619) (lf 15772475619)) (lf 3326271))) (node (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 89464347790445215167578120) (lf 6641602578033813061672) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 114362968260748) (lf 117659958689846) (lf 114362968260748) (lf 114362968260748)) (node (lf 109412288176133265261609002) (lf 8560172030501967134728) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 46732801187861) (lf 85772107743256) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 8634103139577201721384) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 14362001480) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 8560289130689348747284) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 8412670144302153367576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691421721) (lf 963864886311043116) (lf 3691421721) (lf 3691421721)) (node (lf 120410684874907) (lf 981901274516242516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 7674737351848366751806) (lf 3162395) (lf 3162395))) (node (node (lf 10805813393) (lf 810733701276532764) (lf 10805813393) (lf 10805813393)) (node (lf 15369674949) (lf 8043735278220454035508) (lf 15369674949) (lf 15369674949)) (node (lf 1044961022799544484) (lf 15301804132) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3244363))) (node (node (node (lf 253969) (lf 3391869) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 8412526037910170271784) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 12214796342) (lf 14966989007) (lf 14966989007)) (node (lf 7584194637) (lf 6051198665889813790732) (lf 7584194637) (lf 7584194637))) (node (node (lf 47832447000599) (lf 7527046284777389129752) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 7527082324569524437036) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 15435874376) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 7969930276531855818784) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 83570400690200) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 1035922480349102124) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034775) (lf 128657088397396) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 8560262135479863541828) (lf 3260711) (lf 3260711))) (node (node (lf 99517413531813) (lf 8412553052910864777244) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964805) (lf 98963563479092) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 972858891627593748) (lf 131407277777095) (lf 131407277777095)) (lf 3473749)))) (node (node (node (node (lf 9518817198302440800262) (lf 3375461) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 127005875314855) (lf 8412670146501176623132) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 954863182198407222) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454243881) (lf 7969624018563054534664) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5435957261) (lf 11274616839) (lf 5435957261) (lf 5435957261)) (node (lf 59926672416805) (lf 11274879016) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912791199888) (lf 125356808634426) (lf 114912791199888) (lf 114912791199888)) (node (lf 1076488969238724782) (lf 8560081960708442816524) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 48930482233367) (lf 7527091320773662916632) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557072917) (lf 8412553061706957799468) (lf 3557072917) (lf 3557072917)) (node (lf 48934106505241) (lf 1026932871938179148) (lf 48934106505241) (lf 48934106505241)) (node (lf 3318163) (lf 8560081975002093977638) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 7527028272577902870556) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 7822257255745224917044) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600517664) (lf 14362280022) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522869) (lf 8781695136252470034526) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (node (lf 7046766631) (lf 85769960816668) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 918834387058524214) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 8560027915313891016712) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7674638256168252833928) (lf 983047) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 963862685677174824) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 981901273039798344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974947) (lf 7969759133148945661972) (lf 974947) (lf 974947))) (node (node (lf 119307280507017) (lf 1053925882802536472) (lf 119307280507017) (lf 119307280507017)) (node (lf 100617327796375) (lf 918828888426643500) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647448) (lf 128656551526476) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260687) (lf 7305793455477668479024) (lf 3260687) (lf 3260687))) (node (node (lf 53328528793629) (lf 8412490002516081475612) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 98964100153396) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 15704342624) (lf 55531981545509) (lf 55531981545509)) (lf 3227973))) (node (node (node (lf 9887652997286160605194) (lf 3424627) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318121824393) (lf 8412490009113151242280) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465227) (lf 981884782378696758) (lf 5436465227) (lf 5436465227)) (node (lf 131407411765419) (lf 8560199052099731406856) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516339658901) (lf 7895963151853741735960) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 1035920280788975656) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 125351037239368) (lf 52232641372183) (lf 52232641372183)) (node (lf 991349) (lf 8560036930209727168534) (lf 991349) (lf 991349))) (node (node (lf 120407194837147) (lf 963853889584152600) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120623129) (lf 981879284283686956) (lf 8120623129) (lf 8120623129)) (node (lf 120410617757850) (lf 1035944469373648980) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440925) (lf 8191291221909447508030) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 810733702350274588) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 954862085102796852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273482311) (lf 15435956326) (lf 57731273482311) (lf 57731273482311)) (lf 3440973))) (node (node (node (lf 647179) (lf 3506557) (lf 647179) (lf 647179)) (node (lf 129204361732267) (lf 98967321215016) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 1026922976333332538) (lf 16040714443) (lf 16040714443)) (node (lf 7315497005) (lf 7010429357724455305228) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546408279848181766) (lf 8633850929201975492632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 8486313016404165951532) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 8053981256) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 8560289137286418513952) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85837127663780156267462668) (lf 1026904285441196056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104466155454634) (lf 128654404042796) (lf 104466155454634) (lf 104466155454634)) (node (lf 12913153249393756454942) (lf 981902374027870294) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 8560226107782356140102) (lf 3162411) (lf 3162411))) (node (node (lf 125906229469349) (lf 102265050841116) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874311) (lf 1026919678603984948) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 792727000757698602) (lf 127008828350631) (lf 127008828350631)) (lf 3408215)))) (node (node (node (node (lf 1613961) (lf 3506533) (lf 1613961) (lf 1613961)) (node (lf 126456052383911) (lf 954848890963263516) (lf 126456052383911) (lf 126456052383911)) (node (lf 99739700883462732043010058) (lf 1026920777310076982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 7969660047360073564168) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604689) (lf 12080021515) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307602444) (lf 8412634124301227360296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 128655343566906) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 7969930265536739541004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797333) (lf 8633895965198249279512) (lf 2214797333) (lf 2214797333)) (node (lf 12148162724) (lf 837764096744439852) (lf 12148162724) (lf 12148162724)) (node (lf 53332287332377) (lf 13690994764) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7674737338654227218470) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 8412471988117571960860) (lf 10805829787) (lf 10805829787)) (node (lf 12819292319) (lf 8486340042399976734772) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 125358956118106) (lf 1859683) (lf 1859683)) (lf 3277113))) (node (node (node (lf 9740205152083120300038) (lf 3260783) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727649128485) (lf 125354795368476) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 954863183003811894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542568) (lf 7969741112153366380552) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3422740499) (lf 6641530511643681980440) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 117659019165736) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 116555749425224) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007667) (lf 8781505944386189901844) (lf 1007667) (lf 1007667))) (node (node (lf 720660063086346376) (lf 7822338305145354944536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135801968320663) (lf 918828890037256236) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 963886874932985940) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 7969903263730184568880) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164884652056) (lf 774704905868115996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 55530505183301) (lf 8043699249423435006004) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 1035953266137808996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743))) (node (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289445) (lf 94569274638376) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302214727) (lf 100063075106870) (lf 5302214727) (lf 5302214727)) (node (lf 130857655943338) (lf 8191327221019652587528) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117110136316053) (lf 8486258962213521129496) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688749) (lf 1053934679835361320) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511405016791359471638) (lf 1035953265466703944) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 8560172038198548529174) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952629915) (lf 981868288093667352) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120508441) (lf 1053936877919010860) (lf 8120508441) (lf 8120508441)) (node (lf 6241869853) (lf 14227865684) (lf 6241869853) (lf 6241869853)) (node (lf 3277089) (lf 7674737355146901635140) (lf 3277089) (lf 3277089))) (node (node (lf 55528357404707) (lf 7527091322972686172188) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821735768159698950) (lf 963869284357554228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 15704457322) (lf 57731273252903) (lf 57731273252903)) (lf 3211601))) (node (node (node (lf 81605370723245044590002182) (lf 83567715745803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128654538801323) (lf 819747499211669544) (lf 128654538801323) (lf 128654538801323)) (node (lf 8781650092566125297862) (lf 112162668904506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856897103) (lf 7674512144379207122956) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 118209782161559) (lf 810731500642664472) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 954875277631717452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007725) (lf 7969786163542802956324) (lf 1007725) (lf 1007725))) (node (node (lf 720662262378037388) (lf 1035911485232824344) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124085) (lf 6863008549512073887796) (lf 4094124085) (lf 4094124085)) (node (lf 122610245099679) (lf 1035945568885276758) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457325) (lf 8560289158177139441734) (lf 3457325) (lf 3457325))) (node (node (lf 15369347237) (lf 85768350007324) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 1035926878395613236) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394310) (lf 1044942873944719428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440987)))) (node (node (node (node (lf 1351829) (lf 3457383) (lf 1351829) (lf 1351829)) (node (lf 26940786663461) (lf 981870487116922908) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 100063611781174) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500738601) (lf 7969669054559328321544) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 12214255627) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 112161460944936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 981896874993221704) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 8560289126291302236172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48930482233353) (lf 102264782405656) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499191) (lf 981879282807144492) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 1026932873280389196) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 8781587019075087368230) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 756690507358601244) (lf 10671579287) (lf 10671579287)) (node (lf 1564849) (lf 102266661453876) (lf 1564849) (lf 1564849)) (node (lf 6778806307) (lf 128657491050586) (lf 6778806307) (lf 6778806307)) (lf 3162431))) (node (node (node (lf 92919001391241) (lf 3375473) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670217) (lf 128653330300956) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082885) (lf 116560447045686) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638233256) (lf 7969849198544423469064) (lf 15638233256) (lf 15638233256))) (node (node (lf 46732801122323) (lf 702645111196188696) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 92366493712424) (lf 11879702699) (lf 11879702699)) (node (lf 972894631594852500) (lf 117654187327560) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 111830139851395718072385586) (lf 8560226080294565445652) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 972865490711134344) (lf 918817894920978456) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107986125593821334) (lf 954857686519414828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584816600607743361050) (lf 963886876543598676) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 8191327243009885143088) (lf 3277079) (lf 3277079))) (node (node (lf 10805829789) (lf 810733699665920028) (lf 10805829789) (lf 10805829789)) (node (lf 11953940565910847266882) (lf 918833287546896436) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 128108474425541) (lf 1053967665184194660) (lf 128108474425541) (lf 128108474425541)) (lf 3457353))) (node (node (node (lf 13758734477) (lf 3506553) (lf 13758734477) (lf 13758734477)) (node (lf 1044931881915957412) (lf 7822230227550390878248) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449731143) (lf 125356540198966) (lf 7449731143) (lf 7449731143)) (node (lf 7315742821) (lf 8781695088973470040072) (lf 7315742821) (lf 7315742821))) (node (node (lf 14295670933) (lf 92369177608216) (lf 14295670933) (lf 14295670933)) (node (lf 91882494582086001678942224) (lf 11275272232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653084887) (lf 15301640264) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 8191327228716233981974) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 119856968712216) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8634103141776224976940) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1035944470044786772) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 7969930296323065118788) (lf 3227941) (lf 3227941))) (node (node (lf 55528894308389) (lf 819740901605031964) (lf 55528894308389) (lf 55528894308389)) (node (lf 15436792007) (lf 981883682867068980) (lf 15436792007) (lf 15436792007)) (node (lf 108203214782563847118798886) (lf 666609718919331852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673))) (node (node (node (lf 1433759) (lf 10200743947) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 918826688061177896) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 116560715481146) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 8781316788803793485836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117659959230615) (lf 8043591147639215128600) (lf 117659959230615) (lf 117659959230615)) (node (lf 12282405043) (lf 8043600165833586163756) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 8043744298613848326220) (lf 53332287348821) (lf 53332287348821)) (node (lf 958525) (lf 7969930278730879074340) (lf 958525) (lf 958525))) (node (node (lf 87971467526284) (lf 128653061865496) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094074909) (lf 8043600170231632674868) (lf 4094074909) (lf 4094074909)) (node (lf 122610177917086) (lf 14362083414) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 8191327260602071187536) (lf 3244337) (lf 3244337))) (node (node (lf 56628540153895) (lf 7896125283639350624284) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745221) (lf 128654940913716) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 972891876976427088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277151))))) (node (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 112160655638556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 837769594302578742) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 999917872787210328) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1140957193) (lf 92366493253643) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 1053934678895558696) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 102262635233338) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407411994799) (lf 8560054939110678544396) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1677910037) (lf 810731503863889944) (lf 1677910037) (lf 1677910037)) (node (lf 3557187605) (lf 100067101294636) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 981896875395989580) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 8560289139485441769508) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 6641584557038233780252) (lf 6375612447) (lf 6375612447)) (node (lf 1432179320012849182) (lf 100067638165556) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 53332555735073) (lf 128657222615126) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424565) (lf 8560289168072744091736) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 1035913683048071196) (lf 26940786663433) (lf 26940786663433)) (node (lf 128657491853515) (lf 8412634131997808754742) (lf 128657491853515) (lf 128657491853515)) (node (lf 66527500509225) (lf 8191075019440519381000) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879587985) (lf 112157702848519) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 954855487496159272) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 112158239719496) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 7969732111551181389844) (lf 958563) (lf 958563))) (node (node (lf 119307280507029) (lf 83569326751768) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 11543314476) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564376788) (lf 126457528238156) (lf 14564376788) (lf 14564376788)) (node (lf 3162383) (lf 8191291210914331230250) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 98962489540660) (lf 5033730115) (lf 5033730115)) (node (lf 128658297356515) (lf 126451891093600) (lf 128658297356515) (lf 128658297356515)) (lf 3350935))) (node (node (node (lf 614411) (lf 3506545) (lf 614411) (lf 614411)) (node (lf 97318121824421) (lf 6862963506918730334248) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713499443340) (lf 981884780768084022) (lf 112713499443340) (lf 112713499443340)) (node (lf 109412288167125515646877738) (lf 7674737322161552801800) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10182836931263069331474) (lf 6862945483724127797272) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12819226795) (lf 1026913081534218280) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 119854284357704) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 7969714098252183502870) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 8634031073187070640152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120623157) (lf 117659287601196) (lf 8120623157) (lf 8120623157)) (node (lf 122060489244874) (lf 981901275053113428) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195163) (lf 7969885257028256448574) (lf 3195163) (lf 3195163))) (node (node (lf 10805780625) (lf 8412526031313100505116) (lf 10805780625) (lf 10805780625)) (node (lf 125358554316997) (lf 954862083492184116) (lf 125358554316997) (lf 125358554316997)) (node (lf 125909249589412) (lf 1053968764695822438) (lf 125909249589412) (lf 125909249589412)) (lf 3342667))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 8486313014205142695976) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 954865381221662778) (lf 16040730831) (lf 16040730831)) (node (lf 7584194605) (lf 6124985642184786214924) (lf 7584194605) (lf 7584194605))) (node (node (lf 84022336846697872777953286) (lf 7822194189957278826520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702697) (lf 7822230229749414133804) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631447) (lf 128650377510984) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 8560226086891635212320) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537319477269) (lf 83570937561112) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911276715) (lf 126455380754476) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034719) (lf 116556286525524) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309863) (lf 8560289157077627813956) (lf 3309863) (lf 3309863))) (node (node (lf 11611218085) (lf 8633913981795782049820) (lf 11611218085) (lf 11611218085)) (node (lf 57729259987013) (lf 98964100350004) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 936831194120192022) (lf 131407277777063) (lf 131407277777063)) (lf 3490133)))) (node (node (node (node (lf 1155209) (lf 3391845) (lf 1155209) (lf 1155209)) (node (lf 127005875364007) (lf 8486457122796149047324) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485861384) (lf 963870381587365942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755017) (lf 8559919828922833928200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731785) (lf 11274616843) (lf 2214731785) (lf 2214731785)) (node (lf 33538124849165) (lf 7822338313941447966760) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912791199888) (lf 1035930176930496570) (lf 114912791199888) (lf 114912791199888)) (node (lf 131407344681134) (lf 7969849200743446724620) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1677910025) (lf 7822239225953552613400) (lf 1677910025) (lf 1677910025)) (node (lf 33538661720085) (lf 8486340038001930223660) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 1053954470105055308) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 8560145025396877279270) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 7822176177757792567324) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 7896044232040197341236) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600452128) (lf 119854821277786) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178809))) (node (node (node (lf 40134926016521) (lf 3506539) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 10469769244) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 918834387595395126) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205353373736) (lf 6494001586253917896712) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1543675923) (lf 983051) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 8486466136592473571368) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 116554675683400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 7969786154746709934100) (lf 974931) (lf 974931))) (node (node (lf 119307817394325) (lf 83570400493592) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 8412634126500250615852) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564376728) (lf 112158240014412) (lf 14564376728) (lf 14564376728)) (node (lf 3293455) (lf 7969876242132420296752) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777241) (lf 8486276978811053899804) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734143692867) (lf 12080185396) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139018789) (lf 8053981280) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))) (node (node (node (lf 9887797112474236461066) (lf 3506547) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 128104984289447) (lf 8633850937998068514856) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465223) (lf 119858981978166) (lf 5436465223) (lf 5436465223)) (node (lf 129207851638955) (lf 7969930263337716285448) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108525703317) (lf 8043537104443686584344) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 1035920281325846568) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 128649974775880) (lf 65426780905495) (lf 65426780905495)) (node (lf 958565) (lf 7969786155846221561878) (lf 958565) (lf 958565))) (node (node (lf 120409073885339) (lf 8634040080386325397528) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557105689) (lf 981879284820557868) (lf 3557105689) (lf 3557105689)) (node (lf 6510321755) (lf 1053958868151566420) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 8191327250706466537534) (lf 3522845) (lf 3522845))) (node (node (lf 2886000675) (lf 810733702887145500) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 116560312827956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 15436021862) (lf 61029942616135) (lf 61029942616135)) (lf 3457357))) (node (node (node (lf 385055) (lf 3539325) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 819747495990444072) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 102262098165818) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 774702706307989528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879653521) (lf 8633886968994110799916) (lf 11879653521) (lf 11879653521)) (node (lf 9076798002144061571270) (lf 917576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007723) (lf 8560036937906308562980) (lf 1007723) (lf 1007723))) (node (node (lf 88521223397525) (lf 1026904285978066968) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155454618) (lf 94566053969964) (lf 104466155454618) (lf 104466155454618)) (node (lf 12913153249393488019486) (lf 981902374564741206) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195179) (lf 8781587036667273412678) (lf 3195179) (lf 3195179))) (node (node (lf 15369314469) (lf 918820090991411228) (lf 15369314469) (lf 15369314469)) (node (lf 44535120453641) (lf 1026919679140855860) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 936842188833816618) (lf 135805726941351) (lf 135805726941351)) (lf 3424599)))) (node (node (node (node (lf 1220749) (lf 3539301) (lf 1220749) (lf 1220749)) (node (lf 1035927981531660455) (lf 116558702215196) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99740291179273090748661770) (lf 1035927976699035702) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 8559955857719852957704) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436088337) (lf 100060390408203) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 8633995053186144632872) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 102262635364410) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 8191327223218675843084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677893641) (lf 100065759117336) (lf 1677893641) (lf 1677893641)) (node (lf 12148162708) (lf 102266124582956) (lf 12148162708) (lf 12148162708)) (node (lf 66526426865737) (lf 8486529206778466173004) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 7969930279830390702118) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 8486258964412544385052) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 8633913994989921583156) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 1035947769116541018) (lf 6913040483) (lf 6913040483)) (lf 3309881))) (node (node (node (lf 9740205152083657170950) (lf 3285391) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 2751766537) (lf 1035913684256079900) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947084) (lf 8486457137089800208438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542568) (lf 8560036922513145774088) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1220629) (lf 702645109585575960) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 981877084186689576) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 116556286296136) (lf 119311307415701) (lf 119311307415701)) (node (lf 811091) (lf 7674755343157132083220) (lf 811091) (lf 811091))) (node (node (lf 7969714099905612644488) (lf 918817893310365720) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855784546461073558) (lf 112161729380396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961290) (lf 8412679184486756958292) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 7969930285327948841008) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884619280) (lf 94568469331996) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042054213) (lf 918833286473154612) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 1035953266674679908) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293511))) (node (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447385737) (lf 6862999535715749363752) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989323) (lf 100063611977782) (lf 6375989323) (lf 6375989323)) (node (lf 129207784521898) (lf 8560262102494514708488) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12147990677) (lf 8633832914803465977880) (lf 12147990677) (lf 12147990677)) (node (lf 62125695672361) (lf 128654135607336) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 1053967664244621384) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 7674737329858134196246) (lf 8121147495) (lf 8121147495))) (node (node (lf 119859250954395) (lf 8412697165899917639704) (lf 119859250954395) (lf 119859250954395)) (node (lf 1405152774043533336) (lf 94565516967980) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6510321749) (lf 1026937270790029396) (lf 6510321749) (lf 6510321749)) (node (lf 3293473) (lf 7969885260326791331908) (lf 3293473) (lf 3293473))) (node (node (lf 55528894275619) (lf 7822239228152575868956) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 117659824472116) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808365639) (lf 983152) (lf 61029808365639) (lf 61029808365639)) (lf 3244369))) (node (node (node (lf 1302673) (lf 83569326358535) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 100066832859176) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1712209) (lf 954865382027067450) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 7969660049559096819724) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782210711) (lf 7527082313574408159256) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 6863008545114027376684) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 954875278705459276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007709) (lf 8560081973902582349860) (lf 1007709) (lf 1007709))) (node (node (lf 87971467575444) (lf 126454038577176) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094124077) (lf 819754093060210740) (lf 4094124077) (lf 4094124077)) (node (lf 122610177982670) (lf 1053959967663194198) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522861) (lf 8781695123058330501190) (lf 3522861) (lf 3522861))) (node (node (lf 15369412773) (lf 85769960620060) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 126455917625396) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394278) (lf 936857582399258694) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473755)))) (node (node (node (node (lf 1613973) (lf 3178857) (lf 1613973) (lf 1613973)) (node (lf 2751782949) (lf 8634058096983858167836) (lf 2751782949) (lf 2751782949)) (node (lf 129207314784459) (lf 12214403126) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731139051561) (lf 8191029983444245594120) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14026940557) (lf 102262634921995) (lf 14026940557) (lf 14026940557)) (node (lf 96768634470564) (lf 7896161319033439420456) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430150867) (lf 112156629106760) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992464) (lf 5903633724897170210836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 918817891968155672) (lf 5972959257) (lf 5972959257)) (node (lf 3691405335) (lf 94564443029548) (lf 3691405335) (lf 3691405335)) (node (lf 53332287234073) (lf 125358016593996) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 8560262118987189125158) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 92369446043676) (lf 12819095707) (lf 12819095707)) (node (lf 1564833) (lf 918833285130944564) (lf 1564833) (lf 1564833)) (node (lf 7181492323) (lf 14630649946) (lf 7181492323) (lf 7181492323)) (lf 3244351))) (node (node (node (lf 92369178460297) (lf 3408241) (lf 92369178460297) (lf 92369178460297)) (node (lf 7046832169) (lf 85769960947740) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 8043744286519220420662) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 7305793433487435923464) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 8412417942723020161048) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 92367030583336) (lf 11879702695) (lf 11879702695)) (node (lf 117112082825364) (lf 1026938369496236104) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023651) (lf 8191327227616722354196) (lf 2023651) (lf 2023651))) (node (node (lf 972865490711117960) (lf 112160387203096) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974220062870) (lf 954857687056285740) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245066955) (lf 117661971955796) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 8560262124484747264048) (lf 3293463) (lf 3293463))) (node (node (lf 10805829785) (lf 7527082315773431414812) (lf 10805829785) (lf 10805829785)) (node (lf 125908377247941) (lf 918833288083767348) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474179749) (lf 128658162139236) (lf 128108474179749) (lf 128108474179749)) (lf 3490121))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044928033423917192) (lf 7896017203845363302440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449862223) (lf 126456051843126) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 5534689831825006821388) (lf 7315742797) (lf 7315742797))) (node (node (lf 954862087519273109) (lf 6641602569237720039448) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11216124826914795126800) (lf 6715425585324827770924) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881943) (lf 1053968763756265544) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 8560262110191096102934) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477275) (lf 1026904284635856920) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576050203) (lf 1026915280557473836) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 1035944470581657684) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 8191291225207982391364) (lf 3162407) (lf 3162407))) (node (node (lf 55528894341157) (lf 819740902141902876) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200178887) (lf 119858847760436) (lf 126458200178887) (lf 126458200178887)) (node (lf 108203214755541699262988326) (lf 738667312957390860) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375445))) (node (node (node (lf 1695903) (lf 10469212167) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 954855485617012776) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 117660227125306) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666798638) (lf 7969669056758351577100) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 963870386419859607) (lf 810731502253277208) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12550840499) (lf 819749696624312364) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 8412679180088710447180) (lf 48934106603593) (lf 48934106603593)) (node (lf 893021) (lf 8560226089090658467876) (lf 893021) (lf 893021))) (node (node (lf 1302559) (lf 83570937692184) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 819754094670823476) (lf 4094009373) (lf 4094009373)) (node (lf 122609909481630) (lf 125358687682646) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260721) (lf 8560262142076933308496) (lf 3260721) (lf 3260721))) (node (node (lf 88858040197222780681601030) (lf 918820092333621276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 98964100481076) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 999913474740699216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293535))))))
set_option maxRecDepth 524288 in
private def p38546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af2006c70b00191c26384800ca113023c012908886bf0d7c0c582b30705430601490c0a08702cc0139042a0ff118c83f50858de24212872c0a51f6d438e0548fc0a1c30b3c83a5089a11200c286fc197024a03e2859c589080a42ca86ec7150f3b217c3ce83888eeb21143ba50db8b46195a86cc197025203e286bc2ad21ab025416d476d8eda09a2847d08f07154276113909ca1a7128c2a647a390021e8a84ec09121391d8e15b80290ec540a619287668ec7062c1af902907161d8c428879e8f8f1e9c3e350d18e421d1642f8744820b02bc08280e6a19f065c04150cd88e642d2396c28b0116409a03ac72d00e9432e05590c788c6020a39dc0ab0e6b1194041472b906e1cd2393c02500ea0094393872b10be214438a873b0062431c07350c98d321212863c21b063a0842862c7af0e29420684081b6a1870ea48515047a08e01d2860c2b1205142fe05590baa17b1ec43e1c8610f8542ee15e8082a09301d482480e8a17301d4393885f0e2a00ca85bc32f073142d615f8082a16700e483781b6a15f062c02190aea1630c9c3b350af81660c9c835428d851a3e92856c67119d542a62268025075242a2855c02521530fbc1e750a78fa61212398c73100e94296012810901d1428e32084189f7b16147de505f804a417a850c27f05b5420e0849082a13f1c9c03a506980ea1c9c42f9068a05b40b4100509d821e1d9a847d08f00e9212e433884b0d79426e01282210061426638c877ca12f0424047822705561d9a84ac025080200ca849c585091140d60bf83888ecf009484888010ece07fc0039034a123009438e8030a08f411c102508f8e5a1e8641b87a0a06f01d481b81b68e53003403a87290e111dc64008770a11b0694845c4df01f51eb642887ac8f731e9c3dc4fbd80ea12247de8726a11341bc0d950878e321c92842c54f093a159429c5083804a023c0c181b301ce42068268752a0ff17a41ef507d838605da83dc70510aa219c432507989f204ac27747138e261f9a7f3c2bf04211fce43387f290af216442b472f8e5e01d23f0c8670fc11db63b68fe705b541de0cf8398a0eb119c041507390be1db2838c8510ec541be3a9871990a21c62836c109036541ae0138075209203ba834c77905c11e6643887988ef701fc1cc476f8ede1dec16e472390c21c8a833d02505b93e9635e87051f4a212282dc0450052073c82d82690ec24196430876ea08f411c3b150638052416a3afc00f002205ea387c7b900ea1c3c39847078e0e1d7a830c72b00e9417e03a87270e0f1c1c38a80348f6721443d9505d8ece20043db505b839e080282cc3a9099a0f5282bc027012208f482ac10f20450b7e16f8074a0a7013416d87230ef721843bd505188c2020a827d04900e91e063c08074a09b214439d504b812a409a824c73b208f214439547818e5a3f7407342df8e5e0b7c386c70d0f011cde42f8736a08b009c0478109204700c403a90230e2940c6818875ea0870624073504190be1d7a3a3c8610e8d1ebe42f87ae8e532184394503f812a40ea81ec029044a07fc0d9875f10be1d4281dc1b3207301d481bd0230ea11cf639e88370ec940d6073803120671cdc818c85f0e291cce4308732a05f1c343b3482990ce20a2816c76700ea1c34397502b858e09da814c1cf03fd409e16d902580ea1de4811c85f0e4d408603c8398a03f0b2c10848438596084a388c7111085407623b84409fe7147424086211fe51c4e389885ca03700f409e501981ea0cf280bc3ad0891405636b860f0dd91e164338784a027033480844d18dba0f2c268501185fa0c5a805c0810afd163e382858f20162192807c58d0da2125c40387e3095d403617f8316a017219c4025009893e1494803c0cf0975401606a8316909b213435e47e390b21f8a3a1c7130e85400e3ef87f190e21fc2800c6bd0fea216442647eb90e21faa7ffc27506e11e1e42c87869ffb071402a817881cb1b8428480e509a53fee16382729ff30b1413a4ff7877e11027fac41f08813fce376858b0927215c42c88068917122c03d84929fe31b4427f849709593fbe1b78373058e09d2691c4690851345e68b8d230c0618546924d239a5e18146914d179a3a346c3048d169fdb3fb472783ed1c913fb67f08e5307e2391a7f5c2dd1fd31d7c7f3c85f0ef13f9642f879c9fc701ec03f81c89fc3100c1f58e4a9fbf1ed47eec8370e793f6e17f83149fb3198c7ebc6cf0b763f56382881110b221a2278c6e309e23f4e23483da9fa311a41ec4fcf88d610a27e6c47301053f2e35f86c509e53f262328fc7833615e2243c44d090d3f160508197025207227e1c12f0a611fee42f87fa9f8311942484fbf8f5e3ef642f87d29f7711a421144f789ee1b042784fb988ca124403b857c8af7066c0e445778af601fc2bb4fb788c612427dac19b08ca15f27d9c46307b53ec621e846108453ebe23183d89f5b1b240fb83149f57154c37884130cbe3ea629b8fa78e0a1fc47d2c87110c53e8e42a880f90ce203a7d0c6c90d82083419e4f9f8d921b040ce819f06753e7600f817c9f371bc42a984130a793e662f88f949f2f153c29c4d799f2e35442808d789f2f141c2898d3a9f2b0b1410c4f938a9e1bc42b2849d0a6d3e4633285590869303e7c88c0f0a3a31027c8c5070a16304a376c6cd0dd93e3e23e84811a25) (ReplayFast.packedGroup 6 0xf4a755c2ab055e3aaa8f6c5f1043105160c480b302890136843804ca3d7202443451e98c8219fa8f3c2c7010547963298d22a3c702bc0598e60a093009c82451e18dca1b2a8efc07b00f21a3a8eec2ed00ae0a82134c2a9039a09fc13451db88ba173c1e751d98102084a8ebc19d0201475626d846f07bd413e0c1904f01d9474e1b58ffaa3a30afc12682f0a39f0e34180836ca39b017c0be51cb973a0dec58b500f8e0613f480751c98b2e16d28e3c49709fa12ba8e2c0cd062d470e2518548a3830c0419d51bf894212e28dec811105546ee02f82a4a373074418a51b7909e1c4435151b58d8e171a8d9c7e710d146c62a7858ca35f128425d51ad8fc2203c2d986b7095946ae25084bea3530bfc18c51a780be053c0bd51a5877e12fa8d1c0f523431b9c27c519f8dce0cea8cec49f0979466e0f6831aa333213c4168646a32f170c8cac0210b81464e24f84baa3230bf418c518f883e15328c6c3bf0b8d462e37380f5067546260f98fdaa30f09bc1b951858b4619428c1c41f0a8d4606402858aa2ff1b9c07a852509e545f60a78548a2f71f8c25747d58f561f528bcc47f0cca10da8bbc0d9097d45d64138862a2e7144c25784ad016e0eb40be8449035611dc2c951718942151a8acc55122b145be3cc8748a2db09bc329516b8b46170a8b4d07b0dd9459e137836ca2cb1f3c3fb516385ee0d928aec047008245728b0c0db0635457e42b882aa2bb11fc21b515b8b32191a8acc4990a7941de163836b20ed455e01487b70f6640bc83080030401455602384591015454e04d80828e471c8c3d84e898126021c0488e88a2a309048a7c3a907ea45361e78721a18a00d2272c46f032a13942a08578820b066c05487348113009c044914d020a1cdc390514d82ca01328a5c2ad070545260488241080200d28a3c5a50ca1423e156908ea28b0fa41e78f2fa18a00ca796cf2f1e660ffc7964f2f87d20fcc79751438ae6128c2a35141833a054289fc32301cd44f607c810109be04fa89dc4030dd618b23b7c27f039a1dba89cc4c30add44de8188200a26b08ac86051338eca44c63d08388a25f127c25c512d906e1fd429b512b893214da894c1cb213640c40ff512785fa0c52892c25505e1448e0d18082a22b410488a512187f610cc0199087009d447e38f87dd091144760d280f8a237168c2e051198f460e2288bc2c305e1445619090c087230e440414fcd834e3f32889c589090544461d283cca21f1e9c3b450e183464382886c7510365442e100800b079d3f2623990f6866714cc7e4432b86660cac3654fcd859e3f32884c73d0409441e34c867ea20b11942bf50eda1da4302881c3252085440617b8360a1ff10cc02750fd89b60f6287dc40500713fae15585d10d2e3fac10043bd84021d843b487ab0f7220941de83d10a0218aa87cc4cd01dd429e40590a6a1ef0b3c348472b8e1a0b82006c72b001943d638c8034a1e711c41ed50f18d320b82877c3a5079d43b63b2879506ad43ae16790e988e2020a3b7c2a90ede09a2873cfd50b71430e19290b3a1821cf4821476d808a1db2857c737208542ae38c8038a147011413f90a2a14b045c01850a3839a1db284fc0312066410a84bc8691012162a849c08b05163fb282dc7d110d141660849042867f03ec3738338866f0cdc361833ea0a70814823d05d079d41163758358a07b025481e502d804a42ca3b6c2a90ed93fb602090528e5b01043964fe1805240b27cbc029208d1c1e01587069f23060c82244f189e213ca438c451212521be15682e090db011c851486b808e430a2b8c45f0ae1219e15b90ae90cb115c82c48618c023fb2082c1830209217e0c190a490b3060c84b4851889e42aa028c04100a12136158905a908b10147f04035804a00d2018c025006100de0128036806700940194039804a00e2323c6ef0c8d191637786448c871bbc321453b8de214ea29bc6f10a6d16de36785b68b731b3c2dc4145808605120ffc02903fd09a60228268828f010c0a34149808605221e8c02b07a10f3e01583ce809b01040264417808e105a1e6c02b07990f5601583d487a700ac1e942038052080a103c029040d08060148200840b00a410240ef804e03ba074c02701d103ae01380ea81db009c07640e7804e039a20ac0470829013e020804e907711fc7c843118da60c42259c6d1096512c636884b0895f1b442574419808e10621b0c6f306c114f6378853c8a731bc429c48398de23e5a1b2c6f306c90d8e3798362895b1b4425645bb8d9e16ea2d9c6cf0b6516d636785b4906f216442647ef90b21fba408c859102120c643388648f97219c3e5477390ce1dca3a5c8670e95208642888208f2721443c9475d90a21d72405c85f213d1f0642f88308f53217c3e0479b8f521e6a3c6c7a90f191dde3d487768e9f1ea43a74809901620223fcc80b0ff11f9e40587e68fa3202c3e847bf90161efa416c84510592076422881c8f9f21143e747bd908a1ef2409c84510251c2e438870a904f21c4413481990e220623d3c7a7107520963d388248fbb1e9c3ee4801900220e2411c80110451e5e40087968ffb20dc3fe4795906e1e523aac8370ea91c2643087088f5721843d5475b90c21d6a382c86f0e0921a6436870490cb2194382486390c61c12427c86b0e09212643487048d7b213c35e470b9092)) (q (ReplayFast.packedGroup 6 0x204212536b8bb24a9a9b4c6b70a794d9e2a486c906e54d9623993638592020a9b0c46f21f94d7e23f858aa6bb1b4c3798375109d0a4e0ef8292a6b7053c993535986020ce291ec0c32479085e15f8216a17342e400291f4a6af202c00283cca6ab0c9499f53538cc616ca9a8c72304054d3e04892a6a6970c94087822b015e4d2c073806f00ca4d36102903100614d2e115873f1fba40bc38d820500ce42929a4c6c906794d1e1238fe6a68b0e941e8534384fe435a9a0c46d0592193434652a78e464a9a99fc1cb043e07fa99ec473034e15f2945c1cf251531fe50d837918fd4cee1dc91f8a6734ce499d86650cc6346299dd3391b7619a469453398cb6197c32e8d1a89ab140424b84d4a66f0df41bf8af29c2b3a7c70e81071c294cd636e86d91b9d384608c8e10a663185c9984db78c2e182c3108db6a5d70fbc97f50ada15a3392971d2e30c12188c54252e3951618346714861a5c62182422d2e31ca6211472b52e3a5d64b8a999d33119b6188c54153318c4a1884564532f87720edc53e4d2199ca0ed46934cdf9a420ed466f51fd8c06185c30a8ce299ab336c8fe8cd4a65b01cc03881ff26571cf4076532983960adc0ff532789421522992c1a102a14c8e48b8909068e260a20ac3a7085a1052990c5e521e50136043804d00614c7e2a28158a63b028401f531b8236023c0185319849e179c10b43bb87f216bc1dd531788d6150c2be5315812200c2345c18521111a2634480810d154c4e137829ea623093c987c2bf04254c363ad87609d4338540878ea0a6171c3416d52b181464ac2984c6690b654a762ec929ca60f154424c84aca553072c95451eba3d6164a982c54302a53f7e7ef83d4894b1294365530383224c0626680e8a5ff4bfc1fd84011ed94bfe7aa84071eb14bf61558f96a5f7170497cc6c5097d4bde29892f58a5e4bce24f84bea5bf0fb496f52f1864e2162389c7130dd94b5e96b840aa5df4bbc7ab84091eb14bbe1ff84011ee54bb61f483f507e63d92975c3f307de0fd47bf52e9839e3f82831c2b120c544a61109128a4431b9c91052e780120f52954c21d25514a8e0a792a2a5cb154491f52e3a5c610142038f72a5c73dac2048f6ca5c31ed43d98fdd20c2000407452df87ce390296ec5990cba16d296dc5a10b854b6636286bf09e94b5e3df885ca5ab18f431d85fd8b42171a2fcc5fd0d7e17e2969c1831cbd4b4639b80e6a34b127c8d252cf883e1942966c05f08914b2e1d48414a42b062490a52c983be19ac2dd472380164532027c723009d4b1e331924ca58b125c2565145874a4512961d09905b94b060e48ea49c33044c70c52bf82163842709ce19020e384a74fc11b022e043c74f40ef840e1cf407752bd829e05da959d2b301c94aee2098436a57307cc8dad1b506294ade2d085faa56b49ac8c052b38fd6200a0f1c1cb0f621edc3ad902f1046078c10183470c554ac612c803ea55f093410852ad8e360fbc019464f8c9a193c2fa514b830a452a955c22505c14aa61558fe0a053043c81452a78e0e0802952c27b25470c041b750d189c604b407d40b1811a06340b0853521fe434405852a1874a0f941e6529f83964a7615c8200a537120c87ad0f50fad4a662f4921aa52f1a142d285f4a16f0b2c85b503b887e108a0a3c185207502c60588161028d15062a08158a52b08fc17052938a6a0522948c19305760e2a947c189016603ba946c02703221cba945c2b1040d4a260c780eea50f106c8a15285878a00742e3464988da19242125283909e20b43215281905a1fda5e4cbc9250222fc0618a0ca50302fc0628944979324044e380c1179149fe42a880f0b6549f636b86eca4f719b421a5279893e49de37386caa4df19a49375275876e49ce2cc85b2a4e303d437384a30a8e3f4c27c526f876a186c2d9526d8332479a935c6630aae144430b83b7235949a635b84a90b7149861bf9260a4cf05e400b8176a4cb107c22352638fa22052930c66d0096497e42787cf0875497637384eea0b7156482d883aa4b719c42cf8642a4b3017c15052579022210292ac8310d6612ba89bd1370069494e1c08360a4a3165c3678fa4a49f11fc84b524da3d61632925c7e7095949263638314a48f204c3c452458e0a1d3c0b652438b3216d229bc4130a6d490628a923f893212ba91ec4970a0612ba3f4c78d0fd148ee250854ca473213c388869ea46f213c40985b2a46b20b4322514f88aa453a8bad1750c890d86379837706c148ce3cb871ca46300cc8438050a45f1c4c257517ba2f62122916d1b3095948ae36686ed10aa48a640788310d6216d2913c2c50425425684a9225a066039a911c2bf048e084a551caa3151e0ed453f522181ea127c27984f5243f11bc1ed43618cc2099c431879906c1487602282a90e5d486e1258212a17b11541d483d5217a106290cc459075217641ea52178bb20f4a90ac0b32091484e02384571015484615b819320c1483e068831a82230444076520d8b0215ba905c19f06d60542904c0a70332020a903c0a7240b066c041520388e20f7a786c2bd052e09ca71dd2031c7608ac7865203847e089411e8e36a403186c30a8ce0a3ff198c8e451fd8c12183c3028cd8a3f7128c8be51f98b3216e28fbc42f085a39ba8facf2f079947ce73b81111cbd47c6054809b1ce947be22783ef0e42) (q (ReplayFast.packedGroup 6 0xdec0ef9492a97b156c4e854bba976154c2a78d12a977363c2ac8d08a9731e1c35cc6b9062152de1bd89b4a96b033c29754b3a86a0db2a58c66116e552be6d0854f1b6552b66c9854f1b4552ae5108d8f0aaa28b2510c54f0ab62882a54cbb70aa62f62a53c05b294b0f0422449c3938627142aa8bd89387153c2ad89c292270d4c48954a3a946153c2ac8d0a94e70d1c1a88a72a94734542a98d90a94311ec2c5549f8c3614742da949d9f461bb2a4dc0cf25f552661809278a2d31b348b4549788060ff41f88f54a92b1b1c1b65493909252463c38811062252142dc548f816e05b2a43c4a1290d52361a38c24a9171b5c69354898a3a2e7aa43c4b9003e46baa42c3ad016e12fa686cbe70ab6273a502cd0d140a15645164d0d8ac2156c6894a019a1a15642ad8a009a1b34342b08a24a90713ec25d547fa8fe3454a40c561145d51fe2ac855b140d51f66d285591a3d51eea3d8bb70ac22712a3dc5590ab626faa3cc4a128ef0084a3ac01d097d30ce3698d5b28a22d02505cc330a9e30d2504ca090a9e15545054a099a82156c5045473876e51c69259272a4eb0edc93a924ba4962052a37c499092e35baa31c55f28c551b61a68900a8d7070c0be5469868e3172651c3b9076e328aa33c669077248b2a32c0b70621518e2a885571439518624c922ca78f4f1c3e6843495ff0d1c57f4afd868e2bf2a2fc3b9235934661c6820d1a315176532834b1701516e1bd81df109220448fc83b719e151661a38b06a8a30deca284307860e3e92a2bc5510aae2f62683c5510aba155c683545586a22952a29c1df164d51460ef9414a89f0304484544d899a39e2a25c8230f6d51260ee8a54a88f3fe419c54458aae2762a21c2f50dbe1c2a5d0c51d174151060a785490d923fbaa1fc3c30b8d50f6372833ca8771514365522d8da248b291ec6d1247a21a2a1cd1cf071a50d2a1bc6bb062148f63f3923ca86b3fe49ac54338c3649d2a18c347187950be1a38c60a85b0d1c57c54278cba509aa15c6610cbe2b92a14c301071a0dba68cc6e526b12d765ae866b0cd22cc25aecb5d0cda3462a13c6610cbe2cba4fdd427285227ec2ac8a0aa853156c2b08cf4a84f15742ab855f13fd50969238310a847181493e542183d20a7aa0fc263001e0a92a0ec34713a9506e8d984b2a83311a4212541786da067c0a954158dde166432e94139faa16d2941c6ef0b32197494154119f26361aa07c4610921503637185fea8171b646c3540986f226f2a03d25b22be4f5aa02c6db1889500e30a861b17555006484834d170d4ffe214846108914ff62c6849389261bb29fdc6150c2e33a29fcc3c122ed4fde14c83a2a7eb1b343678beea7e714742858d76a7e3070c8e651818fe646029f7c35512114fb61a88aaaa7d7256c1a28c4ca7d30ba415253e7896612b41869268a2b719748ad53e5816e47329f1c5c10b8e07a431d41bb8376020a9f0c14b02f145ce42a885d0fc220248b95397a75a4da64e8919986f22e724e5d39713951aa63f388148d4f466435386a90c8e4a0429e519990c646643f89368a2b33e9c8ac53df86fa290a9eec5130a2e334a9edc5130a2e333a9ecc35115ad4f5e304927ca7ab188437653d38c020eb42e053d186764f3e0ce81528d771aec25753cd815212429e5c6150d414f261db8ceaa78f1f8c18584aea78b12048f553c386fa28e29e0c829277f20fc34f53bd85d207a415253bb86fa27e29dcc2b7205132ae06280c311892186283851d195521164308844a00712648ac900309594ede293853101ea04d29dac099214d200e3f88802a767040409e516386ea458a9d8c2ed05494ebe3388d608bb70f2c2ed53ad86ea0df44f653ab9056191a9d4c6ed0db22f5a9d3c3b71fe14e966e9848119d54e8e28884fd19814e861e1939f83ea171a9ceca3f018a359a9cdc6cd0da22f329ccc3c30891278e1ba837d13c5413e013904ea3331bbc8cc539786ea0df44f35395939a0de45cc539383ea0a929c8d1bd0b694e3e32d8dc0a71b14442898cdaa71714442898ce8a71321543765387818a28ea9c2c61724e94e0e2828d38a7030b1413d537f8a22144c27e8cc29283141c4a0516fa2de05b29becdd10cc636f29bdc2c90d1d4de636d8b86938f2e4c1bc89c6972f1bcc3778b96a6ef144c27e8bd4a67714442898bac93972e5c1bc89caa5371bbc5fe4bf98a2614544834beb97f22fac32d8bec97f3198c32e8bf8a4c3024c94d51518ac2498289ec45522a140b60d2913c9fdb024c816408b81163fb2345c11b0d154ab604992aca5570ab49555029845640a294ac2ad252943c604c90f0a42300a4908520d88a248328f7c09323dd488629292209fd708a47f5509d85564272977c65d2675135636c84d4a5d711dc97552af857e4aba96fc3f525bd4bb697692eea48315449205293831a4a4a93ac65d24e9485e22e9216a403181490050ff811a43fa904c2c124114dd60cd857ea24b02ac892513f831e44fa8aec66522b94486046912090e3025c438486f812a21ba435c45510d515c60c9857090cb00ac4324415889a10529b9c13326394c6615f9318a62f068498b530583424c128fcc65d23f142de0d190b6a4b7196c92d51d1814647428ffc60323fd47b616691eca38f155c8e34051810e01422a0c1a10a814dc62f19310a6df0b14139536d84ea) (ReplayFast.packedGroup 6 0x5cc7d554cf819e070c25f817d02ee1b148c68013299e475c09a4bbb8cda2eeaa59c5590a9e2ed2a58c5210a0e14744915411a822143c2918cbca823249c285894ca7ff2d3c8428b44a4f71bc43778d9a984715642a78c22a49f4bdc2604faba7fe111a7c9c447013e1242663c2bd04e9310636c86db188112de25b84a126b6053c2a6846b198e45da685c559249d331e1df84248f7b0d1ca5944b7896e1a9ea0886610cb62dc225bd4e3096e1a9c1df94a31b421b4c29e86f1077e0eb442787cf1baa34cc5b98cf1082611ec93d46a7896e5384a518da10da61a9c27d84b90982127c06787bd198e0dec5a3850911e5331e27d84b9093e125466389530a3e3312663c5650a123eac49f47bd9b0e14244be46a78a7a1bc4369884f105a37543538d330826375c6c6925b2012373c4c18b69068a3192353c6f110c61fc442487ef0aca3e4c24e9085249a104c0a081ab285205dc61880cf01ca24fa29ec37b16e512de29e94b10d4e0efca6d848b0f7a0dec5b88b51166e11fc2098f79096e0c2c75b47bda9b60efca5183ad0dde1b4c0ad884f10d21ef440494ed16a2342c6cf8ccb198e18848f5858b236e103c0c382d706a64222a76c6d30dde213c3e783bf075a53bca79841320b610d423d8ceea9b7141c290851d1266402466246a7a96253b4a7094a30d4e0dec5b88b51166e11fc20994db168e4024a7bc35311e5536e2b291811f251a9ea7686ef0da6212442b86a71b3e4f5c6cc8b6929a91a9ea7686ef29de53cc20986a70da6213c3e7830329b611fc8f58437035601240be80cf29eb0d4c99154f39a0a4024a78c353127d53be37786d310c61fc42b29085093a3eac0a08347285230c2a70c53d29c153b627d85070a4212e4260849f019e254aa58c6d3271636745b6854f06f621244348857101253b41df94b0a9db36742a7938b0da62db41bd88691012212442b853d29c252c66968dd308fe52c2a75c35312f952c62a794b119d64f5c2c586211b92159437685a11b0e5264a694b319662197c330865b166535be4ad90091add331e23f847b198d52c6290851d297e40244965447a962511aa74d4e90cbe198459a54e996d619b469553eba0124faaa73c6610cb62c0a4acc35312b13606a1491cf02823fe484293590dce1b946c0546b819e51aaa72c6e5041a168431885f6a9c71b4c6d68b5b1b221bbc1bd866129c60eb41df94a31a2a334c42784130f9e49ec23e8db0a9c736cc6d68b5b0cc20dec3778d910a7a1b4c6d894e1294634544278413105a496c6d4834706a2316468c8ac0a9c3016c22354df871a4d62a6cc46709211a9ea1491cf0282099435354d78cb619845ab54cfa852473c1c68171299709d415e83a2a86b17ec2fb93c988e20f6229ec53d08d64c5c2be8fff80fa069c7ff453d8a7a4d6c5b993c928b114f629e94cb299e19841bd935b0dde1b4c20894d90e0a218c3c687f1286a3e4ca6b5435a6b6109c1df94350b8e0744a6f82f506220d1c05b91a51b19537e62294dd893e4fe2a6dcc631bae362c1a69009130153662a794d79b4253561a38c4ea99f4d6c9e454cd988e154c61254cba6b64f246d994c3868e3162a59c353122150d636294cca793473c13a80810851350e18094b28a7b14f45b64d29871a1aee8e786e7286914f629e8d291a8635946d68557298653143698dd31b7e077c35d88490d621ad451e80c506221e2440993fb0b691aee3f187870aae530c51e80c51baa0c4428986baa7171bc46ce4d43a816510429e8d291b5a35946a193c91b7d350e69494c5271534a66a194c329960eb43698411299e2cc400d842508c234a46d654cf8786532a9c5c5572715350ea65853d288236b4a08940b1a860eb46b2938ba7163674a30c6f128c1532e6ea834706a2318456b838d239e3fe49ac86bf03de171aa23cdd10cce2daaa08d4471ba5502e1bd8b6c9a87155c2a78d42a74b012c6ef4dbb83be3f5a5b4c6e5287114f66ea853d26b612845b48dad1b760eb4a6294c319ce28f42ad8dbf16da33ac0ef851d1fae1aac9154dbba98a530c25f84b909f636ec2ad835319ce36fc5b6897d03be48ac292940a9b770d1c1a989db299623025b4c53d26b6530c3698411282236b45988b69075a006c2458d299ba634b45b68a3d274a416c0258de296d336ec29e4b31966234a43368b689b770d4c2508dbb097d511e3338b6ca82312841df84bf06a636ee069897c99af077c2dc453d8a7a3752598c6650cce2cc250fc7ef0fe914f636984111b5a533ca628a1f075a3674378854f16da0dec424886910221fe429e8ce722d24b2428e8cd699cf339c30a862119ad339e6dd861b19cd14f635794d30a7a31260a09428943f36b4a678411068e0d4c50f8c49298a1b4c25f84b928220df41bd89b1019e23b2a08d4111b3931261a38353143e3122a08c6f110d21fe47c98d870a4a25f2624c6d30d821b2424f8c4906f6511c5804c4988223674a629410943f153c50f8c4912b2473c1c680cf1ff212fc3609358a9a71b6c63054d1855e409aa08c6f110d21fe4a0854cf884e0efca6784bf299a4a12a67c6c91fde10a403f8461294e054aa66c6c71fde10a403f93f902a5532e8e7838d024e53267fc8336a88f473c1c69446a98f18042e04a1f8ab6153c50f54c596da19ac6df54c386fa53061bd89b0a97f141c28e8cc0a927)))) (q (q (ReplayFast.packedGroup 6 0x20c44319415107e209c350827f22f90a169c8883f101e20a4921828522f949ee04c8699055e419a6cdd27b0d9e552c2cc8b6b1b36556e1bd8fa6aa97552c1bd93ff2ab62c12aa5c84910d2552c3fc90851899556eaa587f49a0f05046834b3b8cd6197459d55598dda3e8c921494d8a3614044a655578aca287aa24c1df2891287e50f8538aaab459421a55538cba185c1db851928e155466c885511aa9553e5498553156d553602d817ca77f053c9df44b7896e36c269fcd3f187a1274aa5c2f50dc220daaa4c14102ed4ad628892b4a0032d8c1bd8bf08dfb1bf437c8bd7170e127484286e1063e4002a24d44915e9502ea058bfcaa8f11fc8f553918b321a841408289272245f2aa2d4c50cb6198432e8b5eaa87367c8428d8a9f4f3e9c8424a0b8aae282a8bec5990c893ffe0a7917d0a9a3ffca8d55338dde3f5493953bf8196016c0bd4d458aae153c6a24bc58aae153c5e252b589024ad20fec1fd1e3548d693593be8dbf213c2cc92348bbb167c36f867103fa177250fca1f09a554ae2358578aa5311b4214523b829e48eaa84c413086951ce2889472a84f1b3ca284b5da84e2d72a74c6cf2829538e35485baa99713cc27a846f0af9531e23e8434a8830b341084afd80f615fa21bc43715fa50ae0a79440a7a7147c65b4847908e162a959d2b30b154076208901ca4834f4c9204afd95fa0bfca155461816e4042a20c2ff1fdd50b63f88538a857035c0fb8318a7a702dc18b53c7838604e2423c809108d4db600d817a907b208c3154819903220f225bc6711b5110de21b84b7180549562ac8557176112de92a84b715fa053ca848437273654a4a20856328524db43818c01170e1b6c7f98baea6db4a6c5988bcf26da155c28981ab106221240bb88550fc602dca9893d309654db694d8bcf0aae144c926525597d210dea8484b715fa51042b1936d1b6614f46a086d31662053c6b5855710d21f446eb8d3308fe49542c784fd035636340bc84a3009215342088436a6db2bf40a794410ac650a4a84936d278e0deca2c53c7829e50a43698b312a5212dca1885570a264f1c3778849249a1f8c0d58177016e12cc25783ad0d5e531c8b453c7829e50a4a17536d95fa053ca1494c2a4ab20c4402814f0b16158c9b3936d0a9535063778dd49a1f155c2c588050fc24952684c46b0849341e05b81768e271b643898ff085f70ecc7f842f98dde20c2063c4770ac6162a006c34d095e0bec17c800d018d33ce0619240985716842e24bbb9a0e33ca57ecafd2a1212dc6a08c2b2a4a34245ef94b315de2f045d784992a862eea684cafd299530aea928bb7174e2dfc5f38bc717b20ecc36d93070fce2174a7186ec95fb3504a848afc97770ecc23d84ad086a1f3c3f24afd896e54cc6838bbb18560dec5b9837b15fa144c1bd8701093234245938b6d076611ec20993c69a130deca164c2ba7161b4c61594e910d21f9c6878cc91a1214441d9847b096647ac92f80b7035601240be4d0f9a6633c428883b328c130ae6878347160330ac336865f160130ae615866115f1343e1a38c4f0a260d1ca308c310766307a5ddc4b72a66343c5dd837b15fe2d625ddcdb3271654ac68386d310d21f9c1a38c251826311c1d9930695df50ac5dd8aeeaa87104c5fe54cb896e2f3a41cc499107135068e78ff92852052c1c69359066e1b9c07d81c3299533d627386ca99e733d42ac854f19e533d667a85531a815506357922ca3c316848f0538b8dde4e2a687cd0f0cbe19845964d0f9a1e19b45aa553faa7e5482a8ec5130a2e146c4934c378db61b5c61b5509aa823ff4a8e9509250e12449ccc05b273155060a79508aa7f145428c8cd0aa7b12041bd953b85ae46daa9ccd550a3a32e2a9bc2d7052154d662b8511183954cea188d6aaa634de4376552f86a254b61a38a76aa570d1c2899522aa531b1c7f74d8f8aae15446c755279b1e12646a95525a6762eb45f3851117994ceea928ba1a6762e82a92cba70a2e2f1aa91cc350a2e304aa90c967126214444a4551f88ca1102a8ed509029e51047ff857f0786119420d8440aa3711ac2bf5519892e48b2a84c3c32a11545e2409180a007154480155119efe3bac2c28f869a6b544469a4d478a9e351aa8ac5570a9e35229bfc1c302ee475c09c48619a6a4dfc4308d6a9a6b545469a8d530a1632baa8acdb30a02145c65e551387b217e28c0c54f230154469bf94b11a7a141465b48e1868e2382a87c6db0dae317aa86d429071a052ca85c0fb066d542602d8faa896f0f1425b55078a42541628e88f4aa0711fc2408b9eaa0323fca7fc523174d53f6a7e851d0a0a2f52a7ecbad1747141c5d15181a10a15948c054fb8b3e19c432254f98db61b645bd48038a9e162c401853aa96b12e4a5a84be896f12dc8bbc4a122ed53ce310860b17e9538606d8316a9b72f7c5d9c56517ad12de5d984b6a49f4024a004bb3893e45da25bd4db019e2ecca6d80cf096e53825d9c6c929c112de25b81411fdd23ee47d88ff0a1e2f4225bd4db0d8a125425b80db019e493c2e08be918062ecc47dc5210a0e23ea5d9c60117d2300c5d993a8a9df0b4c1d154db898214bc25f86c529b553b615e809d05e12ece42a87f317fa2f7c8428f9b1765538e5d3862117c9536e2e381c3299f00640be524fa99e493ca6d94e18a5e12e2a6dc6c91fde) (q (ReplayFast.packedGroup 6 0x1bf657f80e5001a0c0417986c9029e47ec2a6857310521bf405b890f2012238432e81df06f60c441a387891026490c30d8c1e921f0c0417f924e9053003457f91fb0ae615d42b180e506022da44148513286120a60a786c90a9a104432e86ef060220a40e18177016e516418082f30d9e077c1bd834706221e3438285570ab24efc6104829a4ce06ac0e2890f105216342ab8afa90532014414915b04ca0dc41c78082921f197437786cf06f649342ab834706a6243a5b4c00d05fe0c040729401029e070c06581769677155c5e74aff81ca003418082ff05e61b247ff8aff16d255842cc865d0dde1fb42a78b3b068e312c2838c3e96d32bfc00686c91ffe039418082ff05e655842cc865d0dde1b3c1bd8b690a9e514442486e91f4a126469f4b69967635c257fc00d05fe1b247ff8aff060203942cc86ef05e61b3c5ef94f917ae1274a008837019e070c3fa8b6895ff0034072830105fe0bcc9bb85990dde53e43678bd7179e125c425885528061bb23f6c6cf2925039657f87ed01ca516c006830105e61b245b985990cba1bbc36781df06f65244424854f27d52bfe00682ff18051fb6072945b001a1b249ad814f0a9a15cc06c86fc81cb516c2cc86ef001a0c0417986c90d9e3ffc5be8b05168a2d3c3708565093a212c41b87ed0fea03949ff8aff11e12df6367800d05e60bfc18086ef0b32516c3648fff16fa19740ef837b292221249fc94ba96fb2e145ea86e117ba159424e884b106e1fb43fa80e5210a241c57fc1411057033c83e46fd897e05ec21f8424801b00346d6882b1a522df44159009189a00343de86fc905700345ad843716fa551462686fd001a2bfc8e78ff929be1b9413281df0b3212dc322882b102248049214aff95fe077c1a38c410c2a3152620cc412ab21ef427d80cf26fd31360068db2976736bc30b8cd096fb00346d68b7d28b61bf400686cf16b655441a394512aba31625bed45b001a053ca1494c30df9287e0a7836e92b32f442858ba68dfb1bf40068be9238a25a4aaf834d18b11bf60068be729c2516a006cbb3189a287c290851d0a0e1bf44ac854f001a2df458d900911e52df63678b7c989302dc6b74a1f943e2ece37e8959189a10dc0068bb3201253aa5d9d54516da153c37886cf06f60d1c43487f91b0e42146248c6095f7239c1a68afa8eb31f743ac48e186a6238250fc6fd189a36040068a1f20120d4c6949322943f003437e89590a9e31346c08bb3019e070c0bb814124822d1c2b2849d0db2558450f838d239e0384a6452418cba153c37885330d9e0deca2888690c2a1fe4aa14bb38dfa256462694f70cba153c367837b068e5144302861d0c2a2ecc6228d831a322ad25d9c54f0de221243f78565093a1b64269924d0216260237ecc4d0dfa14846c0800d29fa402448446fd9b021bf45fe4b69aa92421237ec959189a36040068b690386033c0bb81412012153c29986fd071a473c6a18ff929b62f5c36a8337093a038450f46fd976653e42cc865d0a9e1bc45eb8c01093a287c30a86fd22d12da6a0a8b689b374fbc5364b699b0250046264959989a2da4a93800d2012256428e852112492df6375945092b32df40068b692012549c626895916d234a45be9527086e55146268c4f96a2313c36d8c4a96fb2da46948d8116d2549c006900911fa31341a68b7c9ae319742cc81df293e0d1c6084b69801a49046268d9b1b0231340069241086e55145ef8b511b3a35c40ef86d92ab20d1c3028c4f16d23662625c1df2ab218541a38c4aa6ef141c9bb8bc29b37141c28e8cba989b3604a2d8c4d1a5240246328983068a300a626cc4d2a9636046cd94290282153c37886cf1b1a300caad8b729b3731346c08fef180605046c6854f0a66552c24e8d9a9adf0eb42604c4da8b63604aab952717ba35bc6948c4c9adf130c1a28d6eaaaf516c9208da0a817008425f524189423ffa6c0d4e1001930ce32e955896771b6436d8c3e801b516c36684371676155c28992411866549c9c5800d071a555c6ce940b1062218c42a87f128463602aabc00d285205048e78ff9071a144c2ab956916a21264694833729be2d1c07086d52aad5156a2a8af4aad30034a148141239e3fe41c685130aae1b34aae945117be1264694833729be536c5eb80e10daa287aaaed1cf1ff2181430a94df0dca3732006d5632716144c2ab86cd02b61664ab0955d28a22f7c4498895170e54c424c86db10aa214ca38870b0fc20ec40065567975e55961a38c1eaac731841a38bfcaac3516457a555d8c2a54b6600834718c55316a968a6c986710dc9208b3b28b650ac61952418cba5312619d55f238a30cc630834d12f930ceaaf91c50a2655746198fdb03a2490caac88150db61f9c9208916aabb557c8e286152373318c1a68980986725741a68c4e9677516c21b8d652a4e545459d8bcf18660d1c3028c3d16d2358259dcb3b1aca4714aaf894b187a148436d955d23725562aaec6151ad1549e0a78feea8b710dc6e28db316e635aca93954b0aae1b3c6a08c0328b63752aa9c3d70bfd40663739018aa4f35acaae942b2a4e36bc17f942b1b1e47144b38dab2aa63342aafc2ff238a5052aaecd6b285637546d084990aae0bfc8e289831bae554c678554b8cd619745b55415a39e0e347fc8d430dce54329c8c7f110710a1633586cf050a) (ReplayFast.packedGroup 6 0x2a482855a5832a0542864c0992191568e2f483daab4310b41dd5135864a44d2acfc44f09924a8239ac0a5034e1cd2acec2c50105566e22a83a9079943e60c890f8a6f719349bd55998b46194a91ac4810cc648d2acbc7e10f7556560488034ab2716948b6505b8cca416aac8c2b70705563e22e81cb208d4d7e2ac935eab1b050c842558b85ee0dd41b1506f811e06cc8378032ab130fa47b055878abe12caac2c6c70d7e0cf2ac1c497245f48bc3765581a2fa0744132829eaaff4be42e3557da2da09bca4a557b8be25092878c2af21e14276192909ca8c7017c2234c3f8cba30fa8bec65d22f92826a318a08a4e71974939515d8ab245729fac6d327e940d615d9034a58f1b3c96341e38472078a3c0c0270f01423e0c2908ea07b0aac81e52e1804e4b82abcc321265155de156872f0e1a4a52abac5d92432417410250478bb2411c94e557387f600ca956c71b006147d608492ad07de3f7442f800923e948560219214a4531b3c914557185da0b94041556f83ca0c5217dc55d05f555b60549074aad707947ed52438c12490aab4c2c3240d4f6e9ed8cb30a3a353aab0d5611ba2199469555618cb6197c697555f854a557615182e504f52976aae835306aa2972aaec8f906a2232a9d8c0532761556e329936f0bfd51b6a8d82f0a5db4bb4721946d1cad555e7e98fb30881526e1df949aaaa30efc2e0554b8dca0834a1a54a9a96652a2aa4c6c70d7e0ceaa9fc5ef0d9554e62a3854d2286068404153678dca17ea606cc0d26cd54d62508158aa6306540ac5527803a05f2920d3352481548e7818e5704423c7a9f7cbc7260e2f62148c26705213c861e58d8c992b1bcc3778c94990b1bc43798c849deb3bd46a9855919f13bd62ab855d1a253bc69f78d550aba3452742c55715553a067408f211d160a1c77a4e819d0209fc1458e849d033a041418ef0aa433c0474b828b1e79544e86991050a9549de25192768a331464a89551b857a0b0c3295515857a09caa86c19d01f53a862d191969b373a8408b81071c3931de1a6893298d753e46cd4c6798ce31ac28b8c7698cf144c6334b0b86f60dd458554fd86ee0dd457a47a58f4e1e92074c0e90002202aa7cc35106a62372880c375220153ae06d84bf29c31b2418b54c9867a0ce40d180fa981b548c28e8c0ca96319bc329539b8da64e6aa4fd51b0a99524e7e98d0909dd50c6a188b72a8e313ec27b8860867f0cfc19b546d87ce3922a2dcd090a9951660418c138aea05342a44c0d981a304c2898c1c835303c40d45411a9625042633c51d18cd5146a8a955097f72e6c1338bfaa86337541338c9aa49349242e14b19963e144c58c4b49a60e2d22a17cb2516b2144459f542d80fe0f6a625c02518951a4e03c807b0d253e9e7d393d2a8572d6c5a88565168d50961668212995f50944908521195d509628d8513124d50560b88173027d4f4ea9f952127a6354a9ffc37524bd4fbe2ab855919f54d6e9ad93dda7ba54e29f5c0f302694efe07a8336a6ff033418d525da4ba1b9c9bbc6c906714d9ea9a8c3aa6b733c46b585111b6542f6a8786ec92a725742b28952a17300ac85c4e3b8a6a42f2717c0f72341070671d8243047e08b471741bb838206ea687c6d11a1d4a065c3834b14d9447623d911ca49f014c0bc52438cca45a2920c6d71b0544761d985111eb93ffe2d1826f0ca636ec7ff814f26ce3f341b84fff9ffe41f62d193a0a00312442244fff84de168c32b865308da108a1c8c38f072136ee02982ed054134e61bd8dba8a07140c69c4fa79f4e145c28d88e29f4f2c6429188e69b03148c4a54d718932154437e45038a06253c27f892c8a331b8c2fb45038a32140c6604d399a72251c2868cb29adf13d488e84ee9adb0d1c6054d3f8db2362a627c6db18c531368eb8176964718545914c4b87de42e2620c1df03ba294a61fc5990c852e861308b81802609725bec6071b952da630d861d0c2a2a2257fc34715c92bee1db8baa9417126424b8d6c92271bbc6b2490f83d60c5235dc3b90d75176e33885da8fdb2dbc0ef8bfe8dfb50b4431428985121a8a374c3b70c2e51c235dc3b7194d10de1dc83b719390a163018671050903969408f9a801b003421b8da5086e00346df800d086e1aec072830105fe1ba235dc7ed071a1aec3f691cf1ff21bf4a6f86c12a1a033c0e184bf11c3006c0be47ed8fda10dc072800d0dd11fb6a7086fd801a10dc37e85571ab51bf637e8d290fd920a64148913170120a61a3946c8dfb0394366800d086e1bf43f6955f285205043778b631afe365480086611f4d1fb6006843701ca1ba421b800d01ca471462e834d12e11bf621b800d01ca053ca14942b0dd351a45f840e5886e3714006c6e9001a03946d9400d81ca003418094c28dd3039400682ff17d1039600680e50dd21bf4180942e8dfb03946ea46e981ca003417f8bfc81cb003418082f30d92039457f86fd10521ba480487ed09f6147429084bb097202dc1d688e303be0deca1291f88fdb1fb480488e08fdb166432e86ef0fda153c62746e990521bf4072800d06020bfc17995610b32197437786cf06f60d1c50594510dd235c47d28499187920a657f882920120394006830105fe5002414c0e5001a0bfc5d086fd01ca003418082ff05e6166437786cf17be2e1c5e784990db6212c42a94032a61))) (q (ReplayFast.packedGroup 6 0x443c08280831cea028470584072d2a4a547395695808e113482f529588de066c88780830142382c2f88e671fa213ac84ed09d1cbd443e2f28e7b0be2399c11485cb059e0b247368e6920c641c43be90e31cea1a7494a50b19cbe47cc85850a783560604419ce6102fa4c121d5c44f214e20cc3e087b30fa60f3c864800b074a10ac1d58e6ea14f0abc34c844f0d010eae23582af0d32113caf68d090a8618fc7308021031606040c48e651cda398c72f83ab1cce176410e867d221e08021d5c17f2d2639ec34c809905960cbc04180a11c1608f4b44876f2bb239a2140c005055e1a6404c844f00561cc485387dd0f4e1224140867e85bf08cc73242818ab20ea41d283ab000a0264227802b1bb6377432f84390f921f3c413884f0c8e0a0416f5693ad2608fc87856938b9e0abc34c844f2d231de43e08680ad1b39ac1578699089e086c04c83ef2d1239ecb46968f8e3a00d2b46c5cf2d1720043405689855e026410d83ef26d6399c34c844f0496399401a87150e3a1f0438682dd04fa09fc7348ff90c7e19fab43c2af0d32086c04c825104ae399c73285d9253e41c43be82e0ad0b004c10f8e64ad070aec22983d907b6130c27584e30b9639e473b8193106b1a0490687fd10695a0634a86971cea39ac16090caacff04a42718e77233a32bab3ec5d9074a11741ea551d88a6024c11e8699223e00e2763c01525a9014e029817c9c4b401c0a84d819b02390c1f78f5c9b030f8c1f48e4e99031bbc6404cafa7a61386657951d1b01135e27084d70d95386670c8e25021e3b1a70cc1211c31177e2cb85dea0db023c836567b9956252ab3cd5bb233d239e47396791352030c4d05679817e030457348e791ce22cc06288de9d6f17c49014c818de21bcc6404431885a3adc2188e74885b10cc2168e72acef0ab482f50f5812643d48f45675821203b2b39c19701f559c60088138ab87113c2c483eb0911513e07a8526a463021c91851e9885a570a824d22724460a8a777c2b523d138de82492e100120f32714ce371dde090c7144e37846e08e471b4cab9956513c4e852bf8aae156c4c74e9f8de631ca709ce9f257e384ab37c3ef07c63912b36c3f91ed559ae8cb83c6acd307b4ad855478ab2551ab33c47f0b25599624b8501095d4a0e36792828beb1b0c36385f4acc708341305661809610ea97fc60107ea4bfab2fce650b5e39bab2ec20d0bf61b1c19c52f9877e4be48c6549da93a49cab2dca150aae28b2506c55b0aae2832b2cca230ab63642b2bc1c3019e47329cfc3c5273d59561bf855b1061594e2ff8fd10ca159460c39088a797198c9e5564f8b0a061c0db5087859e194a028d08700a1592eb258bccac9b11c48674fa39f4647fab25c3b9177d59262a18fc6ac8f072c1108202a4c719a421d92630b7559160a79428ac870d44468564186a2234ab1fc26f239d58f618691fe885f475ca6f9140809f0234acd842f009d54ce2cb9236a71b1974a994da39ab24e346d1563b8a2e58ea666cccd271a32c2b1dc51d1a9558e650a80c3139d58de6b386031abd58d6061897eac6725d40618bf4ac63003c09f495392a625a2812c09920490d06372834086cb0bdc1338364ac5f1694329562d85d60a92b15c2d32b0158a623e91b6ac4f136c7e8562586720cf40d1927901f5588e25093258a9a4c942a3429186ee0a42b10d1ad27113d6e31f8413084e3d6ab0fc6f322d1587605081c8ac3711f43515619877e12e2ab4c4732ad1176e30585daac2f0244120869d2bbd58561569092ac2757a41199098ac23127cb07c6e701ea13d2b06c6350c3a3d0a8bfc49f22fd50cea1985172939582e00f84b88a6f127429b560981ea04eab03c26f06e20db436393050cad58161909600ac070b24ab65601856e08129bbc6c126ed57fe2ea95d0a0a7175415b9052a6d711749b555fd8dd62a6aafdc2c904f50f7e23183deabf3083412e55f7876a4c22afac6d10abe20c2af9c24d2bc52b0e22e8ac2a08f39bc7338e7108ba072c561c3a507ca411a30ec61d2be5294e5648a6b03be294a311c1d903b62fba30ec61d0c462b1c3048ac28c47181430a8acc8c3b184430e86231b6957ceaf98a8b1592185c56c55f3abe633b430fc61f1b8157ce31292e2abe3090401c55ef859e1a3a70ec10b0236047c70e55ed88d6108aaf5c3f307ea3b0284cd09905b557a61198030abcf077cade55e588c2109295fc11503563a7c95f55e3865e0e8a812c2af204a43c2af0ce6b1cca428c7345081830642040735027808a0aa413f9026abbf0aa417055dd83960802aedc0a5007d57661628210abaf11a41f042fd85fa575600e8316aba7174494f8769104a18a20f1c5d503c60f3aae8d157079e573e002800b1fc1444e1f59112ab9b117c229858aab631684ad855cb88be1a0aae4c2e9053d177e30285deab8f003c12d55c581ea04f2961c091258600d28d8c5652361570e2268484ab83156c92655bf8416020aadec6150cc648ae367922b0d5a1aaca0955bb8d921b0c27955b98c2a0edc28b85bb1f464f52adbc20d066d56d620e8446ab6706fca03c3950745407680e9406a5af4b5c37655b18c62170aad7c1c3074556b61bc8830ab031664409882d2b0216d29e0d3c10c851b7e36786deab571bcc0d7837923d54d3e155934e861f0c3c25855a984e209ac00655a7832a) (q (ReplayFast.packedGroup 6 0x39f4239868eadb311dc2088015088647dc12c85cb002629f4732821f261e399aa26c1a501f515b600a91f7012e11342c284830fae1eccacd84cd098a397c73b812d256114d622687b32b36130c04b802b008e1f54a268e79030e161426684c500ea397c73b87fd025a543473085350ad9513622683a90f660f3c2e5959b098651340c28183030239b472f8e6123ae0cbc73385d92da73f2473e544da65a00ac023844d05a60ea43d983cf0b9606ac11890251cfa3f241d147d5854e0aac1578e670faa39f210ec21d03960aac227802b013211cc2368e791ce6011ca268e63030e161440587d32da65b5e1f196b2adab040c0db56d3889e5b46241801523ed5b2e72f812d1ced5136023844f00565a24a2687b70f6640bc83081ff03220c74b3bd0d91cbd51361d4944d079e175473d418bad1200ac7358099046600d438a87af2082062c73382ab03965a8c0ff8e7d063a11cc2368e791ce6484cacd8191031a130c72f91d71cc1062eb448e6b013208cc01a871f0fba1c7438687150f5e112cb6585cb2d9e39f4239846d1cf239cc023959b098613342628e5f1cee04ac07c950d065e3984736818b2ced5b3e735823301320abcb468699244e0b74b66c27f1cd15b2e2258099215239cc2368e7d0d320a061408488ad9302848f88e0b2d1208cca2556c78476453ab62c1011cbd29367348e651cd60a7413f823514995b061248212ad37116cb4d8e78ad7f0e2473652e7a0ba399c9b980151cee39bc155822525ce4cb60098e64a5cf0c9408981cb267e4cb43b487b9254141760758e7d059a1f562f3842d84a2084a075c66f0faa417472f96c11cd65afc08180eb1cce09443ea866f20ba397cb608e6b2d7e040c0758e67026639dc22e80a1002a39bc1f292a10f6a1ecc7ee87d7085a0c74191901f1cd910b6076817f031e06447368e7905961cd40418e7508d610b486440eb855e1174b5585d9064a08143b287691fba1ee497380eaad831f5422e801504b239bc9b98e7725421ed43db8fdd205e5b0408196c51cce0ae42ec8325040e001c07556c5ad8a0c7495756c581da063cb61c39b1cd95b0612c931cad7f028400a8e6f0faa004c73296b91cce094401f56bd8c7e09a473456b9843a59f42ec87b7205e4a7a82ece7d0faa028409480151cde004c732803f04b2094486c8e6b1cce3aac18e967d20ba4cfab43d2b11cd5567e85a8fc79cce5a1482347d589863f1c26484cd0faa39dc73c81332562119473596871ce951361d484552b360f3c26186491cfa1764733825126e639dc2648fc68c93130c32487d51f8f5ae472f47d5898613242668e771cf204cc00a8fc7235614a2324c4c300fe11cc73c84c5099a39dc72f813301f50eae1d29689089e19240f185af1cd6026434e883d0baa399c16683ab079a1eac2368e7323d21f54ad047ab8142433c0418e5f033651321d5c5af074a1ec43d595a11ce61ee438f87b710465a24a258e0b0c92078c2368e6b0d3a0eac314544b812600d21d5c5cf1cfa175473382cd0f721c7c3d9844f005602648a483ab1c160284041817f033241841568e6c907b512c1e741e38c920eec73b80151cde0e9409986012d12113c0098e652cbe08e40f18e67049a4abc8c894250b9630ac1e78a6511a61edc1a9883c8c93005473783a51cfa1a5400986491cc90eee05080151cde0e94acf8e6b002639941dd8e7d0d2a192611c96b68777597c7328e6f074a0f2427d86012d12113c16195691cf213141e687b10f5656841dd8e73085611b432490cf0b8a13dc65f56bb81321a74244559fad2639f434e96890132567c239846d1cf239cc26291e91f7e566aacfd6931cfa1a7405096890132113cacf87b70f6640bc3eb84890b0239e40cd8083054e0b241668e691cce073c2ea82290401567e227959f2542397c26196b9832e04a407d5687ad2639ecb439372ad130fbc1f196b31c155a1eb4396891c150eae2e580471ce601147349693268239f2140c3ef08ba214485483d3050239cc2b583ab1cf15ade2e78e6f2cbe0f9c8ed944ba89618a298fc243006d4a4e08590428af70c741ca839b071a398c98f81830216478c0734145a7020d741b58e6123c64a4c82181451cf2040c085815b0af6398ab5ac3a72d67005473752e9808a4ba2b57c11b255a1d540d9815b269a0c8473696af008a010cb58ce6924163982b57c80b0e2a4c6ab56c045008e39a4739846123cd5aae10e82272d4a3992b54c5d908ba1ecc83883cf00164a72b53d6a32d4b004c70556a381320ae411396a187de4daab4fce6f2bcb10f4af24277812a061c13b569d814a3f32b4dc44f0e6a39d27f7c43d1cdd19f67f78e6920c61da43d3867d0c7e190473996998a86348a7f7c46f034e0b1c8f3836b0142398c0c18e5f2282014c13943678d2e174411482ab0052000c00581cf1cd20b1c13a827b04fa0dac16e8e610efa1ecc38c91db006a39c47058fef1cf2117c0c683669fdf0b1c23781a70e6a479c73a80a108a649ec0c08e629fc31a5c2e882ab0cf509de34b85d104520aac1b380450086000c7348e611fd608041b582c704fa1da413b87a70c7e19f21b3c2ab00523f843979067039e200413e8e690cfa474c7fd863f06ce3fbab4bc67d085618fc21252958326062c73c85431cc144de0019136a21f066c23785f10bca399c73d82ab0452) (ReplayFast.packedGroup 6 0x7fc3b0876920e21f0c3ee9061082a159c24350eb8baa174473890eb1cf959de18e8e67064a59dab41c22500ce3fbe10081cb2659123e7f7848ea0d739f434c84530132172c153808109865a0c72f8027031e03bc73382c51cd25a2c90e40ef831e009c193800320c241ac8388007040d000e000800301dd1cf6103873d251d4ed634c93b4ae2b39f403c845308be39d4aeecfc11cf108862e58e77054e00540108e0b1cca47cc049840500661c5482097151cd20b1473382212bb95c5673285cb04ca5c4c73382bf041639ac14e827f0466292238bc4911ce90ace0c18185046b397c1978e6c839b01142f88e710056179c73d808500f601dc03c81cd1c16029405096ed1cea398c735844f0d3a0aa413f823520ce0b740c387831cf21f742b695c31ced07360e681d10be239c42f38e7b0b96021403d83f5047600d48a787150e2e1c74739907305661d6c3868e6b055209fc13481e105ba18fcb2f869d1cea10f421242b3815639d4159844f08a639c42f88e7c8567029c73180ab1cea021403d80770b960114b8a8e7123de130cb8b82b31cda5c6472f84cd2db55c661978100ae2f00947c8880b1cbe06040c28e611cda0cbc8eb5715814e398c042807b004a01142f88e7d056a3e444058e5f030e5bfc1ec5713839a0ac41108200a06340c401a56d38146382c0538e63015639d4042807903060424b898e672da611342278e731ce2084c10c95d704360c742618031206659d2b69c0850146382c0538e632e26399c084818300f601e4b698e710426086410d831d00621c5439b80ed09860f82b69c0a71cc6028c70581090306011401280ab1cea02141f791f5099a00cc73c87150e32202cb7482b52da639b2b89c183056240a2b88c10302125c3e07c8e5eae1b0aa413f9612ad8b130c26696c4ae171ebc39b9705063a0cbcb84ce5f2e0f043c07657059f323e5473885cb0bce0f4cb81c3f51cf51a4e9478e5e8c9717ac3258692ae0339dc09086eb11b55bfe2758e789f7b11447de454186d615040d382c707320ca419886cb0bda487ab7ed0291ccd43f61b581a721fa39cc2a18158a1fb11bc0d391e72dfa43f473b56fd810a009c226804700ea1d540868589036d5bee9b98e6f088647dc73b96f987ee29f29aac4c305725be400993551cc95be63b28fdd064a03b23e9c007040103a63eb87d3209a03a2b7bc21b00263994b7a821f1ccd5bd62f496f3a3b20f6ab76c0a301054a4e18e832f2526397a755ceab1cf25bb42628e770256398c0c390412dba0c740818025010a5bcc736832f1cce08ac01c871b0eaa5bd4405800303fd5bd60c3808500f601dc85f8e750b0a06dab79c1871fca5b7407a831d02060094042807720de54a44058e6b056e0aec0558e671cfa39d4a1d85851ce606dc24187532dce42aa837c04300d639841c1906f2de30d74b77c15b02a13aae73c96ed098a39dc095904107de0f2c73a80ab1cd608f475583a2addb39e4b6e8025010a5bb41f78e7523e202ac73196ef1cd6061c7398047242654a415587b11cd95bbeb7683e907de39bc73a843d09155bb607a96dd038e398c0c38103010a01ec03b90b92dda39d405590bf2bc6399ab76c58519795b9e11b80211cc95b8e04280329e5f00b4053813501ea040c0558e75010a01ec1ec8e7121520fbc7974483815639d40538e63010a01ec03b8e6f23ee55cc1fd87150e3e1ea43ee8415090614cc2c285791cf13aae18e832f2dc6399c7558204aa530614156880aa18b0fd412183cf218a00e2a1dc32f1cda0b3419683352dba03c4081831d08da020c04296e71cee04ac73196eb1cd219349a09529254a17aca1d56eb830a01141598075028e1e840ad835f070639841ae8150add301141599060adcf0214236802d059a040c27d813f014e39ac11e80310e361e548228e7b0bce4d04346921b0c7e5782887c06900e2113c226845108a639c47398e791cfa575cab4910f1cd55b961ec8e70adbb112c07a80f107b25b74738503d825a40f2b71c32f1cce03c4081812b025a398c705822b011e5b8a85fc2ab056239ac85f8e68adc7119c167831d010602ac73582ab269a5b862e58690adbf119c2bf56dd88b65b6e2bf8e78a07b03d409496db1cea40f47368faf1ce21174b4d82cf1cf95b6e07a844f089a39c47e88e72a07b40f4052813ea07b398c07a80f102060c74038844b1f5e39c422a845b08ba39cc73c8e7d01060b3416482c31cce39a473581cf044a40f43b1815b2db34c14730508b8256423244bc1030242423473b47c5879e476c2e585d51cfa399c387c24d284919ce00a8e6f026619cc73880a11f8239d41f1844f074a00ac01f80130436399484683ab1cbe39ec07592b104a239f47358e671f9a192404c87d5064a39b419b83cd112e063c387467389b614ba29ad6d70a6915b60bf81831cbe04b48454535812e06ac1d4802b089a011c2b68e6b0faa14d43e287d720c206140c38183030239b473c8e5f1cc219ccae191139cee04b48464673889a1a6473e8fcd23be18fc20c853302fa4f3a2b6c09707521134051801523ee15b473c92b10ce606140c181811cda397c730812d1cee3f348898e7d0fae1eccacd83cf098617648eb87b1865e399a339c56d1cf200548fb8e6f012e0ea4015844d008e5b641e787b10f661f0c3eb9061082e47a4153863f0ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x54009965f0b9229321ddd37303c6329403e82112cf22ad21b3c1e3194a39b405082cd08e2020c0ca8e6106461a4a0f1c0eb1cf6399c1de821b06ce0eec73b80150ce639e40f18e710f56004c7348e652cbe073c87993c90b96138c8318e5f0ec21d6c0f0827f1cd60c943ae41e3877639dc3398e79002a39bc1b383bd0436399c0758e7b014217541f383a508b60f3c3db87b3205e1f5c8318e6905920fc472f8197219e55b42368e751ce6078c73580990d3a47a21f8ce67077a086c0758e7b0baa0eec73b80151cde0f9c1d286731cf2116c1e787b7205e1ed47ee83250406001c87c43bb86ce0ef410d8e6701d639ec05080151cde0ff41dd8e7508ce105473883a507e239a493682c91cda04148678e791cbe116c193905287e3399c0758e7b082a39c42ea8367077639d400a8e6f07fa0ef410d80a1090e01f416782c31cda39ac1f8856720c6397c3b487b9268a130c07f950d063a1d8c7304567864e43043b487b909924d12243ce6708ce159cab643bb86ce0ef410d8e6701d639ec05083bb1ce211c43d58e69090e020c2b3d0cf0332065472f8e6d1cc20c9c3b1448786ce0ef410d8e6701d639ec16782c31cda39ac04c869d06424aac7f490c0882b0d9c23883bd01d6028420a8e5f219e004c161825c882b0d9c0758e7b002a39bc1fe84150026597c8798c2b022624a220ace6706ce1eac7348471077a086c08183f11cd6430c1618e61032a5bb21b3c01501d639ec7338e7d0ba20ae41de821b1cde121c2b38e7707fa10541298e6b0dd618b440f90410f82581410096831cda0d9c31f8fe08acf04cc97b44879cde03ac73d8e670ba20ef410d86950d2e39d473582531cca597c94f87690f7220942438e770ce639e4872845f1ce20f9c1d287c4890f0ff4375862a877b399c05083bd1cfa00fc0758e7b0ba20ae409981291cee397c11686eb064a08143b48825002a174473783fd0c56004cb2f44159cca597cae943bd9cce028420a8e6b26e639dc1de8e710f5639a401f83f1839e0aac0758e7b0452040c0948e5f064a07fc3b2879520890ef60758e7b04524dcc73b80151cde0e941f885d50556004c732965f03960ef220ac0a1082a04cc01f44158586399c050841507360cdcb269064882b03ac73b8e7b073639b4190822d0dd629d2075c0a1082a39c407584871cfa39b42b38e6b04b2445c9b98e7720ba399c15b832120ca436472f818f0e7a292a832c337032e04a4ab4925d01f541762f39048882b105473382512de9105620a8649a64239f220ac0a100263994324821b082a39b4abc90710efa096473590f11f6e39d2324c4151cda07ec0509373002a00fc73b8e6f020604a4b428e5f066e4c84193818f1cfa29bc1fb8e7526aa3eba2b3d05d1cce446473b85670c92116c2278e7921c639d2324c0151cde417473380eb1cfa1f5432492a125ce1edc72f902f20c944662b39372890f03ac73e8ca51cce446412b82591cca39ac2438467043a39d288cc0eb1cfa0b3cb4d8649194a399c9b980151cee39bc95087b7205e0e6c73582ab25ce397c832d0d9063a004c99f8e6487570eacb594ca58596066400980151cca39bc832821b049a09447358e7b194a39c41d283ab1cea4426ab68e7d0d2e5ada832c2cb0426419473d85e90bce39c40758e7ca0cb0b2c10980151cde004c7328601194a597c11c8c2b1ce20f9c5414ca581420664165808308c639d42388e7d0d2a11a473980151cde110c8fb83f91949309e88480ec882b1054243475d8266005400992b118565b0c00a813300264ac473d965f1cca08e473780a301c20e048328e710eba00fc261824d1fa23ebc19b84430862309a832c133256239ec00a8e6f08b60e940f183e71cea414caed824d1ccd1d769588e7b0026399411c80a30eba00fc39f824d205e4ca4733479f831e0ab43cf8e0b0122043c11e87ada23242423cfc18f014204cc00a8013007e39bc73287ad0f3e348a3d6c21b209a41c43d6875d2652130c7338fd11f5e09447398e751cf60e9cad0475d831e009c94780ed25123984081810b021e00040038e631c1600540ca80a1002600fc732821b20ca1e7c3d1875d20e24ca47338251049a39ec735965f055a078413f8e692b3a112c231872f013239d2832c10f1c16042c73180a1020600fc0c78d231cd6093473382b70711348e15683889497132408980ec8f5711c4050926d059239b404190cf056e05fc0ca8e5f1cc20c9c349873da2321cfa349d28f09864f222b3c0131cca086cabc90710efa1d943d08fdd04b239ac19082b701d639f42b38e6905921cf403f8195032e1eac3498e608e7b0b2405096031cea087404145678026399413f82db00ca0e22243c0a10332121c73880eb1cfa0b3c0414487814249b473480131cca121c12c8e6b0562072c10d81fb2cee07fc3b0906504d218fc9908e7d0c8239cc00a8fd11a46128c2618fd30b9659fc9798e5f0e7a3984b4c84f1026614c2243c0a124da39a41588199002639940e581fb007e4dcc00a81291cee39bc72f808324120c9410f82cf1cd60a740ff8e7d04fe1d848238a490eb60f640f0919d076e292a20ac4151cce09442f491d8882b11a473984631cea11bc22593211cfa1054735801504b25a14b7d44158572004c73281cb03f600a473980471cf239d411280990d32005473791f72cee) (ReplayFast.packedGroup 6 0xad473e82a91cd60734b69474f854e1d3c3bfc5cb04311d6e0d181008e9f019c3a78e6b268e5b1c732474f80ce44f218cc74f1cda1d6c734807300ce0a9c30080ab216a432c23384611ce239f473985cf07520c64705875d2bb2086c8a7475d865e397c08790c486330934aec83190e791d3e15682bb0e9d1d6e15482b50e9f39ac73e80ab08ce42d23a4c3f5045e17549a8473d849a0afc1098e7b0026005461580151cde004cb2f8e651cbe03ac73182b3049a0afc18e810b0472234c09c8a8307f20f9c73a8e710be2432c7d785ed1cfa130c26b80ed06521cfc736870f8f4640d218cc24d002a0afc73d832d0426004c732965f063230ac11c8a6515921bac1a98e77025a234a1dec01307791a6e11b8e648cf3029c867464b889e101ca25871f0fba1c7441187150f821ebc049864b1cfa1a542e791db0912121431490a9074a156433484390f92209c33c8681056a456a325c40728961c543d7846d08e639cc73c959b098a13342618e770c96397a339c12b01f5192e03f840728961c6c3aa80fb0256398c2e9c0930ba5173610d847704a2093c12585e71c163a2473285cd1ce20fbc227944b0e2a1c6c38e90731fca1ebc39b87a90eaa1c3420c807f031611cc7318e790ba7046cb2744199c163a2473582cd0d1a18fc1348e691f2a4d0418e8e730752566c20c85330ba6397c1978e6d055a0e1416d835d04fa4dba2e9c4c31c16043c26690431cf239840d085788b9b179c87945878d2a1a64216ce7b049e39aa146c24d04a239acb498e7a816b0fc4736862d1cce0b2c2e580b51cfa173c2168e7a816b172c3168e67016a1c3c73540b5889e0a342e5862d1cce03ac7318097030600ac81380b51cd21f649138fcd04a239e473d858506630fb4b5d428d8b9618b473380eb1cc6025c0e8810b030600ac6ed8ddd014639ac81380b51cd21f643bf92271f2a43c4128803d065246441988e7d1cf6192c1f685d30b9a1a7436596bb11ea0b8c24a8587060a0c24146462d81d6398c08586730b9617642ea8e7d1cf614d4739869b014639ac155862d267d1a6e23682cf0106067c73090b30d274d0473446738396080c316c0b50ec915ee16580eb1cc6060c00a87351cde39e41d28213099a172c2bd45ab87e239b40758e630216060c10d8239043e08c473d8e671cd6005416592af1cde5a6c18e83a50426172c2678e750e6a39e4266857b9fbe03b2267d37106620ca436580151cde0e94165969b01d6398c29a83e31ce60f3c3da8fdd0af5132e01580eb1cc6060c085844f012e18ac733832307020f2405a87b509961cfc82687a30f2e1d4cb748357036e06cc73483090b0e0b141c38141008601d415682bb1cd639f41268fe7284a17bc95285cb0bce193c73d8e7307da0ea41e7438782da1d243cc9163070d132e0758e63030600ac07680e7099a00048f18e7900ea068415682bb1cd639f405190cc816b03ac7318097089e042c0c18ddb1bba3f743aa879501da039c82181b703660d5c26684cf0996002405a91e30b0e056c1be8e79260a05b4739874d0e9e14d441b87051cf617342d5869b07da20f2315c3230396087c15b81ff0acf1d948388fdd20c2105600080e687e30c8c0758e6303060d9c73381cb043e0adc89981fe86cf0d9cb5943ab812a0ab419181d10216060c13e829d21ae09943be87790efe41343c98fe50eaa410c1ab8383036e06cc18491630ab645ba1b3c38103a203841b3954907560ef61288ec687570eb4075838103a239ec2e2823907ce16bc541824d07450d9e07592af074503ae0758e7b03c6329473683671ce20ef412483ab002a39bcb2f83e70b92436460a83bb8646397a1d5c01503c60ef410483671ce20eec0758e7b049239941d58e75049a39ac73783a507e2397c0cb910887e3078c1de82491cca39bc1b38e71074a03ac73d83e707760eac73a8209020a39e422d8ca51cda064c18e824d1cd60ab426683cd22621ed21dec0eb1cf60eec9b98e770dd60d9c738801503c6004cb2f8ac91856509456785cf1cf90d9e1b383bb81d639ec11c932c86cf078c0758e7b01420d9c0cb80151cde0eec735824d057e42d49b990cb08d239dc22184312bf90eee05080eb03c60d9c1de8015194a39b420a83f10775105673d8e7d0d2e0ab4737844b08de118c2348e791cea39cc221843103260fe402388a727690fc60f181970142020c10490d8877b0b34b2643bb86ce04a498e436783c6329473680eb1cf6397c1b38e790ce611bc73b83bb06460fc21ddc1e30142066c04182a7194a39b43c78fe5031e0c8c1c4436783c632947368e5f031e0d9c73e82bb077610543c783230f390eee72f8367077a172c0f18ca51cda158c0c793731cee131c1dd85670ffe4834243456783c6489c73483671cfa117c0758e7b1002159c23184691cea39cc34a8eee8acf20043d181e3244e39a402283671cfa117c6528e6d0576063c01380eb1cf6028485a82151cd60c7434b92910cfe099c93d84879f6639d21b3c1e306ce1cfc3cb957b082b078c6528e6d01d639ec1268e6b06461e7c73b83f1822641121dec1e3194a39b472f818f01d639ec73e82bb08be0ef41268e6b06461a5c1c487a50d010ef673e845f03c6329473682bb0ac6397c0c780eb1cf64dcc73b84c707760ef42318e750d2a20d21dec1e301d639ec05090b52b3a)) (q (ReplayFast.packedGroup 6 0x1f47328263075609fc1918e691cbe3e5413a81a50b96179c31f8e792b9639f23e4c7ad0e6e0d9c088802f00fa03ac12882491cc639ec732870f1cfa1f247348f991ce200ac41a8e6d21ae09f413a864d1ce6011c22a9528906b05fc0d1819f034e397c8f193011cf11eb61b38111005e1c543bc857b1c1603ac12682491cc639ac73287ad1f2a39a43e4c2a904fe43523d6c02f0222094473d824d1cd603ac73180950e1e39f403e85cb0be217bc73887a510de0b8caef8e6d04fa39a40d1819f034e09d43278e5f1cc239e431f8e73099a38ea3d2c07f00ee1a7438b470f855e1e922bdc1110af639ec127824b1cd6399404895e88af704440178835263600dc73183f5032e39c472f85f100c639f21b3c111041a0d9c705857b048e092c7358e7b01221c3c38a95f1080e1eb2387c367022215ec70582471cd60c740bf8fe50e6e1c3c6918e6c8af70d9c7058111041a0c740178e650f9239ac1278e7b106a1c5439b870f0af520d6018803701261eb61fa8e751f6639c22bdc367022239943e48e6b049e39ec705831d005e1cdc40f8e630f5a4c6c72f871b01ee03c43ca90450af5207e0cb81951cbe410c73047c986ce382c18e802f02fe024401887151fca1cdc38783ab1cd91c3e0cc81a3033e398c3e48e5e875702441569613070609f413f881e86cf0444106831d02fe03ac126824906ce398c7328e5f00c639f41d5873f208603b473084c3033e480c73683f11ce10eae08880631cfa39ac732820d063a00bc3d1870d0e1e39b41d5914b2686207e734835d26dd1c3e03f90f68af714bc73b4367822203acaf9411182220d9c705883701e201dc01f43678222065c731811b0222065c731808f005e01f4018871b0f2a0844088802f063a03c41ac94f906ad04461b3883d02210d9e03b870f0af60d9a387ce7b106e0c740758e6311ea39f472f802f02fe1cf47358095055e1a5c085881f01da0b84386873e86cf20dc47a8e7d1cbe01f43878e7106ce172c109470f80fa131e2f482128223397c017817f1c16292c387808f106a39dc26381111fba4ab247ace5f005e329447a810f1c1523d672f80eb0216398a387ce63033239b40ca8e61005e01f41088ca5063a39f4821870f0e7d20d6705802f021220d46528e7c906b382c3ce8109005e20f4047817f106a00c40009224906b292c012802f02fe023c41e909f2046398415d819f1cd9131e705802f1cee29d42638e790342066c7308e63011e20f484f481f89861a6c73884cd1cf2069c736874187e24cb234dc07f07b100be10d869b005e004c7328239077a39ea34dc1030d36382c0098e65047208c4b438e7a8d3723d410d87410d36382c087802e8e83086c41b469b8d36172c10d80770e82179c2f48e7d1ce20d9c2bdc103007d0d9e22e80151cde0c740758e63103e39d40098e650af60d9c736481f88ba0e9404b83e3106a0f3c73687b5033e069c7ee91e321f239e23a0c0e11cf61cf411fc23f1cd51a6e10d807d04250e5e22e8e7c805f01f47058ec71cf600bc90d869a805f3b1c73d8e0b0b96179c2f48e7d1ce211740178e5f032e398c04791452dce39ba017cec71cf6179c73e85e91ce211747058837005e39e40d3819b103e398a017ce71099a39f42e5817f063a03b43a087b9072e0f54017800500121e0415d83951cd93b1e1218e0a994b01f410985e71cf655ec7388ca51d8e382c1fa88c89fbf06940d3819b1cbe1eb47314ec79cf600540098c2b2cbe234a652ce7b00fa084418e817f01e2397c65284cd1cf2069c0d0819b1cda398473190430f5a1cfc39e87a31a4639aa652c07d042203c472f8e7b063a05fc0768fdd0e36329470583f5006d329603e821101e21cf4ad94c15832e047c7314acf8ade1ff43da4a759cee47cc08e81971cc5292e08d8e63032e24a60878e5e91eb397c0cb88a78236398a3cec45d08be116473887279cf2589c7394397899a0f4a031c21b00c606640cf81a71cc6398473c8397008604242168e0a80c7086c0bf8e6d0576018c0758251049a398c73d8e6b0d2e025419182e10f3a1de2031ce6d0436382c39380430002018c73081951cc60424018872b8e2a1cdc89f47279c16043c7058e6d0e4e398c0cd8e7908be0aec10d802702fe01fc03b902301261c5a393ce0b1cda0aec0bf808f0f5a39ec127824b1cd63994af4832321b90e5e0cf81a71cc239e40218397085b117c128824d1cf639ac1578697012a1cac9464397834e39e422f819f1cc2478c0bf807d1c16023c39382af072e10b241ec31d106f01f4108481f9c16207c34d483582fe0aec22e8825099a39e40d08e6123c6010c3c04825a5c2413c02280051cd20f542e59226903f1eb473d8e0b011e01f494c921b1ce2172c2f38e7d08ba1ffe8a287d9804239ba3d6ce0b048639b419187ad1cfa382c047817f213e00c4730871503421cdc73c96750986133475b8e708f93416473047c59c16090473682ad011e1e7c732961304fa09fc7348f991f2a09d473885cb0c9a453c73947ad9c160e5c1218e6d064639b4047817f0f591eae14b82f08f4b1a5c170479f83564d1c1d1439780fe01dc7058067056a0aec1578e691cda39ac93681a3033e069c7318e5f23c639e408483971cca08ec01887150e6e217c98184c32dc90e5e9a383971e191c9e02187268f2f0ae42258680839b) (q (ReplayFast.packedGroup 6 0x16042c28e771cc6138c0758e711c160fbcacd47978ba20ae411782010ed21e9c3cb4ec7815612423d8c02700521ec472f4e3b88a6117473a8d23a19639c2428c1090306478cb7790888167086c017824f1cf638ec17790b48013063c38c8027012e5ba473487150f5e03840178001001202cc40582b7055a399c7358d231c16214491392231f2a086c1278e651cf638ec18e90b5070e029c7314e3b88e2192c73843878e361e543aa87151fca063c084868b06ae06dc2ad8309070d21462e585f110a239c2691c24d244e57642f3873c994b063c01380970212135c38a87190f5e1cdc07380010012305473e957b1ce2113c42896e90b96309e9138e6889af025c01983ef080e10147388e7b1cee4dc42f484d707b9305622982bb20c1225e0148045012e08ac19090c120e24844b748e79030a063c7318e5f2116225c87d8e7680c70af40314ac3844e565253ac5cb0bb2399c1279226949b03ac7318e770b1223d4735818708a2025c5268fd32642172c2f88e7b1cce100c45192a8949b11c47398a4d1cce17c41ed4a4d808e114404b92a91497172c1ed48f588e200bc41ec2c32dd9105673381cb1ce24a743b487b9107a105473c84c5099a5b2a20ace671ce2072c94e87651fba41c422e82b9020600a40758e63044639d404b88671cee04b42b68e5f20c20c9420a4867802a411a41ed67d2d6520de0558259007e00bc41a8e7d002a39bc0098e65077a399c0e5883721ca39c241bc2231cf25a14561929d1cee1da409687b91cbe1334b3e4835858641d240fd6e91cd11f26047811d00651d0673680970736398c0c390390ba50ad615f824f05e2113c235869b1ce642a43db88010e8239a415a86410d051d062358e7321521ee438f83ef012e0a5c3a08e648d37172c34d93111ccd1eb612782128e8308dc01a469b805e176473e84730586020a2bdc02f01d6398c29a8e7308d642d4b768e670586176473e43bb802608c47324223814a3f020f1c2cb074503ce23780eb1cc600bc90f83d90986136c2758e771cbe03cc73385f10bd239f473d836703c639d405295bf0445078e22981e286cf00bc15382af06cd088e73d802f014a0054009959d216a30acb2f8a4c83c7060c01380970b121a5420180e9091103ce90f80eb1cc603cc73a81e3077639ec2f28e7d05725a1411143bb83c603cc73a846f01d6398c017819904460a9c1558367adda39aa111d21f0b9611bc1ec84c309d6397c0c181a51cda025c97492151cd243f473041e381e639d40758e6308de0f642758e5f0306130c90f85cb00e6114c73e93211cf606641928c26834b0c9c99596008333088c99640f381d6398c23783d909d6397c0c184c3243e172c01780a500ea39f4b4e8e6d064e020c07682c90e7e39a4817928a80eb03ac7318e5f03064d52035d3211cf500be3d28e7500d6113473984511cf203cc738802f2c4e39da017c02f1cce1e9473a806b08a239e40d38e6d034a397c193819b1cc606848f180970b120434840406b8f4a39d404b81991cc601ac73681a31cbe042c0d38e790b0a067c8f1802f1cce0c94840406b8f4a39d404b83bb00d6066473180f31ce200bc733802902fe01fc15b80750eaa078c72f81a51cf216140db836709c60f621b3cc151ced078e0178e670f4a39d404b82b701e639c407784c30d3501ae3d28e75012e03cc738802f1cce01fc021806b1cc206740cf8e5f1cda03bc26183d883331e9473a8097005e399c0bf81e3032e06647058e5f277239b204bc093012e0d9a1ddc5cb01e650b473840f3805e399c1dd8e5f034639b415b87a51cea065c731809701e6382c1f7844f0c5a17642bd8e7c8c5b08ac953457b80fe01f4b7040f3805e399c01487a51cea0eec72f81971cc6025c227819d1cc2010c0bf81a31cda0adc83090710f6603cc096862d063a005407e8e6f09860f8c88840f38f4a39d41dd8e5f032e398c0d28e790b0a39dc2bd83eb098a249c0798cbc8af739dc1dd8c151cbd0eee3d28e75089e00bc733802902fe0eec73180970af6133473c81a7034239b473091e3056e0c9c02190610f0241c408181091c1618b60178e6700ee004c01f8e6504364ca22bdc57b1cda1e9473a83bb1cc6113c04b91f51c1600bc73380131cca087c192862c8af71e9473a83bb1cc6113c04b91f50e82382a1ddc7a51cea113c0178e6703c606540cd81991c16398473c8e6d01261334433411188b639c422f864880c70a5c892402f805e018c73180eb032e24a47054063805e04440d580631c1609340858e5f03460e8a031c11b005f04443d68737005e39ac127824d1cf6382c0318fdf0af639b473c871b0eaa0eec73185d31cea1e9603f807709210eee0cb83bb103d00be0178681812a02441b3ce6301d6382a031c7ad0e6e0d9c08881a3106a397c738806323da39f2017c7ad0e6e00bc3be87190af6382c3d286811ce11e9607582d3106a0e8a340c11104a239ec3d687c106ce1f242e585f10f4a39f40318e5f034a39e422f82af0d011f2603e8218805f0b4c1b38111005e1f2441b8e71107a399413185e91f2a39a415490a0907b092c8f68e7b0e1e39f241bc7c91c1615ec38c80250f5a1cdc1b38111005e05fc03e88351cda0ab416d88370496086473d85cb1fbe39e422d9061000a431241bc27d055a382c16987ad0f823f941b3811102fe) (ReplayFast.packedGroup 6 0xaa4022811b05661a041978e5f20ae00c4225831d005e1c5438d87370eaa03b40db84c30ad25b6a3d6ce6b047a046c159831d0d0200bc1758e6d065e397c0188715071a1cdc42880e68b0f486c73d42eb83560e041d140b3814e398c08d80a71cc602ac73a802d010a0bac10b8f950436093c0598e69006239ec73e96d30e3e101c2c38e5f0fba21c41c3d02d1cf10bae03c82eb0f5a39ea175c0ab1cea029c73182b3063a488c7328025010a00bc11d840700721c5438d87191fca1d543ca82eb1cbe0cbc73690450ba641bc73b8e79182a423473e96dd01665ba461342eb810a02ac73a84072446399411d80390e2a1cdc0538e63063a5b4c8218e691cc20e1c9138e6d05d6474a494d70d1cd121ae735824110d61c6c3ca80790242086418e904490d702143e48e65244639ac09095f088330fcc03c8e7b243639943e487150f5e0fcc03c8e7b243639943e4871d0e1a1c543d487371fca41cc0888e75089e00b403d892910d639ac119841892530fcc03c8e7b243639943e4871b0eaa1c5483981111cea0214acd8e7312524c640538e63023a162453ac2b3036d24a6732807b00f239ac34693412d791f2604287c9006a398c11980a71cd521ae16684fb005e130c26484c51cbe39e407d8473240e04fa41ac71915851f163408649ad76122473d86990c911e7e72f818f216101d603a8e668ebb168c2e341118e7a39ac73d846708ee00bca6c91f1014a398c705879f1cce1d743e28e5f022220d40c38e7909be5b7a41ac31d055608f408d86810cde376c6ee931b21121c6c38e87550f2a1c340db835705b60b842ad837d0cce48e2088ce6b1cc6382c73387c51cbe0aac11e802502361a04017902d020239e426184e30222061c73896af2172172c1f4863b0c6639bc411c5bf04b51f1619288588ebb119ca6c847723e20294705879f1cce39ac11e802f1cee04fc3e28e690eba430489a831d2e1d1f16a6c80a51cee119c705879f1cce39ac11e80790d22172c2f28e7107e64d3c22a8e730c9a477a3cfc0790bce1a423aec22505561a0483890410efa1c5416d827f1cca004c705812100720fcc3a3d3211ce11d1684e8e0a8e7b119c7634739863a18a619796be8af300bc26184c501f604ac73b448592521a0473580971cea00bc01681a5219639c424283f50f721c7c98f45718d0239ac04783a11cc5069670586811cd6025c73a808501020b0c15f82bd1cfa399c73485d1045e418c3b487b9034a39c42be83a9074a123c739448d887a12320d2ce0b0d0239ac15f8e67045e0b0c73e85d1057a39a483190410e2a1d943fe87a1058239b40478e63034a135c081812b1cee102401b44d7805e03ec07c84c309d60c7473c92910ae21d8c1ae85330e71069672f86811cd60afc733822f058639f42e882c11cda025c73a8065021e06942618fae890b00bc04280971cea1a0473588351cfa432c0418e7108c215f41d48e72828b0afc108832f1cbe043c0a28e710426172c01783a5090a39f471d9145011e413a242c5cb005e179c73d8485029239d2242c097089e1d720a2c2bf04220cbc72f832904260c742e5802f2af6131c2f68e7d1cf61cf471d96811c16432c08782431cea025c20384d7213e1c7438f8e6110461f7489d8629090a39dc2d4842b028a39bc21884690a8a108a0a2c4b5078d041608285791cd104163a2873708b219bc20887471cd6093caec9227063a0cbc8a381051cbe02140a247478596011c1698681020a486c7ca832f0f62397c40581891cc21a0e15291d2820b0b2c3d78047005e172c2f48e7100560ea41ea880b079e130cb8c8e5f10ca060c73c8e632d12041473a457985961f0483984590c8215e41348e650d06486a2bcc4590c821f0473585790d07172c3414579849e210a199c3a908b21ebc1e785d91cce172cacd84c300561ea402383331cd221ac32085330af24c44735473982b239822bcd073005e1a04134880b1cca064c90d8e79010215e2199c3a908b21ebc1e785d91cce172cacd84c30056011c53a92271cd65a3410d86811cea202cb8b83331cc515f61fa91da866711dc8f887a90f5e00bc0c781931cbe39e484584651cee56741f98e692b3621ac261833286bf00bcace8e690e2a1f0404190b5059a39ac73e869708b23bba0a4c0ab106901a6017806905861cea034ce631c1639ac88b8e67223239b4034831d1cc6382c8888071089600bc2bf857d224a130c29991e31cc259d439c873f0e8e1e8c386814906be0d74734827304fa08f486b40699c164444084806900e61f143cf8e7b1cca179cb098f952d99449622593171ce6115473885f10d2144667318e0b222e399c2259119262e39cc22a8e710be243da88cc02f089615fc261810900d2478c42f8fdd0e3608f4018511780d201c40399028a2230b341678e6725e239b2884c10f007143f62399374a1cb11acb2450ddad86398a86cc5d92d564332867c191205143368ab95cf07a943162318e74a18708ac73350bf864a399a859c0eb01e6043473150a18d0257c4832d5a31cf53e5e11791371f2d41762f683daa0a708ac705504f8736398a823c02f045208bc73596ed1c1540e62a484288be713ac90145ed8bda17cc36550358e1a1c3a813c0eb049a029401e8e631cd639d4085869d07da24ba2f5c5eb2a7d3f8615c8e7d005e119c85f4fdf8986)))) (q (q (ReplayFast.packedGroup 6 0x60c1558029007e39ec34e86810436000c0368e7720d21134228872680db000c0758e6303060aac014803f1cf61a7434084031f7a42cc73c4003808e39cc0218e61008a39a403680eb1cc6060c15586811fa23f4c26185cb000603bc18e90771cd900fe0758e63023e397c013818300ea39d404b803f0436096412882571cd6399c732810b0faa0c9499f876520e240bc7ee87550efa039c2bd82e1000211e4397403f816a39f43a380eb1cc6047c72f810b023e397c0758e6300ea39d401f84cd1cf2130c05a8e7d0a6a39cc236802f0afd00fe0758e63023e397c03a8e75012e00fc73587d5089e060c07496d71c6d03a601f8e6b0faa047c72f80751cea113c0758e630306025c97080b51cfa14d4739846d008a001473483d5059219342e5868c816b00fc73587d500ea39d404b80eb1cc6047c72f8183004e114c34c81b31ce202d473b810d2b86132407440b59ce201d473a80b51cce5aac39041b380ea39d4229803f1cd61f5404b80eb1cc6047c72f8183004e042c0798e790b0a15ec3ab87510e1a202c87880450002089473490811cce0c74aec403f81d6398c03a8e75012e047c72f8183004e028c0d98e7d08a6004c01f810b1cca04e41de8e712dea399c19282b90ace4cfa1dec0751cea047c72f83c9016a16ac20a41b380ea39d40758e63005e23d42628e710a6a39ca03ac6930c02044473e811f1cbe03ac73180a50216088c73c845f002639940c18027005e1a043ea81b300ea09447338325267e18ac8388e6d2d5a418203ac601022239f408f8e5f01d6398c0858faf2dea01d20d9c7d50d0218040888e7d023e397c0758e630216088c73c845f030639c4266801525c239bcb3e83a51cce0f5412885cb104a0c7410a411f8c020ef426181b31cea004c0888e651cfa047c73b812d09c64ac4aed80151ce239ac1288e6f2d72399a08fc601036639d40888e7d077a088c73c845f099e130c0758e63023e160c41b8e6b0af61d443fd856e8d2720dc735457b8d0206da267c0eb1cc6061c1f8c2231cf106ce1de80eb1cc606cc0c38e7909d639c429a90a71ce506ce1de802f036639ac00a80a307e213142678e7d1cf2137c23584eb1cee567c99643f1877a03ac7318e730a6a39c427183f11ced133e0d98e6b002a39bc12c821d077a133c2718e772dea0fdc54096851ccd133e22880151cde08741de84c31ce20f8c1d28acf07991316236883c877b00bc07d812d1cee133c3498e711cea08741f583bd1cf2131465e43bd805e040407d86931cea03ac2678e711cc614d47398833036639ac1de8e67002a39bc0518097207a15ec235828d2d0a5bb415391569067398c0c38181106639e2349c4cf025a39dc30081111cfa004c7328015077a3f1a267c12d1cee040c0758e6301e63f4473c818707e23ebc73a43f19ce611dc0d98e6b04b20054737844323ee5bdcb7c41b3843a1f5416980eb1cc6025c01781b31ce20eec08180f3036e39e43a8845107e23f440808e7324261ec41d143f181d6398c08181b70ea21fec07991391cf10eee7318097005e03ec27184eb1cee39e408f845110f221dc81b41b383665aca10ec0eb1cc616142c491131cf106ce227802b0faa03ac04b802f07c60e940d9812d002603ec07c8e6509860c741e687b70f6640bc8308231267e220caf98e6683670f8c0758e630a6a39cc227802b0faa025c73b8589023e06cc0db8e670ea61d4411296a91016574473e80450b961a4a0d9c0eb1cc639dc2c483e304a20eec54040b5879208740968e5f03661ecc05a8e6b07761c82146c44f07c643ba05ac44f002a004c9578e6f1cca0c741f183a50b5602d41e741b3843a04b472f828d01d6398c29a8e73005600bc7f681b31cd65bb400992af23b239942e583f1099e39b20d9c75301d6398c0968e5f0306040c227802b012e0abcb6a906103661614021815b2db239e210ec28d01d6398c29a8e73089e4ac401f8015043a39ac03c807b1cde1edc3d982af0d320f8c10988010fae43242e596968e4339c48588e672d4e17647328721253d42c60758e630d320abc227802b012e0a34878877d0e1a1ecc10e812d1cbe060c443872e843b113c01f801500f239bc1f183a50426172c1e7418b9ce2399c10e8e650396062c73e929d0e4341c43be90f0843b0aac015809708965a9c73e846d08e639cc73c80472d1208744058715006a5a9210ec1870322398c72f80eb0af2382c390959a83170aac169846d1ce611cc73c9689008e025c225802f043a382c0c5905f2143061c731509d9cd611a4739804708de39e42388e7d0d020864109821b046a422c70580eb1cc610b4af98e5ea117101c84542358322064c11a508b808e0abc225905e898f411473c8451012e488c7328eef08e239f42638e7b080e08ec34a80350e2a1c7c39b87dd0912160473b83dd0986138c72f819104320c74b8344c7849e131a822c46f1dde475473b840508de00940178e6b07c213ac72f91f321421c647f6808310d641927f6c09705960b141668e6d1cd239f40c7804518293bbe01780b321690bae08d82b3011e0c74012802f05d639ac15f96eb1c763bbc73e8e7520863fb4227844d08a239dc7388e731cf217c426d95d6a087090c11b8e7b1cca179c9114eef815600bc22590b485d70b4c1754c2786ba452a428ce691cd621440d583a290a3) (q (ReplayFast.packedGroup 6 0x21c208fce67005200ac73e803f1cf600bc114811f0106119c0c58e74823f00fc73d8229005239c42ea802b1cfa03ac73182c9059e39a473690631fd221ba086c0291ce200fc73d80031cce17540158e7d01d600bc0868e6b0d3a39d42338083059e0e8a086c0291ce200ac73e803f1cf603ac731802f02920b0c2628e75010639cc04b844f07da11cc1d48e79079e16143d987d72da1000e0158e7d00065092014c029005643cc73e4075adfe397a014c03f1cf600ac73e88f51cd6172c2f88e67055608a4014877d20e23fba014c02b1cfa23d4735803f1cf617c47338229055600a40528e750d3a01d2014c02b1cfa23d47358471007e39ec0758e63005e020c15382cd05920b3c7338e691cda08a40e780290b960804838877d26864cb2014c0eb1cc600ac73e82cf1cda06141648e69008a23d4735803f1cf60b34733822900520a9c3408fb31cea1a74437877d0ef241c440590c108a20c9c73c85f31cbd00ae01f8e7b000600ac2e585cf1ce21744b798e6681e709fc16e40ef855e4182015c03f1cf600ac7388067802a39bc1f38003002a00fc73d80131cca597c11c8a8318562a12015c03f1cf600ac23184691cea39cc0338013002a39bc22191f71856597c1fc8ca080cf00ac01f8e7b08c639d434a8067000606648ec8e6680cf000c56684691ce6118c73a8003007e39ec00980152cbe110c8fb8c2b152900ae01f8e7b005608fc015803f1cf600bc05190b50332399a015c02f0056399c0338e6b014642d2033c02b1cce03ac73180671cf203bc7368185044639d4229803f1cf61a5c0018e75110e221481240ef807e39ec34b800301d6398c1658735042239d415987b108a603ba033c03f1cf61a5c1b3800301d6398c017845f030e019c73682cb0106084405287b11cea03be443902480cf117cb48886e805700fc73d80eb1cc600ac73c80ef1cda03cc735869700ce21ba079c02b1cf203ac731818708be0d9c01780a3217639a497480970e2d03be22f803f1cf603ac731802f04ee39ac16096ec805700fc73d836701d6398c017802b00e206140c08e6d1cc25a0433e402b807e39ec1b3802b1cd61a5c03a80678efa41c494f932c80570d9c01780a321765bb473482c11cda0c8483187650f421d843e1802f0ec60e2c730835d02b214cc2a18e7308b25ad44364003807e39ec017821b000639ac129824d1cca399c015806700ca025c73a81491cfa174494f87650f4203bc86582c11cda0c841c440ef8436000c73582531cca0934733802f007e39ec01580971cea052473e85d1253e1d943d0806500ce028c07580ef21765bb473482c11cda0c843b183831cc20d740be815081df39c410d80031cd6094c732824d1cce00bc01f8e7b0056025c73a81491cfa174494f87690f7211842328e731cf2486443284c31cbe105407d402b800639ac1298e65049a399c0e580a3043600fc73d80eb1cc600bc01596ed089603bc0378fe105720adc73a8e7d1cda23d4262847321d639c47398e7907da0ea42c283cf0f6a1edc3fe902f04060c74b62856e81df00fc73d802f000639ac01596ed08960934733821b01d6398c0778e7d029223d42398e751ce239e41f685d5030e5742077c03f1cf600bc0018e6b00565bb4225824d1cce00a41298e65043603ac73185d1253e41c40779061030e39e42b6846f10ce39da077ce7b1cce17443378047115639cc23485f88057000c735824d1cce086c01f8e7b01d6398c15382c305820af473e8e6d1cd217440c292e908a6117c1f88e748007004c0778e7d000639d4052802f0056118c04182d3043603ac73280f303c6399a079c03f1cf61a5c153868101d6398c2e881cb04023fac838827f0efa39a443782c71cd903be01f80031cea0294017802b08c6020c16982cd170103a661381508057000c73a8e710056029401f8e7b005e17542e78e671cfa0b3483a402b9ce203a472f80031cea029410d803f005e03bc0158045008e22ac7348e7308c2020cace82c90bf103be22d83f0805703ac73180ef1cda00ac0528681007e39eca9487790e1e536473e40ef814a00fc73d90e11cfa173c34b82af08ba5a4403a40e985a603ac1d180031cea0b4c01f8b81005e0294b56821b01d6398c1658735010639e4233842d1cf9000e10d80eb1cc6000c73380e91cbe060c08580f301de39c2079c03f1cf61a7434080eb1cc603cc0db87530eae413438695df10de0b8c3878e691cda09f473e8f9923a64a4c73040f381d6398c2c280f31cf103be0018e6701d6398c0748e5f0216060c1248e650d02086c01f8e7b2d26132c73e8e6d01de161473c90271f9903be1f6844f036e1d64b5d40e981d6398c0018e67007e39ec34e821b005e087407480f905660cbc73682ad10de0eec3c18e710fba113c19840e9843a03ac73180031cce0924732803f1cf61a74340821b020604b473b84030dd603a473895c30fae1f6c3c988210e1a0d6c31781df05c503a601f8e7b1cee100c0758e6301e639e42288187149a228c45090251cf9000e01f8e7b0d3a086c0758e63005e0aac0018e5f043a01b473880750f061f748688e7708065aec4388e7909d6040481e80fa816b138c07d40758d020b82036c2ab089e0fb42ea96bb0fae1ecc838910a80070aac340821b007e39ec0758e630306000c738844f07da57fa001c0eb1cc6) (ReplayFast.packedGroup 6 0xbc04184671cfa40d4b47402b80521a0416980031c160094017802b1cf6090434e84070106112c04b909d1ce25a4c73e847308da086473c8e73046a011c05a8e5f065e55dc73640b5899a566c3dc871f00d9025e0018e0b1cf6101c014869d04821a0401780b51ce217c4237846907ae39f473c8e73151208340808097211502d62e580031c1600a434e82410d025a4c73e846d0d0a39cc85487b70e1a585c1718e6904fa3fe2015c0290006382c0158e71016a172c2f38e7d01e608f4001806d1c1503ce34c844f0006382c1f786810e2a1c7c3d787dd050102d6109802b1ce200a4169921b1cca000c705823300da1c7438696cf0b9a39f201fc2a901e500ae01486810006382c012802f0bd24a648228e651cf208cc228802b1cfa0abc34c821901d608d473b8fd31ce6011c82b811f204500ae01790e88053000c7058e6b005239ec01f812d1cea00ac73382bf0bd2131a04bc1911cbd00ae0018e0b045604b473a8e6b0056000c705802f012e399405a8e6920c6410438a819901060b0c1608e7d1cda114c44b4199856201140968e751cd600fc0018e0b004a112c23788970e8239e205ac0b5029239aa04bc12d1cea39ac01f802b0006382c0178096816b04b473a8e6b007e00ac0148e7b0006382c017821b04aa093c7328e67012f025c38a90412e264a7c7348e7d08e242ea04bc0031c16025c017944b21361014081810f016a39da096ce6b1f6e00fe01f8491007e00bc09690bb1cd104b60968e731ce239d401f802f033242d473341998056000c70590a90f6e40bc1159062825b39d401f802f216a399c738802b025a39f40cc937b1cd1066622780031c160fbc04b82b10c590606838928a82930af43d5412d8006382c15c822b0006382c04b96a080c7000c829403f805200ac738803f0102018c17880031c160e84731839d046e08ac7368e651cce0a5c9a382eb1cd1018e0158e710006382c0318e75012e0fbc096846d1ce642a43dc871f00720e84453412d9ce2000c70580631cea04b4739846b1cf201b41d0871b1cc61d542e9412d889639c401580031c16018c73a83ef012e1c8c3838e7d253a399c0148e7b08220ad423a4063805200ac01f844b010239ec01781110e76118473e82f11cf239cc13e81491cce04b473280631cd21904426414982921c547f287af1fce21940c08e5e825b4a7c986812c82930ea40018e0b02920f543da8fdd0f423f9c18e82352e12060611a8739065e0aec73641498006382c2668e5f0af24c6c731412d84fa072c0f080a38b5218f201fc0811cf6000c705802f043609541278e651cce00fc73e929f0ed241043dc87152636398c0368e750e76118473c8e7310ca48642bc8e5e80db0fbca25403f8006382c017811108e639d473c809723de0fbcb62831d007d00ae015806d1ce100ae2e584870006382c0148e7b0146086c0158e670b96025c525844b08de11a42388e791ce639f415c812d1cde0f748a18149080a39dc27190cf1cbd052602380970006382c017944b20be1c540c8818d03261ebc72f8e611cda13b42748fdf09c605641b484bb24c21b2c21585bd078d04b623b83fb086243d41d3944b0ce21c543d4841680db00a40158e6701460b9c0368e750006382c73d82551cca086c1f7869b289639e438a871b20821d54abc85d321b9047e08180b5816a397a086d7111cc503ae2028581223e512a051c0290b9618ec73d406d805e044473e85d91a4500ae2e580291cf6093c15f9223244e0a8c17840298006382c01780290b9600ac0368e671dde028c73885cf1cfa052407540a3857e000c70584c7218901b6014802f0ba2175473e8e71058643a201fd0312c8d00a60018e0b048600a473e86010006382c017803f0146399c2fc82b900da42ec0418e69034a0b0402290631cda1d9483890410f421ff438a810d0072040c26b8e5f23e6063c193879d1f2d04360018e0b081239dc9b0879d242239e2051c03f005239f40018e0b005e42d422580a31ce20fd408f8e7508c2119418c8e731cf20ea42be87b90e3e04b40868037090a040c07c412d8006382c1d4857d0f6a1e8402383f5063a08d482f86290909047e04b810c8147112c237846907ae39e473980470006382c15f802f219639d42038695012e0094a25871f0e321f7443884891cc6160473b852f0256397c0c88c152d8500fe0018e0b005e028c7338eef057e00fc0868e712196131c73a410d8006382c8a78e7308c203ae3258e74814700a473e80031c1600bc15c806d010606941ed8e7108ba019a036c2b90006382c0178081089600fc0338e71219611bc2348e751cf239cc34a84072d2a1e5c0c68193039e39847368e6906d63c340e58e6480cf0fd4953403f800615c47054029805e0b0c01480828057000c705822f0476399c9118e64805300bc0a48e750006382c2368e7308e239c485487b90e3e1edc81787b3008e11cc73c844b080e025c0148e67208600d2014c0031c1600bc11792110e9200e4736831d2e22413a001c0030b9600a4738803f00ce39ea001c0291ce200fc73d80eb1cc6000c73385d5005601e403d8085014602948238e6b1cea01b4155844f07da087496995d0805700a4738803f1cf6000c73385d5005639f40758e63005e043408f8e6b02920b0c2628e75010639cc22783ed08e60ea473c83cf1f7e))) (q (ReplayFast.packedGroup 6 0xa403d83d880cf47c409f40298006382c017802900ce39c40718e75031601d423784711cf239f40c381911cc6397c0d980970ce639dc20285812a39025e0c580671ce201d42378e790322025c72f41b38316019c738807508de39e40c88e5f0006382c0178103024203ec2718e7680eb01d403396e480eb038c73a80671ce2000c70580290056399c1138681005e01d473691e71cd206cc2e5906320821c540e584e31cee048487d41cb8006382c014802b1cce089c0718e75005e019c73880751cda479c73481b30b96418c8208715025a39bc0c58e5f032239e426d8221010506ce03381a587b639c204bc0e31cea025c0338e710056399c01480031c16138c2758e771cf210142c088350fae1f1203ac18b00ce39c40c7819300e9062e0c58e6901c639d40338e71005200bc0d283db23ce020c1ec8e6d059241aa0d2c0290056399c15586810006382c012809700ce39c42348e73008e1cc43d3822701c639d42388e7d0d32419c13e8081031639a433f863f04e9062e0718e75012e019c73880290056399c15580031c16089c340802525d248742e588011fa643cc7398e7d0c82441a096c3fb2895047e0c18e6281c7019c7db8e70816b000c0908e0a812f025c08f8e74812f038c73c80290056399c15586810006382c1138097016a1e7c73684531f9a39f208fc02f023e39f422c8e732e2a414208fc0e31cf200a40158e6705561a040018e0b044e025c05a879f1f9a39b2071c0290056399c15586810006382c1138097016a1e7c736802f08a2117c22b8e751cfa39cc1679050816b112c05a8e7908a21c5a05ac06726c239c204bc0671ce2000c70580290056399c113802f012e03e407d831d09c613ac73b8e7908a2117c22b8e751cfa39cc088905108120b2473480b52181025e0338e710006382c014802b1cce089c340802f02065b7408084e309d639dc73c845108be115c73a8e7d1ce6044482884092be2438416487151cda44547344067805e019c038812d0316130c07d96dd0201019e0158e67012e39d40cc80290556000c70582270d0200bc95383f31cee0694033831d01c6397c08080f909be04ac8508e7881c7019c01590be80cf069404b8e750006382c01486810056399c15582270332019c0888e7d254e0fa473781b301c655d473984610919038e081802f0986038c08f41b38056399c04b8e750332000c7058029044e0aac10290410e2a1a0401841a58056399c04b8e75033200a415580031c16089c340802f025a062c261810101f60c74081934c833317640cc418b834a115422d8e73031639e20d2c0971cea00a40158e670556000c70582270d02433486c81998baa044473e418b812e39d423280031c1600bc828818b07d2123a0c5c0971cea00a40158e670556000c70582270d024dac73e81110592175473480b520c504b6014802b1cce000c3a24097879200a40158e670006382c113802f2d46062c73e809726c639a204bc02b1cce000c7058029044e0aac227868107de4a9c2e596a31cfa0f240c580971cda0b3c09681992246397a0ccc1911f9239e2096c02b1cce011422780031c160fbc01482ab044e1a0482f40978056399c0e78096823f03ec72f40978006382c1f780290056399c1558227012e07fc05ad0410e2a2b0a04bc02b0642399a015c0031c1600a401582cd1cfa025c73a80b51ce208f4079c003023e382a05ac02b0102568c01582cd1cfa00a404b8e750d320b1473482a70d02000c7058e7b0482101c54480f3041639947e980b4823f01b438e870d21e104168228e7881e708cc13f90990069025e01582c51cd20b3473e80290d02000c70580971cf6090434b80f31cca1dbc01f863f0c821df473987192bca452473740f3805200ac1668e7d012e39ec34b80031c16090405a80f3004239bc2008a8881e7000c7058241059a39f4340820b1fa639c438783f50e1a5a3a05ac0290006382c01580811ce60d7c8a487d8812f025c73885e91f65025e01582c51cd201141658e6d059a39f415380290d02000c705802508ba02d404b8e732bca3ec431f929500421cbc732877104d1025e01582c51cd20b3473e8641016a00a434082d3012e0084af040b580560b3473e82cb1cda0b1473482a700521a040018e0b1cde0fa407980b51ce60ccc38a823d006903ce34080031c16086c12580351cca1c7413f930a816b02d410a80031c1639bc1f4802b059a39f422e82c51cd201141658e6d054e00a41758e63047a1a040018e0b20be08d494a8fb51cf102d601582cd1cfa1174162808100521a040018e0b0b96178c10580b51ce6123473783a507d2025c8a640b59cfa39a416980031c1610443208659012e2a1c1f48e6f0042399414e827f149d025e001823d1c1500ae01480031c1600bc0158e7520a239cc05a8e71047a025a05ac02b1cea00bc8634097805639d4aee802b1cea00a40018e0b005e025c1fa83f3022239dc73e80b5046a061c0c88e631cbe04ac07c40b5855e0ea422a80470d02000c7058025005e418439787b30f4602d443283d51cbe1ce4b6240b5855e1a0402380031c16009439887c722aa1de415782e10ce2122c2158416812f1154023802b1cea00a434080031c16025c73d81111cfa0abc82f80031c1600bc11a8193032239b472f810501f21c540818038812f00a434080031c16) (q (ReplayFast.packedGroup 6 0x2b401a87150e6e4a2426183d91ce243e48728e78806b000c70582330052021403d80352d9201b204bc0e7206657a203ac0051cbe00a40018e0b014e02cc731820d021204d411b88728067019c000831d000a397c0c78029010a000c70580751cd602ac0538e751cc60fec0849225006501d603380431cc2000418e80051cbe063c01480031c1600bc03a91f11cc6042407390830e7e056c3d180e880eb0c740028e5f0006382c03a8737021e039a03ac0031c161c5411e812c80cf0c740028e5f031e00a404280031c16009440590610ea2413403380051cbe063c01480850006382c012802f1cea47c40558e631cd641648478e612de241b2033c0051cbe063c0018e0b00ce415c735406d9ce2101c8324067805202140018e0b004a001472f818f20c2413418e802f014e02cc731820d021241646528e6106025bbc0a3400780ce202c83087810e2a41c40038033040e0fbc2e581a480cf00a40558e75000a397c04280031c16000407380211fba39bc38d9572801700140fd8336800b00a40018e0b000a029c731811b00da399c0018e0b045601b4733800b2082019c18e90c11cd200a400282ed2a2a01b47338067063a002c7f28029000a029c731835d071a39b40c2959080db01d403380f5063a002c7f28029000a029c73180031c1602cc197832d05660834736806d06ba0e0c15d8e7d0be217ac2f390431ce21364af588c880db000c7058029000a029c7318067065e39b41758e6905da5452033c06700da399a033c02f01f200a400280a700ea000c033800b0f5e00a400280a71cc602ac73a8075098602140018e0b07de113c90b959b07a639f473985cb268239a415890b9030e0e1a036c02f01f200a403c82110052000c70580050166172c0558e75014e01d4261821b23de019e09f84e31ce1002e0148005014e398c0558e7500ea02140018e0b005e1c540058e6700ce39dc2718e7107de01b47f39711043600e2036c029000a02ac73a80a71cc601d40338e7709be39e42c2800b1cce1d4404280031c16046c53a40678052000c70580050e2a029c73180ab1cea0214202811d0f9255cc3ec8e6480171c540018e0b045600a400280a71cc602ac73a8075010a000c705800b1cee138c73883ef023600e2005c405023a00e2002c075000a39c42718e771cd6019c73380031c16089c014808500da101473a91f10016398c3aa811d255901b603a80051ce213ac73c84e31cee000c7058e6b00ce399c0148085106a1d4c3eb800b1cea11442c08648801701d40028e7109d639e42718e771cd6000c70580290152398c08e81870b0615ea002ce6b00ce399c15580031c16089c03a84c300da1c543d79041000a025c0cc820100160f4204bc075098601b438a87af000a39ac0338e670556000c7058029044e41040178e75015a113c1e6800b03fe0c740e380f8800b01b438a8e6b00ce399c15580750986000c70583ef07e639d473b819909be001473c406d8006382c73580671cce089c03a84c3005202140368e7909be39dc1f980b5007101b615580031c16089c014845b00da061c071406d805202140018e0b219a06640368e7480cf39ac01480850006382c11e80971ce2019c38a80310236038e731806d23e1019e04b8e710006382c735802f00ce03e411e832f1cda0ab403a84c30052021401287af01c639ec1fa80eb10d639dc8468e7908b608d49ab40eb805e03e403a84c30006382c2e5820d000a5c048468e7881c700bc07c832f1cda0ab419680750dce130c07185cb0bc6001436584e71cf1038e3008fe5005e03e41978e6d055a0c740148079243639940718e77211a39e411a838881c7000c705823d063a00a40908419075639f415980f323e2398a04bc02f00ce03e41968075005201ec274905c80cf39ac03a8029010a01e40018e0b01ea025c73884e309d639dc1088e79043247b410d85e91cfa39ec22f869701d6019a04bc07501ea040c7358029010a01e40018e0b012e1c54af48e650422086c12597030071025e3d7807501ea39ac26180031c16025c73c845b01c60abc1548e7d2e0a39a2071c02900f21dfc002c45b0f5e00a404280031c1600941e983d507de00148f890a11015025e03a84c3005201e4001902d23e25a2410c844f0b960f4a03ac029010a01e40018e0b005e040407d831d02065b7403a8e71012e39ac0718e67065e39b4156823d00621c5438d871d1fca1e54386835905b60b840c58e65004239bc8a285cb0c12161a0c5c27d055a0c74014807904fe39a4139835d0709038e04b8e6b00ea39c4017810101f6040c014808500f6000c705822701c6066473a83ef00721c542bf8eaa81c7025c73582ab0006382c113802f020203ec081831d005202149a6409780ea39c4017810101f65b74081831d005202140018e0b015639d41f780971cda0cbc733822b00721c548209351005201ec03c85d92dc239f204bc029014e398c0558e7500ea39c4017810101f65b74081831d010a000c7058025030a025c73382b72252399407185cb0bb2175473e8e7b04aa062c73784832ae639cc38c9341103d062e2df863681c700a404280031c160adc89487ff1cc9025e01480a71cc6061403a8e710006382c0558e7507de00bc08080fb02060c7404280250166172c7978e732dc650ec38a87191cfa3f948378c1480eb) (ReplayFast.packedGroup 6 0x40148003268e39940e68e6905de5762001c009063a00d47338033000a397c0018e0b000e398c084800100e600a40428e6b015a0abc154802f1cfa39a473881111f2a1d3c30085cb0bde39cc8a2864f2d3d002601980051cbe000c70580071cc604240008029010a002473580ad055e0aa4156802f1cfa39a47368e7102220fd4af880390e2a42bc7304009806a399c00080051cbe00a40018e0b001239b401f8e69039a3994123800a807f00247368033000a397c0018e0b000e398c0848029010a00e484f8e60801300a40558e750066001472f80031c16001c7318109000201cc0378085057639f4018871500124b4201cd20b00a6474a01ac00700020adc1588e6d1cd200d4730817d241500d60028e5f064a00a401980031c16001c7318109010a427a019c0031c16430c00080031c1600cc73682ad057639ac8218e7c8067000c01a8e0a800f000401480031c16029c73582ab055a399c73680330466001c7324033800200a40538e6b055a39b41548e69055e39f41558e6700e601bc0028e5f0006382c0178e7100661c54b8584c3099a43f473c4033805247c40018e0b014e39ac0178e7107de001472f8085221100be00082ad1cda0aa473482af1cfa0aac733807300de001472f8029010a01ec0018e0b0be20f8408784c300625c2c38a4001800a397c01480850006382c0008071005e00cc02391f0805f018c73580031c16089c0178e66806700040018063005202b40198e731cc600e473880051cbe382c01f8e67008a1c5439b90411fa23f4c26185cb0fa6217a019c0051cbe000c22c84570065011673180051cbe000c705810900520214018403f800a397c0018e0b0212018c735803f000200e47388029010a01e40338e65253247b473d8e7d0f3a011473b877d081242aa033c0051cbe000c705810900c639ac01480852bd224a438e870d0e2a1f040318e6b007e000401c8e71005202147ca8f990b9617a473e8e7b0d2e0b7413e8ff90c7e19ea017c0631cd600040018e0b005e0b7a031c00100e2001472f8029010a000c70580ab1cea011e02396fc807f000401c8e7100e2001472f8029010a01ec03c80031c160c7401f8e6700c6114c73e8067014e398c0848767208e01aa033c001063a00fc733806308a239e423b80391ce201c40028e5f005202140018e0b1cd602b4113910f0ece136c8f94063800a397c01480031c1639d48f880ab1cc62164735403f863a00e47388071000a397c01480850006382c01f8e65008e39d48f880ab1cc639ac08482332bd2025c84888510e2a478c386873701da130c83f8e7b00c63adc73e40638052011c73a80ab1cd647c473180391ce21a5c22f886f1cf215047364047807239c40018e0b08a2114c73c8e7d0be2411201fc0391ce200a40018e0b007e091c10680471cc647c42288104808f000c3d68e0a808b00a4042870e807f00a403c80391ce24a6473d802f000a000c70582130be239f4229879d23e239dc8f981370812232201cc0051cbe00a4001844f08ba116c73a91f1006739f40348e78805f00a403c80031c16086c109802f1cd6090473d92990bce0e5c738402f805201e401780ab1c7639d473e844f0be239c2003c21b0006382c010823d1cde051473540018006382c00080331cce001c01ac21b047a08dc7358e65001700840a28e6e800f001472f80031c16043c0028e5f000e047c00380350e3a1c3438a87af20e6001472f81911cf2062473080010066399c01c800b1cd600a48f880450652011c73880631cca00fc3418e68807f00a40428269007e18fc34c91df1cf9018e01491f100f2000c70580211cde0fec14683a50b960f3410984c32d1a43f473e4047805247c40028e5f032239e40c48e610006382c82284e50bd9011601491f1000e00d438e870d000a397c0c48e61000200cc7338039001639ac04280031c160114734970d1cca407c12596171cf501160e2920a800f000401c8007005100e60148045008639a4730920b23a60e7c02940338006382c0028e5f021e018c00080051cbe00a404280031c1600946ed8ddd006639ac02387150e361c7401c87550e1a398c16d82e1030641b40db86671016156c1bf80432489011e0318029010a000c0188e0a8073410439b80051cbe00a40018e0b038a44d488196b0806b00a40028e5f0306398c8f881911cf202140018e0b00725a242028e7126c239da019c0051cbe00a404280031c16029c73181832051002e0028e5f0052029c7318183000f02140018e0b004a408a000c0051cbe00a4042807b0006382c0128e6d031e00cc73580ab014e39d473181090002399c1939129000e3992000c0051cbe000c7058029006639ac0538e630212002c7368085006a3e4401880010e5500d610d8fe68067002c02380051cbe39b40c780031c160094014808520aa002c73680051cbe000c7058001006639940108e6f008e00d438a8737021e44fa023c02900f2000c705821b044e08447334035805202140018e0b005e04b401891f1021900ce73680031c16001472f810f0006382c00080051cbe063c01480850646025a005c0051cbe39b40c78029010a000c705831d0016399c0338001006639bc0108e65006a39d48f880ab1cc639ac0848096806b011c7398029004239940218e6100020c740028e5f00f6000c23b80751cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84619d88430679081e165821881cb104c07286428407003c09a42018ff21fcc434880502ce16320ffc38d0602462a0fdc4a32305049609283a283c719ac0ef880f0f0a1ae42da41e18aae14441db93e6828f141caac4145828a051a0e7c6170c2a33c20e6c5592941072e2a785050aca425a0dbc4a10367107c99241a58eba0064932419986fe0de458a41918da2506a0c7c15102ae06842a3418b83162a54551818b07662a0a0c5d32f1545062637995ac825304a419b4185803a00640bd418384ce01c20bfc8490d6216ca0b0c1c7203505261048393277d05161168e288017002c6db81450c36183c6da41459b6e05146e041479c5208ac10f8e2c828b16a46db8b7c826f198cadc412d8a2645a208fc26f0545047623f869e8237197436f4117893e552a086c3c1097d042e17e912682131abc355855f22f5023e00e808d802604ea026c35312b900ae2af802a80833fe41a0402b818245ea014c46b2409009e0148e8d1d0609fc7434009947e02fc5ff4001866e002402681090066000415f824d04261b9419d83010222055c0ca81168003013400481090066023c0008337009e0e8c25d8195014204440a981590676056c0b891cf0dca0474162959d2682489caeb95a72d82112c10d9471004e39fc7678ed12c2a3b2a013c107005601040138ebf1d863acc75c8ec11d5e064404686952aed0426047852e815f02bc7c186971e7102be34a86991e85024e2b28d8a811f01348cf811b01260442026c009002201340b780b301b214c2026c0110012054c0ab8195060202bc0594009801205042088337009e01340a9815700fe065418083a3233e0cec4a986e52446449c00b895d01be007c25c842309f6112423b880312d101360048011066e056c0b7817307460afc06c801f009a084c372833b022201dc03f90010845013698b8337041a0134aab8fba809b086c02791a112a614aca388e551e9e1a2c7744009811e013408b8009032a04448cf404d866e04241d1824d009a1b948e0815682130654b0e4009823a000404789530282104419b804f2a92404408b8195038a05c4088833b0daa1b94084824d04120924ad38083054a170c4ae8159001a043420e84bb1776042c29d8f871d2e3df400484331a2d045e007817c811f023c049810c80131fdc00487cf12ce25fc41d893c80131fd43fb88570f9e1bb40048d170c1220ec4b0410d821a0562049c07f032a024c0ab810d860202be8cf852e8127013c0be903b097e14c2047c04f022e12f408d8001063a04744a98093023e05fc0ca808f021a259c4a484fd12a1023e72a8edd1ec63afc7c38ee9015e023c84a4093889611b42308469108a51c443a8e551dba3d3c7c48ebf1efa02bc0c782bb01261e0208fc33702b20c048e7833b058a5674372821305de0e8c0e28152823b0684a954117822e046e02786e7233e13cc18081a102b1045e7d88001022e3eec08e41179f6210fc0108001022e046c19d86e52bae0476422893282370c041d0817d02ad045e19b82630746065408486e506760446180815882173e9c085866d02220436086894d128504464ad890712920dec01f410d8a262502085c935126e144c49e4109a44e473c0ac40f381e63b240878e2681e7046c0858e1e81df0d444824001866e0004180815902ae01dc03f81950746093c248863d2732108a075cfe30afd013e36086c9067500060758001279e0cdc026824f074606540a9404da44e473c0ab400181d6056c000919f06760cdc360863b0436093c1258251074605bc0b8852f0aee12ec6578d9b12a6395474b952100990006075863302b60674a86815909861b9c19f91cf058a489c90d821b049e09441d1816f038a05c49f480831a86112c31f85a324f21b2c2e38caf0a62139c27483c3091603bc9a080011c723a2c7998f37009e3cd2000c0f3055a0002079ce8f1e9638f47a3804f1e9100060798e971d2a3a4c0008e8f1c1a064c04c83ef022e42e2079d0931dfa38ac77d8ef9009f0fbc02740ef81de3d047828e9b2c2a3d4a077c0ef1d2a3cdc77e82af212503be0778e391e7a3abc7958f331d12064c08b82bb189503be157869921e21de43e0867e81d71b9419d819d01de056407593ce81df1b9419d83390bc649dca8640eba39e1b9419d819d2a1a0ce42f192790bce083c106814f0d9618f47d680eb074607140b8808301de4e4c7fc40ef995e05043288411083a1184077802101e504166c083fb1c9103ce2988c6b1b6633c4699911d1ad503be96a83ad18d603bc8018bcd12920d3c55440ef97ba2ae41a7895a81d7473c37283a101d601ec17680ab1a864e64076c4230ca103ae178814900b23e7496a40e98b4a168c31940e7832a0722071c6630c06165c34f92570b6502d62a9865f0826555429b40b39c3a386204bc2f70cba0df40ef836504ce0a4c0b0831080eb127cb0c40738a4a464a038c65b29f501be0e8946480db0ddc5c8406b989a04d2034c1a70afd019e137865680c70374a3c91a880a7107c32b4047acb6157c2ad8d52808b363c6a38d52807f1bc43688d7080731b1c35f8338806b07a4ad840339b36044c0908e10805f0254077402980523c8c1438ef680530a2c1418ef28017335490091fd19d900264b9897f284625b2003c6890d2211b432b4005883a451a001c009063a00d473380051cbe) (ReplayFast.packedGroup 6 0x137e0e78cf11d3e1bdc35586f92b7a1bb40e881df10aa2ebc3a5948f23510c8e3778ceb0de2332c317832307860692191c6ef19d618bc2d18cd300c633bc654848b08fe37c4191864889bb006c00c875c86471bc46658e9f26b637f429384df09ba128c6f386cb06460c0460f4649891633bc3178cd3195211fc3778ceb0b4632e43788ccb1d3e1bdc35986ab19e24d6c6fe852723f627e48cb86010c9648ba317ccef19723374317864d0ac6334c65c86f119963a7c37b86b30d5633c49ad81cf0c924ff49178baf035602dc06292bd13f119363778ceb0de2332c8c184a3198a1bc46658e9f0dee1be467881cf0a021924ade860d175e02dc06281df13f2469c593464b9d3e02dc0628baf03ee46a2317ccdd1972334c6778ca909160f1c31740638de2332c678806309f6334c9ad8521235e034c499406380c62ebc3268cf080c73a7c3788ccb0c96018c65c464b9d3e1bbc6758cf119de19243258cdc8c9b3a7c1a3838d183d192e0fb91a9003e1d72324c6f70df2073cade860d03a202dc8d4462f88fe18ba321c41f00a6482c2a54637996e1aec66d44558a4a46ba229c45508a518be1dc8df28c5b54c40be462b8de23ea2314cac906a629922edc59f0bb5187e28e855b2b790e961d2958e8c330e8409a460d8d561acc9174605892e0a1a0dcc1f3249106d62af95bc80cb06e403281b485c3125c17045fb876e165c9d386a926a517e6408874c81b7036c25f45f38a66108a2f7c0db098117b61d691be8bd71bc48db42b98cd20ae2140c5510501178e17f8a1e8bbf0c8c1908ecc890f121c78745dd8cb619c434f45d3a59e1b148c145cd8b2e180c2d945ab838a493a2c6c01f26d9025e40688170f321ddc3c680968b1312840a9458793660df457845838b06161630a862119b9160e6e1861b19dd16061bb8379136915f61648b5c8af7502c18d435f86be394cac48f6c8af31b1c36185fb288217d2164c6510cae0b2413940d5a00a1b2406a8579097d0d7e975835f1c9515e606a857180420c6a101d1d7040515be1df92fa8a6f0df429b456da4e646f461f45678d2a1a747a0454399ce36f49fd8dd08a83536c5f442918eee0a4229fc53f16d24ccc66c8627158d14fe29f8ced0c3e2b6229fd33126661864545453b9dda16247c1417582ea00340ac43e787ce59b229ccf651ee60f8c7bf4537847e03141cb45358a7e57b21b6c11106da056228cc6d92809022674a8eb901123b920a3c6d9028d13c628085131559021e2d18087044513b600e84eb803e171a274c06708da45b2273c1e92b62168c9f144e597ce087464344d986f20dd44e744d78ab25202267c01504c5132e3798c9a899314bca4344c784de0a82262c1e506350f3e1e78a030ab634421b4c19f06d20542247c5651989031e7fa80c7230512369eb915f00e10f561ea8fca8913145c2898b1e890b121477385812a21121e1928ed2890b160ca88448386ea268a0edca6d03b6077457a4479865e081a22ec4a309e5116ea7b8af488b33e0434b8f3688af01f403b82f088ab130ca088cd10a1224c2229d41112a2330c28f8d7a889f111400d8440881713fc7f895970815113630385972bed112e1ec85fe887f5864362918c886718ec8b544318cc64942216c6cf0cc6062220cc6cf2719105630b923487eb11fc35143f381a601ca15bc61b0cd20ada1f8c6650cc6347a1f0c65b17f902fe655967b142e02fc5e743d5a43e4b62043c687228d00c6043803081830f54b1c80c1017e2f321eac9491186031448343d386a625a21e8cc870ab627aa004c00912fd0f3e2ac856114550f3650b855b1aa90f262ab89c4877b198c5de43bb952a198c54c43ab9b5e14546b343a789460e9c2a3429d849e4e0414e43a98db630c21d3c4a32386450427842cd9f2a08641669598872f1fa4188438b89be45048e14389a72a0dd41be89e8870f2dfc28e8b76870b0df41bc8b8e87071b1c36193812bf617da1b5c9e3138a278c1bc8b9086cf1b8463240b58aca11ec05a43658c424b5a13ac66904e90d7e1f6966e8523198414843398aa614da199c6d70bbd0cc622a92ca864f0a64a7643198a4a584217ec19d02b10bae36b924285c7128ca9c42e18cba1ba216fc55728e50a16377828485bb0c0ca2442cf8ab245e2163c6cd0da62f72162c0df003e46fa117c273045e020428c83da8583150c7e742bd8d824d22082c1051b020fcc1f583e51c81041608282bd07fe0fdc72342bd9eaa101471f4105820a3d5a126c5970c0a140412642b98ab20ee42899620856f1b34424916910221ab493742b5901e1b342ac926f0cd21ac441842b3a83245c2158c5592ccd0aa616984770d450a9e388811c85271b5c302866b22d1093612692c4851b42140af91b0833745a437686b124fd03ae0cd80ea823b199408e428b8aae4ad2143c6d122f50a0e2aa81430df90a0624c923f1a0e14e213bc5a1231909d62ae945e80571b440154269818248ba12cc37f0cce2122129c6cf0c0e165c3348fd52bed093635485b284931b94b2e4105820a3daa123c2e92841090e33395368483081c7ca836c847f0314ac3423b8b6a491c10e42399b3e050c52042359b9e375c3388dd4845f09e413985a501020f6a116d53908425162114c6cf0da232c2113c5a504f5088e32b865105921a42110c60d0bb9087617b83750621)) (q (ReplayFast.packedGroup 6 0x156c2b08c248f8b1f1461a855b13ad200e2ad8559131920061bf837915c11ffe4ea855913b11ff63778c608ff71bbc51e4717941a1c5c6a547c98f924afc55047a1877e1e823f4c05905491cbe2b1872e8fbb018c66989f92caa2c9a11cc23919311f6e2d095508407402406781c302fa080c0bb47d9a5fe4b7c71f83f91c8d1e0e2af87828faf0d1c5de47d58cfa26941bd89bc8f5f4c1c5ed45878b0e1ebc1bf89cc8fa71acc25647c98abe155c4c947c78abe155c517439786fa0e5a3e2c55f28891f061bf837b13751ee600782628f6f0ecc68d47b586ea0dec5864213a44e084a3d9c0192a4d06ee0dd817c8f631684a1a43c9879227042ad8bc68f5f0c0c1bd85868f4318043d085c88f5b2bb41bb837f172a00344e4461186f60dd41be8b0f001a26ba307c6ef1ba518261bd83750b0e003458945838b0618443d186091b9a183c67746098c12188467247a383de56c2308c7a30c210afe3778ad68427084c15f829e8f570d445f947478dae2d9a313cabd0aae2a9a308c62725c62a243088ce08c4f189c310860f159913c627887468f530cb409d47a783ea170a3d1c5830c024b6c2d091948f4318042e086c528e91e7e35786d7245a35820aece971dc205747744745872a1d123cec35117ed084636382108f2f00542e442118d7e08422b7c0d30add01d629280748f070df40628286858b0b148d74781aa1a0cda3bfcbf706a625da3bcca6706a623523bbd32708d6588a0a6c1bd029a499a3b8c4a318251dbe13986548eaf1d5c1bd8375148d1da609a8015097d1d9ea5f8cce8ec7128c2ba8e2e8ec3254c1a985408eb3155c2ae8a928eaf295c1bb8a448eab01dc57e404186020e34a1491cf279e0102314c75506aa18a44694755ac8224023a8c4a10d951d3e5e0855917d11d36565874986a22fc23a3ca9f0a0e2a823a2c0f1066d1d06364832d09f11cfe06983c109811cee2bf81a10a9919ee180867b06dd1ce614f801905411cd606b817c8e63582c25d472f882245c21e4c55f07911c3e30d870e8e5b0c041c693d128511cae17783a28e4f07ac89347238cca551a390c6ef1b7d1c7e2b1917e8b0b16146e1471d83a21c6605b821c872f125c0628397095d1c5e506855f14491c56a92834718191a5e17f890e8d271a5c34989f28e1b11fc8a842698a3609a2114cc1f045233746778663183e1b6c38780c700c61c344fc834b069a3f6c546893303ca03545938cb906fe157c0968cd28e1b031c17f8c1f238a31da339c5610311192632e95808bc7017c0bc40c799e2559c60f80c701aa31da13ac2e92b8e4fa2063ccf1018e559a114c347175d031e678870f26b6031c66e8cef0cc6018c60f8cb90db645a42ab8cd2818f10dc67880c70a7e19241bb822916462c82114c0d70989031e1148c73018e13ec65781c3019a0c6c0be817700265052063c3770e061c0466e8c1f19de32e459386150db632a4376885510ba203c8d6880919a6178c1d68ceb0e063fd406386730d8a119c967422999e21c3c13a935b045109d613a843798e60de44fc42758e1e33c413a8437045308a460f86db19ba018c6778cb919961bb4331855120f509d621b827519e110de27d8caf038603343864275983e1b6c1a586ed10aa33746398377086e292453f86a904ea070c06691cd14f910de1bb87030e021c546568b1d235a0ba40f291bb086d1c5665c87e125ca02dc2628b268e1f33740e78cee8e1b05dc17e81388e0f1a14343808288d31a1494b8469228d1bf636792368dd3033c0e1817d02ee003c17e81348dc30eb405b919c8dbf06bc96346bb83be087235cc2ef05ce020a354c6a9069a0d2c46446a992160d5453743498692307234ec80d104e45f234dc3ad1fad1a5e2aa856119391a4e2a989ee885310a42b0855b193d10a64fa855913dd043ea3c8428820f043c0838e168d1b052cab8462d8c5a05ea345d1af0982163400d862c8d07395c0878ede8b1f15942c742a985524b32340d42d01f119fe00a825e8c93192463841178d8a045a12ec25d2dda097a225c6c5089519f61be837f15c5178e93992dd075a07442f1467baa1a0cea326cced194e18dc3268cd0849b0ee41264673883e3e4c7fa466183be08ea327c1510a95185630a87030772192c35686af24964d4a15cc55d07720ae435686af24964c22326c47f1eb9192e13a938884031694aad402b8a3600aa0b1c3752811057e2b2816325ca403c3ef815f2721058e0b1820110710a4614892dc8c9331b430a8c6e8c5f017c15145f98e22198cb1586a08bc74b34a3191bb09bf02aca0742918522205a22fc5ff1f761942191c26f292a019a031c6f119961bbc67583230942018c0c9c5a302db0f1494284be80c71bc466583230942018c3778ceb1d3e33740c9841f2306463c91d81412c0e27e459382bb009205b215dc3c124c9064e6778ca919a6122c23f8193057632a43788ccb0646128403186ef19d63a7cb0389f9164e012c6f182cf8036005c25f42bb99e21bc466580631d3e178c95195668327018c2458ca919de334c23f8df119ba1bc466583230942229437b86ab0dea1be42a38dff0822521c0c984fb19e2073cade8e030dda18f442a885b04361f2c38882cf023a1a8c22f82bb0e5905b667781cf0de2332c19184a10dee1bd435886f909be13ec8d784b9016e0eb40b685f90b65) (q (ReplayFast.packedGroup 6 0x74408580ff027a140c2a1813710972934341413792f625e4496894712d6534c09b43a592f2199c47642df8ef60e8a09ed20f05be149c085813d037e007418fc10102750b7e0f8920e81ff287c16f88971a6a14b42c18303145603fc10d802b149a3b7c34185711a6a14b472b86cd0dde0e9449580371246248449786d70b3e4f5c38d849710aa1e54425831f06ad0e967b28e5725da0fec1ef8f7e81ff225c07f82df1a6a160c2968a2b14ae449c4f68f0318563d9410a868907ba3c7ca918f8b1ee64bb41d24a5783ee03fe16f88971a6a160c2968a2b01fe449c11489ed13fb395c7b289fd25d9291e17f95d493fb0fec7d78f7e81ff074416f8a2b112e34d429685830216008400e82290a3230cc72b8f6507f63dfc3d289fd01fe38544b84a2b85be0b8452381ed1456466a523ca47149f0c6c00f92d492cf01e44b34a4785be07dc170477b8ef61e94810849092cf01f40e44897a41e004c523920e90e321c444b413d827a259c1d14a47948a149c0df810b0202023a522c527003a04fa170c633005618f216fca4505be0c548938fdb06361b1c527852d149a007c00885c505c2291c0634a4f85be483a43ccedf1e3e0c9443c4a4d821603f2170cd3505c224c216fc1f719e236cc16f8dd69497118c7634a4594960c6c00f91b514960c6c5228011003e449c07e8d350a5a3f6c06382e1148f02cc7f189fd148d29164368a44949707ac5224a4787b20412170c97f05c22522522c63d14520c6c515c01f236928a60fb863c944f08f4796496788ae4eca247cccb091e334a1adc35b2466259a512d0ad19dd1f66008831a86bf1f641af4571803e15c2423c481108d259e7448031214a000a4a8c0dd06351436286851f0a0a2542286c9670a1a35ea50fc0111187004c18d445988b23e2c79f86991efd024e0498db085c3230c4a8896f0abe0b8250cc9511af606bc50c4a1d84ce2cfa16fcd6b1b1a371424b861705bd284e23d8d2e942319c451c40938126367a3bdc0810ef5211e42386a2941b575418a44ff89fe330465984fd199d13fe50693a309fe35da506d3831a9d282e1db94e3274d280e6748dd10a8618943058ad52cd2371a4fecfe3279927ce95c81f313db007c18d49e98da2213c40983b70b661adc91646a589021a924f3c55f0dde196c4e649e3878a45da2aaccfd0aaa27f24eec5590aa6158450e49d9952615844c949d79326155455b49cd821245a24dec6d90a0e45a24ddc0d325f126c61d689a08b8318c42e049af98465332421c84322d121de43b85570abe28a20bfc85510ae203c0bf49ad8b661adc25849a588fe199408e82b126be1a8cae682af030e40fa4d1c48110b61c442ee49a18a4a44ba280c5011786141c5e349998942516c99349438ab6157c4a149558aaa255247cc8f90a2623fa4c3cac50cc62b4a4c2d2d50b9125ce23d8bbc92c307dc7ed494da2c20084a754913806a07a448942a9855246ea4a0c04b08fa10ea49ac4810bb924a6133848c923319c408e4913853e0a94483cf952b8d0f562d083d48e831b0c3a042b98a260ae21b3c6d906cd078e1bd81e28f830ddc3e045cd8cc61732482c55722e508be9b7822e85071bcc14149018dde45d20bfc6cf02fd072e37881ca91eb14cc7ad46a58ab656aa084c6a5021104b62ab812c91ab196c9e0422d894608b2072c65f01c9046e377811a919354d471248ab8122584a453c6d328851226244942e85bf197416f45db8dba176a406c1f710191f6e31887da89132c64244851d167100ae410802a834714c46b7402b8d2e00ac0d18837914e0de441b48a793da0ddc4db429d853a0dfc1bb89e6853b2c441bc89b0834755ac17484c503ca0a740d148a5a8661abc93a48a18c6230aa015c02b03ca3f6c45048a380ae58b21f4cf671eea0fa472d48a18056079445084c505d20a7600b8011053a096a3bbd623084a01fc0a887769143068c015d66900551c861e386ef12261c846518df4912f34fc0ce8d7922d100ae085802a90ef353c2ad8a1084d336b42ab8d64805721b44109545110a32bc0158583195e1f1436d86ed10aa1bdcaa2834d10ed00ae410858300561aac35986ef122628f4134897c910f59642a78555145d148e28e852312d1221606e888383d60c6a43ccf2921da3c7a015d1690d5e1b6c48b8c3d0056278243bc94b2bea23122b3c5830de61aac35986ef13ce31e4134891888b3159c22c4609801a182243ac87513ca0dfc586487586ee0de44d646098c1221ce5cc837715e121c643889e906ee26ca438c37906fe2c4a437c6f30dde3012035c1c300d51d663ac8aa10ab22a3a1c1ca0b0959068e0f282e92ad655bc1c1829e827b4ecc0d1813c90db07ac9074801900226841bb89ba8fff0d1c3ff486b90d6155c2af8a2690d735342ad8a0e90cf0314b3245018a2614045e84865835e164a42fc55b10b327741a389cc833b0674509855b1aa106762ab855f145505ce0ce81730269214610c8260909b2664527804b152d210e35786db0dae30dc614946718b520f61a38bf6907320e41be837b130920e64c3837f148920de1bf8b16833f067c0a84835a9fa472a419c83306ee0dd456f483395ee0dec5ba4825a4aa2f1c2ae8bb6903f207c612855d186920860f5880c903f15642ab8c20902f1b246b7480d81ae0c6a3dac7b517260ddc57547ff8ffe) (ReplayFast.packedGroup 6 0x85c0fb811281bb02c409080d5003a0372089c3c703f9037631d831501ba1b1c2e181128243035405880ab0dc6048418d8317268e1b1c0c581270bee15e41618471033e04ec33c813e833f02ac2718618824f28a418d4121803a0484093801f1855049e05586e301620c547f3812101aa03447ed848b0a6232bc00f89f3102e1d7400b84092a2a4c8421281b9033e049c10f822b1c55049e1cc8f811d2a3c947bc86411099048606a80b10c7a044c00e80dd9fce051206ac0b101aa037418d8121020f07c4083412181ba035418d81f709ed041e20483da81ab02c406a8fe70156172c06e831b062e17142bc81f7201a122c29f80c70ae246742718121020e101c75e8f1b2696394a058c48b060615ec4fd80b10436049c0d3831b201a0c5c8cd84c503a2031c36383c7001618cc00c835f07fe098427f8fd323da040c2be86510e4206d41ad82351cb906d6421950f0539069e24581a7062607b41e3863310a2098416582410746031c7e18402834f096c06881b4824f02c42bd88830916007405586970dc60c54131825b0d9218c410585e9078e031c25e8105074614c409381a709f102c62bd8405063602c431d8215038207dc08940b1880a0c5c806831b0af602ac0c581f70d8e122c31e853f078e031c089857907fe0c7c0e083d709c6136caec85f1026a194cad28019084a08cc05883fb047a3cc2058ce451c2e388c7268e0f0162396a119cf3b047a394a0c5c531195e07dc1194113891614fc1e3818b02260e647b0440581a2101225ecfc321be13d2202c0ab0af614c4657801f0466007496a8404836b081c25e8218834f069c0da457b81ba02ac24f857a8b8b0c6c055849f0c7a16fc25f44f7842a00840fe41f383e60c5c36486c320f107ce86f8fc309ed067e0cf81f2887b10f474a40db81b614b62988402846718f411942b389b60aca06dc49f01b51026040807b05e110162e28c2b0a59100e202831f08120ff42018e4082430484710423389160f1c11946398846088a0fec61d0c72122c1af82290226307429481fd19c5101618f83ff880a0ffc1fb8e52880b39142028f6088eb0f5c23a45ef8c76170a296c6c50d7e0f543408d6e81f301fc07c44018cba196c5634399873211ec2408a9887332af423e8a9284670c7c200411384522a2a055c0ab01ae230c08941b5a24e3f6c1cc4113822608cc29341138ae2044c40680aa822702ac2f7852d0226218418f810b0369044e05587a50226404c0e193b2822702ac2f788610a5a193497687a5036a03ec08987270a7d044e08989328c9b122c7e88463088e0154248452d8c7a208405544018452122c326431f863e10041fc83fb1cad100672784011efd14a66768ca708fe334214ec29d186621d2286c92f123e11fc49341219db60fec76a41138d0604840898e208a0709cc32b44ff84c2214410384bc899b15dc20389531ef9114e2f3825a887b10141f78e92880f10f44b2847d126d0d267e89203230906e63548a8b0d5224c43548348815702ac0dc8950844b089422941b98042101c05580dd037112f64b383a2887b11ec240893a880f02ac119c0d50a5d0896a08850c8373538425e40ab815608cc3ec40ff8c2e18846e240ab837202ac07f8225046627b4131875d0c6508960dc80ab01fe08cc18a8fdb0636098c12d86c30bd2179c00b93e9040106e605581b901fe0ba41738233224e27b418a8fdb0eba1b1ca8a8407044a0864319825e844b0b9c177852d018e089408244079fa24f2432c423383d602aa112c7a50e7a41448a341b990da02aa0dac22919e1067e0cf8e3307fe3c420cfc40507ee38c2055ca1f015505767c78d2f1ace44746d740ab833e02ac0ae91271a6a14b407f916b0a7e08cc7ed89ed1096031c7b288cb076e234a0cfc0ab01fe18f44f6875c82bb483c055ca470155001e003865281673f442f29184815707dc05540a7814e51b2055ca29015634d429381d10a7e395c42580b3047a08ac79f8f1f02164d1a059c8db118e22c446588d911a60de40da40ab8156149c0df801d044902ae51480ff0a4e29145268d350166101c0dc85a3223602ac1d1819f1ff6436cacc8fd1003659ac2368053087a01a40ae40ab945203fc88d83ad0b4634d4786951b21b60bc47e8966b0156014c4228a0900c624bc47188b712462484333837f2a31101e2938a45149a02cc5148d350a7e395c2038f3f047a2372203c3031e1a042c9a3887904563c7a1d2c35f018d0c7e7b28f5d080e390a170ce2b1dfa0fbc77c415d92a621140ae88b683e707cc71a4225a0220c7a0f9cf1307f63c5a0f2c1e5044a08ac71c41e59c6a08f4785413d85d2507a07fc0ff0fb2004c07f41379ac60ecc69540ff826e293407f8503027a21dc294889710963b7c4bc892d129e258c4bd86d909023fcc7bf84cd1f5e3dca09ec13d13da03fc7ed9127236a079209bc86d026d079627f887705c24df46de80c7147636146b18c93076e125c3798379245904f609b81ed05c20794aa281d10c0203fc43b8dbd1b0a358c5058ce8826f03fc293813d0a06225c09b81f28467395c781952304663f9c79f4137826e293a0f9c84b12f623044a7894711ae157c24b86d9069648bca308914826f03fc09e85030a4e28a409b81f3112e382443b8961053a212c4bd894f12c60e944de48978b06280a09bc5271452)))) (q (q (ReplayFast.packedGroup 6 0x269c11f8ae4853b1d741d6802b0b061c54a8789fb0d9a42f442a88570fc20a742a18587106218642fb9307068e2f6a2a1c9fb053a1b342a191690f8e285c9838a22853b1acc256829c901b530c5f44803878a1d723ecccd308fa34523e9d4f528011f1e37c825906fa2bd2026d1690de201345ef47218df221543f0885704b20df447384b315cd03f63ae83c5003e149c07e80150e4103f63ae83c50a4e007c07e8015005600cc99147b782a206623c0c01502751dee00a825a8e7b3feca8a83a28e6b256428e8ba287df018c6ec8df907de37f2028c05100611c9e00d811e8e4304fc09d81970201150e37f86190cce4c1c2a146e3883e4b3c1118467089d1b0e578823f13651aa66ae8d3b079632d2352c7d310611a7641d811d082219bc8c246978036557a341c6690cd62be2126cad115562a741268ab48d0356648c282730102108a200c401130d1966292919c8caf1694b29464d883a020a320c5270c763cfa31bc69d25b915f62be954e8bc32b1c2f08a988c33186467b866d16791866333866516511716240953a877717141dd8ac68bf326544c9898f057226321ddc665077517de581866d185917c640189d88af715ec61d45e98d8a19422bdc57b188517865538ab1049a2b32218c49d0861177633486631859171633483ba8b2336146d584fd1ac5143e28785210a0e2332287caad0a1e23422c0c54f132115f62a78559152115ee27e8c568af313c455f8ab309fa2aa221ec43d166a19945b745718ae223bc33288e48ae319b4333893a8a871bd43808b4b169a0bac59545398c2e27a2296ca3b0ab636aa294d37d0cba4e3a286c9b50ab62d6227fcf2119e113e6288819089ef147c3524425a64a1094684807f02a21522279cd3319e2094c6e7420b841618da26dc6cf21cd13160cf80810c7112f6104819e8243048469744b190d2213c3f388130b721adc2cb84b11abd12de240847d13fd118e37986ef1925114e5b5841916c1110e2118656887b19b43338d2e8813005c08f4407880e1432202c6ed10aa203c2dd8c332392337a199c3cb0665100e3c0836e87ff0abc82543fb8d5a06e21fbd01d0bb90f36239822281ab1f1c1e640ab815603521f6c6f11b410fae7e9921f22e10f9e2ae946687cb3f4c879865081a303445b7866316c10eae21e8e0c874f4c9c21143a589f644bc11240ab8156198c475419b8d56066a115c22b0b750d6ea078446863f168c0cf431baa8636c218bc5571b650b0e1618557096e09a218acd63143a31ea189c6030bf10bfe4278191245a204c93442df801e04cc0be4255820a095c12a42cb999a58ec6d142c39ad24ebc6b2429d8de2352212ac29d292e09547b083eb1eb10a7629c83e71eba0fb47ab425587ee0f947b6424188a6098a119c6631bad085633186691a5d082e10582151ab108be1f88dc2845747e42a142178d9e21244088fd72392348210ac3b3076e3472105c3b5076e33e20fecf8f0a5107de1438d6083e7155c45c41f18ab625a20f6c60d139907ae33186691a6106e63679412836b51bc14341a78de21bcc64141a383462dbc1bf8a3e83473744a748dc0833f09cc0034199a93e15220c5c9751abe14546d3415d875625fa09bc4212285049e3358b7082430ee46b3410b874205e206dc6f31919035e06b86670cca198c59740d781ae2d7c3368d1a81af19a43358b3281ab02ac47740d18cce19ac6e040cd9f1a031e6d98da10aca3632055c6670cd625b2015ca1f021602ac406802a815700ac06b802b0156070c06694cf26fd02ae17f86c30d9200ac05580d101aa068c063857101b6118c24893cd013e1cd2083c4810b21035e06b831681ab035431e40f98f6e355a06ac821005503464a6802b821600aa058c581033227aa015c0b10af600ac06a8fd31f66034418d85710032110a06ac02b01aa02c42bd80ab07ae03e418d900d062e1b24363857103d607dc0f880190c7a031c09083d70886100c29884e309b604d40df95a5038e40e4383822f0ca503e605880d50af603e400e80ab07ae3f6c0838121a79a0b7a07cc01d04c617a412d40d5816215ec52580d5063640342b881eb03ee18f40638403033e14c206ac57b01620354068c01d01560c5436486c301a203e206ac0b10af602ac1eb8ec701aa0074083cfdb0ae22614068863d0241035605880ab07ae0b9c17782e90106005c48780ab0d2e00acb3480c7016215ec363857104e6110c4368531080617948f28575074d02c62bd80b1005602ac06a863b020e008400e81f703e2403418b80c70d921b0c1af81a3022602ac3bd812707464a1c9e6412781561dec7dc81f30745044e2048ec6820f15ec055831b062a1b2408340d58af6283405586c90d8621b40d140b18af602c4aea857b01aa02c4514857881bb1b6c09640d58af607ac058c0ab0dc6044a015c10b01620354173802b03d603742b891b50c6503e6298921f07b603e427941078d86041a06ec21904bd00ae06a80b109160374442802b03d61a5c18d801f11420344090c52d018d00ae44282e70d2e0ba424582550c621784990831b078e031c06882730a6232bc329802b283205747c08f5d1e4a3de4320813681bb035434b80b1091603740909669078e0e92090c0ab0dc60954089c31b062a1b24083c0d10345037644280d58162035409080dd0636044c083831a8227) (q (ReplayFast.packedGroup 6 0x4ec0f2c01b27d104ee3ae801500ee01ac3ae85a32b620794293802b003e27ec1f2848b075a160c12d83ef041204ec24583ef2482067ca14950d006610e42b89168827727ec09d87a9066a1b2c92084950dda21543f084ad0c3208fc8b441e5a4ee0c0400d93e9002a12f412d415386a22092056c4fb195e02b443040fd94ba146c289964311f102b60e195c480ef01dc3ae806b002a029e27d8caf10c2007cb04409da39e50a491393cf066d02660a9942880ef01ac01580770eba005400f809907424edc09f8c6a8113122c709840701123b6204cc75d00360a9203bc75d0b4601dc04c951b014e0bc404e8f9c813301ac8b5802b00ee026407e838d2b5e31aa04cc0770eba0264298801f038602b204cc07700d645ac015863b013231aa056c8e10eb9026606583d880ef1d742d1916b00d600ac00f84dd08661b9424580ad0a060264a8d82f1073a545403b95990bce0cdc9bb87b701ea31aa056c5a301fa0c04a1486cb1f3e054a04cc6e50b461d748b585030132149c29884a32b6605441648549002a589c0568201038e1c1a04cd16b0b46140c3ae863f07b20054056896704e6566474085e711ce07947578eb91d4e3ab404c90a2815b501c1d180ad1ff61c1cacc43d9a2d6168c28186e50eba56cc2a281c7002a1c1c09d8651040203d421083d88a8b1d7400a813e8a071b94180838d28524d6436585e70a8a194221dc6e719ea467a077c0ef11b10e1e336866516e10d9651c8a4113f2286c503847d07960d9207ec5a30c761a0434286870846140a035c06b070e03741a880fd14ed0e1e0158b8701fb01ac015834b068e29b406ec2e9122501b602c93e880d703f40158583087601b406e8387001a20cc4378b01170e0d4c3de815b0d3a26bc2ac84a100d6243234ec6cd109e21a438888090d391ef6101891081bb01b460686cd01fa10ec006802b00da20cc437881f160221a4404884f0e22160c06e835302b61a76631880d1862227444d89a481bb20cc4378b0116fe2de49bc812c80db03f421d802b0b060d341a380dd10421b6c1a3834d001a056c600880d00da52cc2ac84a100d623da06ec43b005603f4006834715de0d3436d815b0b06209406e952500db2e5c57791690dda01b43e3885510b621743e587111012457444989a4887703f4015843b102e1a741c3c387181e0d4c80487bd0a3a242a40bc43b181a1a762c1802b0eba0eb421d8b8706a2318c34e950f2b6229da34ec8170dd910ee07e802b069a0d1c21d869d10431cd4804950511fd1a7601583470eba1b6c1d685830dda30045e0869d101910ee1a3843b104200ac1a3834b0db61d741d685830dda20ecad882cd0ef5208601580fd068e1b6c3ae83ad0b0610ec37688210d85205e62c869d186101ae0679009200e0b7c03547af878a205a3d6c58d0b8d18463d6837506f62c2c3088b1112322c223d6cbfd00da1f1c48c87ac8d8721543f093ef0d861a743d7483b94d2296c34e8a628ef756c42d1875d033e0b9c3bd48218eba053c2c6481781b255fa3ffcd9f260e35a2116c771276204dc116957104da0a7a3fdcb3d16ae182409647d796922ce23d7c7af17951f1e57283771715037643980dc80db01b4574469d90b61c4442a87cb0d39135e26b8af10cda2ef221dc02b2a49059e42e880910aa1f843e584b302ce05a421d8bb72a06164a21dc5f708751c861be837513a51b0e5d893071769058e0b18b888d27006c00b957e81fb03f4a9780fd00564a022fbc47d2a062e9a2aac6650cce2cb226bc6650cce2b921e7c6f314f503f607e93e9048e00d4174890687532f2c9728bda85c30e0488040dd97fa2f2c5f28b830dde037211fc2e106fa0dec4d440fd81fa00ac38a823e85c32b9c1bf89c081fb08fc07e83a900560d1c17043a998aa147460d42e197ca14745d540fd847e00ac1e7802b047e13ec07e8b3105c2521c1d4443988720df41bd88b28873237c1bf88b4879f0f3ca46851d1ad90f3ea448bb685c31f5428e82e113560dec4e242e186fe0b821d5cbfd06fa1b0a1d4c9dd00560ea4377802b0d9a213c3e7882d0756104c92d83cf11420eb482d94c708722c7c02589f4879f0f3c1a38c510a3a305a1e7cba90a3a2f8a1d5c3ab068e311c28e8c1087572f6428e8ba487532ff41a38c530a3a3062147c5550a161a4a11fc0fd166200ac2c1823f079e161c3078c4f22d108fe07e8b310056160c26b823f07521bb211fc28f10aa215c59886cd047e0eac3ff829c89af00ac2c186cd09ae42f437688a10d561b6c40683ad13c21c3458344d789ae1b3442a85f70e421fec4184721936e0dec4e846c3a9822ff22fbc8550bee19f642b86cd0f8d17de36688310a871ff41a3929a87574a6ca3d825915c90b861be8ae8853b1b3441886ef1a590a3ea0e89be847f0dfc1be8ae481fb00ac401871500561d74401916b0c6227ec1d685830d9a42f442a87e101fa161c11f88310d6612b46b4423f8c3217dc361866d0fad03f62c1880322d618c407e829d217a0b343ae83ad13f6215401587e1047e150c3e5801f0916168c8b5863107ca137436681370446104400a867d05c21c8414789ee85c3096c17382ef07424fac041428f93f61b34298872107560b8414789a68cfb531c41d867d13e9150e3f087cb0d9a20c43598063095a2d0450b894119f508fe30c86650cce) (ReplayFast.packedGroup 6 0x1b404483d900b2557a201c1c3027d0fbe600837519310f66020806b00da009c044848b06020e34a14814b2c8a55c421383d90b421b9496d84a526b210ec2f3847487b30ba4109863b05e300e42e14089804e01b403580890dca0bc4196c631041a0f643d842f1808201b401582f1001a20d2178c06d008200347788b3105e109fe36c835115690226020806d1662009c169802b0b061b3400688351de23254196404184fe010404483e58b424e7a044c04104fe16842e3802700360a8c00a82e504fa01ac372806d063a007c13d8301071a50a414e85310742022433d9277279d0a761d0813e808301ac13f85a1004e01b4020802b05be2cc416985830d9a325414e947f109e45a438883e507b20fcc63543e58db234fc68283f51af90a76035806d04fe16840208c9500560b7c598802705a6160c4fd91690db20a7417883d98dca18c410694e505ce4adc1eb868e85e3160c64a802b05e10a7636688711a0a58a4662427f804e09fc14e833f85d2094214ec06d16620a7413f806b0056160ca3f8399192a0cfa1ccc301071a350c1b286bf24f10d96180838d239e3fe4201429d805601ac036802704fe0b4c2c18b3128fe0a7416f8c9506ca45a48bf86d70ac636a467288471b990a76169947f16621b341c68d430daa1bb442a885b0e220e6414e91690fba586c307439990b61c44a3f8b310b0e1f5433e84b70d4509fe013806d00d609fc17482e507b218ec15190490b8609ec35f94de84ff27ec015827f05be009c169806d0b061b3464a8b31065b45a442786d729161c446d483f51b9904fe09f944f026909fe013806d00d6331c8e74027865a1fa40358027025226141e2827e86db0364345427f804e17f4013806d16620cb4035802b0b060eb40068279192a04a41b681c3003614c4740815304fe1d5c1aa835111bd054e0a9875886db006c7ce4341819605f2196c0270b420cb4152801b0b8d0cb60358027025226141e2806b004e04a4015806d0b42010416f8b310b0632544fd82f184fe0eb44c242df90021f041be848284ff1b3443491690fce1abc25693ed179d04a631895f880831b94180838d239e50a40208ff924ee10bc1a0402782521ebc0134251878a2612094c0270252065634982a4825301ac03680e7032a00ac2c18b31192a51fc19f40e7871a350c07386e7025106560368b3100d6009c015858324420654094947f06c906560368b3100d600ac2c180e706ca05d6a3d83510be1026e24f85250dce03d4a654033893e1cc2013c0270fd2009c036802b0b0600cc598800d0d9a490464a86ed10aa216c388809b1de220c204dc00d02e900ce035806d004e026c0ca85310dce00ac2c180330b8e1b141ea949304a211e412d800f00220e7c0be42519662003436683a3007207141048c9502d60b8c42a885b17761c4441881758c221822019c09b04a201ac0368027001a0654298802b0b06007c2de827904fe0e540b5885510ba1f844048015001a09e41d6825b065242dc93b803300362eec0ba84071d0206ac2c987d684ff0e8c9b681c5037a0db400a927704b60cb4add82090ae6020a0cac1c301ea06540fb80cb026907de09882de832b03d40e183d509d604e204dc06d00d6009c598848b001a00ac2c1863b032a56bc04d92410d12325481585270c8211647948f0304fe1fea0cac48b0056160c2988f031e7e3dfc118840707320d4c52c409b81ea0bc2013c06d00d6009c29381f704fa0a7c152800f09160f6412d868927020e34a1483a30036026c0ca81c907ba040c0828a251e823d4c72c8f05055a22aa1ecc01b130907de01389fb00da01ac015858303ee2cc40948365992a49041b287c122d104a6180838d239e3fe4201812904b507de013852700da01ac2c180e7091618ec32085c91e063dfc00d827904620e647408a4881cf0e346a186bf0bdd009e036806b01ce009c14f82a52702003c12d86971309009e2c1802b00d601b44fd80e7004e2cc41ec81f704a10f662b3833f8d9a0d940b587c120f509463cb826283ef009c03580f500da2cc42c1802b01ce27ec19f8c8107b20eb42e386c72a9240641cf825106ca04d43e080b722d21abc36b81f687b3320459889fb06ca1f043cf916886cb20dc19a433f80d601b407384a308490a3e07a8780804f160c015806b00da039c31d898505e2007c00d827901ea009c298828e866b1d1c8b442f18422170a073c301071a50a469482a523160e8c04d80e6851f239c760424f84b608feaf1813480db1d741e2806c83cb2774147412982520e8a0b3c50b1af904ee464819880ef0d444e8406d8b4601ac03b95b107ca01b427d8caf10c203d4b0794710946013c29a933d230901b63ae807700d656c42d1916b0276059c31c807f00da0ba412784c500360c041c6833f03863e72036c077027601b43ae80772b6201ac09d85a302ce056c245821b075a00ac2c184c500360e34ad7853102d61b0c1a984071e6e3d2c74a96151df905ae93e877e82cf01b4b2295b10b4612f43bd413b8eba01dc2d195b107ca0eb48b5806b0056160c00f81e50276005412782e90b46546c245819f06020e34a149277080605042939241027e0fbc0d583650dda27ec0b587010b0e08fc1be816682d71bb442a874b22d205ac30c80c509ad0796ad8875d03ca168c31c84c500fe026209dc75d00ee))) (q (ReplayFast.packedGroup 6 0x94c37982bf2c7e11d2129ca9d15a2094c5464217877a0d441dd41db815a010430e80d705d6449c0ba81db06a20b74560851d042d076e893804101ae18d430e8be9080e076c6f5440787fe14743668831107e29645718bab080e2e7a1ffc1db24550bae056802b056f53141a89280845f0d4c49c41eb96ea0de44dc419b83be1bcc0dc417f8cd2066a056c583008202b4500817f1b4a28d40f5851d19b907ae020822f008200ac5f8837d1a3e3694366835312e2370c23f834718ba07ac6dc8d19191a1bcc4de90970e3e35fa0f5c49303560bac9eb86f310b63234388838d29de0fd2056c0ad0dd602b41ff81eb056d10ee21d837d06f626da21dc9d106fe2bd21ffc02b056a0df4517851d13f107ae1ff82e9015a13ec0bf802b00821b340b384eb03d6147421d822883d70ba40f5947f1b62334c3ec83b5083236b498993e9290e3214024925e87ff02b4247852328fe13ec0bf802b0082059c26182b50b0e147403183fe8b0f07aca3f8db116b6161c66981df0d620ed47ec448f815a0adc05685890a3a171c9dd8041091e171c05685890a3a07aca3f82168b93077c9d2421780c6514c10b45c7815a162428e85bd80562eba2c4c1eb015a13ec0bf802b00822fa46d48597091e161e517837d28fe2d6c0ef804b0372377c378801b237e3642291c02b09d7148c1e9852112650f4e1e98be8887756cc21d448f8c6604f21ffc0d70d9a08a41068d190e8a0ffc58d843ba90e026a1ffc8491022077c96481b9075a1adc8df809b13e232ec247828318d10ade68a851d19510ad65f4851d175d06b60d6904a815b160c056817f056a0df41bd93ad136e102451e834706a60c244f088c518660e3468c83012316490215ac02b02fe02b44e8837f15ea0de45ce840917fa0ba45e08c01053e4fa4132800f091a096c5fb820d26f252741da8bae815b160c0bf80ad28fe13ac17482b529e207ac69882b70de61bbc63a84091a590ade68a86cd109e0d1c8b489bd102630c43568d0526a656cc29285ed01350ad627582e904fa51fc056817f008210ec2c382b70d561bb415a8854856f040c334821b0d9a213c4348831056e26f43e78711101208a42c48cef092612dc8ae81ad0ac60ffc8bf88a88b13290443f88811349161ea3f85870de61bbc64484091b59161e15b8cd2887719a4015821b0d9a0f4c3e983531302231443e887b092606ac0d683a307fe0e3421d44eba8fe02b402080d709d62cdc2c2c1df245513ae02080d728fe13ac05642b5856a018a1ffc805107e0fd408e95cd07fd13ae91581df164e066e15b83b5033502b60bf802b0d9a51ec5f48bc1180213ac37986ab25362e74376885510ae0ad420480ac89d700ac15b8bae89271b3439182b10d56124a0bfc04102fe1614275456780562fc2275c17f00820b2c0bf804109d6159c1be8a348acf13ac0bf89fb008208bc51a8d5b018a07b2275c17f005601045f8417f80821c3c9ee856702fe0df452084eb140d05fe0f589fb245605fc5038cfb061a07b21f2c3b9014d05fe1f280a702fe32e437686ab056d15c691581df0849159e0159403005615765f48bcf05722f02275c615142d0ef61de84ea885b4ea460089d1173a10b442a42dd85ba48aa2a2c7070ca514d6a2695b68a370044287c0152355142e539945c88b311644e344eb97da19945dc44d78cd619a457f8682898b4024a5a44b98dee18320afc6f102bd12de3328d0a895b1bc489642118b420842141c3790505051e32e8146894b10ac47a417382e205ca242c6090b0d0e5e2af83968907185c2fd40878102021a226c56309090a9e5e08bf7089a2eba0c4c85510b60a9c0c4442f885e2ef20c4c9bf03122e2a1dec669077911e61be8375131111d61a88a7a823f016408f440984de1c9c20491ab08ea1b1ca0b918688eb019c274842288b30df41ba89e4889729040c48c9888772314339891c88671b6c61e432384de0c8c1b8957d08da1a32217cbe505722f2a214c4a1029a053c0cc442596b62cdc15c8b40880f0b5c1fa43e587720ed465c41cd8a3a07321ecc5170e250e961e291be870f11b4a06433f8aba145c1d980a680f701ec8ef844a865b0e1c59b431b81962382178cd69258a362a11cd3f30ecd039e8df91ab01a614ba056cb27085227e40318258814f1b3405388550dda1aacaa040a78fc21a92044c8fb06a2143a036c239063501ae98793be8083009c0358089008201b41748985002a0f14056406d804e13ec044804100d60e946578861015a47441ce93be80830224013806d00d6010417489850036005405383e52aba412431d838d05e1010601384fb0082039ca08849f067d039e03680270082022403580e7065a48840b340e780da009c020808909f601ac22b816701ea039c1ea949881130104044802709f60e960ca83c50749065606781c32c6251aa044c041032a010401384fb011200cca08433f878a12e2044c041004e01b403595b30112039c0b3413b894204ea0b3c1670a0e1474662416782ce334a085c4a10f6d039e18c809b2832588a044d5b3060250a4073858923c101069ad8027804e022419f80410112009c036806b0056160c3668b31001a325408589e30dd20cb441a816b10aa528c418432d8dca0cb21b6c0d90c59042e00689e30dd2042c00d80d925ea0db2085c457001a056408540898082) (q (ReplayFast.packedGroup 6 0x17341d6805d08910b965fb835115a1094e0e082af00ed070630d85830b52074492081c105ca488c14b829b0e8a473ca35815104a60e749bb80390332001c2008fab075a16ec409885b080b059c37641c183820de60e187b28383186c0b380130b06028c0e892410dda21544078253038210141d685a91b9a0de48e4963f080110162db85971b990de692086ed10aa203c2d483dd03a237348e48401036e15dc04983e91cb6583411e8a888383074405185830cc60a342dd83ad002607041bc861d2455070639c80e7244e07040d64253a482160c2d4821702ea094c0b3840506f258fc23cc35108f118761a8837d132d186e05182e903ce185230cc86b2b7a4f0c5fb46158076098a308c0f520320af4add921f2c1d18360f380228c13084c9df45fd8892111c20e8ec686db01641b640238076008a2f8c0f5011d028e2f880a281df03bc1aa835314d1057e0af84750cc616c469f86ed10aa10b63f087fe82bf32142fd84750d9e09fc0af836a84ff10b413f9168828f10040a345fb8f920d441e4440188020d445f5415f98fe4eb45e789d102be2f7a2fcc9fb03a2160c2d4821708ea48ac2ae835106fa17e22fbd3d917f917c62d485f089eb05842fb84f48633052407a8525063205842fbc3d7010517c62f686328bdf0e8cb3995b68bdb08342f3c1e704e9177637285a52c4a1b2439845c78e0e195a1c2c9cb070a30ca2dac1e700ba4fa2283c01d027d0e1636c8c7e8473079c45141e58b524ce403b81d103ca51fc0a3d22b06d6272c0a383851435079603b81d10e6a079411c94e906d60df428e850713e116260f380768b0f1284069810c8047017406983c1004516068b4922b061a12e20f9c3c906a6250c0f988bc8ae30c242b843798b061bb442a880f239248a461989c906f22ff4b1f8b948ae31f8440791c90b6a48a435b837d061612bc50744f1a71658fc64244d7803e5532219c01f23990f361e6865087cb515c5e28bc6845300ac08ec22902390ad602f93e904da549a08ec7d309ae047415a82b980b251aa15ac4f10aba13c40818715068e177415a8c4f1872192c61642b5868e207c2b882b5186a18541f242b5823a056c15c843311320ad43764571868e30c2278c4d7023a070c15b84eb80be05e417484eb09e1135e3e9811d04061c5426b4519909252e40dc44d78a32160408e81c30b0e146426b8bbb084b10942ae837b0ae1161e06592bc8b03135c41a855d1de215c2291c1c309250eee2d283ba8a33047428c81c30fa514663e984930239119e23384408a271dc494386b8898f0364aa6426d838a06f402f82e927d249641368083083a0084a3143238646131a280c01f1f5513c617483a289d741dc92c43bb8e0e0eea249c0cb2a9911d627883510a010eee32986512b521932175cdbb07210aee379837510610ad642e880910b61c4442a87cb22ba269208ec11d0453186c2d48228851b3e8c93e411d805604720edcaab0a262b0208ec11d03b60d1c15a411d83b60d1c36d811d0b521f4c4e882bb101a30042ad86ed10ba20241468bfd293a0eb44d082291fe60bac2a0428d8dda217440488550fe63004331855b0b52027c5ef86f1051a45a215dc1db068e1b6c2d48bcf101a1bb442a8c0124d608a20edc3bb03b611d415b87d3170e31644f08c6306fa156c33195bd0576074417493130ffa45a41f9851888eb1f145c389e1187a0df406284b908e9076e0ed83bb98b2147460f41db89261f4c0ed8b8718b22784604855b07761bcc9ae89bd22d2204c62286ad136216ca249c7c503b62e1c4f08c09187a1bcc0628475939a0eee3318c6285772e1ca9695e7160d027e250918307763f0404f82ba880f0df44ed43bb87823fd21bfcbe90ab6268415a8baf1212120443242eb9802156c8d591bf09f62ebc2408593035e034c48442af80ba0a92146c55b18020a345eb82290902164c0d783f3121108c6331866b15e107ae5e793a717ad076e39081ea835b275c2ad8580823b16a4015811c82ff1bc455d411d82fe04741a3807703a230944ea8c2d06fa187c6054097812e4b720bfcbc1023b047430d8228823b05fc08e834706fa158462c8475183d047615b81db043619a49bc889511262fa460082b506fe1584376885b10ba1c44404811d07ea0ac4ae682af0359076e2b0866900ee074415a922a82ff27441a389e0815b05fc5d7407780ee010417591270e9201dc02080ad159501de05681db05d6449c03b823106a22f02118ca5b06fa263203bc2eb0b06449c0ed870107760d441aa843b080e01dc1c683012c7e2ff4600890923162f5c36c8507028e1bb4118885b0e220fd203bc2eb03b60eec893835123320bac89380770775123e4e083791719101e1a8912717d10eee17581db015a0eec1be899e8777449c53641db85d6449c2038351178202b4175912702ea0eec203835103b6123c2c184eb08ea0d442498baa89d702b40ed82eb224e05d41dd840706a2123c2c18be509270d4402086cd0c7a122c2fb91b704623bfa247c6e50de21bcc3778bfd0b4a160c2ae8bdf173a0c043a844758a3a05fa203c0ad153a02b4175912702ea101c23a851d151911d62c1817f1519101e0568ac087770bac89380ad0082085a0edc0ad0082076c175912704a7085c0ba825306a20eec379929b2c7e2e721ddc6cd10922044153425394da) (ReplayFast.packedGroup 6 0x7543c886f307621c2405d89cc827748ac0468163061a26dc0848b4081fb015c078804f0b0604ec68c843b24821bb442a87e101fa45a40b181eb00c5058e0468581168103f61e480fd033a21ac0ef828c8277015c078804f0b06035409d405782c6015a0b4cc4902a5058e1f9816680af013c1f980f10b06058c21d888702d22fa45eb805717bd05a602780f102c6160c21d888702d23464092808d0de20cd20b4c0f1009e058c443843b07e6160c642816916b626f45a3416981e2221c2c1808c82c70fcc2c1843b02c62fa45eb89d10ab626f4915929b03a205a20b1c5830876058c4db8b5b168e156c4de922b0dde07445b68169813e01da0b1c4a10b06023c42a808d02bf1bb436c8a1b0ab635f20abc66b0cc608c41a88a5082a71b3c28c414785ba0ffa0a2c08906a23a145604139819603d40e1840303ee04e2078c0f1009e4f7409381c301e2013c2c1812b0926109209fcbcf13d22eba09dc835245604c4046830d168e2d0425c860482632fa45eb8b9d0de626f2095c1c309263bc207ecb5b0aae2d02078c04f0386033c0bb81412012160c07e80f10255049e33181268257059c092812b011a2d1c5ad8b2728562dc436c8ff282572fa45eb8c012a2e2eba092cb51011a2f7a07ec1c301e2124ca5140f18386033c057c31b2355028e3358d38811f203c0f1948525910236335837b0b09022659d8be880af1bc44de404f8056013c044804f18d6028c02b95f90026598a02bc04f00ae02261748c6a80af013c6358057054a028c3dc4057809e079c02b406b87460e4ca0380831742578c194810d24f2007c2d39557083a547c8d0405783a2160c077801d00ae0a3427d8089232603f202bc77906aa0d44481404f809e01640e1834080a30e743f4404f80d6028c02880f5011a01dc02781ff055e015c8c593bf011e02bcab883d70bea11cc3a040af837e1e9409a800f002a1122047c01f002e17f4aaf405780ee0abc0ff805701ea1b941ca839b2ae20f5c234808f026a003caaf408f89f603d42c180b70262007c04791a3057a005c9c082a2811f11941af8cef19d632e421b89e713f1013e07a82af011e06fc1cd9571009e0f5cb07408f81ea59c4ae2408d8c3601ac02880570bf603d42c181d1003a023427d80af05da0a5c00991cf026a023c0df87072c5d02be30d80a300d6014402b80f5003a023427d81d10bf61b94ad980af038e03c48c593bf06021ce4107827b08d25672078c6e50b060e341c98145011d02be009813e811f16a4200922b08f2058c4e588a5091d015e02b80770782268202bc5250be1014630d8103014609f42c186cf00ae17ec23a808f00ee10ac2938e091e06017474c80511cae00540088f651d8216c418693a910aa20c40b489d080a308dc028408f8c36015c23a85fb00d6040c051827d0b06074400e85f90856149c010808d011e02bc009829b1cae27f49188e98815f3d440e88f3f00260ab472b89fd047a4b0c4c58a5906fa56f2047c6e50146160c2d4838d065e50d42d2814680af01ac37280a3011e01dc02b839d015e55c423480d300ba0f048d58faa815f03c40df804f01a61da202bc73f2b660a9414f8057024a1b941c6839323ce11a413d408f80d61b94051808f015e0a5c14d91cf0b0e0e741d0857702ae06a4ab8846907823eaa057c0a300d6023c39f86e52b6604941c68393015e071c8ee822701a650d4009823e824b0e8c097812b009e0432057c0a300d616a430d808f0e7e13ec0e886e50b060e4c0928587010611a420088872455023e03586e50146160c0478297239e51e40f285a508d2110a047c61b02ea028c2d482170916074403585830d9e56cc04784fb245604ec0e3875507460e340a8847907120dac99393a90312536c057413b89f656cc0e88125074604bc095804f281504963728583071a0e4c0a28384811f56cc30d8175014616a410b8583011e0e3409d84f10aee059c7c3827f08f21502047c08f024a0084260414588d2020a035c61b028a057c0a987e9073a01aa0a9c15f028a070430d85830bf601dc304838d072a0abcab8928709e2087c27d824d0c3a054c1c486d724fa45a442a85b1085909362fd8663049a0d445fb86d726d245a2126c6630bf62b4436b927d22d221542b88a6c843f4764308415f828a070430d858303a217c427d815306f2094a0a9c61d0b2e49f442a880f0b6e054c1a88bab076e2f2a0a9ca89076e2a9a0a2c1c10c36028c2c1842f02be070c12681530c5e47340088adb244e05120afc1c110c2028c2938583085e3c0c30d81030bf601dc92086ed10aa216c3f0881d0aba0b4c0af861d05ca0d4410f8bab06662f4a2aec8610a4e3c0c13e8641054a0a7c00792271cae3c7c15588aa885f070429388610c36028c2c181d107ba00847b98f6506f2160c92088610dda21543f085fb04a60b94354835115f5054e2d48153042e10bc1a885e0849b186c0e081c30926160c33181530aba0d4412642e5933629a45588867154d057e2c1924108ea1bb442d871110aa203c331825327961a8c23b82e50b9a19c41d685f72c7e3fd40af42e5a48211d437688550fc217ec3ce8997155e299c4338aa484a7160c14686188383488415c81c10c36160c03b825305a60b9430fcadb06a2300230ec7ab15990b96920866302ce1bb442a885b101e1c44351847705ca))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c1ee8f72819b06e41868286812320642ed40258c2e1c0c240828b24d6105428887bb100a20fcae6840f0b261a8c0128091030e5342064c6cf109e212440987e3019a173406440cd97fe4f9c6b340c99abe4f9c5fa40bf9a660ee46b540b1841621840d48f5c811f002c056408d89b2326a039c6331f0500c6106802b2cc605d412d401981a60064026810304360c741ac878f208204942d4803105d21834ad9821b063a122c0d481c10b96083468c831902a226642bb80c71e323ce41558204806301342d480190a52040c10d831d06b21e443e181250056032421580731a8200c400586330d1208d41ee8f77019a14cc8d58331075a15b41d5852d015900c66a080730b5214a43678d190162161ca5580c7109e204c01881d104560eb4046403180763504106802b04be18045b9808f1805006606b860d009a16a406880d700e6040c10d831d06b21e5438d81250056042c0058633022e15dc0638ec5017e3c1c00c803b1cb5006601880191d39045e2509183083e1d547e0844e821701cc01586e5041a34642d2954b03aa1d1432b80b1034e1804a5580c70d0a1c1c35c81c7007a1cac09a824f027e045a06bc12501920ba4026810304360c741ac87950e3616a424581a901ae002c319813d1e764c540098e5281af0ba4ad9963f0206086c18e83590f2a1c6c372820d0632042c06385c70aee3aec042803d214a3942064c125091601342d481a90192035c0af800b0c66031c2bb8f8281af040c10d831d06b21e3c82085cb041a34643a2809b018e15dc78c960521823d347fd8f26819301340d4848b0b52035c081821b063a0d643c88733094e00ac22a81d5001618cc0ab8ebd266e0c2c06441d5841a34643a2810a83831a24245800b0c6608d47c281a983fa36bc5098cec834310449418dd4833b290c2ad8db2819b15dc06641898d9e3f5ca99830d17e905d630081d129d2054c5fe41738b32077c37f84a1264a0f4420882f704ce52449d54169a3064b3c029918f0eaa06849b240bf8b52002c0e8830d017e2bca0b1c4ff1b9d02ae20c85a90156114a0b0cd03079634920a3c6cf109e204c8e4815317e9015e056814700ad057e292828f0cb1051e367884f102602b48e48147166a0ed45924157940a1b3c8d583ad0042006c0ab884f015a204c6e786070b2e2eb466b8b2482af290c6018b730b9234ca08bc1d1011b1b3c8d583ed10921fbc32c84bf0982125408b84fb0c020fec04640ad8d9e02b4a998b64828f077c2d68bbf2bee2eb2047c1df0d9e21243f7884f102601cc964808f03720eb427d86ad0d6e023425f413f8d9e213c40983ad0b66165419584b51806023c5b9412789420662092d46b0032033c0e1817728d6003c0b9804d0206086c18e83590f221ccc804815b094e16a400d84c501ce54d42bb80c71a3218cc0058f071d8a0c3406440bf8aee16a406386331e0e077c60140ad8d9e028ca998bf48157118c0ab408d9f4203842698d8c80af338c1da8d24809f36cc2ac8d32809b00ac027804d0462013c02b804d0b520d4c055404d809a015c270804d00ae013c2c180ad03e6023405f8bcf13a210ec0f640ad815a2fa402680ad024e0f9402b804f0b0631ac5e781250de204fc68c816b180221549358bae827f160c0278835027d049e0939645015a01340278583106a2e74379813e824f02b40268088815b013402b804f0b0602b4046c08d08b502b61a989690aae252a047c1df02c1013602b804d011e541ca80408f809a023c0938057009e0d4c21c80ad02c60d4c2c181df09f650444ae86f101461b840a940ad828e2554517404d811e049c02b804f0b0602b45f48583009e015c0478127015a270c48486cf13a22f7c21d81af0de2013441888492b821ab440288110ec216cc1d6837f180102b61a9896908b602342a7855b1175023e02b804f011e02b40af8057009e0d4c0b1c8e90a3a238a056c08f024e02b4410852129fd02b602b858306a60dec0ef80ac82c305a405141478a3a153c49240ad89f650444ae896923261bc42a78146811f015c6358057009e116c056812700ae160c0b08bdf17d21bc42a7808f1a3205ac5fb8c01294e216c149828d08ee1c44144408f824e160c02b816117be2fa42a780ad009e5374047416186a602344ae854f12d102b602b804f08b6049c02b858302c202b468c816b10aa203c15340ad824e160c0278161295220d4056416186f6077ca51922a824f128409384fb0e61057e46f852115d1055e0518bfc824f013c0ab8057024e058c2c1845b02be24245f489d1175e05845ce4163813e0e620b0c6cf09ee30020afc353011a07c44624157824e04c625093f8824f049ca3c8076824f591402b804f106a03c422d80ad8b0602340568bc081e31d3c1a989690ab224fa047c83502620d4c04688f280af00ac027805702ae015c04780f103b60d4499d40f180ae03c404785fb024d023e027805702ae0fcc0b3808e828f02dc0a9413b83be054a047c05701e2023c0538127809e160c21d8146814f06b41a889c2811f013c02b94550942013c1f9805701e2160c21d814702be215404794bd17d1015e0278127014e015c9ee40fd8076582205dc6e701ea052422e81610ae615d404140a780ae086c0788103009e160c18e80fd03fe035416f922b02762f3c44a889315ea0d5c4e88b9d014e) (ReplayFast.packedGroup 6 0x5c9f440a180ae027c03585a9018e15dc05040eda49a36ca054cbe716b2077c27240a1801618cc04cc52f044a3e1a035c39500fe0834adb937701ee17bc1e0810d002e3b1c2244057813e069c2d48057073e0e7404c80a90142127c319823900d502a601585a901a2023c05092f3001618cc05b814703a2004413140a1818e36cc52189831bae363428486de81330e74372820d0b4a589436485ed0b4a3fec329810d00220074120405780ae0ba41d182390391015e02b809f034e00ac2d480d1011e08b4979800b0c6602dc0a381d125e6004413180172b6a1ae2047c5a901a2023a02bc6e5041a56dc07d81fd07460f044b38fe30392454c05484488013078c00c804d026e002403f839500ae50a468c93cf2a920004111405780ae0e5403f807d0d2202641749407032e5524076409980fe01f434884230edd015e1ca95b701ee0932004c13703c6026409b81e302e6006402680a103d6069c02b82150d9e2124408802b0b52002c319813d03a2051c8e489830012369c6478ce309ee28da02bc215034e015a0f5c24d093e17b42d2832b0dce0804164933d1f764682050c04d003205cc0f18137049a069c0f5849f0dce08340fe821507460724050826104b618040e8801d0d3612fa116c22d097a542a116c0fb2a91023e1d6808e826f078c00c813700fe08b426483db0ec504de00c81e3045a05cc0268137071a132c0f5c1eb0b52093e31981e7027907ae10a8057805616a40058056826f16a400c81e3045a01340f581370d720e8c0e480a10c6651e413141eb8b5207ac116c4a1041a34642ee932528f2108428d825b0d720e54264838b2b6d078e0b98019009a08b40f1839f098d078e026801902e608b41ca838d03c6093c02683ed09e5093e372820d0b4a58940ac86c901b303642c684be849b15dc063848b035208942978f7c845b08b4a6e819b045b078c11683ed042a00ac2d4800b00ae58fc1b6422d8dca083468c95b705fa08b40de9266845b169407d81fd07460714383845e840316941648fbb040107f62d282ef0d721c1caa941e389424fe412683932c8a132c36785a9042a218c3cc81e303d607f4a3c822c83fb59140cf80e903f9078e1ca83812c8a1b9410685a52c4a0bcc0f1812702820d8c64d424d89424fe40a69645099613cc0f181e482e701340b9821e847f0834a1e83692b6d016e3b88513250e083411f80830726016a11fc1c500aa05f4a93801104b5016e10687710a264a1c25186e72c8a0e8c0e282790922020c5d0853105a21794277805b21a605c4222405b8582016c2c68448843f0c5c6b541ed841a087c37281ed0bfd087e36295852a1a06620f6cfd103da087a118d5ef08e611b410fc54701f60af20f2c20d2b6e14d49bb950d0a9105ce02694af03ca087c00c802b026208ac2da86e7009a3434296943902e61432115c52f0589089e00586331f15087e026804e841f1284159873083b751e40e0820d03b608343b882ef05ce0e7435c82e300720e1a0f2c04d03ca083a10bc00b0c663b02107c0451dea011c0f9c2b52c8a107c02d82c924ca111436284d721c6460a0f2c04d003207940f9849f27f2013a0fec771026e1ae406c9479099e46aa0f2c1e503e752ac04f8a0483cb07942d4819b03d507c65ee8d9719062d3c2cb8660833714bc0cd41ed88de15fa0f5c633001614bc112848b03523dfa0f2c20d0dca1694b1286c91a32042c0f281b7a7f206dca5541e5a97628143b881e3826e1ae4106947903b70364287825a82170834372852f0215075624e84ac83370f0406c84c082171cc436494c881af1b742a78430812f077c04b403797fe180c5fa40258d9e3f5c424830d10221f8c4d640198032009401b406586120df451d8a37147e180c31b4025833601342d48065004a58fc0ff863300161a2411a852710c23e2a012c02b004901960cd8703005601342d4817503fe042c43080d700ca0dec5d68bd509062fd2032cb65164a01945a2419b8056013468c8025833600ac0ba827d0e02086c0ea837511222f9c5d6802517fd07563808c97190e31c444f802483372f341ba8c7a804b0edc012417582ea2bcc1bb8b9a82eb0dec1ba8b14822f16a40688d5f1ace2f3459f8c7b0b2e180c0cd40fd975a31c459289f703be031410e4065876e045a01bc04d003200ac2d4806503fe132c01b8633001605d46b581250cc6075427d952501fa02dc0a381d103be1224174861483ab198c2d4800b13d233c201bc065009a07fc265814901ea1b9c261810304360c741ac87950e361e3c8208737003200ac367820d2b6e3e843a2838109ea13ec0ba8d6b024a198c431879903aa2eb4638958b22024a3c86080370076386a0eac6630a7105d60ba8ef480cb0134081821b063a0d643c987530032076c08185a90a4e2184319800b01ae042c704806503a9076e02680190b5234642658861016235ac0ba812503ab198c29c8cf0821716a40058633021501962af855700ca149c43086330016011c0e18eea81af149c4308633001634f465b80d71abd05d629180468163122c1e385270161045e3038597092e4cd496287e50fce045c6014091812224d20afc497060e181208bc813022d055e9ae8c7c827f0bfc35886b3249616e2092c04d1bad045e36785b30b6e1bd418286bc8217372c6d78ced1ace14442938d8901af)) (q (ReplayFast.packedGroup 6 0x34405194ab140a12840db40a39bd604ec05180b7075a46ac32c8577018e3c1a050cc410b5203441ac888911162afc53c899d0f221bcc2ad8153037202e42cd859d0e11023e31e82251e050196032804d18060134045c34f130501ae1a7897f2a7a23c2032c001009a2b7202bc37d06ea2674b228a7880870994a5886a0807348b435b86fc80630d6c245402d872a03dc19b4003a96e273a000c02b009a300c000802d006201341ba8003071a326a001c37d06160dd4174827d043601341d18c9b239e50a468c8265046a1a24032816f02e23ac475a8003055a022a018c02b009a300c0008375005a58fc0268c9a805b0004015804d18060066026853c801350e43738364800300b4004800102e6006402686cf0b5200c417485291a82212440880431a32015c0e880391ad601ac08c84ab23f225ea035c6cf10922044934802b027e0f9c035964b018624f201cc1d10d9e21243c3802b09ca016c047851500722fe2047c6cf10921e1c43487e700560644a1b806b2c95016e5e6821d18f5015e17491bb006d010e004804d005a35040b986cf0b5214a4424881100620ba4000801900564f4c06480570056016cb19806b00860482035c1e72375016e5e68d672c7a357a02bcd6b0056032402b83b9028e07448dd8d32806300b4004800102e60064015804d00d600c46b589830186300a018c00d192a16a4aa286cf10921e1c43487e7005602a401891c70b5232bc01b84b325ca0edc664805b198501ae2d482350d1232bc29882268073087448d4031979a31ec35d8b3e805b0004015801901be00240b9804d0d9e16a429480c1007209f41748d4110d21d0c0478531006200b4657820d0b96086c18e8ea91d5e0aac102876520e21e543be835921aa048c75280e1073e56da02bc0ab2c6d00e6004800102e6006402680391a3200ac29884630182037c65780a1062a09e47564039809a006404740098002006402685a9007200240f980368013000400c804d0b52002401b4043ac7a592a01bccaf0a62082c1e381a909163d72004c03902e60004004804d003200ac2d482b501a2015c0218d6b2c6601ac3019635006d01aeb19859707da062425584a9019a300a02bcd190b4a015c1ca81591ffa1c1c2a2800523cd015e68c820d0dce56dc07b82fd03fa1d7c0c2825a808705cc0008039009a16a40158019056a03441f686cf00ae01ac1d680ad019212c4021803680d750a40a591cf04e20e34008801702de1124223872b20a1015e2d480d1022e01ac02b80ab806e1b3c424878710d21f9c06485af286d00e600480010032013401c802b0182037c2d480ab1a320042055c02b0182128c06f81b3015500e6000802b0032037c0048173009a030401c80ab995e14c4052c1a909163ae202bc15d0c06062a01cc3ed00560304373872d01be00e4047820d195e14c475280570bce028636785a901a221240c88787076e03f2047c02b0182037c2d4801080d71b3c4248787015221a43f3814703e24b945fc804383be3e9a01cc3ed0056030406f8039041a32bc29885e70dce1cb42d295a51d46010c1068ea91fc64f3475c85cb12ce06ac015821b0d9e16a406888490f0e02a49268563031a114404795b700d63f1433c8260811f0c741ca839b03923abc04292fc80d7497416482732642479201cc02b01821b9c39685b50b52002c1f686cf0b52034443487e703e2045c9e992e4802332bc29882168013013400085a9016200440f980088023013400c80010a5600ac06080df1a6a00447528057143237940b98039042a181202bc9491aa606bc50a403980320004026852b0056030406f8d3500223a9450c8de5001205cc01c875500ae0e541ce8fcd220a3abc7618eb90d32049202bcd350b520e8c17480d10c0a35aa01cc41f2306152c36086c50d925434321833a802300647f189670002013400485a901d602c42e983a1073e17bc3484009800200642958d3502e6013436785a9001215dc06380111dd209341f682b501a221a43f387f91ad60a040da811512b5004600481ab1a6a031c1f686cf0b52004410a80ec802306ac69a826d01a203b2004c52b1a6a00ac06f80c10aee031c75f400182e601340008009239e3464132823502363752004c00102e6006402680090072015c01c80110b52002c11a8dd508324a0c1d6841125e6005c2234057805601342d4852908c61b3c11a88491022023c25081a1264900e6008810b0bda00e424f83c1021a005c7d54039841a00ac943947900720e4c1ca825d01061ae4300825b0156003c0529016807300acadb838b0589004602b85ed00d606a4231820d014216a424f86cf0a5220c441f8731007212fc05b8011073a00c2050c02b075a008405586010cfd00e610686e50b5214a401595b70072138c2ff82490cde180434f87ed034501ae3bb824c801300640358008811f16a46d98dd51806375c6c68da11b9e002c96e830501ad01aea6e819a80130004026800900af16a40e040098032013400483952b6e03dc0a6824c8013000402680190012093424f820d0dca015c19e811101b1015e24f82fd01b100262d48009041e076a004c20d03da08c40f2400182e60064015804d03c6002404f805706020e34a148d1922ce4f3c00083ed2a92194404784670445015e02b806b072a01f4050849f01ee55240cf81e7021a) (q (ReplayFast.packedGroup 6 0x28f425080eb877e1312061c54f110e25746ce95af0186566206bc55b0a9e087c0278da10262290a05ec4a1077e52d2017c04d005a00bc05e866715e902f6a7984811806147405e86e717ee4054075885b10ba20d4388880906020e34a6f86a30b260cec16981ab2bc502f628e86cd09024ea442d885d10ae1c44404869f0d46164c33782d303560e8c1c9838d017a20d4424402d8dca18c42d094e5041a4d9c23880d70d7200b43d840d783de04a2017c04d005e035c07686670d4e03dc22d40ed86a603b441a837b03fe116a076c51d0b061b4c24080eb16ce25dc0a481ff04e6324437982f7247246dc8f5866f05a606acacc83a324a63722075c51d0b06120436b901522d2216c42e871110121a7c35185930cde0b4c0d583a307260e3405e40d78152013401780d90da6120406b85110a3e03ac30580ed2472260c11a80f7829207fc18f40ed82ea0dec0ff88f081d725d49108d5e81af013401780d90da62dcc6e7837b0c16035a06cc4cb07da350418085a324ed035e24091eb247246dc0d5866f046a0b4cacc83a301870e347fd402f809a120401785830a3a49047f986ed10aa216c42e87111012164c0d580c30cce1a9c196942b019b168c37140c38b061b4c34f86a30cde0b4c1d18393071a02f441a8830817b325404bc2732b3100be026809702060c741ac87910f261f0c01780a98cce2dca017c02f0a0a3632017c6d309022dcc1bd80a9017a158c6e7860b1b1a13fc048856b0ad237540178d6b08160d2429383af0766105c699841f1ed100be45688af015212848b895d72306122c6998df70e4648e401791b6817b162c84b88070d661fbc6e784d11b19025e04b866708b62dca04bc2250da6120404b858306a605ac42a885b10ba0aec38888090d46164c16981ab07460e3448e4097844a14bc04b853d017a35046e784ff069237e205ec9831b1a48f46b540a9818e0fb484b4097844a14bc3698481011a122c1268dfd237e0eb41ee8f6b02c2025c0ba96450151025e84b872f20b502360f7843e809b00045f88001009a02f42a7855b0aae156404b820d005a023418c80c8811b000404680c306a622fc4ab81311289025e0268001012e4884064c1390e2d030e00094ad1ab204c451940bd809a4fd42408001017a346410687b501b601940a480f520324efc139958505e60e046e28b63191a160c3338361247252c46df40bd800201940ff80bd24420b2a05ecdc516c636e464690150cce0aec42a404d8002025c026809d8ab651f42918a34809b4fd46bf804d1a321ed406d8b630cce37142c189bc809b35fc282800b0c6601345b185270cce0dec70489bd1b8901362408b630cce0dec0268db90c66002c1e58dc5137a0fac6fd409780020192046c22f1a3901964b883531b89016e36e860f1ba6167c0af40579b32072c6c1404d9afe072c6ca4025946a2fc40628d5a800300ac00040198a7e025a007c4572b65000600780010b5214fa007c04d1806003c00c8065038600948e7838d2b5e0a641a04025809a08cc032800f00320ae40e18001009a009477a8045015e017c8e681dd016e016c2ab8c8709ca08ec3c485991026015c6d5405b98f6016c11d87890b32204c6b180578b760eb4932402580ca003c00c82b9009a02b40e18001004a2b6464b81dd06ea3f5c0a993e5024100960268065004a0dd464d4025809a00040e180ad004a07742d48fd702a602dc8e6820a804b1b3c5548a7906ea0aec3828025107e1e341d683b915360aa438e91cc803301341198019009a003c0218065000202340ff838d2c7e027402b81dd27be011c0dc94e90d6e28ec2c887831ac5015e023899d00ae2aa42bc8ab3018a1812046c04d0032011c00780430d9e023442487e3109e204c05e8a2d142a07844fb40bd809a011c046800115ba07740a980c51ad50066026800f00860194119819d003102ae55f855b1339010e265963f1a810066000804d00324f7c367815303723f5c05b86b7075a46ac521804301430e3404ec09d0dca1cb2021c6592356031c64d82831b410066000804d03ba2b72007c00f009a300a007c00f00ca010c00c804d015a000462085a901a2040c18e80a1043e02aa05cc41f0e7a1952057cabf0aae2aa2056c4cb2c8a0fb2055d22902b61b3c0a9884f03723f5c3ba859b0b3a165c0558dd7107e1dac16b82430d460a5487f91210e4a060412240ab86b222244458aa90f2202f438440a1809a2dca021c00f00ca0134054804700023104081831d008607fc8e780a304ca0282054d337296d028662085a901a202845b940a38d6a36cc6c68d6b148613f41cb40a18d9e054c427939d0eea090c4ce80c51551010e0238c410b52034436781750996054c05094e9109e06e43ba8595013e4e741218043270e0c52021c047109e1c443ba824305ae010a04fcb3f018a26d2007c04d001e300a04bc63d1ded003e0268001188216a40fc8065001e473c1c6809f012e51ac19395ae813f50e437286350d1208d47844097871a025c31a809d013e06a42458efe812f0c0437285a50ea21cb2007c065001e02a4026817500020194081831d01422dcc620809702ea16a406881f90c7a028a04bc3d10a5a025c14882d7147d02a603280a9001f033ca3581c302ee003c09a80af05f902a60268175000216a40fc806516e631042d4863d0b52) (ReplayFast.packedGroup 6 0x3dfc7b9847b07963402026cdcd090a300428e86cd1b1635a4353855700b5006600c80d6808f000c00480450b06147469f86ed10ba202442a87e10aee024c0e680471a6202e46a285270b1601341ee8f70809b1aa41f18382808f147469f86ed10ba202404981cd10aa1f842978047011a35149fe898106a604541d44047977a0d4c49d40458002370a017c59f120100661df80e68013375c001c02f00060d445f4802f00060d441aa821b0012153c00c8351043600045f8804504360512022c51d18d6156c03a863b0e9e526c4e84019814e52a429188fc8013000c017835106aa242428e84810d9a189457a866705ae1a8c420885727521bb40ff86ab106a1712001cdb300061bfc381802f0c4a00042408557003200240238ef5008a2cfc5e6964505ae0764351883f0ee6090c13283150b46014a004c02f0c4a1204001855900121284026800100321bfc03582d70d4620fc3b98785011e34340758bbe811f0b5c37f870303b2090c14a82650092473ca358a0507a20efc38c84be80d714340758b348033086c31e81f916c2188c16b8eff02260062026c001011e026c055893d069e2efa004c54f144252ec5ee834f0a46256a001cdb3001200bc02680a900021894240806b014605d499b96450005028e9cd862516e6171406c80ad18060764051404d805e002405483ed273618945b985c506f6300a004cdb3005e013400483f3005e086c0268009001e12840008625090201ac09380af23c20f1418094b502a102be2408625043618ec057843d0916380c70080bb02ea4cdc2148002817718942e28b72815f086c31d856e80d7086c31e81f927ea2fbc0688b610c460b5c1bd8deb236d0026240862504360004047809b28f203644019447001209e4035817515e62fec16b85c51bda044c6f7409b8a5e0e92026c02f04360134007809b000200bc3128481015e086c026800f07da031c2bb80bb0dca030c291819503ee10f424584fb1ca208f442340c38e5a05540ba80c30da60b1c6f48b9b0286273a061c4810c4a030c2828b450cce1712061c58b212e201433387f3136a2d145a7958d162902ee31d8f8309160f7c1df89bb00260fa2057d3f517de03445b08d9305ae0dec2f5404d890200bc312804d000200bc04780d9017602ba035c6d300d502ee2d0849f02d902be2408625043618ec055843d091638040358c028157086c1df91a5003a2612047cbef069e25ba026c001009a0894297821b018e15dc1268f7d077e044caed8faf144e3952026c52f043607e45b08623011d00be017804d158101d62d09479231a009a026c02f009a01d405580af005a030c1e9814903fe09cca2880bb24e213ec2b986912b322d6c6d48c89125209a2061c02f009a01d405580af005a48841e940af80022f841a9895f07e60322055c02f00ea013405583d302560352055c0af00ea013406184a1099202ac020947f004252d2061c0af00ea013406180b901af07bc02040c38a5e0894046848b29520d4c26640af805e0272055c4a1077e034c25f404d805e2b04017807517d2013404e802d06a602aca6b866716aa03dc47440ab805a02ac5ad837b0b0625a40a480f503fe09cc05784fb0a2e319c1ea8d4d02ae20b40c1800727b502be6d48c890dae587a055c02d244225a2026cbe9013a00b4061858306a602ac2aa8667009a23a45a18b5327aa0f2c42a88530fc21fac05c85271672125c917886709aa02dc4d580e1278d02ae016858316b60dec055852710c202ba061c6d90dae35d2057d2411afa36a48b483cb0dde37e41a48dac815700b405584a10b0602bc37781931b5902be920816722d102ae2c186cd015620c43788d90815721549208404813b00046d240759b6600be000802f00ea153c055851d0aae027455580af018651e401383bf1309030e00083f30c510276000802f00ea153c0558145005e01d42ac8a9d005e01d42a78001015602bc250809d0ab60efca5a899e815f15f40d68a610a460d4c467409d800200bc03a854f0156027431440ab959202ac05789e3157101d6061802f01da00bc061858301ae01d407d8c6b03fe0f3c1f980fc80eb000401780c31596035c083849f00ea010400e83c5097d041e0bf858301fa1d5c0ff8c6a81fb14743668481236e20c491c93c5212e45a46358a6d111e223452a8aab05aa0b6440295cd030e1abc081880b0f06443203ac07518d5035e061802f01ae03b6333945481af000401780c30b062b2c07680d701f62aac55a83d9137a0eb415f81a5067e2a7207dc7572c8a20e206bc02f0186160c07680011596035c078d479008103b60bf8a6d14aa2ad41bd89bc81af00040178acb077e2614a3c80c30b0600bc0bf8c6b0a4620e44de8ab4818700bc56e40bd811a14bc05cc1ef137502463058090812f00046e2405787861d72026c4fb011a1222017c04d005e153c2ad805717be27444f1808880af15642ab802d01ae0d4c02b80971ac225dc03a8d26812f14742c1901510b6025c388893480af14742c185590ab61bfc37d870309024904376885b0e221a7c04b863f0ce228441618057017a349a04bc5830dfe120442d87110d460b4c34f866f10ba202428e85590ab6030c04b81ab020e158c05c947f038603c205cc5d3073e25f4ad78a3c812f19bc1d18393071a02e404b8d2c817319bc05c82c312fa)))) (q (q (ReplayFast.packedGroup 6 0x50045c24097812e00041a98c64812f000448b409384d60e3c1b8409180b20a82047c001186a00ac5e383471aa5022e226853b2a21022678d8f850bb23db2042cf1d0baa3dba03dc73b0aed01c6000802b043e02241a3807080ef000408e850a80eb000408e4071987a155c62c401983ea41f48dd83a1239a178c02f84330a02053c00c406d86a22dea035c34306962f52032cab3068e297a031c5df090d016e1fc8016808b14cc2bb4043813e2bca01ec1c50105009652980250c46310457940259592188c5b0401f838613aa00bc0010b7a559467840158aa6166432d8f9b01ca1fd43fb88110f9e4d4c34a950880231b4c1be884e800719c41894001805600f401280030002005400880f504221e9a00ac0030002004400a81f525a9005601e8017004a005480480cb0805006e2b184b6802f005c00080110006010c02d801f03ea006c00a829d0549010e00b80df0002010c0018011008a016e0fa8984808b14c46578003002207d402240578b424e8201ec043000200f42d0801710c2149c02b40458916011202bc00109da122c001801103ea2614022c041002a06a475c8efd1c9e0c3411b8a6a808700f400085a12742000a01ec0030002004431d81f5130a45ac2e1821300361afca6f955e804b0044007cc6b001d005e00180010022005a00cc75d2abd005e0fa825080030044000874d1b8900460018011002e07a40214011802e00040088019007a4024012858303fe370c5f883f11ab6347c66e8c8d06ea0cfa01ec025002e01dc0e88001140200642c1801103fe0fcc06d8459059600f41de83f1191633646ab8a3105ee03e429b40258032148c0008dc30002005c2c1801100320fcc165871703fe036c22c803d0cb636fc008801907e6000438b801705960274000858303fe03d45f88d5b19ba323451a8025008a1abc36b84af1b721f7cadb823f1f421e641c0918f2b16050c6ca40459fe648bc2b184950932460c6ca403da2d2356c51a80250211005e0018011012e091c9de8017029207fc13d801b09cd005e02293bd091606a402c81e904ea082400b8caf018214c406f8eb8802f4ef412381e90dce200c13d83c50e5a005c8d5401384ca01c2008c003002607a401e80111b12010e02280408023010c2c1803d002221840018013006a015c6be92411b0633146c389a30dd9015e0f4907d0081010e6c6803d8022149c4308003002600d40f480430082122c0d4803d1b9633b41e583dd1ed500f60f48041006a00f429381e9008206a4430848b006a0d240b18f6a8087000c0228012807b373c6788db301223752008c0110006004c0f489bb008206a401a93bd008601246eb8cf11b66373c6c68c031a66013c04886d30cca3754b1f84e719360eb49ff4013802600f4000848b10c202c4293858300ae1b643768cdd10aa1f846ad82fb1a3d015e1e38d731a6e32fc88e8cfe8027000c00882b90025014e378858e8027004400182e92b66093c68c8151024e004a01ec0110a46000c008800105d256cc029803d00ae34640098d190dca08340a881991f424ddc03d83932246106ca89844e807b0ba4ad9800100ae1b9410685c71146071c01e850680af002c43087171b8a35fc0128d5b2482560a029c0030c1a0042009c0011b8a36940b38d7f0b061b64009401180060064008802d80b24ef2008c003002200b429580df1a6a00640f4804101820292016c01100061624115824c802300b400182e904fa0044022c05d2779004669a80df0a56086c000831d1792004475785cb041a17bc754839505560814838877d05b6435404292c0805b0064297808c8033000400c402783b20e5a007cadd0116300a001c0270006003c5468351175d009e013800319a5009e0228027001e160c0018063005a33bc6728baf164e1b5c1a9837b0cce24cc096922119710116013800f00060112026c00d0875011e376885b0e220fda022c58300c600b4920816719de2ebc593866706f604b48b48cb90ab202f465440278002000c66e400f800633c2004cdd5286200bc6e740038012000c6d84009801e0024001861e801f011400780090a3a160c001802d009a009c1f78c011b9a32641a986d70de626040a492211ad2011c09640278dce0034a6f85a3232e092c02b8026809b0114016800f001214742c186cd000630046e68a4106a649f42ad898110aa07fc0a4844b008f09cc35380078b46001a022c003008900660328bf080271bb442a87f31afe28d4646958d1b29003e004851d0b06000c000801901de003c023804d00a6149c02d807500d601b40208ea1091602cc2df8013020901ae307806a80eb155c3138351179501b62d085831a7e1bb4967841f02d21c1c75084950eaa140c3278d6900aa241202dc5830a3a34fc376885d101221543f08577012635147038f870b1601ac059805a80d7147469f84850d4e45a202dcf7107c60bc2029c0010006002400c804d008e160c28e8d3f0dda03bc42e880900ea024c0e68053177a0d4454c40538b0634fc37688550fe6148c050806c809b2b1c1a88bec808f000c00480190b0603bc31d8045008e014c750804c80a715bc07840478a3a34fc376885d101215dc04981cd1f0e34c42b785268033000c00c86e5041a011431887b08033000c00480450b06147402380190a4e37340268349019a010424582550b7e) (q (ReplayFast.packedGroup 6 0x47a048c26f018e0b4c048408d84de017c92c839d0645000e0b4811d001e010431f80bd024a049c0aa86890056000c07887e5019204640468cf300d903260b4805907ba059c0b740bd801e104c02840b5816a0482028c63f008205a42cb812701f2055400588d4801f003c0a781b7017a11ac0c486c906de07d402840bd836e053c04985ab00324dd4933401982fe0604041400f8032058400c8fff01f602f4007804500b23ffc00c856301f6049408c808901924594060400f9ffe03ec00c800f00b2122c0b081a7024a104c0c68f7a817b104c092400f803202f40b480351ffe462400781c30636058424580fb024a046404484a4817b00647ff85cb02aa1a2406f848b02c202f206fcfff0b96055407d859f0032069406f8247277a099402481610c8a20bc09287d1257502f62e5863b017a3e1207cc0f9024d06de0a780970d8a07d43d6418b829e062a074c0e90ca505161a18134822b04540258144836b03c406281128367166426d8419039e01d2026c0db009a045c38581af893a04820d6c141031106ae06b818883534544095419d81ae12ea05ec0a9033a02f20d3c11d0aca04820d2c54f0aa604f20d1c0d7014106860c2818a802b126400a4017881a005a0cfc40f002d0676309801683370ebc00b419987fa005a0cbc3cb002d065628280168327144400b418d8a66109a04bc549012d062e2a580968313153404b4185883e025a0c1c421012d06062b9809682ff15d404b414f829e025a0bbc4a3012d014e2a7805282eb135c1e341738902005a07fc0170f4203fa075c6d301d637820b8c75d075a13e400b416f8c66002c7bb416d823a156c089411785ee0bd408b413781aa04d2094c137068604a2085c0d5021502d607d8017076a02d404b814f133101060208dc4811b0104046404d808201320b5c0410af5004e020801281d70104075406b808201aa053c041014d03be02080ee81b7010406d40df8082037a021c041008505a60208dce82c701040b140098082002205fc041017d013e020804e816301040584037808200da0b3c04109fd058602081a882bf0104105415d808210f2068c04101a1056602084ca82af01045d94155808208d20a9c041286105460208d40829b01042944149808222b20a3c0411af505160208c2e827f0104697413d8082344a09dc041145904e60208a3e826f010455f413580822b72098c041167d04b60208b6e825701045ac41298082315a093c0411bad04960208d328247010464d41218082363208ec0411b65046e0208c64823301046b541178082301a08ac0411609044e0208a42822301045a2410d8082277a085c041155104260209560820f00ac00c9657013503ee0208dd481ef01045b940f18082300a070c82304c1035e250809680f3169403c807d04e21512066c1fb012d01060008040817746ac04b40b3888e137c22440ab829e1402050c547012d027e9938096811f175c453408d811e37149ad808c811f1bbc03880191486375c32d918918060044416801301e102360508d6b011a02dc06293f11485023632e86ef00e235ac6d9808d102a204c3f392e5238e025c6c692870022290c02f80fb01ed02366b58017270a375a026cbe9139e2e6cac68bd4808f02cc1a44041821203340158107002e01042a180d7009a023402380712ac6027c07091690db6023a04fc347011e196c631408fa2d21abca878c3d245a16841d685c0808f00ac020956301ae041c06687db2a1e0efc015808d0212023c1a38c01008e2fda047c04101ae041c06687db2a1e027c1df802b011a005c084804d0a86539c8b4808f01563154291885e811f543c023810a811b041c06b80cd011a005a026c04d011b13ec046808e809b013401a80bb048e0994088810d18020df442c411197fa0d1c203410d891a042e41e8c5e81af041c06b80cc8083041c06685a30081042601580170c4254b2066c02b0199041e083822928d1041e1148566820b0354a628adc81fb0ed400b40fb837a4f8207cc47d002d01d603a87ec80ef0edc00b402580ee0092076c48b0da638140768be8819f033c0dd4013806a091c0098dce814b02942d284e881ef053c04985ab010501060f78040811f145c04740898766005a042c085011103d6051806c81e3035456e4085810a17442e78f14808350fc020404d809a20d2047c51d011d0396072872881df384c09a898281ab00ac06a40ed802e540c4b940d5800203541a1835118c9035610d80cd1805025e6d0802b17be0004a6a406d812e03544c1406b8002301c5cd834314f10196036806b00c901b6000806d14e103ae5df89cf00962bca073c65b05f103960158895000222bc1a3889c8153182c00b40a584de0baa051c0a30206025a04dc09b014a260a018c05f00624b3202cc059201202a424f9477054902a617480a881c30f8460040df8a52558400c944681b70d9c6c640d9893a1424959406d800201b462140d5868e00ac48440bd805602f2066c001056d030e2b080c28183154c06040c98aa244aa002c6850009031e33283f4818719b4b3040c18cbe542205ec61f15b102ee0f48019008102be369837b0cce21a2056c59909b502ae00091b8815300ac00740a793be0d0c4ce40a5812e028e1a2834d014300ac601409f8002037204ec7072b25026e00082291051025e0158001012e) (ReplayFast.packedGroup 6 0x7440114015803e0054001816d0da60c0c050843b025600bc8d98016803f005407b81190d6a1acc37c800302da0c0c08e809700460744188878b0fce064c2574015802a042c00a8013060601ac13e801f002a0c0c0178064803f000424b801504fa000c050812909fa009c3c180a6802b09f400a802f003e07440ef8041004a04640a880ab023a45ac27e85270c62011c0b18df8804b000c0898025000605b409380af0fce046406291c70239009613e80a50029007e08c80030226005413e802f06f6000c0b686d3024e031400f80af04b21f9c3c38001286e0c4417a816a803f1ad4188878b0fce007c08e40158246004e08e800302da1b4c05083750de61c143c682f706ba0c0c0098119012e03dc09b831103a2077c020808902a656c400a401f80060c0c01f4013826e004c00f804080271bcc369800302da02841ba8127109e20b417b8303002603ec08c81b50111007e001816d06ea1bcc09380a10072046200bc003060604c402191c70221000e00b8003024604dc00b8303005a0094000801f013500963698017024e000c0ac813706ea01c4050802d0082218c3cc82e9043609f40e7803700ee057c1e38161091646dc0e181d708323b8c04a876d05c20e8a00bc137004a1b4c038800d060620d400b87a30142014200bc0710da6049c0508303001a20d40ac886910121efc012821b02b604740b981190326028c00b858b0b2607440c3908922d61d7430083ad033d005e03886d301420c0c006883502b21c143c68029043a028c01285a3000221a4404821b02b6064c2c9858b030e422408d91970da6028443487bf10c6049c30086312472005c0cf81690952023a014c00d024500961818029004a02c403bc12702b2010403880a10da6213c40981cf0b7601dc08c40b1804a01040ef8127026205641818029014201c40958039832601dc01c40ad830a06840c486c50799009e35a80ab026a044c27e802681570564052c02f024102860938665024a028433180410cb641f407d40a18cce03da04ec18f031100e60e7803881330584054923880a7122c0b081971d21006e0b68869101202dc029816d10d21f4405b80d7033a12fc27d83ad02c2497c21a8165082204ec00d80a080a711fc158805301390166001811280473f6c0788023000209bc14f82e900b1008e0788001004500fe0908119012e471a011c6d30006044c1be816d02360d140368099004600fc020409d81ae520a011c00302da044c09380fb0cb6054400888130b32035409a81cf26a603f403b81250046046204cc12701f6039c40d865b02d2005411082652b9204d2017c00d005e049a044c6d310921e1c18881d102e100be000816d011200643698303087603dc33388490f0e035404c80330232044c0a4811b023a0bd418881d103be074c020802f02d202a49ad817323d6064414392391a1e061c0d8819b093619dc33a80e48113026400c80f7023a1bbc07d86b30dea1bc4181843b02da00cc08c811326b605cc2578d0f0fca158c3e780cd024a02240614099803200cc1818097836a0462049c2f50235024607d8151015902361be811280f3077c07b4055822a0432019c0330a4a03d2028c155001100fe06a802fab6204d2014c835004a10ea00ec49501ae15942a7862a802b05a401780fa801f06a409e400d803a0584001815d004a00342d1800f007e04642a886d10de200a400a801902820dec0288411230a19bc09392390c02465a006c003001900be0aa802e807f000402f402580520104335802500320dec046800f002a069c0a0803f0232015407f812680ab02340078025034e011404980550a46026202ac003001a000400c8303008200a40ef808d004a003c02281a706f619ac00a8141007e046404891d70296095c31983bb000a01e40e28055019e03cc0364093811a003c014801906f600940d380410cd600540a0803f0232052c022800303be003478386330776001403c8055019e08942978f00812307e429f863d1e0d017e051805e811b000408d8019004a00041a280b100bf080c03640258056026c012821b0002056c081900903860074065803b01de05d40b0848b02be40b47718f5f2ca23902012c00301ea148c0b0853f004901660a2811a80a315448ac403d825605cc0964025805618f4245802503f23bfa018c195230100a600180f6803b028c291806c803300ac078400f829e003a00ad267038603d2007c003001a005400781830316062423985e8802b56a41b983710d8e421a007d267037a00f2001c003002a007400780930b56006401480d7016100a604985ab0312025c014846b02f20e449fb8370803305dc00c80968007005400e812501f2049c027811d001e010436786f1000603ec2cc84132852046c01580f105ea00c402c8119017e126482d80c10f9a20443f1830f25dd00c60d3812101b60752001c015000609bc0528370802b000c0a5801504de36ec04e4015829e050400e8125024e0474007804101f6005402c80b4802b049408c80bf0029007602f808d003a00c40be805f015500c60e283a12376008401840038006053c0288125003b017c2f1817b074200748dd40518006053c0b4800f008210ac09380f9012203ec0aa805101c610440d580be8007000c07d8091801e0104046812502d20474093800b012220fc40791ff03a2))) (q (ReplayFast.packedGroup 5 0xcc3698017001a102400385a500ce049c00c811d0822048400e947680331994092401780560024078800101f605440848017002300ac004801101e1005e369800d02da218c3f880030066048408e8127024a024c00b81a70671005e006816d0da61c143c680030036005a007c0f70226012c6f1870c8017003c09d40098056003421d816d000e000c01981370012002c0208019023a03c4090812701ee077c0ca8173039e509c91480fb100a00142c581a700250066005800d002b01040b6802b01e2049c09280f701f2044c0ef804b039e03f4931400b826e07bc09b95b1000d0026001815d0fb60342003c0f5000e1a240aa800b00120052008c37d00b10026003800b021200240aa868902d200340b6813701f61bbc01580ed0002037421d8099024d002e0018137017200240038155001a05b407d86ef026e05a4015804127ea0534005801901e20ba4324801100b100660b686ef087653a403a8285007a48e2004c137000e00ac004801900824fd40a680010a460554001803302d203ec2cf86ef02da4e5c434886325061fe4208804d01ae027200cc0b900050026001800702aa1a2409b802b02120064076800101ba20d4101816d0011006600381550d1200562458161001618cc7c240138066035c0c2807b0029001e07a8001026e000c00380b900660f74319800b000600cc00981a7008a0062009c0030066035c0568185023600548eb807b002611cc32a821920ee018a00cc1631ee900560c281a2800f00040b480070152049a003c1610916000c01983dd002a04dc0b4802b000e0b4c17482ef02ba080c030843b01d605b4012819700a600646fb91b6803304b409f804b0271001e001803302c2122c09b83dd002a05a400c8081003e070c010863301ba13740038f95004a065c0298f1500aa0c941908ed70eb63d12012c00300660482010c1610916000c0198020803f04dc001803307ba007c00a402182c63db200fc07f000600cc0698101007603ba00cc1610916000c01983dd02d2006400f83a321ee01a40108f9520ee021404f86330be64612010c16901d2081c042401f826e000c01983dd002a071c0df812f02664dd4041801f01760094319802104c5009616680e08033000c01983dd002a00640e381bf26ea020c00f80d72c16067200fc1610916000c01985f3034e021c039401982c2122c001803307ba05a41d180690032022c7b68197028d006687b80030c6603a48c29077074d005600180330a5e0894245816102c63daa009c07d2015000e00c80130246000c1be80590029000e001816d0da6028400f87050f1a0004049801500060c0c04b80178622) (q (ReplayFast.packedGroup 4 0x44a003c0090245001600481590002001c0158003001a20d4008816d0016001407d86a701e2045c00783ad077e06cc020400f82da000c00286a702b21b4c382878d017602dc18881d104ee01e4020400b802205b4004802b001a20d400180d702b20004003815d0916058416780eb0e0a0494093878d01e2041408b800b075a02ec00a806f1141002e007800a8023000402f8002801b002401580f1002200341ba8122802305b40278107000500360038003001a004402b8005029900460928665024d0036003800d008200d409b400d805603c4369800902b20034092816101fa049c92f81cf1fb2035402481d127d204d2006c00700060034002c0050025003601580f10da600240ac8863104e1c143cd88490002045c00180d701f61664a4881d103ba04d4174829f04ca191c0918411035a458a004c001000e00ac0018033001a05b400480f1002e0064008801b003a008c0d181d10eaa3f047fb8441008205341d68090803b054407d80030da600340b6803301b6007413b8041029a166404981af1f4900760018033034e054407d800d02da07440fa8041029a0244a74819902ae016c84b401b8006001c004801700320f0402e84490166118408782a48033169413784e923ba017424894a4802f00ac078800d011a00ac00480f10006) (ReplayFast.packedGroup 1 0xc0198121000e000c0198005034e000408e81270236153c0b9803101b205040a1806d1056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38546 : (runProg 6 (evenMask 217) (s38546,get4 s38546 0) p38546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h66 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s38546 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z5006,Z940,Z940⟩,⟨Z1834,(R (R (R Z5416 u63 63) u120 120) u127 127),Z1834,Z1834⟩,⟨Z2666,Z6681,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4119 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1078,(R (R Z5131 u100 100) u112 112),Z1078,Z1078⟩,⟨Z2047,Z5562,Z2047,Z2047⟩,⟨(R Z2850 u63 63),Z6955,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4793,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u121 Z1274 121),Z5218,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,(R Z5722 u120 120),Z2245,Z2245⟩,⟨(R u62 Z3192 62),Z7561,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4902 u63 63) u120 120) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z5321,Z1553,Z1553⟩,⟨Z2459,Z5807,Z2459,Z2459⟩,⟨Z3550,Z7845,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3795,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z973,(R Z5034 u124 124),Z973,Z973⟩,⟨Z1911,Z5454,Z1911,Z1911⟩,⟨Z2683,Z6762,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4485 u100 100) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5150 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R Z5657 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2900 u64 64),Z7049,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4839 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1346 28),(R Z5252 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2261,Z5743,Z2261,Z2261⟩,⟨Z3372,Z7639,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),Z4921,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5353 u100 100),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 Z2535 121),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3828,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z989,(R (R (R Z5055 u63 63) u120 120) u127 127),Z989,Z989⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5474 u112 112),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2735,Z6858,Z2735,Z2735⟩⟩,⟨⟨Z453,Z4747,Z453,Z453⟩,⟨(R u71 Z1163 71),(R (R (R Z5177 u63 63) u112 112) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5676 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2956 121),Z7168,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,Z4859,Z599,Z599⟩,⟨Z1393,(R (R Z5276 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2334,(R Z5761 u112 112),Z2334,Z2334⟩,⟨Z3430,Z7729,Z3430,Z3430⟩⟩,⟨⟨Z795,Z4942,Z795,Z795⟩,⟨(R u66 Z1756 66),(R (R Z5372 u63 63) u127 127),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5860 u120 120) u124 124),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3661⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3868,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1021 u92 92),Z5080,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2007 71),(R (R Z5505 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2781 62),Z6885,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z493,Z4769,Z493,Z493⟩,⟨(R Z1207 u32 32),Z5194,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2223,(R (R Z5699 u100 100) u120 120),Z2223,Z2223⟩,⟨(R u57 Z3034 57),Z7392,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,(R Z4884 u112 112),Z657,Z657⟩,⟨Z1469,(R Z5301 u124 124),Z1469,Z1469⟩,⟨(R u62 Z2368 62),(R (R Z5782 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3500,Z7810,Z3500,Z3500⟩⟩,⟨⟨(R Z887 u2 2),(R (R Z4965 u63 63) u127 127),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z5397 u112 112),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2642,Z6081,Z2642,Z2642⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z948,Z5013,Z948,Z948⟩,⟨Z1838,(R (R Z5430 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2671,Z6695,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z336 7),(R Z4181 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1087,(R (R Z5135 u100 100) u120 120),Z1087,Z1087⟩,⟨Z2055,(R (R (R Z5571 u63 63) u112 112) u127 127),Z2055,Z2055⟩,⟨(R (R Z2872 u120 120) u127 127),Z6987,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z551,(R (R Z4798 u63 63) u127 127),Z551,Z551⟩,⟨(R u28 Z1299 28),Z5224,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2249,(R Z5730 u124 124),Z2249,Z2249⟩,⟨Z3319,Z7566,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),Z4907,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5328 u100 100),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2472,(R (R Z5814 u120 120) u124 124),Z2472,Z2472⟩,⟨Z3568,Z7850,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R Z5038 u112 112),Z977,Z977⟩,⟨(R (R Z1923 u69 69) u97 97),Z5459,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2689,Z6793,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4617 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),(R Z5155 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R (R (R Z5662 u63 63) u100 100) u127 127),Z2145,Z2145⟩,⟨(R u57 Z2936 57),Z7103,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z577,(R Z4843 u100 100),Z577,Z577⟩,⟨Z1378,Z5258,Z1378,Z1378⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z5747 u120 120),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3384,Z7683,Z3384,Z3384⟩⟩,⟨⟨Z754,Z4927,Z754,Z754⟩,⟨(R u1 Z1672 1),(R Z5358 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R (R (R Z5846 u63 63) u112 112) u127 127),Z2560,Z2560⟩,Z3620⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,⟨Z999,(R Z5061 u100 100),Z999,Z999⟩,⟨(R (R Z1976 u110 110) u118 118),Z5484,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2757,Z6865,Z2757,Z2757⟩⟩,⟨⟨(R Z466 u2 2),(R Z4756 u100 100),(R Z466 u2 2),(R Z466 u2 2)⟩,⟨(R u71 Z1171 71),(R Z5181 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R (R Z5685 u100 100) u124 124),Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z7199,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,(R Z4866 u124 124),Z625,Z625⟩,⟨(R u28 Z1402 28),(R Z5285 u112 112),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5767 u63 63) u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3451,Z7783,Z3451,Z3451⟩⟩,⟨⟨(R Z806 u112 112),Z4947,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1765,Z5376,Z1765,Z1765⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5865 u63 63) u127 127),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3876,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R Z5085 u120 120),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z5523 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2789 62),Z6889,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z515,(R Z4777 u112 112),Z515,Z515⟩,⟨(R u96 Z1219 96),(R Z5201 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2230,(R (R Z5703 u100 100) u124 124),Z2230,Z2230⟩,⟨(R u28 Z3080 28),Z7483,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z669,(R (R (R Z4888 u63 63) u112 112) u127 127),Z669,Z669⟩,⟨Z1485,(R Z5307 u120 120),Z1485,Z1485⟩,⟨Z2406,(R (R (R Z5787 u63 63) u120 120) u127 127),Z2406,Z2406⟩,⟨Z3506,Z7819,Z3506,Z3506⟩⟩,⟨⟨Z903,(R Z4976 u120 120),Z903,Z903⟩,⟨Z1822,(R (R (R Z5402 u63 63) u112 112) u127 127),Z1822,Z1822⟩,⟨Z2649,Z6281,Z2649,Z2649⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3778,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z964 u67 67) u81 81),Z5017,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1871,(R Z5446 u100 100),Z1871,Z1871⟩,⟨Z2675,Z6731,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z340 7),(R Z4307 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1098,Z5140,Z1098,Z1098⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z5580 u63 63) u127 127),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7017,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z555,(R Z4806 u112 112),Z555,Z555⟩,⟨Z1313,Z5231,Z1313,Z1313⟩,⟨Z2253,(R (R Z5735 u112 112) u120 120),Z2253,Z2253⟩,⟨Z3335,Z7607,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),Z4913,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1582 96),(R Z5333 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2479 u64 64),(R (R (R Z5822 u63 63) u112 112) u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3582⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3818,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u28 Z981 28),(R Z5044 u120 120),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,(R (R Z5463 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2696,Z6810,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z392 1),Z4733,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5162 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,(R Z5666 u100 100),Z2161,Z2161⟩,⟨(R u57 Z2942 57),Z7127,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z587,(R (R Z4847 u100 100) u124 124),Z587,Z587⟩,⟨Z1385,Z5264,Z1385,Z1385⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z5751 u63 63) u120 120) u127 127),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3390,Z7710,Z3390,Z3390⟩⟩,⟨⟨Z773,Z4933,Z773,Z773⟩,⟨Z1720,Z5363,Z1720,Z1720⟩,⟨Z2579,(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),Z2579,Z2579⟩,Z3644⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3854,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1006,(R Z5070 u120 120),Z1006,Z1006⟩,⟨(R u7 Z1986 7),(R Z5489 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6875,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u66 Z480 66),(R Z4761 u112 112),(R u66 Z480 66),(R u66 Z480 66)⟩,⟨Z1177,(R (R Z5186 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2210,(R (R (R Z5691 u100 100) u112 112) u124 124),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7261,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z4874 u124 124),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u28 Z1409 28),(R (R Z5291 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2354 62),(R (R Z5771 u112 112) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,Z7792,Z3469,Z3469⟩⟩,⟨⟨Z864,(R (R Z4951 u63 63) u127 127),Z864,Z864⟩,⟨Z1789,(R Z5383 u112 112),Z1789,Z1789⟩,⟨Z2620,(R (R Z5869 u120 120) u124 124),Z2620,Z2620⟩,Z3677⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3881,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1064,Z5093,Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R (R Z5530 u100 100) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2826,Z6894,Z2826,Z2826⟩⟩,⟨⟨Z525,(R Z4782 u124 124),Z525,Z525⟩,⟨(R Z1231 u120 120),(R Z5205 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2237,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),Z2237,Z2237⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7508,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z680,(R (R Z4893 u63 63) u127 127),Z680,Z680⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5311 u63 63) u120 120) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2427 u63 63),(R (R Z5795 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3524,Z7827,Z3524,Z3524⟩⟩,⟨⟨(R u66 Z907 66),(R Z4993 u100 100),(R u66 Z907 66),(R u66 Z907 66)⟩,⟨Z1826,(R (R Z5407 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2658,Z6583,Z2658,Z2658⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3784,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R (R Z969 u67 67) u81 81),(R Z5027 u124 124),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1897,(R Z5450 u100 100),Z1897,Z1897⟩,⟨Z2679,Z6749,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z344 7),Z4329,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,(R Z5145 u120 120),Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,Z7032,Z2888,Z2888⟩⟩,⟨⟨(R u28 Z562 28),Z4822,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5248 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2257,Z5739,Z2257,Z2257⟩,⟨Z3353,Z7624,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),Z4917,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1605 u127 127),(R Z5337 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z5831 u63 63) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩⟩,⟨⟨⟨Z166,Z3824,Z166,Z166⟩,⟨(R u28 Z985 28),(R (R Z5050 u63 63) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1949,(R Z5470 u120 120),Z1949,Z1949⟩,⟨(R (R Z2716 u100 100) u124 124),Z6835,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z446,Z4741,Z446,Z446⟩,⟨(R u7 Z1148 7),(R Z5170 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2946 57),Z7163,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4853,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1389 u92 92),(R Z5270 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2318,Z5757,Z2318,Z2318⟩,⟨Z3424,Z7724,Z3424,Z3424⟩⟩,⟨⟨(R Z784 u32 32),Z4937,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1729,Z5367,Z1729,Z1729⟩,⟨Z2585,(R (R Z5856 u63 63) u127 127),Z2585,Z2585⟩,Z3651⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3861,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1015,(R Z5076 u100 100),Z1015,Z1015⟩,⟨(R u7 Z1993 7),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2771 u125 125),Z6880,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u66 Z484 66),(R Z4765 u120 120),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1198,(R (R Z5190 u120 120) u124 124),Z1198,Z1198⟩,⟨Z2219,(R (R Z5695 u100 100) u120 120),Z2219,Z2219⟩,⟨(R u57 Z3021 57),Z7283,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4879,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5296 u112 112) u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u62 Z2362 62),(R Z5777 u124 124),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3475,Z7801,Z3475,Z3475⟩⟩,⟨⟨Z875,(R Z4959 u112 112),Z875,Z875⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R Z5390 u112 112),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨Z2632,Z6015,Z2632,Z2632⟩,Z3692⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4023 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z5113 u124 124),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2038,Z5547,Z2038,Z2038⟩,⟨(R Z2846 u63 63),Z6898,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4789,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u57 Z1250 57),Z5211,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2241,(R Z5715 u124 124),Z2241,Z2241⟩,⟨(R u62 Z3183 62),Z7548,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4898 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1510 62),Z5317,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2449 u112 112),(R (R Z5799 u112 112) u120 120),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3545,Z7833,Z3545,Z3545⟩⟩,⟨⟨(R Z912 u81 81),(R (R (R Z5001 u63 63) u100 100) u127 127),(R Z912 u81 81),(R Z912 u81 81)⟩,⟨Z1830,(R Z5412 u120 120),Z1830,Z1830⟩,⟨Z2662,Z6639,Z2662,Z2662⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,(R Z5009 u120 120),Z941,Z941⟩,⟨Z1835,(R (R (R Z5417 u63 63) u124 124) u127 127),Z1835,Z1835⟩,⟨Z2667,Z6683,Z2667,Z2667⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4143 u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1079,(R Z5132 u100 100),Z1079,Z1079⟩,⟨Z2052,(R Z5564 u124 124),Z2052,Z2052⟩,⟨(R Z2851 u63 63),Z6957,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z546,Z4794,Z546,Z546⟩,⟨Z1288,(R Z5219 u120 120),Z1288,Z1288⟩,⟨Z2246,(R Z5723 u124 124),Z2246,Z2246⟩,⟨(R u62 Z3193 62),Z7562,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4903 u63 63) u124 124) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u32 32),(R Z5324 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2461,(R (R Z5810 u63 63) u127 127),Z2461,Z2461⟩,⟨Z3551,Z7846,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z3799,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z974,(R (R Z5035 u63 63) u127 127),Z974,Z974⟩,⟨(R (R Z1919 u69 69) u97 97),Z5456,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2684,Z6777,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4487 u100 100) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5151,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),(R Z5659 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2904 u64 64),Z7064,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z568,(R Z4840 u100 100),Z568,Z568⟩,⟨(R u28 Z1347 28),(R (R Z5255 u100 100) u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2262,(R Z5744 u120 120),Z2262,Z2262⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),Z4923,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5354 u100 100),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u121 Z2538 121),(R (R Z5841 u112 112) u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z990 28),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1973 u118 118),(R Z5479 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2740,Z6859,Z2740,Z2740⟩⟩,⟨⟨Z456,(R Z4749 u124 124),Z456,Z456⟩,⟨(R u71 Z1165 71),Z5178,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R (R Z5678 u100 100) u124 124),Z2189,Z2189⟩,⟨(R u121 Z2957 121),Z7169,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,(R Z4861 u112 112),Z609,Z609⟩,⟨(R u28 Z1396 28),(R Z5278 u112 112),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2336,Z5764,Z2336,Z2336⟩,⟨Z3437,Z7730,Z3437,Z3437⟩⟩,⟨⟨(R u96 Z796 96),Z4944,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u66 Z1757 66),Z5373,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R (R Z5861 u63 63) u120 120) u127 127),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3873,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1022 u92 92),(R Z5081 u112 112),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2010 71),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2783 62),Z6886,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z500,(R Z4772 u100 100),Z500,Z500⟩,⟨(R Z1208 u32 32),(R Z5196 u100 100),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,(R (R Z5700 u100 100) u124 124),Z2224,Z2224⟩,⟨(R u121 Z3058 121),Z7463,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z658,(R Z4885 u112 112),Z658,Z658⟩,⟨Z1470,(R (R Z5302 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2401,(R Z5784 u124 124),Z2401,Z2401⟩,⟨Z3501,Z7812,Z3501,Z3501⟩⟩,⟨⟨(R Z888 u2 2),(R Z4972 u112 112),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1819,(R Z5398 u112 112),Z1819,Z1819⟩,⟨Z2643,Z6083,Z2643,Z2643⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,(R Z5014 u112 112),Z950,Z950⟩,⟨Z1839,(R Z5443 u100 100),Z1839,Z1839⟩,⟨Z2672,Z6713,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z337 7),(R Z4183 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,(R (R Z5136 u100 100) u124 124),Z1088,Z1088⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5574 u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6988,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4801 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1300 28),(R Z5228 u112 112),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2250,(R (R Z5731 u63 63) u127 127),Z2250,Z2250⟩,⟨Z3323,Z7584,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),(R Z4909 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),Z5329,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2475 u64 64),(R (R (R Z5815 u63 63) u120 120) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,Z7851,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z978 28),(R (R Z5039 u112 112) u120 120),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,Z5460,Z1924,Z1924⟩,⟨Z2690,Z6802,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4707 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R (R Z5156 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z5663 u100 100),Z2151,Z2151⟩,⟨(R u57 Z2938 57),Z7106,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z579,(R Z4844 u100 100),Z579,Z579⟩,⟨Z1379,Z5260,Z1379,Z1379⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5748 u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3385,Z7701,Z3385,Z3385⟩⟩,⟨⟨Z758,(R Z4930 u112 112),Z758,Z758⟩,⟨(R u1 Z1675 1),(R (R Z5360 u100 100) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2564,(R (R Z5848 u112 112) u124 124),Z2564,Z2564⟩,Z3633⟩⟩,⟨⟨⟨Z267,Z3835,Z267,Z267⟩,⟨Z1000,Z5063,Z1000,Z1000⟩,⟨Z1977,(R Z5485 u120 120),Z1977,Z1977⟩,⟨Z2758,Z6867,Z2758,Z2758⟩⟩,⟨⟨(R u66 Z477 66),Z4758,(R u66 Z477 66),(R u66 Z477 66)⟩,⟨(R u71 Z1172 71),(R (R Z5182 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,(R (R (R Z5686 u63 63) u100 100) u127 127),Z2204,Z2204⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7211,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z628,(R (R Z4867 u63 63) u127 127),Z628,Z628⟩,⟨(R u28 Z1403 28),Z5287,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5768 u112 112),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3452,Z7787,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),Z4948,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5379 u120 120),Z1773,Z1773⟩,⟨Z2613,(R (R Z5866 u120 120) u124 124),Z2613,Z2613⟩,Z3672⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3877,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1051,(R Z5086 u124 124),Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R (R Z5525 u100 100) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2790 62),Z6890,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z517,Z4778,Z517,Z517⟩,⟨Z1220,Z5202,Z1220,Z1220⟩,⟨Z2233,(R (R (R Z5704 u63 63) u100 100) u127 127),Z2233,Z2233⟩,⟨(R u28 Z3091 28),Z7484,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z675,Z4890,Z675,Z675⟩,⟨Z1487,(R Z5308 u124 124),Z1487,Z1487⟩,⟨Z2408,(R (R (R Z5788 u63 63) u124 124) u127 127),Z2408,Z2408⟩,⟨Z3509,Z7823,Z3509,Z3509⟩⟩,⟨⟨(R u66 Z904 66),(R Z4977 u124 124),(R u66 Z904 66),(R u66 Z904 66)⟩,⟨Z1823,Z5404,Z1823,Z1823⟩,⟨Z2652,Z6395,Z2652,Z2652⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3780,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z966 u67 67) u81 81),(R Z5018 u120 120),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1879,(R (R Z5447 u100 100) u112 112),Z1879,Z1879⟩,⟨Z2676,Z6733,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4309 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1101,(R Z5141 u112 112),Z1101,Z1101⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5582 u124 124),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R Z2877 u127 127),Z7018,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u28 Z556 28),Z4807,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1322,(R Z5232 u120 120),Z1322,Z1322⟩,⟨Z2254,(R (R Z5736 u112 112) u124 124),Z2254,Z2254⟩,⟨Z3337,Z7608,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),(R Z4914 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1584 96),Z5334,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2480 u64 64),(R Z5826 u124 124),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3583⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3821,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z982,(R Z5045 u124 124),Z982,Z982⟩,⟨Z1937,Z5465,Z1937,Z1937⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6813,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4734,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R Z5163 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,(R Z5668 u100 100),Z2162,Z2162⟩,⟨(R u57 Z2943 57),Z7141,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z590,(R (R (R Z4848 u63 63) u100 100) u127 127),Z590,Z590⟩,⟨Z1386,(R Z5265 u120 120),Z1386,Z1386⟩,⟨Z2295,(R (R (R Z5752 u63 63) u124 124) u127 127),Z2295,Z2295⟩,⟨Z3413,Z7714,Z3413,Z3413⟩⟩,⟨⟨(R Z779 u32 32),(R Z4934 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1723,Z5364,Z1723,Z1723⟩,⟨Z2581,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),Z2581,Z2581⟩,Z3645⟩⟩,⟨⟨⟨Z287,Z3858,Z287,Z287⟩,⟨Z1008,(R Z5071 u124 124),Z1008,Z1008⟩,⟨(R u7 Z1987 7),(R Z5490 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6876,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u66 Z481 66),Z4762,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨Z1182,(R Z5187 u120 120),Z1182,Z1182⟩,⟨Z2212,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7263,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z4875 u63 63) u127 127),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u28 Z1410 28),(R Z5293 u112 112),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2356 62),(R (R Z5772 u112 112) u124 124),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3471,Z7793,Z3471,Z3471⟩⟩,⟨⟨Z869,Z4952,Z869,Z869⟩,⟨Z1790,(R Z5387 u120 120),Z1790,Z1790⟩,⟨Z2621,(R (R (R Z5870 u63 63) u120 120) u127 127),Z2621,Z2621⟩,Z3689⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3979,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5096,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u71 Z2023 71),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2829,Z6895,Z2829,Z2829⟩⟩,⟨⟨Z526,(R (R Z4783 u63 63) u127 127),Z526,Z526⟩,⟨Z1235,(R Z5206 u124 124),Z1235,Z1235⟩,⟨Z2238,Z5709,Z2238,Z2238⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7510,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z683,(R Z4895 u120 120),Z683,Z683⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5312 u63 63) u124 124) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2438,(R Z5796 u112 112),Z2438,Z2438⟩,⟨Z3528,Z7828,Z3528,Z3528⟩⟩,⟨⟨Z908,(R Z4994 u100 100),Z908,Z908⟩,⟨Z1827,(R Z5409 u120 120),Z1827,Z1827⟩,⟨Z2659,Z6611,Z2659,Z2659⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3786,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z970,(R (R Z5028 u63 63) u127 127),Z970,Z970⟩,⟨Z1899,(R (R Z5451 u100 100) u120 120),Z1899,Z1899⟩,⟨Z2680,Z6751,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4365 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R Z5146 u124 124),Z1114,Z1114⟩,⟨(R u57 Z2093 57),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2890,Z7033,Z2890,Z2890⟩⟩,⟨⟨(R u28 Z563 28),(R Z4824 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5249 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2258,(R Z5740 u120 120),Z2258,Z2258⟩,⟨Z3355,Z7625,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z740 71),(R Z4918 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1640 96),(R Z5338 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2515 57),(R Z5833 u124 124),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3825,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z986,(R Z5052 u124 124),Z986,Z986⟩,⟨Z1950,(R Z5471 u124 124),Z1950,Z1950⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z6837,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z447,Z4743,Z447,Z447⟩,⟨(R u7 Z1149 7),(R (R Z5171 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5672 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z2947 57),Z7164,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4856 u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1390 u92 92),Z5273,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2319,(R Z5758 u120 120),Z2319,Z2319⟩,⟨Z3425,Z7725,Z3425,Z3425⟩⟩,⟨⟨Z785,Z4938,Z785,Z785⟩,⟨(R Z1735 u2 2),Z5369,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2586,(R Z5857 u120 120),Z2586,Z2586⟩,Z3653⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3862,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R Z1017 u92 92),Z5077,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1995 7),Z5494,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2774 62),Z6881,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z485,(R Z4766 u124 124),Z485,Z485⟩,⟨(R Z1203 u32 32),(R (R (R Z5191 u63 63) u120 120) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,(R (R Z5696 u100 100) u124 124),Z2220,Z2220⟩,⟨(R u57 Z3022 57),Z7285,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z652,(R Z4881 u124 124),Z652,Z652⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R (R Z5297 u63 63) u112 112) u127 127),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u62 Z2364 62),(R (R Z5778 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3489,Z7803,Z3489,Z3489⟩⟩,⟨⟨Z877,Z4962,Z877,Z877⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R Z5394 u120 120),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨Z2634,Z6029,Z2634,Z2634⟩,Z3694⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4045 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z5114 u63 63) u127 127),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2041,(R Z5549 u124 124),Z2041,Z2041⟩,⟨(R Z2847 u63 63),Z6899,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4790,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u57 Z1251 57),Z5212,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,(R (R Z5716 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u62 Z3189 62),Z7553,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4899 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1518 62),Z5318,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R Z5800 u112 112) u124 124),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3546,Z7834,Z3546,Z3546⟩⟩,⟨⟨Z917,Z5002,Z917,Z917⟩,⟨Z1831,(R Z5413 u124 124),Z1831,Z1831⟩,⟨Z2663,Z6647,Z2663,Z2663⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,(R Z5010 u124 124),Z942,Z942⟩,⟨Z1836,Z5427,Z1836,Z1836⟩,⟨Z2668,Z6685,Z2668,Z2668⟩⟩,⟨⟨Z334,(R Z4177 u120 120),Z334,Z334⟩,⟨Z1081,(R Z5133 u100 100),Z1081,Z1081⟩,⟨Z2053,(R (R Z5565 u63 63) u127 127),Z2053,Z2053⟩,⟨Z2863,Z6978,Z2863,Z2863⟩⟩,⟨⟨Z547,(R Z4796 u120 120),Z547,Z547⟩,⟨(R u28 Z1290 28),(R Z5220 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2247,(R (R Z5724 u63 63) u127 127),Z2247,Z2247⟩,⟨(R (R u62 Z3194 62) u64 64),Z7563,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4904,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1575 u32 32) u63 63),(R Z5325 u124 124),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2463,(R Z5812 u124 124),Z2463,Z2463⟩,⟨Z3564,Z7848,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3800,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z975 28),(R Z5036 u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5457 u112 112),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2685,Z6789,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4509 u63 63) u100 100) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5152,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z5660 u100 100) u120 120),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u57 Z2933 57),Z7078,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z573,(R Z4841 u100 100),Z573,Z573⟩,⟨(R u28 Z1349 28),(R (R Z5256 u100 100) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2272,(R Z5745 u124 124),Z2272,Z2272⟩,⟨Z3375,Z7678,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),(R Z4925 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z5355 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3612⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z993,Z5057,Z993,Z993⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5480 u63 63) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2741,Z6861,Z2741,Z2741⟩⟩,⟨⟨Z459,(R (R Z4750 u63 63) u127 127),Z459,Z459⟩,⟨(R u71 Z1167 71),Z5179,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R (R (R Z5679 u63 63) u100 100) u127 127),Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z7170,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4862,Z620,Z620⟩,⟨(R u28 Z1397 28),(R Z5283 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2339,(R Z5765 u120 120),Z2339,Z2339⟩,⟨Z3441,Z7777,Z3441,Z3441⟩⟩,⟨⟨(R u96 Z798 96),(R Z4945 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u66 Z1758 66),Z5374,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R Z2610 u122 122),(R (R (R Z5862 u63 63) u124 124) u127 127),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3874,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z5082,Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2786 62),Z6887,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z503,Z4773,Z503,Z503⟩,⟨(R u96 Z1210 96),Z5197,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2226,(R (R (R Z5701 u63 63) u100 100) u127 127),Z2226,Z2226⟩,⟨(R u121 Z3059 121),Z7479,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,(R (R Z4886 u112 112) u120 120),Z663,Z663⟩,⟨Z1472,(R Z5305 u124 124),Z1472,Z1472⟩,⟨Z2402,(R (R Z5785 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3503,Z7813,Z3503,Z3503⟩⟩,⟨⟨Z901,Z4973,Z901,Z901⟩,⟨Z1820,(R (R Z5400 u112 112) u120 120),Z1820,Z1820⟩,⟨Z2645,Z6155,Z2645,Z2645⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3775,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z952,Z5015,Z952,Z952⟩,⟨Z1843,(R Z5444 u100 100),Z1843,Z1843⟩,⟨Z2673,Z6727,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4185 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1089,(R (R (R Z5137 u63 63) u100 100) u127 127),Z1089,Z1089⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z5576 u63 63) u127 127),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R Z2874 u120 120),Z6990,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z553,Z4802,Z553,Z553⟩,⟨(R u28 Z1302 28),Z5229,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2251,(R Z5732 u112 112),Z2251,Z2251⟩,⟨Z3326,Z7586,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),Z4910,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1580 96),Z5330,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2477 u64 64),(R (R (R Z5816 u63 63) u124 124) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3570,Z7852,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3806,Z141,Z141⟩,⟨(R u28 Z979 28),(R (R Z5040 u112 112) u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1925,(R Z5461 u120 120),Z1925,Z1925⟩,⟨Z2691,Z6804,Z2691,Z2691⟩⟩,⟨⟨Z386,(R (R (R Z4729 u63 63) u124 124) u127 127),Z386,Z386⟩,⟨(R u7 Z1137 7),(R Z5158 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,(R Z5664 u100 100),Z2157,Z2157⟩,⟨(R u57 Z2939 57),Z7114,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z581,(R Z4845 u100 100),Z581,Z581⟩,⟨Z1381,(R Z5261 u112 112),Z1381,Z1381⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5749 u63 63) u127 127),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3386,Z7705,Z3386,Z3386⟩⟩,⟨⟨Z762,Z4931,Z762,Z762⟩,⟨Z1712,(R (R Z5361 u100 100) u124 124),Z1712,Z1712⟩,⟨Z2570,(R (R (R Z5849 u63 63) u112 112) u127 127),Z2570,Z2570⟩,Z3635⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3837,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1002,Z5067,Z1002,Z1002⟩,⟨(R u7 Z1981 7),(R Z5486 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2761,Z6872,Z2761,Z2761⟩⟩,⟨⟨Z478,Z4759,Z478,Z478⟩,⟨(R u71 Z1174 71),(R Z5184 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R (R Z5687 u100 100) u112 112),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7225,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z629,(R Z4869 u112 112),Z629,Z629⟩,⟨(R u28 Z1404 28),(R Z5289 u120 120),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5769 u112 112),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3454,Z7788,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),(R Z4949 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z5380 u124 124),Z1787,Z1787⟩,⟨Z2616,(R (R (R Z5867 u63 63) u120 120) u127 127),Z2616,Z2616⟩,Z3674⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3878,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1053,(R (R Z5087 u63 63) u127 127),Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R Z5526 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2792 62),Z6892,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z518,Z4780,Z518,Z518⟩,⟨(R u96 Z1222 96),Z5203,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2235,(R (R (R Z5705 u100 100) u120 120) u124 124),Z2235,Z2235⟩,⟨(R Z3092 u64 64),Z7486,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z677,(R Z4891 u120 120),Z677,Z677⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5309 u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2425 u63 63),(R Z5793 u120 120),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3517,Z7825,Z3517,Z3517⟩⟩,⟨⟨Z905,(R (R Z4978 u63 63) u127 127),Z905,Z905⟩,⟨Z1824,(R Z5405 u120 120),Z1824,Z1824⟩,⟨Z2655,Z6449,Z2655,Z2655⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3782,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R Z967 u67 67) u81 81),(R Z5019 u124 124),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1893,(R Z5448 u100 100),Z1893,Z1893⟩,⟨Z2677,Z6744,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4311 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1102,Z5142,Z1102,Z1102⟩,⟨Z2083,(R (R Z5583 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2884,Z7027,Z2884,Z2884⟩⟩,⟨⟨(R u28 Z558 28),Z4809,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5233 u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2255,(R (R (R Z5737 u63 63) u112 112) u127 127),Z2255,Z2255⟩,⟨Z3351,Z7613,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),Z4915,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1585 96),Z5335,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2507,(R (R Z5827 u63 63) u127 127),Z2507,Z2507⟩,Z3585⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3822,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z983,(R (R Z5046 u63 63) u127 127),Z983,Z983⟩,⟨Z1945,(R Z5466 u112 112),Z1945,Z1945⟩,⟨(R (R Z2714 u120 120) u124 124),Z6814,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z401 1),Z4735,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1145 7),(R (R Z5164 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,(R (R Z5669 u100 100) u120 120),Z2164,Z2164⟩,⟨(R u57 Z2944 57),Z7144,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z593 u92 92),Z4849,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1387,(R Z5266 u124 124),Z1387,Z1387⟩,⟨Z2310,(R Z5754 u112 112),Z2310,Z2310⟩,⟨Z3417,Z7719,Z3417,Z3417⟩⟩,⟨⟨(R Z781 u32 32),(R Z4935 u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1724,Z5365,Z1724,Z1724⟩,⟨Z2582,(R Z5854 u120 120),Z2582,Z2582⟩,Z3647⟩⟩,⟨⟨⟨Z288,Z3859,Z288,Z288⟩,⟨Z1009,(R (R Z5072 u63 63) u127 127),Z1009,Z1009⟩,⟨(R u7 Z1990 7),(R (R Z5491 u112 112) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6878,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z482,Z4763,Z482,Z482⟩,⟨Z1186,(R Z5188 u124 124),Z1186,Z1186⟩,⟨Z2213,(R Z5693 u100 100),Z2213,Z2213⟩,⟨Z3018,Z7270,Z3018,Z3018⟩⟩,⟨⟨(R Z649 u69 69),(R Z4876 u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u28 Z1414 28),(R Z5294 u112 112),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2358 62),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3472,Z7798,Z3472,Z3472⟩⟩,⟨⟨Z871,Z4955,Z871,Z871⟩,⟨Z1791,(R Z5388 u124 124),Z1791,Z1791⟩,⟨Z2623,(R (R (R Z5871 u63 63) u124 124) u127 127),Z2623,Z2623⟩,Z3690⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4003 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z5100 u124 124),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2024,(R (R Z5541 u63 63) u127 127),Z2024,Z2024⟩,⟨Z2831,Z6896,Z2831,Z2831⟩⟩,⟨⟨Z529,(R Z4787 u100 100),Z529,Z529⟩,⟨(R u57 Z1239 57),(R (R Z5207 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,(R Z5710 u112 112),Z2239,Z2239⟩,⟨(R u62 Z3181 62),Z7518,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4896 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1507 62),Z5313,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2440,(R Z5797 u112 112),Z2440,Z2440⟩,⟨Z3531,Z7830,Z3531,Z3531⟩⟩,⟨⟨(R u66 Z909 66),(R (R Z4995 u100 100) u112 112),(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1828,(R Z5410 u124 124),Z1828,Z1828⟩,⟨Z2660,Z6623,Z2660,Z2660⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3789,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z971,(R Z5029 u112 112),Z971,Z971⟩,⟨Z1900,(R (R Z5452 u100 100) u124 124),Z1900,Z1900⟩,⟨Z2681,Z6760,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4367 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1123 u94 94),(R (R Z5147 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5655 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,Z7034,Z2897,Z2897⟩⟩,⟨⟨Z564,(R (R Z4825 u63 63) u127 127),Z564,Z564⟩,⟨Z1341,(R Z5250 u100 100),Z1341,Z1341⟩,⟨Z2259,(R Z5741 u124 124),Z2259,Z2259⟩,⟨Z3357,Z7626,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),(R Z4919 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5339 u63 63) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 Z2516 57),(R (R Z5834 u63 63) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3606⟩⟩,⟨⟨⟨Z184,Z3826,Z184,Z184⟩,⟨(R u28 Z987 28),(R (R Z5053 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1951,(R (R Z5472 u63 63) u127 127),Z1951,Z1951⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z6852,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z450,(R Z4744 u112 112),Z450,Z450⟩,⟨(R u71 Z1158 71),(R (R Z5175 u112 112) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u122 122),(R (R Z5673 u100 100) u112 112),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2948 57),Z7165,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4857 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1391 u92 92),(R Z5274 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2320,(R Z5759 u124 124),Z2320,Z2320⟩,⟨Z3427,Z7727,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z787 96),(R Z4940 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1736 u2 2),(R Z5370 u120 120),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2589,(R Z5858 u124 124),Z2589,Z2589⟩,Z3656⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3863,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R Z1018 u92 92),Z5078,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1996 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2777 62),Z6883,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u66 Z486 66),(R (R Z4767 u63 63) u127 127),(R u66 Z486 66),(R u66 Z486 66)⟩,⟨Z1205,(R (R (R Z5192 u63 63) u124 124) u127 127),Z1205,Z1205⟩,⟨Z2221,(R (R (R Z5697 u63 63) u100 100) u127 127),Z2221,Z2221⟩,⟨(R u57 Z3032 57),Z7287,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,(R (R Z4882 u63 63) u127 127),Z654,Z654⟩,⟨Z1447,Z5299,Z1447,Z1447⟩,⟨(R u62 Z2365 62),(R Z5780 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3491,Z7808,Z3491,Z3491⟩⟩,⟨⟨Z879,(R Z4963 u120 120),Z879,Z879⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z5395 u124 124),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨Z2635,Z6031,Z2635,Z2635⟩,Z3696⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4047 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R Z5127 u100 100),Z1076,Z1076⟩,⟨Z2042,(R (R Z5550 u63 63) u127 127),Z2042,Z2042⟩,⟨Z2848,Z6900,Z2848,Z2848⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4791,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u121 Z1265 121),Z5214,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,Z5717,Z2243,Z2243⟩,⟨(R u62 Z3190 62),Z7557,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4900 u63 63) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1519 62),Z5319,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R (R Z5801 u63 63) u112 112) u127 127),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3547,Z7843,Z3547,Z3547⟩⟩,⟨⟨Z926,Z5003,Z926,Z926⟩,⟨Z1832,(R (R Z5414 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2664,Z6675,Z2664,Z2664⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R (R Z5011 u63 63) u127 127),Z943,Z943⟩,⟨Z1837,(R Z5429 u124 124),Z1837,Z1837⟩,⟨Z2669,Z6691,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z335 7),(R Z4179 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,(R Z5134 u100 100),Z1082,Z1082⟩,⟨Z2054,(R (R Z5570 u112 112) u124 124),Z2054,Z2054⟩,⟨Z2864,Z6980,Z2864,Z2864⟩⟩,⟨⟨(R u28 Z549 28),(R Z4797 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1291 28),(R (R Z5221 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,(R Z5725 u112 112),Z2248,Z2248⟩,⟨Z3318,Z7564,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),Z4905,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R Z5326 u63 63) u127 127),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2469,(R (R Z5813 u63 63) u127 127),Z2469,Z2469⟩,⟨Z3566,Z7849,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R Z5037 u112 112),Z976,Z976⟩,⟨(R (R Z1922 u69 69) u97 97),Z5458,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2686,Z6790,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z368 71),(R Z4541 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,(R Z5154 u120 120),Z1129,Z1129⟩,⟨Z2136,(R (R Z5661 u100 100) u124 124),Z2136,Z2136⟩,⟨(R u57 Z2935 57),Z7091,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z576,(R (R Z4842 u100 100) u112 112),Z576,Z576⟩,⟨Z1358,(R (R (R Z5257 u63 63) u100 100) u127 127),Z1358,Z1358⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5746 u63 63) u127 127),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3382,Z7679,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),Z4926,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R (R Z5356 u100 100) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2556 u81 81) u97 97),(R (R Z5845 u112 112) u124 124),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3831,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z997,Z5059,Z997,Z997⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5481 u112 112),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2744,Z6864,Z2744,Z2744⟩⟩,⟨⟨(R Z461 u2 2),Z4754,(R Z461 u2 2),(R Z461 u2 2)⟩,⟨(R u71 Z1169 71),(R Z5180 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,(R (R Z5684 u100 100) u120 120),Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z7198,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4864,Z621,Z621⟩,⟨(R u28 Z1398 28),(R (R Z5284 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5766 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3443,Z7778,Z3443,Z3443⟩⟩,⟨⟨(R u96 Z801 96),Z4946,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z5375 u112 112),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5864 u124 124),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,Z5083,Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z5522 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2787 62),Z6888,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z514,Z4774,Z514,Z514⟩,⟨(R u96 Z1213 96),Z5198,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2228,(R (R Z5702 u100 100) u120 120),Z2228,Z2228⟩,⟨(R u121 Z3060 121),Z7481,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z664,(R (R Z4887 u112 112) u124 124),Z664,Z664⟩,⟨Z1484,(R (R Z5306 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2405,(R (R Z5786 u120 120) u124 124),Z2405,Z2405⟩,⟨Z3505,Z7815,Z3505,Z3505⟩⟩,⟨⟨(R u66 Z902 66),Z4975,(R u66 Z902 66),(R u66 Z902 66)⟩,⟨Z1821,(R (R Z5401 u112 112) u124 124),Z1821,Z1821⟩,⟨Z2646,Z6215,Z2646,Z2646⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3776,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z961,Z5016,Z961,Z961⟩,⟨Z1844,(R Z5445 u100 100),Z1844,Z1844⟩,⟨Z2674,Z6729,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4187 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1093,Z5138,Z1093,Z1093⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5579 u124 124),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7005,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u28 Z554 28),Z4803,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1305,Z5230,Z1305,Z1305⟩,⟨Z2252,(R Z5734 u112 112),Z2252,Z2252⟩,⟨Z3328,Z7603,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),Z4911,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1581 96),Z5331,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2478 u64 64),(R (R Z5821 u112 112) u124 124),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3581⟩⟩,⟨⟨⟨Z160,Z3808,Z160,Z160⟩,⟨Z980,(R (R (R Z5041 u63 63) u112 112) u127 127),Z980,Z980⟩,⟨Z1928,(R Z5462 u124 124),Z1928,Z1928⟩,⟨Z2692,Z6807,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5160,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,(R (R Z5665 u100 100) u112 112),Z2159,Z2159⟩,⟨(R u57 Z2940 57),Z7124,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z585,(R (R Z4846 u100 100) u120 120),Z585,Z585⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z5750 u120 120) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3388,Z7708,Z3388,Z3388⟩⟩,⟨⟨Z771,Z4932,Z771,Z771⟩,⟨Z1714,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1714,Z1714⟩,⟨Z2576,(R (R (R Z5850 u112 112) u120 120) u124 124),Z2576,Z2576⟩,Z3642⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3840,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1003,Z5069,Z1003,Z1003⟩,⟨(R u7 Z1984 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2764,Z6874,Z2764,Z2764⟩⟩,⟨⟨Z479,Z4760,Z479,Z479⟩,⟨(R u71 Z1175 71),(R Z5185 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R (R Z5689 u100 100) u112 112),Z2209,Z2209⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7244,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z635,Z4872,Z635,Z635⟩,⟨(R u28 Z1408 28),(R Z5290 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2351 62),(R Z5770 u112 112),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,Z7791,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z823 1),(R Z4950 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R (R Z5381 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2619,(R (R (R Z5868 u63 63) u124 124) u127 127),Z2619,Z2619⟩,Z3675⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3879,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,(R Z5090 u100 100),Z1058,Z1058⟩,⟨(R u71 Z2021 71),(R (R Z5529 u100 100) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z6893,Z2825,Z2825⟩⟩,⟨⟨Z519,(R Z4781 u120 120),Z519,Z519⟩,⟨(R u96 Z1225 96),Z5204,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2236,(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127),Z2236,Z2236⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7499,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z679,(R Z4892 u124 124),Z679,Z679⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5310 u120 120) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2426 u63 63),(R Z5794 u124 124),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3519,Z7826,Z3519,Z3519⟩⟩,⟨⟨(R u66 Z906 66),(R Z4991 u100 100),(R u66 Z906 66),(R u66 Z906 66)⟩,⟨Z1825,(R Z5406 u124 124),Z1825,Z1825⟩,⟨Z2657,Z6473,Z2657,Z2657⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3783,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R Z968 u67 67),(R (R Z5020 u63 63) u127 127),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1894,(R Z5449 u100 100),Z1894,Z1894⟩,⟨Z2678,Z6746,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z343 7),(R Z4323 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z5144,Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R (R Z5584 u120 120) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2885,Z7031,Z2885,Z2885⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4812 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5234 u63 63) u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2256,Z5738,Z2256,Z2256⟩,⟨Z3352,Z7623,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),Z4916,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,Z5336,Z1591,Z1591⟩,⟨(R u57 Z2509 57),(R Z5830 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3586⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3823,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u28 Z984 28),(R Z5049 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1948,Z5468,Z1948,Z1948⟩,⟨(R (R Z2715 u100 100) u120 120),Z6816,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨Z440,(R Z4739 u100 100),Z440,Z440⟩,⟨(R u7 Z1146 7),(R Z5165 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,(R (R Z5670 u100 100) u124 124),Z2177,Z2177⟩,⟨(R u57 Z2945 57),Z7158,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z594,(R Z4852 u112 112),Z594,Z594⟩,⟨(R Z1388 u92 92),(R (R Z5267 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2316,Z5755,Z2316,Z2316⟩,⟨Z3422,Z7723,Z3422,Z3422⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4936 u63 63) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1726,(R Z5366 u112 112),Z1726,Z1726⟩,⟨Z2584,(R Z5855 u124 124),Z2584,Z2584⟩,Z3649⟩⟩,⟨⟨⟨Z289,Z3860,Z289,Z289⟩,⟨Z1012,Z5074,Z1012,Z1012⟩,⟨(R u7 Z1992 7),(R (R Z5492 u112 112) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6879,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u66 Z483 66),Z4764,(R u66 Z483 66),(R u66 Z483 66)⟩,⟨Z1195,(R (R Z5189 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2217,(R Z5694 u100 100),Z2217,Z2217⟩,⟨(R u57 Z3020 57),Z7273,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z4877,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5295 u112 112) u120 120),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2360 62),(R Z5776 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3473,Z7799,Z3473,Z3473⟩⟩,⟨⟨Z873,Z4956,Z873,Z873⟩,⟨Z1808,(R (R Z5389 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2625,(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),Z2625,Z2625⟩,Z3691⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4021 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1073 u69 69),(R (R Z5101 u63 63) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2030,(R Z5544 u112 112),Z2030,Z2030⟩,⟨Z2832,Z6897,Z2832,Z2832⟩⟩,⟨⟨Z538,Z4788,Z538,Z538⟩,⟨(R u57 Z1242 57),Z5208,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,(R Z5714 u120 120),Z2240,Z2240⟩,⟨(R u62 Z3182 62),Z7520,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4897 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1509 62),(R Z5315 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z5798 u112 112),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3534,Z7832,Z3534,Z3534⟩⟩,⟨⟨(R u66 Z910 66),(R (R Z5000 u100 100) u124 124),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1829,(R (R Z5411 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2661,Z6635,Z2661,Z2661⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3793,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u28 Z972 28),Z5032,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1905,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1905,Z1905⟩,⟨Z2682,Z6761,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z364 71),(R Z4415 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5148,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z5656 u100 100) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2899 u64 64),Z7038,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4838 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1344 28),(R (R Z5251 u100 100) u112 112),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2260,(R (R Z5742 u63 63) u127 127),Z2260,Z2260⟩,⟨Z3359,Z7628,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4920 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5352 u100 100),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 Z2518 57),(R (R (R Z5836 u63 63) u120 120) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3609⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3827,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u28 Z988 28),(R (R Z5054 u120 120) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1957,Z5473,Z1957,Z1957⟩,⟨Z2719,Z6856,Z2719,Z2719⟩⟩,⟨⟨Z452,Z4745,Z452,Z452⟩,⟨(R u71 Z1161 71),(R (R Z5176 u112 112) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5674 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2955 121),Z7167,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4858 u63 63) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1392 u92 92),(R Z5275 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2332,(R (R Z5760 u63 63) u127 127),Z2332,Z2332⟩,⟨Z3428,Z7728,Z3428,Z3428⟩⟩,⟨⟨(R u96 Z790 96),Z4941,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1755,(R Z5371 u124 124),Z1755,Z1755⟩,⟨Z2602,(R (R Z5859 u63 63) u127 127),Z2602,Z2602⟩,Z3658⟩⟩,⟨⟨⟨Z293,Z3866,Z293,Z293⟩,⟨(R Z1020 u92 92),Z5079,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1997 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),Z6884,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z489 u73 73),Z4768,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨(R Z1206 u32 32),Z5193,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2222,(R Z5698 u100 100),Z2222,Z2222⟩,⟨(R u57 Z3033 57),Z7288,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z655,(R Z4883 u112 112),Z655,Z655⟩,⟨Z1461,(R Z5300 u120 120),Z1461,Z1461⟩,⟨(R u62 Z2367 62),(R Z5781 u124 124),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3498,Z7809,Z3498,Z3498⟩⟩,⟨⟨Z882,(R Z4964 u124 124),Z882,Z882⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5396 u63 63) u127 127),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2637,Z6047,Z2637,Z2637⟩,Z3707⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4117 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R Z5128 u100 100),Z1077,Z1077⟩,⟨Z2044,(R (R Z5558 u63 63) u127 127),Z2044,Z2044⟩,⟨(R Z2849 u63 63),Z6913,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z544 u67 67),(R Z4792 u112 112),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u121 Z1268 121),(R Z5215 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,Z5719,Z2244,Z2244⟩,⟨(R u62 Z3191 62),Z7559,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z705,(R (R Z4901 u120 120) u124 124),Z705,Z705⟩,⟨(R u62 Z1520 62),(R Z5320 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z5806 u63 63) u127 127),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3548,Z7844,Z3548,Z3548⟩⟩,⟨⟨Z938,(R Z5005 u112 112),Z938,Z938⟩,⟨Z1833,(R (R Z5415 u120 120) u124 124),Z1833,Z1833⟩,⟨Z2665,Z6679,Z2665,Z2665⟩,Z3755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38546 ok38546)
