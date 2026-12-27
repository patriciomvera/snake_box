import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s39626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260687) (lf 8707800041680603316260) (lf 57349)) (node (lf 8412526040113757855876) (lf 94568200896536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728433) (lf 8412724196293774934056) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913040457) (lf 1153018270220443696) (lf 6913040457) (lf 6913040457))) (node (node (lf 9740205152083657170948) (lf 3408215) (lf 9445804936808404729936) (lf 9740205152083657170948)) (node (lf 26941189316623) (lf 105564793733166) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432133) (lf 1080969475765305396) (lf 14027432133) (lf 14027432133)) (node (lf 132507192058031) (lf 107761266884616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893319) (lf 13422911560) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 8264843990133075312664) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761431) (lf 1117024664419237990) (lf 1761431) (lf 1761431)) (node (lf 974935) (lf 129751768203276) (lf 974935) (lf 974935))) (node (node (lf 2080595983) (lf 1008905279020490804) (lf 2080595983) (lf 2080595983)) (node (lf 95507501207548606221221916) (lf 9371954881531346681884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298154428528259072156) (lf 882803942785318926) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358887615) (lf 8117504219226196017166) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335429) (lf 3293473) (lf 114361826410556) (lf 1335429)) (node (lf 3288670245) (lf 105563585773596) (lf 3288670245) (lf 3288670245)) (node (lf 11953940565910645915652) (lf 8486285994806401679404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960547) (lf 1062970470351863900) (lf 7449960547) (lf 7449960547))) (node (node (lf 1155211) (lf 3309929) (lf 1155211) (lf 1155211)) (node (lf 1071961176731410574) (lf 123157785346106) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 8412724209487914467392) (lf 7449731087) (lf 7449731087)) (node (lf 132507057660081) (lf 8707745983091911983112) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437673631771) (lf 954846693215076376) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 1144046256949018648) (lf 1515577) (lf 1515577)) (node (lf 14295834777) (lf 846751500763291656) (lf 14295834777) (lf 14295834777)) (node (lf 8523833403) (lf 8117504218126684389388) (lf 8523833403) (lf 8523833403))) (node (node (lf 4362330141) (lf 131954281373760) (lf 4362330141) (lf 4362330141)) (node (lf 139100905971885) (lf 8265006123018195828766) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838161) (lf 1112503467505221658) (lf 8657838161) (lf 8657838161)) (node (lf 70926889394241) (lf 107762474844186) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 303109) (lf 3359031) (lf 140752253354076) (lf 303109)) (node (lf 828755251310133384) (lf 117658348077086) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 8412616112101741101100) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590572) (lf 8781280757807751200776) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593097067773902854) (lf 3473779) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132503030849705) (lf 16107765832) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353737) (lf 1080987069293789256) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056439) (lf 6493893502061884063756) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539877081226) (lf 1026906486276390940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9150449853405299277976) (lf 6641602571436743295004) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1007707) (lf 738667308125552652) (lf 1007707) (lf 1007707)) (node (lf 70926889361469) (lf 8781343811501069385742) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15235063971) (lf 1135023663659057236) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 6641602578033813061672) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 11811577904) (lf 15504007331) (lf 15504007331)) (node (lf 141303956250817) (lf 8707800036183045177370) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 8781532987974186729532) (lf 9597689991)) (node (lf 97318390243469) (lf 16107503656) (lf 97318390243469) (lf 97318390243469)) (node (lf 745551) (lf 1144046258291195948) (lf 745551) (lf 745551)) (node (lf 9298240007368016167084) (lf 6936669400828223897608) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 126459138850916) (lf 417811) (lf 417811)) (node (lf 6241820755) (lf 9150612004428334268512) (lf 6241820755) (lf 6241820755)) (node (lf 8389566517) (lf 8781343810401557757964) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241624093) (lf 954855489308098600) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026781) (lf 8265042150715703230492) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 1062947927746248716) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653501) (lf 129751902421006) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692565667) (lf 1144037459983581280) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362592317) (lf 9371729708147047514152) (lf 4362592317) (lf 4362592317)) (node (lf 134706081079461) (lf 15973376110) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 7231916400593078714404) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 3195157) (lf 8781641061171104284708) (lf 548869)) (node (lf 11342766243) (lf 109961363914776) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231151800) (lf 9371954888128416448552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912811049) (lf 1062957276212330564) (lf 6912811049) (lf 6912811049))) (node (node (lf 110511187370117) (lf 3195229) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 126455514972206) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738501) (lf 9372080995515052818484) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762366017742) (lf 130851011411976) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546503) (lf 15301959780) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 8412471985918548705304) (lf 1515671) (lf 1515671)) (node (lf 16711868629) (lf 1144052859924365436) (lf 16711868629) (lf 16711868629)) (node (lf 2023639) (lf 7674638245168773726220) (lf 2023639) (lf 2023639))) (node (node (lf 2080595991) (lf 1135006071473012788) (lf 2080595991) (lf 2080595991)) (node (lf 106115557187757) (lf 9371972895929856196636) (lf 106115557187757) (lf 106115557187757)) (node (lf 8523620383) (lf 1062947927880466446) (lf 8523620383) (lf 8523620383)) (node (lf 1153061709118619838) (lf 8707854072781503954958) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1204363) (lf 3227941) (lf 140750105870396) (lf 1204363)) (node (lf 3825541129) (lf 123155772080156) (lf 3825541129) (lf 3825541129)) (node (lf 954875284611965060) (lf 8412526040109193527340) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906726115) (lf 1153042462899437660) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206980094170578948) (lf 3244397) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 138550948364346) (lf 26941189365801) (lf 26941189365801)) (node (lf 1958095) (lf 9371954901322555981888) (lf 1958095) (lf 1958095)) (node (lf 1085498367919390896) (lf 8707800026287440527368) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590957988797898440714) (lf 1035911486507892760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 8264852999531353325596) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 936847137911209992) (lf 16711950489) (lf 16711950489)) (node (lf 16980598971) (lf 8707854071681992327180) (lf 16980598971) (lf 16980598971))) (node (node (lf 6510092319) (lf 954873081494143048) (lf 6510092319) (lf 6510092319)) (node (lf 9298023808194401697964) (lf 8412724190796216795166) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510321745) (lf 11006271524) (lf 6510321745) (lf 6510321745)) (node (lf 14167680482238152835136) (lf 130852219371546) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 8707709976285125509168) (lf 11074084997)) (node (lf 33538393350181) (lf 136350046027806) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416009) (lf 8486511174787770613804) (lf 5436416009) (lf 5436416009)) (node (lf 132507057873069) (lf 78074452492296) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113811198828687) (lf 3424633) (lf 113811198828687) (lf 113811198828687)) (node (lf 132504104607917) (lf 123159530176596) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670284) (lf 9298185943824139583560) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056403) (lf 8117206980551277395980) (lf 2056403) (lf 2056403))) (node (node (lf 4093878299) (lf 1134992877333479452) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550665754) (lf 1080959578549895196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853147) (lf 12013633548) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658288700) (lf 6936714440123032567822) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528357437477) (lf 1035945571368353878) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 8412490009113151242280) (lf 12953575611) (lf 12953575611)) (node (lf 6778806341) (lf 12617932860) (lf 6778806341) (lf 6778806341)) (node (lf 9482770506747171700928) (lf 9445723842328297963546) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10134610055) (lf 3162443) (lf 8781587035567761784900) (lf 10134610055)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175328519692063621130) (lf 1080966176827719726) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9298240007367613317292) (lf 9445426594857286320136) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704687641) (lf 3277185) (lf 5704687641) (lf 5704687641)) (node (lf 1466515) (lf 139653278580836) (lf 1466515) (lf 1466515)) (node (lf 7852433477) (lf 1135039062526099552) (lf 7852433477) (lf 7852433477)) (node (lf 16712114389) (lf 6936714439023520940044) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569869) (lf 1144006673658003496) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860085) (lf 9150485866255372320796) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766869) (lf 1153019920293822476) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 7674638246268285353998) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125905692598437) (lf 1144039659006836836) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567473) (lf 1080966176425066536) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260004) (lf 846775148047990832) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260681) (lf 8781442902787499622436) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3162395) (lf 103365904662576) (lf 548871)) (node (lf 11745419427) (lf 138548666662936) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 1080990365681238056) (lf 565315) (lf 565315)) (node (lf 8120770601) (lf 990906279244038224) (lf 8120770601) (lf 8120770601))) (node (node (lf 900803497552822404) (lf 3342685) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015240155279) (lf 102266661453876) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832738445) (lf 1117024661466447930) (lf 14832738445) (lf 14832738445)) (node (lf 141303419363565) (lf 8117360100739585015816) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 16644137080) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 1080966175351324696) (lf 1466519) (lf 1466519)) (node (lf 15101255833) (lf 1112467182413004808) (lf 15101255833) (lf 15101255833)) (node (lf 17249018041) (lf 7231970430594467725324) (lf 17249018041) (lf 17249018041))) (node (node (lf 105014032031887) (lf 1135009370007896122) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021037) (lf 1135039057962696732) (lf 139100906021037) (lf 139100906021037)) (node (lf 12913153246644708950046) (lf 738675004706947098) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 70927023841401) (lf 6493992588950267789338) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1089541) (lf 3457325) (lf 130855037943876) (lf 1089541)) (node (lf 97318121824393) (lf 138548935098396) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503909065) (lf 1080966176693501996) (lf 15503909065) (lf 15503909065)) (node (lf 1126030764565946594) (lf 6051162634893771505672) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842879528) (lf 125357211287616) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1513262256791076936) (lf 1144046259633373248) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 958547) (lf 8781641045777941495816) (lf 958547) (lf 958547))) (node (node (lf 120407060603027) (lf 756690508633669660) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227672) (lf 1062947927477813256) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846250171) (lf 9445795892225754628108) (lf 16846250171) (lf 16846250171))) (node (node (lf 6510092313) (lf 131954817695755) (lf 6510092313) (lf 6510092313)) (node (lf 9298023808193998979228) (lf 9150611968144450551838) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821469) (lf 1112496871106445348) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969569) (lf 8117360110635189665818) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13221798021) (lf 3309885) (lf 8781532981377116962864) (lf 13221798021)) (node (lf 59927477755949) (lf 95668786282536) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490495625) (lf 9371954890327439704108) (lf 13490495625) (lf 13490495625)) (node (lf 132507057823949) (lf 7674485120582419595272) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927837191354310794) (lf 3219847) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1080961229026328744) (lf 125358687682646) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430150867) (lf 1135039060915486792) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 6051225687487578062860) (lf 1728691) (lf 1728691))) (node (node (lf 6241361947) (lf 864777999202385950) (lf 6241361947) (lf 6241361947)) (node (lf 855787295844221082) (lf 1080962877084827676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 882782500765073420) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 8707601871202370748430) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274414894044227608610) (lf 1026943869671735392) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 9371720700947792756776) (lf 12819325103) (lf 12819325103)) (node (lf 7852564549) (lf 13959618640) (lf 7852564549) (lf 7852564549)) (node (lf 9482761497348356702400) (lf 103365099356196) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1368199) (lf 3342667) (lf 9445723865418042146884) (lf 1368199)) (node (lf 130304812884109) (lf 109962706092076) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679499) (lf 1080980470479093806) (lf 1679499) (lf 1679499)) (node (lf 13503584176538450182222) (lf 7231862342004387381256) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10182981059645553180690) (lf 10604339230) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 103916265447589) (lf 17047617662) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804037) (lf 9372081019704308629600) (lf 14832804037) (lf 14832804037)) (node (lf 16980549813) (lf 8707601870102859120652) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719730829) (lf 1144008872681259052) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977645) (lf 9150539909450900865052) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890928797) (lf 806234502782550030) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345000124) (lf 7231970431693979353102) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413499013) (lf 139654083887115) (lf 99517413499013) (lf 99517413499013)) (node (lf 8657575993) (lf 9298023796645367906344) (lf 8657575993) (lf 8657575993)) (node (lf 1099008066820014244) (lf 1112503468981616688) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195149) (lf 8707709969688055742500) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 129754184122416) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 94568469331996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 1144046258022760488) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 1071971072536854608) (lf 1925227) (lf 1925227))) (node (node (lf 900812294652502148) (lf 3293535) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 16107601972) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747535) (lf 8412616123096857378880) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363505) (lf 8117414143935113560072) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893321) (lf 774702708119928856) (lf 10268893321) (lf 10268893321)) (node (lf 1368215) (lf 1080987066072563736) (lf 1368215) (lf 1368215)) (node (lf 15101239497) (lf 12013600776) (lf 15101239497) (lf 15101239497)) (node (lf 8389615723) (lf 8117450174931155845132) (lf 8389615723) (lf 8389615723))) (node (node (lf 104464276209806) (lf 963875882702389312) (lf 104464276209806) (lf 104464276209806)) (node (lf 106115557073053) (lf 9371720695450234617886) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843297) (lf 846761396367941658) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 8707601877799440515098) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630585349) (lf 3260721) (lf 130855843250256) (lf 4630585349)) (node (lf 101716705222793) (lf 95668115193886) (lf 101716705222793) (lf 101716705222793)) (node (lf 117661570236550) (lf 1080969475228434476) (lf 117661570236550) (lf 117661570236550)) (node (lf 68726792429613) (lf 7231754255613330292744) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891447050372) (lf 3342703) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526761) (lf 139650862661696) (lf 97318524526761) (lf 97318524526761)) (node (lf 184724396580936) (lf 8412670170690432434248) (lf 184724396580936) (lf 184724396580936)) (node (lf 2056437) (lf 9445804897225986129928) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 864776899690758172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 8412471988117571960860) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1152996279988445192) (lf 1794139) (lf 1794139)) (node (lf 70926889607261) (lf 6936669404126758780942) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1297089473536049176) (lf 1008922874092453972) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592287) (lf 1135039058096914462) (lf 4362592287) (lf 4362592287)) (node (lf 106993846205060452603936802) (lf 990882085961695268) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304224751809) (lf 7674728324857902694426) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 8707854091473201627184) (lf 1543577607)) (node (lf 59926403915789) (lf 109962437656616) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 9150620983040286703660) (lf 14027399365) (lf 14027399365)) (node (lf 132507057627309) (lf 9445372551661757775880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 16107962464) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1117024663211278420) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 7231817308207136849932) (lf 8121131109) (lf 8121131109))) (node (node (lf 499741) (lf 1144001176099864606) (lf 499741) (lf 499741)) (node (lf 1126004372998078618) (lf 8265006121918684200988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718556701) (lf 990868890009886732) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 103363622961166) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 95119098552483) (lf 131956428505155) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 8264925063722461151272) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 14764925020) (lf 130307497681093) (lf 130307497681093)) (node (lf 3318163) (lf 129753378816036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143286557491204) (lf 3260753) (lf 8781641085360360095824) (lf 9740205143286557491204)) (node (lf 1062952877965025420) (lf 16107536428) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 9150620984139798331438) (lf 1925339) (lf 1925339)) (node (lf 132507192090855) (lf 8781388844198808289288) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2080579607) (lf 11678081070) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 5829873772398985314328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 1144046262049292388) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040562678857908) (lf 103363488743436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 990895282651873420) (lf 900818890849321012) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311917) (lf 8412724189696705167388) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344076) (lf 1112485874513608718) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 8117450176030667472910) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113757855906) (lf 1144052852273938499) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744829) (lf 8486403086197690269736) (lf 141300197744829) (lf 141300197744829)) (node (lf 15504007335) (lf 1062946276330856496) (lf 15504007335) (lf 15504007335)) (node (lf 3326221) (lf 8707745998485074772004) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3293455) (lf 8781587017975575740452) (lf 90117)) (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 1080987067146305576) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040425) (lf 990895278289027123) (lf 6913040425) (lf 6913040425))) (node (node (lf 92919001325703) (lf 3424599) (lf 8781713149551467921500) (lf 92919001325703)) (node (lf 61026184060967) (lf 109962840309806) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832771277) (lf 9371810779537410097204) (lf 14832771277) (lf 14832771277)) (node (lf 140203907735727) (lf 114358336749576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429659287) (lf 14228217940) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 9150287705672744402968) (lf 1515699) (lf 1515699)) (node (lf 14430134423) (lf 1135039062928752742) (lf 14430134423) (lf 14430134423)) (node (lf 2040055) (lf 130851279847436) (lf 2040055) (lf 2040055))) (node (node (lf 253979) (lf 1026919680415924276) (lf 253979) (lf 253979)) (node (lf 95509714816837451367415836) (lf 1080989265364287516) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976408625308) (lf 882783600276701198) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204578824383) (lf 8707800029585975410702) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1138823) (lf 3326241) (lf 120958896275516) (lf 1138823)) (node (lf 2751766537) (lf 109961632350236) (lf 2751766537) (lf 2751766537)) (node (lf 125908377215173) (lf 9150368781461153497132) (lf 125908377215173) (lf 125908377215173)) (node (lf 8255299691) (lf 1112518865097424988) (lf 8255299691) (lf 8255299691))) (node (node (lf 1171595) (lf 3441003) (lf 1171595) (lf 1171595)) (node (lf 8781505959783715618958) (lf 125356808634426) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712335) (lf 1080987068756918336) (lf 1712335) (lf 1712335)) (node (lf 141303419117745) (lf 8781532959386884407304) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85231410240267290920763402) (lf 963853892469833752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543157) (lf 7084261378811794538524) (lf 4362543157) (lf 4362543157)) (node (lf 16711852185) (lf 846775145363636232) (lf 16711852185) (lf 16711852185)) (node (lf 17114833147) (lf 8707800028486463782924) (lf 17114833147) (lf 17114833147))) (node (node (lf 6509813789) (lf 1116998270033264704) (lf 6509813789) (lf 6509813789)) (node (lf 139100905971869) (lf 1080969474288910366) (lf 139100905971869) (lf 139100905971869)) (node (lf 794705) (lf 990890334647713818) (lf 794705) (lf 794705)) (node (lf 70926620958785) (lf 114359544709146) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 565253) (lf 3408183) (lf 130857722298476) (lf 565253)) (node (lf 828759099802173576) (lf 123155906297886) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416069) (lf 8486403088396713525292) (lf 5436416069) (lf 5436416069)) (node (lf 1639378441399468076) (lf 9445363544462503018504) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9961593105863866925062) (lf 3539315) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132504104607919) (lf 136352864600136) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855446076609906966728) (lf 8486529204579442917448) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023635) (lf 6936615359831718608908) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 1035913685531148316) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 6862963500321660567580) (lf 1531963) (lf 1531963)) (node (lf 745499) (lf 806234502648332300) (lf 745499) (lf 745499)) (node (lf 68727329366109) (lf 9445426598155821203470) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1017911383462019235) (lf 1144030862913814612) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228243487) (lf 7084324435803647606824) (lf 4228243487) (lf 4228243487)) (node (lf 15772442787) (lf 12013928496) (lf 15772442787) (lf 15772442787)) (node (lf 141303956119745) (lf 8781587012478017601562) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 8781641074365243818044) (lf 10134560903)) (node (lf 130304007577765) (lf 136350717116456) (lf 130304007577765) (lf 130304007577765)) (node (lf 876623) (lf 9298276000423524368428) (lf 876623) (lf 876623)) (node (lf 8855504637150434525356) (lf 7231817306008113594376) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 945853788618670227) (lf 3441023) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 16107995236) (lf 1482931) (lf 1482931)) (node (lf 5704933445) (lf 9298185957018279116896) (lf 5704933445) (lf 5704933445)) (node (lf 7852433461) (lf 9445426597056309575692) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093878285) (lf 1008898684836642856) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311931) (lf 8412616103305648078876) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 1112518859728715788) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224522429) (lf 130851414065166) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125906229436579) (lf 1144037459110920259) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592305) (lf 7084360464600666636328) (lf 4362592305) (lf 4362592305)) (node (lf 130307497435301) (lf 17180917811) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 7674638258362913259556) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3227925) (lf 9445723847825856102436) (lf 90119)) (node (lf 11745435815) (lf 125354526933016) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231151792) (lf 8486529186987256873000) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121000009) (lf 1071964475467087940) (lf 8121000009) (lf 8121000009))) (node (node (lf 110512261111941) (lf 3244381) (lf 110512261111941) (lf 110512261111941)) (node (lf 61027123585039) (lf 16107552814) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906480325) (lf 1080969476167958586) (lf 15906480325) (lf 15906480325)) (node (lf 8855513644349823500462) (lf 140746616209416) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429708439) (lf 1966091) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 8486258962213521129496) (lf 2023609) (lf 2023609)) (node (lf 14430150809) (lf 135800021213210) (lf 14430150809) (lf 14430150809)) (node (lf 2039929) (lf 8117360102938608271372) (lf 2039929) (lf 2039929))) (node (node (lf 2080595983) (lf 1144013270727770164) (lf 2080595983) (lf 2080595983)) (node (lf 106115557187741) (lf 1080990364875931676) (lf 106115557187741) (lf 106115557187741)) (node (lf 8523571231) (lf 1071955127135223822) (lf 8523571231) (lf 8523571231)) (node (lf 1153061708850118846) (lf 8781641049076476379150) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1335435) (lf 3260709) (lf 114362363281476) (lf 1335435)) (node (lf 89462576903014139050622984) (lf 125354795368476) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1026932878649892996) (lf 1080962878158569516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16846266603) (lf 1112519965682810988) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206988890263601156) (lf 3260781) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622125) (lf 109964048269376) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695887) (lf 9298185939426093072448) (lf 1695887) (lf 1695887)) (node (lf 1153054011731607728) (lf 8781587002582412951560) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 87421711769747) (lf 131951597019160) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639513) (lf 8412426952121298173980) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 990866690986631176) (lf 16711753881) (lf 16711753881)) (node (lf 17114816747) (lf 8781641047976964751372) (lf 17114816747) (lf 17114816747))) (node (node (lf 4362313753) (lf 963880280748900424) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808194401697948) (lf 1080987066475216926) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838173) (lf 12013830180) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002361) (lf 140747824168986) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 7674728336952530599984) (lf 13221568645)) (node (lf 26941055082509) (lf 138549069316126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224663142137864) (lf 1080987067414741036) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 139104127639781) (lf 6493893499862860808200) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 783713206178758790) (lf 3449251) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607913) (lf 138552693194836) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670280) (lf 1080990367828721736) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056371) (lf 8707502790911056789516) (lf 2056371) (lf 2056371))) (node (node (lf 6241361947) (lf 1144000076588236828) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559963) (lf 6862999529118679597084) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 16577036300) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672121417788) (lf 7231862345302922264590) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 55528894308389) (lf 131955757768790) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 8486276985408123666472) (lf 12953575599) (lf 12953575599)) (node (lf 6778806309) (lf 13154803780) (lf 6778806309) (lf 6778806309)) (node (lf 9482770506747171569856) (lf 8781713113267584204826) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 9445669822222513602628) (lf 11208351879)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695949) (lf 8412616113201252728878) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999))) (node (node (lf 5704687645) (lf 3309953) (lf 5704687645) (lf 5704687645)) (node (lf 1482805) (lf 16108011622) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 1144046261780856928) (lf 14832804051) (lf 14832804051)) (node (lf 16712114357) (lf 7231862344203410636812) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186381) (lf 810742500255236140) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 9371846795140289593372) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733455517) (lf 1153057303689166860) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 8117360104038119899150) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 99517145063557) (lf 1135033559263707238) (lf 99517145063557) (lf 99517145063557)) (node (lf 8657575997) (lf 8265006128515753967656) (lf 8657575997) (lf 8657575997)) (node (lf 1062975421309026468) (lf 1112496871911751728) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293449) (lf 7231970443788607258660) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3195163) (lf 107763951239216) (lf 155659)) (node (lf 15503515811) (lf 139648178307096) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 9150620980841263448104) (lf 680003) (lf 680003)) (node (lf 1621361843396968488) (lf 1112510068198965328) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 900812293645844612) (lf 3162463) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131404458762415) (lf 105565196386356) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480269) (lf 1135039059975962682) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107217) (lf 8707655911099364409352) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910025) (lf 16912572540) (lf 1677910025) (lf 1677910025)) (node (lf 1564839) (lf 8265006119719660945432) (lf 1564839) (lf 1564839)) (node (lf 16711868617) (lf 806229004821676040) (lf 16711868617) (lf 16711868617)) (node (lf 1153058410315284664) (lf 8117414146134136815628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 855771350710796430) (lf 1144016569262653498) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557138605) (lf 1144046257217454108) (lf 106115557138605) (lf 106115557138605)) (node (lf 12913288357932333449246) (lf 806234503587856410) (lf 12913288357932333449246) (lf 12913288357932333449246)) (node (lf 70927023841377) (lf 6936714446720102334490) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 872488965) (lf 3178801) (lf 140750642741316) (lf 872488965)) (node (lf 101716705222821) (lf 139648446742556) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794311) (lf 9297996777246626889772) (lf 15503794311) (lf 15503794311)) (node (lf 1941613) (lf 76974940848136) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369129474381430828) (lf 16107700288) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791076936) (lf 9298276011418640646208) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007699) (lf 9445723832432693313544) (lf 1007699) (lf 1007699))) (node (node (lf 102815008776339) (lf 774704907143184412) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 7084306414808068325404) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 1071955126732570632) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16846119099) (lf 6051225688587089690638) (lf 16846119099) (lf 16846119099))) (node (node (lf 1297071879068287000) (lf 1135017066589290568) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1564735) (lf 9298185920734395400222) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 936847139790258212) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358904001) (lf 8707655920994969059354) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 882795696314450053) (lf 3326269) (lf 8117504237917893689392) (lf 882795696314450053)) (node (lf 59926672416781) (lf 98967321215016) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712329) (lf 8486529189186280128556) (lf 1712329) (lf 1712329)) (node (lf 132507057823917) (lf 8117206978352254140424) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7600842271574514024582) (lf 3375485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080969475564880044) (lf 16107880534) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698586323) (lf 1144046260170244168) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 84671790792716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025421) (lf 1008893187278503966) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004373065261234) (lf 7084387479601361141788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725987057749) (lf 1112496869495832588) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768189) (lf 8781388847497343172622) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88255274378863047984037892) (lf 1035951068926492768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 6641611585233067819048) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 16577593424) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 107763145932836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3178833) (lf 8781713136357328388164) (lf 1122313)) (node (lf 846773498580074636) (lf 116559775957036) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794255) (lf 1080987067548958766) (lf 1794255) (lf 1794255)) (node (lf 13503516619794991923246) (lf 7674584199774221926408) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10182981059645553131524) (lf 11275427880) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 134702591025317) (lf 138555109113976) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 1080990369707769956) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 8781388846397831544844) (lf 16443547861) (lf 16443547861))) (node (node (lf 103364630364300) (lf 900815592314437678) (lf 103364630364300) (lf 103364630364300)) (node (lf 35738221977629) (lf 9371900838335818137628) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218701) (lf 1112479277443743758) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513899808129212) (lf 8117414147233648443406) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229502117) (lf 139654083993726) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575985) (lf 9371810772940340330536) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 990888681219186736) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 8781496945983028166692) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3211553) (lf 130853695766576) (lf 1106053)) (node (lf 1384489) (lf 95667980976156) (lf 1384489) (lf 1384489)) (node (lf 11953940565910847266882) (lf 9298275998224501112872) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449976939) (lf 1112519963803762768) (lf 7449976939) (lf 7449976939))) (node (node (lf 106507) (lf 3318163) (lf 106507) (lf 106507)) (node (lf 855780697969049742) (lf 138550545711156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465167) (lf 1080973874617188416) (lf 5436465167) (lf 5436465167)) (node (lf 132507191877809) (lf 8781496930589865377800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393353) (lf 810731505138958360) (lf 12416393353) (lf 12416393353)) (node (lf 2023591) (lf 9150593950447406153752) (lf 2023591) (lf 2023591)) (node (lf 16711950549) (lf 9127780360) (lf 16711950549) (lf 16711950549)) (node (lf 8389615707) (lf 8707745985290935238668) (lf 8389615707) (lf 8389615707))) (node (node (lf 104464276177038) (lf 1008911878976176192) (lf 104464276177038) (lf 104464276177038)) (node (lf 139101174472877) (lf 9371729702649489375262) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321745) (lf 846775146571595802) (lf 6510321745) (lf 6510321745)) (node (lf 70927023611969) (lf 8781388854094412939290) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 106501) (lf 3309873) (lf 140751448047696) (lf 106501)) (node (lf 6789194545579406164104) (lf 98966650126366) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 126457663258758) (lf 9150449846254446313516) (lf 126457663258758) (lf 126457663258758)) (node (lf 1639378441399517284) (lf 7674476113383164837896) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 918828892453707914) (lf 3482023) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106114751783085) (lf 123158724870216) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573321) (lf 1080980472223924296) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 5682236762817187397644) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 900805696709787676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416524441) (lf 8486258964412544385052) (lf 12416524441) (lf 12416524441)) (node (lf 761947) (lf 806222408020246540) (lf 761947) (lf 761947)) (node (lf 68727732019293) (lf 7231817309306648477710) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1297089473536032792) (lf 1026937272601968724) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8523358271) (lf 1144046257351671838) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 1062947929356861476) (lf 15504023779) (lf 15504023779)) (node (lf 141304224686305) (lf 8781532969282489057306) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8781641067768174051376) (lf 2617319431)) (node (lf 59927477723149) (lf 123156577386536) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455598217) (lf 9371981911925203976236) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590605) (lf 6051225685288554807304) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5570256915) (lf 3539325) (lf 5570256915) (lf 5570256915)) (node (lf 434227) (lf 136354475212896) (lf 434227) (lf 434227)) (node (lf 14698569875) (lf 1135039061720793172) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 7674539165976971395084) (lf 8121131093) (lf 8121131093))) (node (node (lf 761885) (lf 810740301231980584) (lf 761885) (lf 761885)) (node (lf 1548349) (lf 1080969474154692636) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 990890333708189708) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719069) (lf 107761669537806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517145063587) (lf 1117015862219309152) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 8412499016312405999656) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 15839158380) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326211) (lf 130852890460196) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152082650513412) (lf 3293521) (lf 9445723872015111913552) (lf 9740205152082650513412)) (node (lf 1062952877763625100) (lf 136350985551916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794187) (lf 1135039059170656302) (lf 1794187) (lf 1794187)) (node (lf 132507192090799) (lf 9445471630853560107016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838675991) (lf 12080734260) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675520925874) (lf 6198808653873847435288) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 9298276031209849946212) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 107761535320076) (lf 991351) (lf 991351))) (node (node (lf 990895282651873420) (lf 954862086377865268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33538661785629) (lf 1080987066340999196) (lf 33538661785629) (lf 33538661785629)) (node (lf 8265136760400524181660) (lf 846775145766289422) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8658083951) (lf 8707745986390446866446) (lf 8658083951) (lf 8658083951))) (node (node (lf 8412490009117514285188) (lf 85772107743256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 1080973873006575656) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911015) (lf 1062946277069520944) (lf 16040911015) (lf 16040911015)) (node (lf 3162383) (lf 8781532974780047196196) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 9445669804630327558180) (lf 155653)) (node (lf 3154452519) (lf 102264782405656) (lf 3154452519) (lf 3154452519)) (node (lf 869299194305118384) (lf 9150593959243499175976) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121016393) (lf 936856486645727300) (lf 8121016393) (lf 8121016393))) (node (node (lf 110511187370119) (lf 3539287) (lf 9445795936206219739228) (lf 110511187370119)) (node (lf 34637904994319) (lf 123156980039726) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906513101) (lf 1080987067951611956) (lf 15906513101) (lf 15906513101)) (node (lf 131407411994799) (lf 120955406614536) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546515) (lf 14362435670) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 8264852997332330070040) (lf 1564857) (lf 1564857)) (node (lf 15101255893) (lf 1135043461646352504) (lf 15101255893) (lf 15101255893)) (node (lf 2089207) (lf 140746884644876) (lf 2089207) (lf 2089207))) (node (node (lf 2080563215) (lf 1035926879670681652) (lf 2080563215) (lf 2080563215)) (node (lf 95509714830349899516968988) (lf 9150611967044938924060) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8523620439) (lf 936826793187762190) (lf 8523620439) (lf 8523620439)) (node (lf 1153061709118619886) (lf 8781587005880947834894) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1204359) (lf 3178789) (lf 129754989428796) (lf 1204359)) (node (lf 3825606697) (lf 116558702215196) (lf 3825606697) (lf 3825606697)) (node (lf 125908377247941) (lf 6862999537914772619308) (lf 125908377247941) (lf 125908377247941)) (node (lf 13355992209000642732130) (lf 1071977669606621276) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1269899) (lf 3178861) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 16107651130) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730831) (lf 9150593972437638709312) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011731837136) (lf 9445615746041636225032) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85232590831888008332066826) (lf 1008889888743620632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 7379409283991684235292) (lf 4362543129) (lf 4362543129)) (node (lf 16711950537) (lf 846751504722788360) (lf 16711950537) (lf 16711950537)) (node (lf 16980599019) (lf 8781587004781436207116) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362330137) (lf 1135012668542779456) (lf 4362330137) (lf 4362330137)) (node (lf 139100905906333) (lf 8412670147600688250910) (lf 139100905906333) (lf 139100905906333)) (node (lf 1056865) (lf 1062947928685772826) (lf 1056865) (lf 1056865)) (node (lf 14167680482238421467232) (lf 120956614574106) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 140753327095916) (lf 4630814725)) (node (lf 828759099802157192) (lf 125354929586206) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535120437257) (lf 1080973873275011116) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873125) (lf 5682236760618164142088) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9961593105864873598986) (lf 3252619) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751766697) (lf 138551887888456) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229322191048) (lf 1080989268317077576) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023603) (lf 7231763265011608305676) (lf 2023603) (lf 2023603))) (node (node (lf 237595) (lf 131951865454620) (lf 237595) (lf 237595)) (node (lf 11584834534455804051482) (lf 7084324429206577840156) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832853203) (lf 738667312688955404) (lf 14832853203) (lf 14832853203)) (node (lf 68726792364093) (lf 90169483231246) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1351717) (lf 1008923973604081750) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 7379472340983537303592) (lf 8523341871) (lf 8523341871)) (node (lf 1053968771944571042) (lf 16577331248) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141303419248833) (lf 9445669799132769419290) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 8117504248913009967172) (lf 11208302727)) (node (lf 103915728511117) (lf 138549740404776) (lf 103915728511117) (lf 103915728511117)) (node (lf 647179) (lf 9372062976718496792620) (lf 647179) (lf 647179)) (node (lf 9298240007368015970476) (lf 7674539163777948139528) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3557007385) (lf 3539327) (lf 3557007385) (lf 3557007385)) (node (lf 1532083) (lf 136354743648356) (lf 1532083) (lf 1532083)) (node (lf 64327672045637) (lf 9371972933313251541088) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 90169349013516) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241361933) (lf 1026913083346157608) (lf 6241361933) (lf 6241361933)) (node (lf 33539064504365) (lf 8486403079600620503068) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218715) (lf 1071955127001006092) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 140747018862606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413531813) (lf 1035953267949748324) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575929) (lf 8264952085320225423400) (lf 4362575929) (lf 4362575929)) (node (lf 134705543946405) (lf 17181335680) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211529) (lf 8117360116132747804708) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 8781713118765142343716) (lf 155655)) (node (lf 11342766215) (lf 16107372568) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231119024) (lf 1080989266169593896) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8120999977) (lf 1153029268759904324) (lf 8120999977) (lf 8120999977))) (node (node (lf 110512261243017) (lf 3277149) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 136351119769646) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758931085) (lf 1080980471284400186) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762365821102) (lf 7231916385199915925512) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642887) (lf 1966219) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 1080956279746527256) (lf 1564851) (lf 1564851)) (node (lf 15101255881) (lf 806221308240166920) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259515448) (lf 8707655913298387664908) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2080563215) (lf 900822189384204346) (lf 2080563215) (lf 2080563215)) (node (lf 139101174472891) (lf 9150620974244193681436) (lf 139101174472891) (lf 139101174472891)) (node (lf 8523538463) (lf 1153019920428040206) (lf 8523538463) (lf 8523538463)) (node (lf 1148555360443678910) (lf 8781713106670514438158) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335443) (lf 3309861) (lf 120959433146436) (lf 1335443)) (node (lf 97318121824421) (lf 16107405340) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026937276696404100) (lf 9297969755648862617644) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040943843) (lf 1153051258992459884) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206988891270258698) (lf 3309933) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416622121) (lf 116561118134336) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 1117024661869101120) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011597390000) (lf 9445669789237164769288) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 102815008792731) (lf 1134990678310223896) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 1080950782456741916) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 990890333439754248) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114816731) (lf 9445723834631716569100) (lf 17114816731) (lf 17114816731))) (node (node (lf 6509797401) (lf 1008916277022687304) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808194401632412) (lf 9371954882630858309662) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838161) (lf 806241101328810020) (lf 8657838161) (lf 8657838161)) (node (lf 141304359002337) (lf 7231916395095520575514) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 8117450194722365145136) (lf 11074117765)) (node (lf 59926672416805) (lf 139648580960286) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 9150593961442522431532) (lf 14027399365) (lf 14027399365)) (node (lf 130307900350637) (lf 6936615357632695353352) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 927828394254614662) (lf 3473785) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 864788446912544936) (lf 139652204838996) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1080987069898653896) (lf 9150620998433449492552) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1859795) (lf 8781289767206029213708) (lf 1859795) (lf 1859795))) (node (node (lf 1946378253) (lf 783713205909569566) (lf 1946378253) (lf 1946378253)) (node (lf 138001528627387) (lf 7084360458003596869660) (lf 138001528627387) (lf 138001528627387)) (node (lf 16846119067) (lf 882782497342382092) (lf 16846119067) (lf 16846119067)) (node (lf 114852565098911132447113276) (lf 7674584203072756809742) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894341157) (lf 1135024763170685014) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 1080958479843557416) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 13959299123) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506746634698944) (lf 9445795899922336022554) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1171591) (lf 3260747) (lf 8707854102468317904964) (lf 1171591)) (node (lf 130304812884133) (lf 102266124582956) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794253) (lf 8486403089496225153070) (lf 1794253) (lf 1794253)) (node (lf 69826438324271) (lf 6493992579054663139336) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10182836931263069306884) (lf 10201686040) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 4094074917) (lf 16644964472) (lf 4094074917) (lf 4094074917)) (node (lf 14295916741) (lf 9298276029010826690656) (lf 14295916741) (lf 14295916741)) (node (lf 16980549861) (lf 7674584201973245181964) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572230797) (lf 864785695783780396) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 8412670146501176623132) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766813) (lf 806229005224329230) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 8707655914397899292686) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229469349) (lf 136355549110392) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362543153) (lf 1080969474959999016) (lf 4362543153) (lf 4362543153)) (node (lf 1099004218327990436) (lf 936845484885434416) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326217) (lf 7674692301558441803812) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 114361021104176) (lf 286739)) (node (lf 15503581351) (lf 86871887822876) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 1117024660258488360) (lf 811075) (lf 811075)) (node (lf 1621351947657871400) (lf 1062963873282097232) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 7379454317793297612932) (lf 3211615) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221903) (lf 109963242962996) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1144046259230720058) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 8781442887394336833544) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 204809) (lf 17046790270) (lf 204809) (lf 204809)) (node (lf 1564823) (lf 9298023787849274884120) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 806234502379896840) (lf 14430052505) (lf 14430052505)) (node (lf 2056315) (lf 8781496932788888633356) (lf 2056315) (lf 2056315))) (node (node (lf 87421510402190) (lf 900825487919087680) (lf 87421510402190) (lf 87421510402190)) (node (lf 106115557138589) (lf 8412471989217083588638) (lf 106115557138589) (lf 106115557138589)) (node (lf 12913288357932333383710) (lf 10335182874) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 70927023841345) (lf 7231862351899992031258) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 73733) (lf 3211569) (lf 120960238452816) (lf 73733)) (node (lf 97318121808009) (lf 92369580261406) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503909071) (lf 9371783753541599313964) (lf 15503909071) (lf 15503909071)) (node (lf 68726792478821) (lf 6493884492663606050824) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 774704907278172292) (lf 3285391) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369129474381430824) (lf 136352327729216) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 184723389923400) (lf 9372062987713613070400) (lf 184723389923400) (lf 184723389923400)) (node (lf 111830139851395718072385586) (lf 8781713103371979554824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407194820755) (lf 810733704162213916) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526441) (lf 7379454319987958022172) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 1152996279987888136) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9372081034554964132026) (lf 84671925010446) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1297089471254331416) (lf 1144024265844047944) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362592315) (lf 9371972897029367824414) (lf 4362592315) (lf 4362592315)) (node (lf 17248821457) (lf 990882084149420068) (lf 17248821457) (lf 17248821457)) (node (lf 141304358772929) (lf 7231970438291049119770) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8707800048277673082928) (lf 1105927)) (node (lf 33538124849165) (lf 102265856147496) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399305) (lf 9150611975841031946284) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091597) (lf 8707502788712033533960) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880040) (lf 139652339056726) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916691) (lf 8412724220483030745172) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 6493947545257412608012) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 1008893184392585246) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 8264979100320919928860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 936847138179645452) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 9445471634152094990350) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274414894044026257412) (lf 131956428505099) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 6862972514117985091624) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 14764703795) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227907) (lf 114360215797796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 9445804930211334963268) (lf 40134926082057)) (node (lf 1062952877965025444) (lf 123156845821996) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925327) (lf 8486529190285791756334) (lf 1925327) (lf 1925327)) (node (lf 13503584176538449985582) (lf 8117306057544056471560) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10182981059645553180676) (lf 11274838056) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 134702859460773) (lf 139654620758136) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416773) (lf 9150621013826612281444) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 9445471633052583362572) (lf 16443547829) (lf 16443547829))) (node (node (lf 120956816408716) (lf 1135002772938129454) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723839311925) (lf 8265105201110486532124) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218653) (lf 9529876494) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 8781496933888400261134) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229436549) (lf 1144050654123114616) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241712) (lf 8265042157312772997160) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449927779) (lf 990888683031461936) (lf 7449927779) (lf 7449927779)) (node (lf 3260685) (lf 7674728330355460833316) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 140749300564016) (lf 1138821)) (node (lf 31339370061861) (lf 98966515908636) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953868501719538221060) (lf 9372080988917983051816) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742819) (lf 1153035865829670992) (lf 7315742819) (lf 7315742819))) (node (node (lf 122891) (lf 3342687) (lf 122891) (lf 122891)) (node (lf 1071961176731410598) (lf 139650057355316) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 909391) (lf 1080980471687053376) (lf 909391) (lf 909391)) (node (lf 141303419347153) (lf 7674728314962298044424) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101165338640520) (lf 864774700667502616) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023575) (lf 1080990364607496216) (lf 2023575) (lf 2023575)) (node (lf 15101239449) (lf 16577003528) (lf 15101239449) (lf 15101239449)) (node (lf 8389615675) (lf 8781532961585907662860) (lf 8389615675) (lf 8389615675))) (node (node (lf 855771350710796430) (lf 1026926277485690944) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472861) (lf 9297969747952281223198) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 882803943590625306) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590881) (lf 96767358402586) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 129757136912476) (lf 2483134469)) (node (lf 828759099802173604) (lf 105563719991326) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 126458200129670) (lf 9298023798844391161900) (lf 126458200129670) (lf 126458200129670)) (node (lf 1639370194860933164) (lf 8117197971152999383048) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849709) (lf 125357748158536) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 9298113886230101524552) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 6051171644292049518604) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 954848892238331932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622825) (lf 1080956280014962716) (lf 16711622825) (lf 16711622825)) (node (lf 6241869851) (lf 806229005090111500) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492573) (lf 7674539167076483022862) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6644080675) (lf 1035944471856726100) (lf 6644080675) (lf 6644080675)) (node (lf 4228341807) (lf 9372080983420424912926) (lf 4228341807) (lf 4228341807)) (node (lf 15772459235) (lf 1071955128611618852) (lf 15772459235) (lf 15772459235)) (node (lf 141304224686273) (lf 9445615755937240875034) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 8781713125362212110384) (lf 1543626759)) (node (lf 11068532865974057410596) (lf 125355600674856) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13490495625) (lf 1117024660526923820) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 84671522357256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 138553498501216) (lf 483379) (lf 483379)) (node (lf 981902380739747986) (lf 1144046260975550548) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121131061) (lf 8117261023746805940236) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093878285) (lf 837761898996252712) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 9371810766343270563868) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839366271999406669852) (lf 990868891822161932) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719037) (lf 114358739402766) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125905424130211) (lf 1135030260728823904) (lf 125905424130211) (lf 125905424130211)) (node (lf 9371810785588751483038) (lf 8486285992607378423848) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 125909316706469) (lf 16577822828) (lf 125909316706469) (lf 125909316706469)) (node (lf 3416479) (lf 140748495257636) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869319544422404) (lf 3342673) (lf 8781713142954398154832) (lf 79791760605869319544422404)) (node (lf 8707709976289488437388) (lf 138550008840236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925259) (lf 7084387492795500675124) (lf 1925259) (lf 1925259)) (node (lf 140203907735783) (lf 96766150443016) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 12483387450) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319140) (lf 7084252369413516525592) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1540295949585891350) (lf 9372063007504822370404) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1040503) (lf 114358605185036) (lf 1040503) (lf 1040503))) (node (node (lf 120958896808076) (lf 963869285632622644) (lf 120958896808076) (lf 120958896808076)) (node (lf 68723570810925) (lf 9150593952646429409308) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976811344028) (lf 1112492471583473678) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634747966) (lf 8781532962685419290638) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412526037914533249156) (lf 86871619387416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 9150485872852442087464) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720846502) (lf 1112518862144634928) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 9445615761434799013924) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 8707854084876131860516) (lf 286725)) (node (lf 6912548903) (lf 105563317338136) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 9298167911833444024360) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121016361) (lf 990899682174271556) (lf 8121016361) (lf 8121016361))) (node (node (lf 92919001325701) (lf 3178845) (lf 9445804943405474496604) (lf 92919001325701)) (node (lf 61027123601455) (lf 125356003328046) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027432077) (lf 1144046258828066868) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452463) (lf 129751499767816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 15033524320) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 8264898033328603856920) (lf 1515687) (lf 1515687)) (node (lf 14430150857) (lf 1144050660901109880) (lf 14430150857) (lf 14430150857)) (node (lf 2023655) (lf 7231916387398939181068) (lf 2023655) (lf 2023655))) (node (node (lf 253967) (lf 131953476067380) (lf 253967) (lf 253967)) (node (lf 106115557187765) (lf 9298185919634883772444) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510272543) (lf 990890333842407438) (lf 6510272543) (lf 6510272543)) (node (lf 9445881521099734106302) (lf 9445669792535699652622) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335431) (lf 3195173) (lf 130854501072956) (lf 1335431)) (node (lf 3288670217) (lf 117658213859356) (lf 3288670217) (lf 3288670217)) (node (lf 1026937276964864197) (lf 7084360466799689891884) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040960235) (lf 1071977665580089436) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 9298167925027583557696) (lf 14027448463) (lf 14027448463)) (node (lf 1153054011731837104) (lf 8117504215927661133832) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85232590957989897477251082) (lf 1026904287253135384) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 7895918118056491204636) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 882803942382665736) (lf 15101141145) (lf 15101141145)) (node (lf 16980599003) (lf 9445669791436188024844) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509813785) (lf 1144019867797536832) (lf 6509813785) (lf 6509813785)) (node (lf 7084401006900703232156) (lf 1080980469405351966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313297) (lf 1071955127940530202) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680482238421270592) (lf 129752707727386) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 7231970450385677025328) (lf 9463472261)) (node (lf 1417261) (lf 16107421726) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 1080980470344876076) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091627) (lf 6051171642093026263048) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911367) (lf 3375481) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030833321) (lf 139651399532616) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118984) (lf 9150611991234194735176) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056419) (lf 7674485122781442850828) (lf 2056419) (lf 2056419))) (node (node (lf 1946378253) (lf 1116978478823964700) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751533025091634) (lf 1080958479038251036) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846135515) (lf 1112479277309526028) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419772) (lf 6493992582353198022670) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078370853) (lf 1026938372113596502) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 8264916056523206393896) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 12616958003) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171700960) (lf 8707854079378573721626) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1122439) (lf 3457353) (lf 8707800059272789360708) (lf 1122439)) (node (lf 130304812916909) (lf 139649252048936) (lf 130304812916909) (lf 130304812916909)) (node (lf 876635) (lf 9372080991117006307372) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 8117261021547782684680) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704491033) (lf 3178881) (lf 5704491033) (lf 5704491033)) (node (lf 1466531) (lf 138553766936676) (lf 1466531) (lf 1466531)) (node (lf 6241820741) (lf 1117024664016584800) (lf 6241820741) (lf 6241820741)) (node (lf 16712114405) (lf 6493992581253686394892) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241624093) (lf 1134999474403246120) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504349) (lf 1080973872201269276) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890977949) (lf 1152998479011143692) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527037) (lf 7231916388498450808846) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95119098552453) (lf 1135032459752079460) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575921) (lf 7084387486198430908456) (lf 4362575921) (lf 4362575921)) (node (lf 1099008066820260036) (lf 846773490995847216) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227913) (lf 8707655926492527198244) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286727) (lf 3326229) (lf 9445795905419894161444) (lf 286727)) (node (lf 15503532199) (lf 136349643374616) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620096901296) (lf 9150611973642008690728) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778593321) (lf 990906273405468723) (lf 6778593321) (lf 6778593321))) (node (node (lf 756688309476966532) (lf 3293533) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403519221927) (lf 139649654702126) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906611405) (lf 1080990366889197626) (lf 15906611405) (lf 15906611405)) (node (lf 9372022478413690945710) (lf 7674638242969750470664) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7895918115861830975622) (lf 1966147) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 9150341748868272947224) (lf 1466535) (lf 1466535)) (node (lf 16711950551) (lf 806222407751811080) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 8781442889593360089100) (lf 16712114361) (lf 16712114361))) (node (node (lf 87421577519247) (lf 963872584167505978) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399599773) (lf 1117024659453181980) (lf 103916399599773) (lf 103916399599773)) (node (lf 12913288357932333449294) (lf 1153057303823384590) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 2105473) (lf 90170288537626) (lf 2105473) (lf 2105473)))) (node (node (node (lf 729663413244969092) (lf 3457321) (lf 129755526299716) (lf 729663413244969092)) (node (lf 92919941079177) (lf 136349911810076) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964839556) (lf 7084387488397454164012) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16846282987) (lf 5239505895649074839560) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887652997285959254020) (lf 3342701) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 123158187999296) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 1135039060378615872) (lf 1712209) (lf 1712209)) (node (lf 1007733) (lf 8707854069482969071624) (lf 1007733) (lf 1007733))) (node (node (lf 120407194837147) (lf 1143997877564981272) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622761) (lf 9150296715071022415900) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 1112510063367127048) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114816699) (lf 8781713105571002810380) (lf 17114816699) (lf 17114816699))) (node (node (lf 6510092317) (lf 1008916274136809539) (lf 6510092317) (lf 6510092317)) (node (lf 9298010295745849426076) (lf 1080989265498505246) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101305041) (lf 882803944261713956) (lf 15101305041) (lf 15101305041)) (node (lf 141304359002305) (lf 7674638252865355120666) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 8707746005082144538672) (lf 13221601413)) (node (lf 33538393350157) (lf 94569274638376) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646789) (lf 9298167914032467279916) (lf 1646789) (lf 1646789)) (node (lf 139104396091621) (lf 7231763262812585050120) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927837190347636870) (lf 3187075) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8855301943827497320616) (lf 123159664394326) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167571) (lf 1117024662405972040) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 9445372553860781031436) (lf 1859763) (lf 1859763))) (node (node (lf 4093878299) (lf 837756401438113822) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393243) (lf 8264952078723155656732) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126020867820241050) (lf 882803942651101196) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792886373586534460) (lf 8117306060842591354894) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88253503491431971867082756) (lf 1144031962425442390) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 9150359772062875484200) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 13960110160) (lf 7315693605) (lf 7315693605)) (node (lf 9482770504547611443392) (lf 96768029491236) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1237127) (lf 3293515) (lf 8781641078763290329156) (lf 1237127)) (node (lf 130303739076749) (lf 105564659515436) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925325) (lf 9150485876150976970798) (lf 1925325) (lf 1925325)) (node (lf 69826438291503) (lf 6936714436824497684488) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981046451145162756) (lf 10470121500) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 93091568025198314593337380) (lf 16913399932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785989) (lf 9372063005305799114848) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549845) (lf 8117306059743079727116) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730843) (lf 1008900883859898412) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 1080980469271134236) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 738668407637180430) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131196) (lf 8781442890692871716878) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905424130181) (lf 138554572365948) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862534705) (lf 9150449844055423057960) (lf 70922862534705) (lf 70922862534705)) (node (lf 9003074083391570215076) (lf 936847140595564592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178765) (lf 8117414159328276348964) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3326235) (lf 120958090969136) (lf 548883)) (node (lf 15503515783) (lf 92369446043676) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 1135039058768003112) (lf 1613893) (lf 1613893)) (node (lf 1621361843262521384) (lf 1062963869255565392) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 900812294652502150) (lf 3277151) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 123157382692916) (lf 131403384938639) (lf 131403384938639)) (node (lf 663631) (lf 8265042170506912530496) (lf 663631) (lf 663631)) (node (lf 141303419363537) (lf 7231970428395444469768) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 466969) (lf 756688309610414104) (lf 466969) (lf 466969)) (node (lf 2023615) (lf 9371810764144247308312) (lf 2023615) (lf 2023615)) (node (lf 16711868569) (lf 9127223304) (lf 16711868569) (lf 16711868569)) (node (lf 8523849851) (lf 7674728317161321299980) (lf 8523849851) (lf 8523849851))) (node (node (lf 104464276209814) (lf 954868683447631936) (lf 104464276209814) (lf 104464276209814)) (node (lf 139101174472885) (lf 1080956280149180446) (lf 139101174472885) (lf 139101174472885)) (node (lf 12913288357932064948254) (lf 12013748250) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 70927023808609) (lf 7674584209669826576410) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 129756331606096) (lf 2483101701)) (node (lf 101716168319113) (lf 94568603549726) (lf 101716168319113) (lf 101716168319113)) (node (lf 126458200178888) (lf 8265006130714777223212) (lf 126458200178888) (lf 126458200178888)) (node (lf 68726792478765) (lf 6936606350433440595976) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918820095354028164) (lf 3309935) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1369129474381414440) (lf 138551351017536) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 184724396580942) (lf 9372081002112122585152) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023669) (lf 9445795890026731372552) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 837755301926486044) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526425) (lf 8264898035527627112476) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 1153019920025387016) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2072701) (lf 6493947546356924235790) (lf 2072701) (lf 2072701))) (node (node (lf 1297089473536049180) (lf 963886877818667092) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362592303) (lf 1117024659587399710) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652176) (lf 990890335318802468) (lf 140752589652176) (lf 140752589652176)) (node (lf 141304224751857) (lf 8117414153830718210074) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 8781587024572645507120) (lf 1006706695)) (node (lf 59927477723173) (lf 105564391079976) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646729) (lf 9371972904725949218860) (lf 1646729) (lf 1646729)) (node (lf 139104396091565) (lf 8781289765007005958152) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 221203) (lf 3416479) (lf 221203) (lf 221203)) (node (lf 1080969475564863656) (lf 125359358771296) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14698602707) (lf 1080990368634028116) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 6936669403027247153164) (lf 8389599349) (lf 8389599349))) (node (node (lf 237581) (lf 1035914785042776094) (lf 237581) (lf 237581)) (node (lf 1126003273486450842) (lf 1080966175619760156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057693) (lf 1112503466565697548) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 96766553096206) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414894044227608580) (lf 131956428857440) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 7379481348182792060968) (lf 12819226783) (lf 12819226783)) (node (lf 64328208785445) (lf 14765416540) (lf 64328208785445) (lf 64328208785445)) (node (lf 3252619) (lf 120957285662756) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098481635332) (lf 3244369) (lf 8707854109065387671632) (lf 9740061028098481635332)) (node (lf 1062946280693858444) (lf 125355869110316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695883) (lf 9150611976940543574062) (lf 1695883) (lf 1695883)) (node (lf 13503584176538181550126) (lf 8707601867903835865096) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1237015) (lf 11543863340) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 139654889193596) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134705007206597) (lf 1117024664285020260) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 96766418878476) (lf 16443416757) (lf 16443416757))) (node (node (lf 120958896808090) (lf 864790093830291508) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738221912093) (lf 9371909845535072895004) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053717661) (lf 12013649934) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 7674728318260832927758) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6641602578041397330052) (lf 1144052853146370172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 8412616109902717845544) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911075) (lf 1112510066051481648) (lf 16040911075) (lf 16040911075)) (node (lf 3293453) (lf 8117450188125295378468) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 107764756545596) (lf 1204357)) (node (lf 26940786647049) (lf 102265050841116) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940559313576148996) (lf 7379481350381815316524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255283307) (lf 1153057308252569680) (lf 8255283307) (lf 8255283307))) (node (node (lf 221195) (lf 3162467) (lf 221195) (lf 221195)) (node (lf 1071953480082833550) (lf 105565599039546) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 647183) (lf 9371900858127027437632) (lf 647183) (lf 647183)) (node (lf 141303419347121) (lf 8117450172732132589576) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269787) (lf 900803497686532120) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 1117024659184746520) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852233) (lf 806241099449761800) (lf 16711852233) (lf 16711852233)) (node (lf 8523833451) (lf 9445615748240659480588) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080612377) (lf 1035933476740448320) (lf 2080612377) (lf 2080612377)) (node (lf 103915996946589) (lf 9371783745845017919518) (lf 103915996946589) (lf 103915996946589)) (node (lf 794717) (lf 936847139119169562) (lf 794717) (lf 794717)) (node (lf 70926889590849) (lf 103364428267546) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 130856648556636) (lf 4630618117)) (node (lf 792726454291169416) (lf 109961766567966) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 126458200178822) (lf 9371810775139363586092) (lf 126458200178822) (lf 126458200178822)) (node (lf 1639378441399517228) (lf 8707493781512778776584) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 106114751783081) (lf 126457259802696) (lf 106114751783081) (lf 106114751783081)) (node (lf 132506252353741) (lf 8412724213885960978504) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007219) (lf 78074720927756) (lf 2007219) (lf 2007219))) (node (node (lf 8043618171440365453450) (lf 1008892087766876188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622809) (lf 9150341751067296202780) (lf 16711622809) (lf 16711622809)) (node (lf 745555) (lf 1112473779751305228) (lf 745555) (lf 745555)) (node (lf 70926889492541) (lf 8707556835206096961550) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11208532131) (lf 131955623551060) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 6420241649148895789096) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 1153019921904435236) (lf 15772475619) (lf 15772475619)) (node (lf 141304224555201) (lf 8117504225823265783834) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 8117450201319434911804) (lf 2617368583)) (node (lf 103915728511141) (lf 126455112319016) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399305) (lf 1135039059036438572) (lf 14027399305) (lf 14027399305)) (node (lf 9298240007368016167116) (lf 6493947543058389352456) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 417827) (lf 139653010145376) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 1080989269927690336) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 8707556834106585333772) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361933) (lf 864783496760524840) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026797) (lf 7822320292945868685340) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861148) (lf 1112510063635562508) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 120955809267726) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413499043) (lf 1144037459110920203) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 9150368779262130241576) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 15972810803) (lf 134706081079493) (lf 134706081079493)) (node (lf 3547567) (lf 6936768495413189017636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083657170950) (lf 3359063) (lf 9445795929609149972560) (lf 9740205152083657170950)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 1053962173398220938) (lf 1080966177230372916) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 132507192058063) (lf 103363220307976) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562903) (lf 12886040640) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319574692) (lf 7379400274593406222360) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761491) (lf 9372081021903331885156) (lf 1761491) (lf 1761491)) (node (lf 974951) (lf 120955675049996) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 1008905281906409524) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 9298167905236374257692) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 882783596854009870) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358985967) (lf 9445615749340171108366) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8412526040113556504708) (lf 92369177608216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 1080980470076440616) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121016421) (lf 1071953475719815216) (lf 8121016421) (lf 8121016421)) (node (lf 3244303) (lf 8117504231320823922724) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p39626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103c4a080e5124d269623d84710afe26344cc8395033126664b1879d12cd26264bf879d131126364c689dd0f3e266a4c6c79d0f4626920ccc6070c1a06643ce89d113ae26344e9419993de279c4c689ea832b065418a8198931b16ec4c649958e0a44524c6c02b003a26324c7c1b513071fc44bec8d11035254e376864f0bce2546363876c92471bc43b8491f88f611c405280a102ea05cc1d185788dd316bc2bc420787920d420e5c32d0dee0b8c0e5419d833a24420e5c39705f5067623b8023033a13ec0e5851f0871072e19081cb033a1c0c479820712fe1ba43738713060a0ce44bb898f0f36444c4c546e9864225fc27d802908f61374381847d0056260c374871306060c1419c8977131e1e6c4c3898b0e461b4c3c3867d0b891ba638186b90dca263c4c48793130e262c1e787870cfa180c4c2420789f611dc011820686431c0c37583330e25072e0ce84fb08ee008c103802b05d6007438183210e261b9c0fe86e90dca1ae447981cb123e248c4e089bb0f2626fc4e183cf0f0e19f430189bc924723cc38183210e261b9c37286e900560bac00e81fd123e072c35c892313ce1e4c87889e892471c0c30789230a5626cc3c990f11369248e0748923079e1e1c4958603124319f4494491f9372274430789ad0a5603a449241cb839626e44e8860f123e26b20e5c1cb0f4226a44f380e9221214ac30789b2839711c423d8579003a10bc4cb899b133a26940e585531fee10644ca891f8a5603a488448bd8fc222f435a4321833a13ec23b8023087e247c28f8525067e1c3c19c819d0e0613ec014847b09ba0c141818921064225444a985f70cfa1b4c391910b13dd254e18383050f0e1b1c2fe495192a21e6c07489b892a303a44e14921932e03a448e491f833a13ec420c477004610e2371c72f0f1117c63f088410601067623b8023033a143c103c5250871067638189210e260ccc19f819d0a3e144c4db86e312f9067638189210e26081c19c830511e606742848999138a26ac3d0879b139a272c4e787230f0e19f430489c8833b1c0c389833f06120c1405280a30be2249407c819d12a517c63818713067e0ccc19c89c70e061c4c19f833906120c1405280a30be2247407c819d12a117c6381871306120c143cd9119067e17c4304891ea233029405180f9222606744ac49c7a212263c07489a993821e844cb498f93121e844bb492191e61b9c375892112fa260c289860f12f1248637386e911e624842898517131e26ec30789a8931f03a4493860f123d248e49787931259248637386e50d721c0c47989c7139a24844e287a10f2626644e589cf079e180c3c3867d1391248637489b70a521b8e0748922840f0ce419f82070a12146c4cc892303622712103c6e3067e0ce41038921136e265c28781b113711b8e199833f0672246c4bb897d0a1e06c44bf4207840e1bfc371498d8bda179c32981f6840f23cc10386e381d217c619f8339060a1c0c48e89291246143c190c92522121e6c495892f0e4619f43c34207840e17c419086e3060a0c0c052898f06b21cbc39489cf0f2a2732371c30506060294289850f0c1226b44c6879b06b21cbc4da45f186722664289860913290c8637182db067e1c3c19c832108e200741da835d060221043f0883d05de03a40e281c70396248c48c89270a26143c21491090cba17c288bc6e50e2544561e791138e461e22888c39d02f1443e365831ea21b1bd417e510b8f42275a17cc2e305f10bf617182fca213249449687a11239441e7e7901904b23bda43fc25b20210d1e16e83468543237c43f429f853e0c4c1505105a20a03ba10cc1bf04314416430880d916a2032881c54902750bde17182f68eef1ddc35c8772a2032ccc5f1836717cd43fe172872906ad43f636385e897e70b941a845eb8e0e084c2e085fc881f17ac35d85f08817103c182840a97df2fcc5f5879717dd43ee1828313048143e665690f79a0a1e5468350f58de6179a879c7b521e30f3c3c450ef8676090a876c04d213943ae20183fb063d228686785cd0c2b218c30a87d98fb22282874c0a104de124c02680b8a1cf22a442fc8c510bd439619a8243211f0c4c20349f5809e423a4edc0a1009e123405c49a393ea276c3cd89a2a1c7098405c423f847e0c1c12250e188f600ba86fc0a3019d437610a85bb0bf9436e01e824b21b302ac86bc2b121ab1fc44688834a1a7028c06680cf0126024408583d70676425a868c4870142128c036802f016e1334066810502560f5c0cb509d81424272867c4110b9a00e420f47d781561fcc3eb885f083d43362e6863ca1971fd4864c8b51119431e20885d5008a107a862c037044601ea861c62708fd430635084c8a17f218c416c89b105942f634986270cc542ee14480c2a173129c263509b807a426c055c09b0155030e04e80c2a16f011411085d303a542d6049809121670cec11e48818d6a2204858c8d7117d42be11a8092a15b04540da50ab890a1a4c854c4a5098d429e3f790a5919e1fea851c8cf1021428640988d10ff9427e456889b0fed427624380b8a137074c84cc7f31053231441444cd894e033a265c4cb08d6133284bc707041e0c7a1a2c2dd06be0d1284ac3d50e5e0d52849c4ad01a542460ee81ef005d423e246842aa11b1804667508b841e17f2844c06f087d079e0ec81e7005d) (ReplayFast.packedGroup 6 0x20f40e3491f93ae27b43d189a0838f06644eb89ed0f46071c4d08335079e1022466c313060a090a41ec83d03322334488891b920e1e8c47f48cd866a0f3c1658406907b066438982cb08151c4e41e89a2838f275c3cb89f2835b1c0c19e8712833b1c0c38941998332246c0ce88cd107a1c8c0e3896313ae1c14303860d13a606b44e841c7833a1e8c466891b033220f44d08723038d20f64cd883c919b066448d819d132a247a0ccc91b033a066446683a1125524b62278428925724fc3ce8948919b066405280a102e906660ce891b131a24dc1e78199066e11ec238857909e213cc4d28408907f0f5446647df8fbe20fa48dc1990a4e246c0ce49298e0a1c8c3c2491b923623ca48ec1a111fd246e30889008743029405081ca83330e8448a819d03321e444894199833223b20e5c157028a056c76e4199923a06640e58925120a137c074891a839724740cc81cb125224962ba8924925324f448280e512f524161718397065a1bc417d41cb920a067448e81990ade072c492c0a5014244420e5c5190396184449d41cb8a32072c072861112f1241648e8199014a02844b0856f120a072c0bc896e923b0e840ce88ff122f1e6448a4905922e0e741cb896e874306740cc89050741246e4bd80e712692416486891d12321c8c38289250aea15bc3c2867d1252246c48281a5033e24e2494c9171262039c4b049258e461c143c28477004619f42db84c1087524863918788923b1c8c425c70521e50e861d0884a9237181c49449058c0e255a425c19d0fbb244c3cf88fe87430e8447b890d0fba24bc47c47dd8332067447683cf119a0cac37d88f3122623f410282dd06da1c741de834710961f7442183010c2203ec480850d1209246605280a30329233605282e50e5e0d621d0c8ed07420e4c1cc877391de039447d43a1879e0e841968933080d0e8648680a1059209e4050802b003a0b2432981fd04e506664838199033a1e5c1d08773123a24b44b8839b1235232632b87768ee706743ce8913132a0e8236ec3cf0f110e860ce87a30f2e066448c898d12da26844d386570e461dcc1d283a1128106660ce819913361b7441ec9a70f46278236ec19d0332263448c870b0dba258c4eb86110c1a252c4d689d10a62108c4a947e19196232236ec19d131a1c8c3d189a1038f257c38286070c1a267c4ce81ad8cfa16ec2fe83130f0d066648c819d119a24ac0cc879d038e0e540d68948838f249449b892f12ea0f3c3828999065223341ad898912420b6c36e81c712920bbc303838b107a27ac4c887e10cfa0ef442487870e2a0d1a0ccc19d1256266448c88cd0e16256c308860d129626b44e885310de6108c0cc495b872a06b449f494b8c22181c4d6843113a524de49689e10f222772496c79d0f2e27da0d6c9070f3a06b4496492f81460b0c4b5492593ae1e744f7492182862664466824713120ebc492892107921c1439787869257067448c88cd073a0e5c49b892b124b250c4978797124a03944bf492f925e03944c54943927e1e5c4a5492b8e0a0f3c39187871256248430389450cfa250a495c9870cfa181c4c249218c0e0394490892a926f06744b1879712d20f3c3918936919b091c05280a10056007446689070f3a1e5c4cb899312ce25744b487770e46193c3b8817b03f62594378893112b60dac0e689aa9327091c483879d0f2e265c46689a91322264c1e789b49353091c483879d0f2e265c4d489b3079e26d448949ab814a02844d549b58e0a1ddc391864f0f0e19f4303860d13c926ce12380a5014200ac00e894b13ee0dac3bb864f03f627a40e489ab9fde3e4c0aa8ee893530284052817a932f11f423889f313de1ddc391866312ef1bb43b8491f920e1e5c48a491d8f2e27cc16489709233067448c847108f615e42bd80a5014205cc48f839d12ee1e8c48e497793722494074897e85ff0b8c17f491d932e247407489769233067427584f109e624624cdc7970f32266a4b5c683053d24de4b487898e0a1e22466c0a5040f0b94103482f905e22ec46649338592243248dc0a113e6246c4b8492785c60cb417d491b8cae09e248cc47b08e20294050891b02e615fc4938937135226ac205896b123203944a282c91265246648c82c9125525ae4b582c9130d26a605280a102e626a249bc0a5014205cc17182fb065a24dc4d5c7970f46269c4b689a10e46195c3b74927814a11c423d80a102e615fc015801d048e249c17182ff05f607ec19689370f2e1e8c4d389a10e46193c3b74937924a24fc0d5899a924f0294238847b014205cc2bf89a9048e00ac00e81f7014a02840b987970f4626ac49389371281249e3918755124e262a49bc40b014a43fc05081730ede26cc0e385ad126e3e4c7f681450d42251249bc37b06ca24da4d9c98713161a5438283cf0f0d26ae05280a102e6245c4b7c96f1261246e4d285770eb21dac48d891712c624c43d1895f072e25be072895a9237246c1d0896f135325fc49280e5127d25be3d18941073624cc48c80e512d525064bb891d01ca24e21d0c397074225b43d1896e923711f4015824712360b8c1cb894113361e644eb89e10e0a1b4c4d482fd060a1e1c33e840f0b8926a6015801d03f616ec30389d292831e8c48e81ad1271246e123802b003a07dc48d860d081e274248dc927123606b449a49278c1a)) (q (ReplayFast.packedGroup 6 0x21ac234484590de11a2421c86908d10c0642283008fb7210c18040198fb600623eac7d500311f4e3e98018a28b104422385cd00724512881c04b085525be050896ea1bb029488150cf8e0e437209ec0a5027904e60528138827f029409f4141814a0502849c447219d032e05180caa117028c84940d38146034a3c2c7050f090d66172835886af0b941ab478d8e0a1e323c3c7050f0d04ee052813a8177028405d40bd814202f205ac0a101691e2e382878a81c70ba407142fb85c60bea4d9c707211517f638385fc83870b9c0e140cd81460332266c0a3099902e605080b8816f028405b40cf895a033a362c6c5136526f625389bc87731edc49543b587720ed20ccc78f0331225e45a889691db026c0a680d711da02ba8aac85d0fc9454e028848909ee17942175151895211fa89cc5472271453e23584730af54536146831e916f226c45b46758ef619d28a5c4ad052a1a2a8a4c04b091213c48a3c45d0851018e0318065063d451620f9143a1ce18f23f6c8550fd9026612c8fd0812f025c00d8098a2831bb43b7513f891213c40288428a27b120c2d984c8a1631d142af420186021ad4858884283f3080401081f8819f028c0358297019d44ee0c7831ea27315143695137932a1902884c15d2211211e1808859108d204e4688812a26b0cd4202497d8abe22260dd897d11113ede24084289daf3edc76b814b1e253ede0a3815f1f6d44ce1298ef8a263089c03f512f8fca1fc646887f0a25b07a411f512b80a210aa84ac2e52129223644688b510c144a63968788a24f1d1431f512588b2131260ec033044e02ac86a82b69837306c60387971839448e3c082990d1944661e6911903353ba619b8ee9023944861138a56a23f05740a481611db9447624384c8a2372ae4557879715690d561728354a2330c242024811902203bc4678806a22f0f9c159510b8036442a88ac4d10da5444e1138076917f22fc35a5111804e07ea885c02703ed44260a48eda8faf00fc2e687d6a1e72acc2608aaaa1e3157486cc9c310e9229e45388d110e93fb626f858093ef12244fb48098fca0206468880880ff0204000807e9dd30c542024901a19a173448049f78af213dc27789dc93e703cc405c8c5101527be40888cf10b5220e465888293db082c14e435385ca0d4a4f5c1b313d32044467881893cf0184023809293cb16c42bf49e190fa208e42a882293bb11fc4ebc62f0c5a1b4a068c0a301a1274e1f381b693a3012c22e842a939f035c07649cd814a11fa4e5c56d08fd1ca6394835293930cdc202491d8b3a157a232c46508c224724e3c44109891fe642a87f8938b018486f481f916a207a4e1c8d1111126ee05089ba938305842af49bf889212e24dec0a31377018406649b9806602aa4dbc4b9056e26d641d887a93670c3c36785fc935b00e42e982230c2b185420f49ab85d607f24d4c47108d603324d3c03300f526960a3897901ae23b240ac8b51029268e03684389343012c04a475d8ea61d74369499f80ce114421d499d85361a3a4cdc22121b526664c680aa932f18fc4cac8ad111d264e238899185d20b9c017498da13e18fa4c5c033044e43624c4c1110362025410d82b6930f1c443e849858fa21a0c3e5483b913620ea4bfc87d112212cc230855c908300fc420497b8052007c24980bc92f3026c01d8157015125d62d484b892e300ec057909f0c7922b644d88ac92df123405e496d80a210b2371c70507aa1b8a4b5c04b08ba10b24b4c33d0485259e171833105f50d46172835092cb1a5c26447fb8ff6233c3f1487190e211a24b1c85d10e9258601f895f81562576259895b8ff2215443e435187a60d424acd0150b4e405a3f3c8c50fcd253e46888a680471e3c01147b3879e1ecc206434985ba04841a448df85ba0d2241fc309060a064a1dac3b50776253c41f895891bb237c46e4957923223c405280a30306061c79b49498a86062c0924925862a103248ec0d70249240e3b980aa90bb234442e4901a1ce107a476c1251093428c3f74841815210743b9c7f910aa219223bc893119e21ca0e3c8df1091008e011890d038e11dc260890088ef071c2db85750046252447789031202149c07388ec804724340e38199014a028c01185af0aea06543b9847711dd1dce165840b0ed61ab223bc91d11e1008e0cc892b1222071c4208023124a24143b9402392920074238844108522434011895312b5008e4a4890d0f32255c2208477004624a433e843a9083071c420851111d9256e305899c908311044204957803a11c4220842912a6182c4f4494b855623e24a4c1c70a0a11dc01189438a3210e248bc8ff122e244248dc3cb123525061d088ee927b149c288843892630c5408e491b84160afc14d41c7838e2432122c703222d071e0e381990056007448d833505960e6c1cb89310d4e1aac32781ff127a0912498c1c712360e5c1cd819905960cd4015801d1262193c0ff823d127f0c4c206493d88ee11c4499c45f098924c60cc891b05961ab40e38397073a0e6c19a892b08fa11dc238802b003a103418983cf079608f412189310d1e07fc22f86ed0b76179c21484f10741246e48d8932927313ac36949378dda193c3b649339266066249ac3cd081924ce49589109263250c4a3492f8d921dc20e3c199038e24ae381833d222d20f61ec868a838f) (q (ReplayFast.packedGroup 6 0x21ca96fc80510f94b764218872a5b721cc85289aca5b3060406052d78b5212ca96ac7ed10f9477601991dca5a71d7c2bc52d192b602a2967c94f0c794b3631e92cba13e02aa964c95b01554b1e01d80aaa58b429441952c3893e061c062490188222402960c025012926ae2e389aaa57f189c34652a98dea4aa295ec00f00f54aee8fc8590a57342fc0e952b784360b4295ac7ed00f54ace0068076a56316ec36952af808a175421052ad8a0210e2955c5990a6d4aa60f982f8a54f26ec1eb89c4a54b164427d843893bb12a44ee52a385120312916c13f245a04ea950c457253f12ac033843b118a10e285dc4a121754a76248816d016d4a6e27391cf2533223492e52978e7a16ac2b1529586320a7292cd25921b94a4e8518124a52321b4443528f90c2219440687ed25174a2c077528d8afe15ec37787250da54a2e006807880330064432841ea513035c92651cf8086473a943c26901714a1603885fd086d4a0e0c3859f24754a062a6854b24ff17642ef86d2a4fb4324234527ba4ba48c4402889088cb015c2325279806a015c91187e50fc6204c8528464a4ef06044d6492d89e224b293ac6a91691170610985c1038549ce30d863ca4e3046c08c831ea4df1fc44bc526d8a7a49342cf90a322ed49ae37685e8a4d31274421514d819a453486f526789ba1b4a932d209015d498e01680d503fa0bac0765261852e0a6418f512380c2448a8a6c3d72299497e0248061215d49762cf91b0a4b709fc86f5259832211fc09f873106a5495e3f890e2a4ab078c01752538306230e2a188c2a4a3088c03f524f860a065a926c1832497150c09252498b6215e28eec15723ba488a923c501063d491614c80d0a48712b4066522b891648aa89dc19122754906903847ea47f27a40da523d804e07f291dd231247306d491bc81f100148d60248090a46701c418f5231893e48c2232c18108ca0302918c187018148be06090a7015148b61e98728a457178c8dd522980ae01e2913c03f0b9a489690480a8a447045403c52218b3a156a90fc047016d4876249826f009a02f290dc62722a1486624982690175485e3b9915ea42b02a440687f4a427092c05548bb831622ea908c49f03160312907c1db005d434e25690d2a41b00fc12585d3241702ac904c773083d481e31592058c521b4a8fac48f23e9480e332847f0e6e14e42b052018dea0bfa8ffc0d7029a22c28fed1390da618ac23f51fb8c162cfa8fcc869112947de245847ea3eb198c333875f0d5547ce27f84dca3d7122c8f551f1a2da1fec03b51ef847e29628f6c02d03f547ae2f1912aa3d326e489789a6a2ab00cc11191a922aa269a8f0c48f0bc2176c8f04423891617642ef842322721604325847ea3cf152c36951e5891e197c8f1c765227211fa8f0d1390afe15ec3aa8938a3bf0f4439451dda25e02a28ddc62704c646ea8edc16509ce21028ecc4ad1375467e025919ea3af117404851d58ebe197a8e9c48b08a2178c88151d18ba6107a8e7c4e70839473613489daa3971cdc32f51c980a2178c21751c7a366109a8e2c7d10f9e1c8c3c651c387aa1cbc3c651c18b7617f28dfc46b08ea198a414c8290fe602ba8dec62723771a54331516d894245b28dcc81508d146de2e38662a36b18ac31491b389da13d436951b18a7615728d7c865235b1fe405451ab8fde02a2087c501021d46a62e98447083d469e22b8092a34b1bbc3b85187a30e46628d1c04d04c202d28b9c04322e5468626a80e2a33f11448cec0670121466e22789f4a333035c8cbc1510249465618f9193820a04240175191a14a03028c7c0d70249463637984f8a3171cf432151898c6a15828c3c9ef22bd46160128090a30710a48c0c6f30bd145fe033802ea2fb1cf431f517b8a1610e28bcc5c703a545de443855ca2eb018c04751738c7a439c8af5171853e286a8b7c48d009e02da8b6c057217545ae29d8870a2d312ac036827f01a5459e0df802e91cb213c472516582ca02b28b1c63f08ce157a8b0c5dd0bca1b4a8afc4e70841457637385bb0bd1456e025806708a2024a8abd0a30a7a455c09251598602238a8abc0171085448e0248235011d438e01980a8a1a70a5486f508d8a8622ea4d6c0570181269612989b892e312a421c4949852a23b625680d091d7015c06148e98956034246bc18b1162235600680c091a309e450c48cf846208e418f48cb895601b4066461588221852462c06121a5210604d88409187027c4d248c1888e26b245fc09b12e122ee01d88ec8faf10443eb48a1888e228245ac4ad224522c604f894890b30284871441d88221072210c4110841106e208841a883f104420f470d8df61c3227ec70109f91df637e877c8247027c0914129813e04a2093c09f024d21562ff908c824b027c09240c5813a0312177c2db05dd030604e80c0868b0ef41a240a9813602a2056c09b015902be04d80ae8e530b94394484f90b2213a180c8cb0601006642a801890a72154429481790aa205a407c855101d201642a880490d32344434482791a2209a418c8bb1061219e45d88669147235c45f489f91ae235244dc89b11d5214644d8850912722d447447d5918a1f522dcc8cf0b71210e46788428fa7233c3e9486f919e22c2436c8cf11251ad646186b490d7230435a4625914618922dcc89f0b7111a6436846890d3) (ReplayFast.packedGroup 6 0x4b56224807b8936015c25a92d500f5269e22484b525aa269aa2bc46b0171515603084cca8a7011c84e545180da1332a27c7f1267d5136248816d243d512e19782f6a89305844e95447845e06fc0fb544582aa0492a21c5e10bb61b4aa20d343267d50fe255887b10e622dc43685950b1e05fc27d80d3087e09fc2f98676a5fb166c426c497096d20c624b84b4868b11b497e425d85560d1412e8831109950f6025842ca877061c6125439895a01b42fb843aa86f126425b512b890244aa9c2c443270a4e9aa1ac1fb03f2070417a86d2a867124c13880baa8630f9c15b542f890e2162a07c45f008e128c663940ea32f14f48cb542d808e12348a350b182c2167c29d90b0a85705740575429914e18f2a13c9c5254e4d72a12c03f08394fde24093f6a54b14ec43690a50b3e48c40c380552549508e24185af09854556223805722a9508624784790c8e1602a0fc4a30b5e507622984c4a837094c055541988c6096431e5417883a22342ad54158b6a132aa09c6bb09f15046240844d0851503e2438932a81b057c8d6c55f235a22429b8d371015d502e42480a8a8131d84330540787fa501611982d6a8074dc40565303891e4c0a969c48f25a54bb6243921ea46700cc976406f80de48caa00c48d08514bee0b692faa7ff0c6412153fd91ae1fba9fdc15311ad4fe6027842ea5db015c24d92ed00f14fde22c8426a7eb016c2f853f3903e4fc643c84b2a7df0f340cb8309081125764ae80a8a7db051c99d53eba5aa01fa9f4c06d27cf12ac21c53e5945e4f8e515860d142d4f862278426a7bf111425953dd803648f2498c337126210229edc489085d4f663f9885f235301148d453d7805a07f29eac35f15254f4e22184b4a7a3126c25953cf82c602a29e6c255015d4f2e2448426a7932aec564841915ad4f1e25380cca78b1b6c38653c387b61e2a9cfd39f1e9617347a8539f8ba6173c7bd4c7d892205c405e4c27841e024a5a2ca9915660d74552437786ee0dec1b58c7c86e70dcc1b08b4106ba2d121b0c37306c20d9c6134c3384b630ca617c2632639309602b92e900f52d0e06b803b273e04a21b9cb43184a0dcc61753c1849e21fc80c53bf9fe23c32619c2551fb130b69df8c3d185a0d7461953bfa77e30bc1b48c26a77f0d8c1ba8c24a77b09441268fd081fb040407e802ea777258c25953b9888a00e403c53b7807e02aa9dac4430892349a9d9c68108754ec66b880571a294ebe3b1857c981b088460648d7a146429424f88d6a75b205443c53ab8fe221d425a53a984420bb40eb53a78b9a110c20f53a58d224c72912c03f24494e8e083802ea74317dc21f48c1882223029cfc8150fea02ba9cec7070e0a1a3a824c6f705f93f7e12d82591fbd3fc67f8904904aa3f9a7f8c24f04963fc2666c2491de12386082802e913f1c5c6668749113e23829cdc49b01893cde9068f36a73317dc8445397893612d29c2c96309692d5625a804326792d3e5a78b5506d22dfa9c0d38527014e5611382211ced1f7e3ef88daa727181c5c54c8f8c0e323a9c8c1c711a54e3e01f890308394e3638387050d114e2e02b807aa71301bc21d53878892015c98f5321888a4c82908c5cd0b9e36ba458d211214222c29c2d385182a183c67b53858c22182c606538380c602529c0cbfb198a1834667537f886214da9bec4a50d2e130a9bdc61b0932210a8c8c05723221fba9bcc4b90c7a11042e3842ca6ef05fc27d8596a6eb2354092537382ca4cfc9b8d0cb0ab94dbe43a885d239d4db60338438a6d714ec24b88688b07142421c457d8afa11b42c1536987ae0a729b3c487016d49e60a29278a6cb051c12980aca6831fc4852934101514d8e24384c6a6c300fc977535f8122024c10590b2a6bb0244049820b24e14d6e8648562a6b3011c9435357894e13129aac77b0b294d4e0b88265017522e63fc88b8931b263405753518096114494f534f8e8a15828ccc53d23314d364468560a697205c4485349883a4d1e446855ca68b1dec5c0534392b612da9a0c00101814cfe01d92eea67b258c20e533b807e02a299cc411007e139c0b280a90fde1fcc3fa884310be432499bd1890841119608a814501ae03bc40390a52146119299ac01b004a15240b6813f21ba02f42bf83d307221ca2943c493250d19a622b80950a2e10e2330c66108de19a2999c681266308542fe532f841608f2392c7250e4e11fa996c3c50ef94cae00d802703fd4ca6244847ea59b00f42e792cca64f1c8446f53258dbe15643a4532380da12ac86f4ccd8e2e1df2663c067087214440484cc38902440a5fec3a312cd2fe66618bfd17f217fc5fb4cc3998e18343038cc2998f33343018cc6a643424c8a2885f08c621dc25a531f893612d496f80c2a63b189c332531b803610ea98cc48509854c5e29d891ca62b44e43aa8578a62700f4988c25901554c3e00080a8a61b1a54256868aa617126425a509b8b9e426a984c26101794c1e0af92d125ad4c161ed878ca60716c496953018c321cdc33252ff82da02ea42cc04d10b14bf623c8662a5f715242bd52f980d243aa911c03524454bde27592f589e6481a979d2f112b64b5a978c03325df057c05452eda5aa12ca975c549027d4ba68c887e288d311a4973d0c90ab5481633486630e4a4812972c7d50fe54b8e315862909ee13bc36952e1a322)))) (q (q (ReplayFast.packedGroup 6 0x36a26ffd56d0b8e37fcab0c03f2ac237329cbc963272d55b6a5e8e010ed6123c33386271bbe11e4a5e8e010ed6123c7f68dff895e11546ff5567a97a00fc1338e010ed655ac23a86271bbe509433085c72a8e559aa12d56b0c4e377c23c94bd0ed6123c3508fed9b9a110ca9a88750fe2217499d942502863fb2ab5d4bd0ed6123c133803f0cce19942e386a10d2a55a66ef9567aa6e37323eac7d51b81559601f841105c20b7c3e992e510b6050c7f68420aac7015c2238018aac3126caae5539807e54e2aafcaf515721e7c57b555d8886553eaa784b4a92f123ca4b54bda97a556e6e3803f2ab3093c055954d8fee2144a8854bda97a3702a94c2fb03f152f6a5e8dc70822027468b805702ba4b92a5ec03f2a9a091c13194bd1b8e20b4a948da8aaa315248a8554d9c02123c6e3954905b25534aaa95511bbe189c34a84a9185e46f49c687650bb644e490d80a51b295546aa89557aa6a3732aaac0672aa711548575551807e21d43f893ceaa9f258c20f554d9b8e36a42e99522aa97128ca825523807e0954a9180aaaa93051c9fe933aaa8f1154a8255458936168c25b554392f24f463f885a310ea110c9e855258fe221d4a925213848e171c3334e01aa4237526ffcdff1b9927ce01f82e105b627cc99d4dffaa42375403384a3087213ec90994230d421a4c34e8dff1c0225e425087ef10da55060c385a52a7b1dec2cb5213807e0b7ca9e921304961fdc41690b6aa7f0fcc159553da8b617cc03384a3284612143498ddf0512128401f82e105b6055c4bc87f70fde1fcc41d88b7214a202c33980c501da18640c08111034a0ad410d8095003a012423f85491b2154ee3b5950caa73484c12595238fee20b4a9155378886107c4b1930aaa6b110c985553380ae345aa98c53b0b211f5604e82e105be1f52a97c66d0b2954b6436859488ef14ec2cd866d25fa11dc2ca53558b3a4d523eac7d50ffe42eaa95c2592a4554461279510aa5300fc16f82db0ba609540ea52e585c20b7c01f92e5267520f641e8688a9670124a5955278b7626caa92c4431061548601f82e105b64cfc2739520a42f00fc90b933eaa470b7c16d803d03a954860b289f393e61fca420c41110812076405881caa3f139c957551d891a2162a8dc5a90ab925be027896eaa330b8416d9517822a03b2661c45b1985545616f82db007a073aa88c2dd05b60574a8855138a8e49faa88c3e70701485617082db007648529b7d36f25ad543e24185af26ad54362a4816f0b014a6e0ad929aaa1709c405c55098b3e541e29d9372a83f120ca0f5505890a1a8426350af809242baa81c28921b554063b99164a9ff49c404a54fda8e2256c8b2522782ae489aa7dc4a308714eb641893ad251153e62e98a5ca183121486054f7891e15eaa7ac56508fd53ce02b9230a9e314ec2af48bd8b5e13223a4c8bd11a61d223ebc2530fad4ad62238227256a424aa28d295032d434624380b9094e114c036945121a2232c263843b04220f5c15e8681053953be0b68549090e0284253936724b3007c92c5289828a4a224bfc26f0ccd203e2d484450072139c08a815b12fe1fb4407928aa9db112456054eb894653a622684c6a9cf11644fa52b784fe4adaa72c505086d538e34d90a8a9c3171c21354dfa34a197a2b0c53b0ac14fc62ae849721924fc2a6ec49f2549472624591c8a28f012c8a354db8446112401b807a925b122449652db89364b6c96b54d990ca1fb489852fb89224bea95cd2b9083d535e02784f1280150760c3849f0b3e14eca0e54d589364b5aa69c49f018153460b6897b21b94ad695a8864a4d314ec93454cf8d36116c24090a8a99b018486954cb849602ba91dc1872475532603089bd26ba5152472c3c10e420d1c472877ca98f124c05e516780e2459aa62c5ed091617a2212c4250bce123c27c511f8e3a1d2276bd11f1dad530e37b8966a98301cc12054bf8fc21c32a5ec7f7015552ee370871d0e8e4e441a354b987a20a6aa5bc32d0de20be2a5ac2591fa952ce11a81faa9631c7446f54af87b21e2aa56c447244952ae24d9191a322438a988c03f26221dcc9575099a1320752a54c3d912415116220938e909314f4a2288490159529e2e384df084152963b1857ea94749bc43a4c2f8d2a30baa50c32f0dea07b417e405d80ba017c180549f879a1022a4ec33305f5526e3c48688a9331a7c3b08664a92f1dac3325215a42a03b2a4ac907005d524e22984caa6bb0f5c9ae50d5856e435405654918dce06b2a0ed41d0b21523e402889ca91b0cec18f548b8732102a962c0c5258a0acaa44c04905e208dc0fb548782e251b2a42c16d0179520e01e9212934f126c02b8227134d51ae3ad946aa9031da436953f580b24fd2a3fc06d005d51f628085fb063d51ee1249430a22700d408a9112a8f3127c93b5477844e0ad2a3ad2c5056151b6026946ca8e7112425a54718b5212daa37c04d04d602e2a36c26b017942b60ad90aca8d71d443695469895601b4465843902fe13ec2c8546786620bdaa1fc06d10f650fc45b84670ce151960338092a8c713ec21f50d9a1b2157a974c29526454b7696e84b0830b01740c280c080f34ba403c546187be06daa2fc33f0489444600d9110a8bb009c2f5843aa8b7128c22a945980ce10eaa0ec89d100a0302404c4a3283901f603e880901d9) (q (ReplayFast.packedGroup 6 0x1984a1086669bdb139c9a391ce9bc702bc3b9841c9b2b36547ed4dc78116025a4f7d1cf13de46626e0c5a12081365612a90269b23099c3b586609aeb54048e74d2ba59212d2470c707087d022e9918291119612aca66806104722384045843b08721b14085909691c308e49918291051a232c25594cd00c2028c4c8929f2ace10fc38385eb11c1342e13394969687123c8fe49f382be4972428c48f0cbe11e42bc47d588d634aa258c49909611f4e9448e648dd3125c1c1c54310850e060fc932b0582437a170c2331b51049e2a18183024d0b7e17182e5075d0b6e17482e5027d0066a908019048e00fc05587f7105a0b6caad82470dd10b6e00c8e0105be091c01f80ab0fee0e0c6e38851094e0b7416d815d070237041f586a1227a378a16fc7d52ab600646e0803f0822026c16f82e1048e02ac3f787d300aa434c6e68019048e00fc05587f110ea54d46ef47d59c021dac00c848f048e0b743ea8d950a862d0a414c17f11951f5601f841101360b7c17080ab0fde1f4c02a854902de54342bf84df271e110428293e68dd309b437442d985b21a32374c2a72ad90e0e1338dc085b31de42ca40198faa00646ba4129846e023a091c03f049620a485b40199bda006401f812301521fdc42895111b8d048e1c1801993e6121400c803f0246171c700876b1b8254e49728d910bc2176c70180a90fde1fcc851885f0842137c094876b090a0b6468591390dd104a626f82e105ba04a429c86e89c074b940a38d949b23380c6c852e58ed612140b785492ab1048e4f98485094e00fc208809b1bda38043b586610cce1a7423c8de307e655dc6ca8147024602a4972817f0fee01544de80d31076345c13f9476aaef05bcaacc5af0afd485613f82b4a3cf1bd44b34df38a9a479a6f6c0191b8127ce4f98dcd088600fc6f3c5c71b33107c42f8877106127ce6f99215003200fc4f98ded2ab240824f9c019007e379c4f995591b32380e0c1812293e700646f3803f0a9255644bc815713e61fc426f88751c064c0c8144de7807e379c0ae9575815255363f88875109b168c4264df3a42a00646f995751bda4084aa69360aaeb006490a95571be555ce24c9470aad3258c25c5215aad2123c3b586671b9a189cab98ddf1b2a051c091921512f212640d39342aae71dac247950d09be055c4f95569aad23732ab8c46d08f2199aab4cdd52aaf4d84a8cc7f1261b21d497e4e038b5a21326f9c03f1c0655646f940198faa00646ba51bfa68602a27f6c4ff0da5006600c86a10d2a555a091c2e105ba00fc0a3940b024536a617881f885f311ac23a866682131bd417c40c98d721b1c2f6401980320b6406481090b8e55a42539505088248941c1c15d1b8d042600c83830cc236a425390c102120b4416980d104660f343df84089b53198400c82d901920e0c7f68da9091e1d7c331847502120b4416980d10466527a084c2dd05221ca455240c9852a12b4313930d21a61a3416882d301a204241ed8335212d006601f809b237e171c064957305c20b7c20884a72a0a033422080550031032699191bf0b8e0324ab99505088250ee0ab9224a37f104404d943b02ae4b9402a91bf019950ee33082d92ae250ec1698291051a54647f680c9018e55cc24286630c5217f4aba82332ad555d616d8241065e2a62a1dc2dd05b650eaab9c2d92aae55c614a84ad0c4e4c3486982d105a60344084833507ee425aab4c03f2ad155be2758580aad710fcab3c70902160c7aaabcddf007e055caab5565875204b41d855638ec22482aabc0a90fe221d4aab4da99b9a558c6ef43839b8e05741c18da8aac7126468b844525e63752aa3c5d32a6d19d624e867491c3018405188cf011623827f6d5211fda4f3e25395469fdb3fb4ab18dcd2a6a21d43f893cf1b8d558ea668ddeaa471dec5784fedaac61a8434a8e010ed65594247803f1fda548c3334fed891e11e47f65565aac61a546ef55639c0200fc3b586610b8e123c3328475263a551cab45561883e54ce4b18974aa47171cab455218faa35d21c1c03f01521fdc42882dd05b60954a9183830b8e1cdc330551985ba0b6c16b943b871a0e5c548447788c611da95cc04525714ea602093a8918b011c46251878086461a8abc09f22ad21260aa8848a66b127ca1d425d86be09721bbc49126690d861bb83608cd3019c334550b8a8622ea5a1c14d1685331e22b8cc6a59b0964966526d829649b2a75c0352a314f3e02193cea85700cca154465806a11929e0c35b27813f7e1298fde90ff094c43f409984b60262a5ec6a322794c3614a930ca3b710448ed45b9882a16e28afc04322bd52de249950aa90f1204a7554478092511a9d0c4a927414e662549398a6a712449a95425890e02ea993c3c1264d450e8a1841ea8031244a4353f9872e52da824c04f2801383e24693f89bff0cc48244bfd8de22ff2695c4750cc91f5601f8411013a0b8416f8dff0faa091c0558d170fde015c3e947d59bfe52f401f84111a563804247876b1a2e015c3ea8ddf0c4e4c7433386930b8e5582695cdff297a548401f809d284a171c7078d2b0ed655ac23c95332ac934ae208809d05c20b7cab18d2a9c1f104404e82e105be12142478e0f1a56110c02b8018a84b54846ea94bd0ed650943304dffa97a00fcab38dff048e09b405587f7105a55b616f8dc1216e) (ReplayFast.packedGroup 6 0x51f421d563d8c364512b1dc49b270958e66f98140ac6f137c99ed33d09694cde01f816509ce45cc99b9164ac6b15e449cc4f3127158a624185b326f9587e0af891cab57051c0c1959ca66f119c3fa90c90fe6217c99b491d8e7a247237fc6fd0dfe19c2acfc54902de15fa4b1c4e71d6112c64b184b0aaff256c8715511828e4b42a78c4991a55502e2cf94f0a69f1d8cabf52bd8c364332385d61f0e164052462c4e70a764d3a385c8c5007e587c385903728361fcc42f90931d050e361e4838d0e5126360b2873d1319491689d88e88e172314b0f870b206e00fca0d87f7115a094c2e692732071230e0a3940b2c551c2e462961f014e105c38588c304a6491420782772579491601f941b0fea207c3f790a30fee22b412984ab08ae018421c85110a2e046c088843b0bf6140470195ab2a420c7cacf88e902fe0f6c1e686230b9a54443e587370c85230e22b84ab00c210ec2fd8e031c2a567c92288e91f8205fc461470b918a58a4b0f870b0b9a105c2078253014e58ce13b8a768e1700fca0d87f310be1fbc43687f70fb222b412984570956018421d85f3087213ec70180492b56025410d85cd219a108430984631f46137c38592ab2b2158c61f981baac5f070401746238b4a0fcc0dc45418c461504421562d8a920502b15c147249958a681b961f8886587a86bd0d72835589e24c9616ac4b17346cc5623865a0c7ab10c7f310be570ab0fc8c52c3b528c418561b8b5a12e2b0cc24b1fb1461e29e9186ac2701b4255843b26974c8c10a9368870712741c15199ac264d2c8cc56178c3619ca4cac9950c85585627d817f2a61584e29e84e702a21572b08c40f15c5583e12887450c85169e2d384b8abc3125caff5421a9860bec378857ca57b173453b48c5918a5084af092bc939f052408a82ed139d4af695e9014ac1b186c934560b8e6e15f2b04c9e92b6522262cf90b102c222224f5c18313d64a22a6cc15901dd4af674194d9206d4ae601c90c70baa093410f886525721fb495e528f807204548e784e702b64a3ab03c7c50815581640f8838ac070f3c3c555e1a8422314af055f590ea25d2af0c4972bc257fcafa560190b6424aaffc03927095786af08e7cabfb473c273815b26b74d6c43055fb88fe57e63988356abef060c2a18594abeb578480c55f38bf610faaf8c4972709536608a94d921251f963f2885d235157be1289430abdb12648c755e1abc257ae41888770fce57a608a9130abcf0fcc3bd87a6abcb21d442e95c28c7f186c31f55e38c363a22af0d5a11d0d5746128874522c705848b155cd805a07fa374c4992709044e08987da813f027c3745427844e293aa10ce03284e4054a1388c52bc2578ca1095cd2072450c7ea55cda842574423595cd1375574602180470172091c480861b207150868ec84ad2b9a5724a1055cda8425134ae680ff2ba156feadc95beabc7509c77e55e1a84e40daaefc17f13dd450e30d9142a52b0c5494a55dd90c6576e4568642abb307a42e68ae2a28701142ea824d2285575e17182e703f9575629385210af1574e30d901aaba30184023808f092202e490f816d014626ecae6810503cd573e2e68642ab9b4a9c0cb89baab974eb47e555c9808e124490f80b92b8f05c413a55c5896a26d415855c3808a4742ae0c60d15d92bae3038aeaab7f023c93895bd85c60b9c35f86cf0bce07f2addc313032d56e611b822f063d56de3bc87c8ab6b03fc18f511784a2445aaadc1052ab556ce0c195a4ab4f05644e9542780c2028ca13804713224a82a13d427118a569c77895b1808a56be2e98d98ab5b186c8a155a7918a1734ad3542789565484ad68457284d56b6ad08f00ab5712ac0308457087617ec21c85012a4201249228095046e425c89d95a2a2d305fc8b455a9805a07daad3c0431b3156960a489d2ab470a6447455a1892e463e02193849c0712ac701512784a2449a6f7c145231d2c2613f9322918b105c05188c506220c0c18786bf0d9e110c70a8d551bde5684694806d132201346d985ef0476047410f85d5022a2c22ad0c0a300c2011c4c8488f911e22b48c5485390a622baac2d5850b621d443ad893925f552162489484ab3f0a6414b9270ab3b0fcc2d281b6a75f05bc2d893aea2ef14ec2cf815b09ce45daacdc0dd02815666248959782da15242c055958c3646e2ac9c1590375491608d927122764912408c1152512051406b88108c8322b432055918306150c2c851b9813e150c8dc9288ab1f563c15b4997a1621d144cb558f929e20d2ac5c15b2b1556363bd8cb0ab17139c92e558982da152409e55878a0a160295dc53b0b3e4aeaac2c49102da560e2d8956c8707027c1c155818baa093431e536991964da4991557f82de15f2462c4ab118955f61e68404aab70f4c0998196a84f01840239426918b110403684390876110c77e88c52ab555ee0b58196aaf30fcc15b5429a8522132aa8c4912aa11da6ab6857b0ed244e2aadc4472ab555deab6875b227155b62bf857d09e644e2aadc4431d0555660ae81b6aa730fac0db5521814601840248990aa234a247e25501a5123efaa3bc29101a20f34169525583ea49528f6c01f23d9508694d9034a7cf0b8c17381fea68f0b6c09f80e1240d4b9612a8fd4a5934a6c7ff529f88da11e433251fd80d64532701c7070e1201b421f4e01891e))) (q (ReplayFast.packedGroup 6 0x224e070969e8c7f0fac39f863f0f4e224c455542186625082b3dd67b0fe512c62d484b1239d5b5634f96d4adbf1a7c42856db8e6e158a428c5b10ebe123c42892f70cbd567e247959eadaf13c42d8869f0ebe4c0c42895138a8a544ab6ac75f0cc15b4e0c192890a865b6a1c2c15905da095c39f8384ad5f5abc2be56d18b525102846c18321195946b288e8aad732bc49e18a46ad671cf4b2652598922028c94e854902da4962b3fc08b1d05214e132816b28490e161c288530c8545663a285629b8f481cb4443e587ca4562045ce030115205e40b92888117022c03080a31b8e372cb12c04b1321577e2e78ae2abab054c9e6c03d27995446a88884ca993117ca6446318b7a18c435c85e8902f564440b889cab7f16b425b4dc79b8e4c8a9e7c04b08ba4f3aa66c04b08b653229e7d27101214b267e982591df5497e2e796cca247173cb5c50998082056417680ec9a8f407c12a8fd2914f058c1769099015d0ae645392728117351c8918d4700c2554cb6a808b05725acca668f252daa022cb124d47adaa022c15c94cd1fb5022e6a384410116279a6e3c28d05225b7a6a3c44124be5acc6a18d47264659fc6e342b9a59251549e782b928a54f3e96480612aa64b24a2a827f094e5b549e796b31de2186c02185cd083e218c45b96d30cea52f477a52c9adaa4f3caea80472b7e448c800804325923e5cad68247017211ac24889bb2bbe3ffa964d44d259156feaf696d0a247216423589c5051a448c4dd80ff254e0184023899304c208d48d193cf082e028c0cb812b02d658bc08d95bf0d6e0bec2f381f8ada3575402396d5279e0184b688859224611ac248899313762714953828d01fe105cadf929b1c455b469e78fd8abab5b54b5996e32c4a3bb46ab8d5524be448c02185cd083e218c456964d0e6e59fc03090df08d611ccaea96d6ac4b4c8c148828d2dc65b440189624adc74f3cb598f0085730ae422f89e6adab5b540239323051a0a44b68c0610146380cb68899124e15b56a6696b31e065b8cb6a96e50882371ab72c9bd01fe515414682912d66046cb7056d5adc6515413f84a7279e5acc780861b218e218cb6a88b7297a19d478256e3ad66551c77e4d3f9a7e34f418f56e19a96352418f56dfa4e25b42b6ec0492cf1551e0229546adb7204c44a8594adb312748dc56b588ce1652b3dc85f08414f3eb5a93cf2cf55b5e94d8f20adab4a6c77f56d3a5363bbab3dd67b26b25acc77293592d6653347818efd0b46174c02284b1083d5b4622b8dc6ad9f519c04b56cd98a62f243038c54ad17057cb4556cb88be543a497c6bd125d5b263848530ad8f15b433356c58ef62b7ab61c76b091e5b0a700c03f0fe22174054841f083a050c70056c3aa1a1464acf56b388ae5acab60c5b10ebe1f32b5fc86d2a615af607f8196ad67022c9918291051a5ad4a66809714b25acc55f860328755ace38396b2ab3f1dacacf56bb872204fab5ad32305220a342208061299a5ad2b5cc2592d6f186c45f56b59c0612ac6e3843b2d671b1493854818ec6567a3acc75929015ac690b8dd6a21f1b048875699ad324082619d3430155026604c8c32ad5f15240b956ab82be05747b9568782be36da665cccf1996181c5fd4eb582c605347304d759d6a5a1ca0f92271ae95a1eb438eb52d555ab602b9222ad57489cb5590369aeb35d481e56ab807e5902619cc3320493ad61239227007e3ad40ab92250152171c3f8887523b65aac11a91111062554c81b56ab8ba6401c2e988312002117cb4e85af15761a8c2d2900ead3f13ac26e4eb5a44e00fcb43815701521fbc852886d2d5a5a7cb558ea924620154251967108a61a8c34d84391d6e3ad427d84a12a815ab602b91dc845b08cc116831e91ab060446a9196ad57126c01f93ab01515aa62e99006aa971154aa556a78b5e4302a7dc06708aa53eab52c41f083a38062e384df1c014b969729020ad4739fc12a8e6a854b0c1c15256a1a14a48c2b4fd1db1d5d5a7622f85af099559b6251966c854b0c14152569b8b36168475956998b4240a2b4bc31b05495a5613386610ece4812b49c741262d5a461339408ad1f0a3c345568d88f2160203cc49f00f15a2e0a38fc6aad355a420f56898ed6123c3335687a44e3d82b42c77b0b1d5a0e3b58e00ad030f3c346567f851a0a44938567582c64082147c28f2ce959f622f84c6acf7115c92f567985c60b9c0fb56778d465052b3ac293063d59cea6a895b26c159c62519668acdf16acafe566d88a6130ab35c5990995588e1719622acd3120c45e5667a12621943fc8978accb10041675229893621d443988770fe242943f390e3135a067c91443858e7e0fac1c2566381fe0472b30c77922361e643cd8adaacbf153c23f565d88a610ea31fc73f0c7d0b8612f82e0acb722dc43d930aa66f173499b4773a2ca1dcc8af52cba596190a655cce319f61e8c6555659893e210ab28c49d2ca1595e39e863e9d5b111c756565590c2203407a55dbabb61fdab29c0670879594639e861b013610442ce853b24d211a445284192c99593e0128438ac9b186c31d407980ae01e2b25c25904b63d22b24c4670ab5591e239846d098d57762ea95dd218d591613f82cca417171c90556438e061c143e75641893634aaad6c5cd2b594b2e01f92caac7f12a43e887cd0e221e04a3ec06f0872) (q (ReplayFast.packedGroup 6 0x429469e8a3b29e634b251dca3b0bde34f46d1954501420b9c1748d1302d65a8402a80571a62348c017804f009a02c46938c291a29344e51d8d130892344c02b96f929a9368eb868da31a2645bc4078d9caa8b34f43f188732a8a5c4469680570892488aaa2c5ef2773028496b519793b645bc6a1c26502ed34f62f78a3b27ea365a2f7ca3b061a0c4417282e91a7a5c3cb8280a50936356cb838d5b1ac2126c36786bf061a1b4418880c1135a0154686917f2c4a01246a784f91a8617bc2ea84e703362e9251dc49b1476465c6ad9545093652aa8cbc1810936035c9dc9197102a21e4a3853b98142126c9dc90a524ee5c4a9dcc0a10fc64ee4b89d2d71a594ee602b811524f211949dc844109be41247035711893651c2b83d0a5295721cca3852d7808e45fa51dc30d0622047c0c996f109224d4c0c082e3147621646d582ed1b91361e2178dc3061e0c34181831125ae361cb708d77028e52acb83824727fa02b2b83c1472dba36ac01e93fd015152ae0a3818129563462aa2d0a5214623526c3d2d71b8610bcb8395452e1e25e43f88875030e4bf46c3570f830e34eaaa2d6f12a8a365cb86c30d06220b941749709833604e2aa2c9790fe221d43fa881f02ae0b94174817502fa099cb85814108da5c34aa29708ae1b099c2578695263a1d842d185b717555c2e186831103355c2617282e31b0e362c2d484992b7e06dc6c683df0ec20ea2b83c42f061a0c4417282e91b2e5c162a4819b02815c0e2a480a52de95c0613196dcadfb0b9c17185e303fd4b5e6e1842f26b24b5cb7e8d191aee49e46cb93f5101e375ab7ed2d7082e4d649da52d7a6b209a405092d708825bf46878d27009e25bc82489910286137c02a892d24f634b2b7ec44925af4d6496b8d811a4e5bee24d8057030e5bec4d652d7892e013c050899100aa09a44b7935925ae343cb7e8d1302da34b4a6a96ffad4221cab7ecd0f009e02844c8805503020304852887329aa24b469652d7809e02844c880552dfa4b5c4968d86a5af4b5cb7cd6f910ed5bf602780a113220154918804f0142264402a96fb8ffe5be63f39222adef013c4964c298c661b3c35f82e3038a0bb412b85d50bde30a2b6ec2352db95bd6247921aade30c3c186957586060c44b70442f885e55d2ac3c1472a9a438a441c77d11c6220c27e5575861a0c440cb88ca885f168c6e195751bae561c4ba887510fa1fc44e1882312f210bcb3fc829215910be04586cf0d7e343494d815b1a4e49744ed804f2a3a123426f82690bd210baac3c4410a76168c24b808b01460b9c17495872cfe01b4a34802f112a013c4e1958b1a4d59fe22085a32bdb125c29d9469119622740bf88232159561e04595ed0882168c24b89790fde21b49f49615119555d604582e505d2152416d8141028605b40bf95872cfe050c01d9574acff022caf6c4491a19561e2d1849712ba343408a81b5103e21e4418495d807625728bfc2e705d245faa63c95b10614fd60b682daa7970184b12537b82de0b6a902c271298d0b6e2a482daa2b305c43b5827105bd427e24792050eca19826aed09f24e535662e785cd1dd5354629d8e988707051c1c149a3828e3ed2435c03f015e1fdc45692bc8707428c1c180172499162e0b0915887eb05fc066400b801621ac2c5844f0116215c2d183f51c7a14eca1b806d095610ec2f989a309f6126443d8873116e21b4b1391690b210fd604584ab089e268c280806d087618cc335848909e244fc9e58e310b8e16ec8e090cf0bd20c1c18988e90dce1bb408e81970a6e54342d88e37070a390a005c58b10d6354408a806d0956022c153844f087617ccac385a3286e4fd443d887310ee21f40ad88b70fce208c6ae8d590892488c03f800b002208a41fa937aab0f01b4255844f087617cc4d185010c6619ac24484f1227e4f2c8e090cf0b7617a4183831311d21b9c376811d032e14dc2a485990b02050c9fad43710f621f441188b7036a45a4b134d5189325bda435c86b2cfd2c6e028892c90d704544358d511e42056c2c5844f105212ac4d184fb0b3e127458d4d5190d6162c0ab806d0956380c30d866b089e268c21d945d0a0213fc3629123119625e43fa881f0fe6202c0ab8035022a028c0bf81b51aa2014401780d501c603bc076819109be0bac116896d03ee171c12388be9aa3167c7ff486b822a162c319866b011621ac6a852abab0e15fa6a8c06d095624b4278844f00a24f2c4d1843b1dda549c28085bb2382088c2f483070dce047429b8b0d0b621a92435c1150b1618cc335808b02ae25e43fa881f10d535362df85fc90d701b4255892d09e2113c02893cb134610ec86785bb0bd214048e088e90dce0c1c0bf811d255606d2433c86710d52c6e0da953110da20622c5c08b2de2162caf68e3910af55344bc458badea5bc424c82a72dee01b4255861b09321124985887510ee1f9c9118011001621a408a807f045221f4411887b116e35346a885a307ea17cc303843b087e144c28a850d16350fd62d181150932186cb138671078a162c3bd93f5036a06e442b815907e95bde4bc87f110ea51cab7ad6f1093257fab79c15b1e315bc60458e831dfa599c815489389fe224ab77d13b063e0a4406956eda1d64712b75c17f06ba06cab74c03329e15b9e2398580adcb09944ed56e388061f42b4fc4df2091) (ReplayFast.packedGroup 6 0x411e1ab87332bf52d4e01980ae969705aca3643738f8206721b0c361049e092c7f54361a08e09547f0435f86e60d845a98b4b06be2d325a9c37106ca2d4ab50c2552021040607f810101995a1e3c88ab6ac77598456f56318c5217122c1c51f0b054686082812b234152f625394bcaaeb437c1eb80cca47b012491e8094aa0f123c3af93a4a9a7054c12780aea97716acb1854a589b2041c0715309809a4c22a3fc5b129494ff624885af27a3129c26453cb80ae534a9dac627206103ce26f80f2a6cb01b4255843aa683204c092525b861e0c0c121925a91d7126c47552b9801e42da68fc2231a3d496e17382e3009a09bc0fb516d888a4c2c96f916ca1b74f440554e29892e34aa6dbc23d011d365e045870a9aef0c3c18196fd1aee098c1214d938442345268fc2211a3d35de17382e30bc607f2556c30f06060b9c5564d6d85ce0ba4051947e9627015c06187ff0fce11248624a878c1e59024c8cdc3049636aa2f7d25b131510be2cd950685b712bc1878303062210bc15382db150e028c38585ef1c122a246988b13132201446dd823b023a087c4ff4b1380da2a1a2f7c42f054e0b6c2578a870e162c4c2f78a892a4236ba2f7c42f1b6e094c2f78d3d90ea1fc496345ef906217bc21782a7095e36dc12982db150e1c2c051844100da4c8c255843b132209fc2f9803101561fdc41d88b70562589c69e868114f24ed402882769a7b4d040288e0a96272a1c991842f054e0b6c2578a870e162c4c5448dca962710bc6db827f21b6087c68c4a8981464f2a543c5ef061e0c3418183112dc20b6c2178a871b12094c42688750fe202b49b281432e1a35b2543d54d085e0b6c6ed825301564d940008d3d1b2d0b6e21792b905b638a458987f7107652ec6b482b1151629a432986c5150e180c5444d699bc20a246bb4b139b6e4ff495c842f054e02b4a418d690286051c9bd8b1304da364aa5dc2db264538a631993fd06b60b6c714878f0ec21a4417282e3154a2a645458aef077a52ea714d3fd085e0a9c186830305ca0b8c2068e290ed60eac0a18de5257236dc05687f110ea1fd440f87f710760b6c21785ad07e612e425b82b7036e06ec220849b043605fc088807511da025c6874e29aa9a35a66db93fd257235a4217465993c206da16dc5ef061e0c3418183112dc210bc95c827f0cb254fc41a87f127fa0b6c3b58d69854e02b4a4181432d0e09b45894659a7fa0b6c3b587610e6e4ae42f78d691c5216a40af91650fea1fc486488750abe1184a3842db861e4ff421782a7061a0a7413f85ef06060b9417182db0d2210341d4826d0cb236fc4cd8d688cb30b6c9fe82e505c610bc153830d06060c3c14e8691081a0ea432986590756050c13f92b90bde16b4a9f883510761fc443d80ad0972110c2248d4f13a2343216dc2db1b6f0c3c18685ef2ae90b6e9fe92b9085e0b941718db7015a520c0a18147075e09b4b4382db1b2536de18793fd085e0a9c186829d0c4e0a6c13f92b90d9e1afc17282e30fee1fc441d887505660ac41ef83a904da01b4b1d84170bda197c2478221088625d46db563b854e0c3c186829b014609fc110898b1a2a58946d753fd885e37241f382a727fa0c3418184052c5a195c55953fd885e4ae4153830d060610146e483e714dd4ae62f7842f25724dbeb78824f1b914ae62f7830f061a0c0c18892b92dc14ce62d4804326de139c2309348a57310bc15382471626050c1258dab2572372c01f933b0fe61fc442f887526724c2c20f8de10b8e189cb4491cf1bad4ce695c84431b954ae6028826d2df91dd62248a588bdf4ee499c85ef0eea10bc68c8dcb1b56111495c8ddb22b24a3c6eb5339885e17bc153830d060610146e483e727f94c861248dc896270c3418182e505c60e9c1d78761081917be3ba8dcb21d201343ba86cf0d7e0b9c17185ef21d2091c68c93211bb52ab6171824303ed1dd6246877528de4ee45568daa93ff04544ff4aada2de0c44181811d085e0c3c153823b0eea276c0b583991a320c34188821f14ae27fc0d2819714691dd66e49339085e0a9c1868303080a1b2c35f831105c60f9cb1d916f152658b43ba8577155a04740748a0695fb2bf40d3819f16b12bf658981a315f958ee21783e726720a9c1868303080a1b2c35f91490eea58b617282e32a8b2a4c54f8369156d4d06699821f1b794ce699c842f054e0c341818405061e36ac6e483e7047a4d029fecdab054e0c3c181823b1a32087c52b53418442295a99cc04f04de5bf26c3c6cf0d7e0b9c1718261009a54742f7c5e703fd10be6e1842f1b0e17ba96bc4431ae917be2f78d769b4b02840278990947700cc2248d2a8bdf17bc51d89789b4709646ed4d9d90ea4d044394a3b947617bc0a393fc9b3710043ba4d3dae1a050c0568d2dad421fba51dca3b0bde25e43f790a529e6346251dc5ef14761fbc69680a52e1a050c054803122fd34b66d293131b265b7412f82471b3605740564a3ba14a28ec91880012e16344c8a48d9d2c763692689c2e505d258b251dd0a5246217bc02a8001147638846d2815f014a02a4b1287f51c1230a6864958a9477015451d9625014a365a51dc5ef093628ecb688e069477126c04e82e705c628ecb5885d5185200740528d93046a07f2614d17f009236dc29d933894771b3c35f85e68bdf17bc05092d72a8a))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c38382152c452e366658d010c1230520c9d70903252da637a82fa967f2da459f860917195f6e66289670dea2b92becd46703da0b2c6628ae2afaf1adc17d4cc5998a519c11a9673866204727c9c96b023933161988cc519ef115c08e4cf3a44e4092662ccf3198933d63c88c0899e7183c3058a62998b2b0c3068a5898272cd43068b6897f32afc5fc4c0f85f61af40714c0b8b9a3c6255fcabf0c02183c3058c12957f2afc3028609181d2afe605861119e9215642a8cc519e6181467b485590aa2afc3058d0099fb051c7c94c4d978e18346264cfb99fa33ec3c98ce0959315642ab8ac896ef110cb394b7587920d4a593cb2716ee2dd42c68b8096ef16242c38b76964f2ca4593858516614f1e03593c6afab0cc41e482fb0d720d4a2a9c5551452154c512455594622b2c2aa8adcafa701ac06557d18a2a10ea104c20d04115f3e220969ea98b531421457cd88862572914c03324515f2e00096feaf931cf498b57c7886e10e42dd82170da647042a6862f22a15f1630c866691c7238cbc1405d89361044b69877b00b94a9624f92a4a76701b425193b3264501e60c38078af871a7481257c18a925e9a904c039241226e2bdfc4a721815ef602380b8a91b061c95152dd895a01840678091012655d4080948c908b211496e8843115a216c31d855308350826104802eaf771cac3c257b98d3a59b2bdbc4e726e5430e05184ad21854f0622693c113e9075e3af857c83a300dc03b400783ae001c0e857b5af663f941138e74af6708841118e90af6316d440457af88be5052bd6c1871e7d43f635c90fcacbf1b34363854e8b87070c36686c70b86597abd5c18703063cd2bd4d0fb05a95e9e251847eaf4b0c4c182823aaf47062c61257a180ae4ad601c92b4af3f191c23f579d8b5226fabcdc14312dd5e662459146ac4313ec850c49f02be4a92471c0012709205601f95108e3f47fc85094788cdb05944ae42b98eee2b7208bc2b9286d01760c0849b01ae05142d1928911ae46e4b6988b1102a206438f83c50cda20040da932d2462045c02e88e2a79b58849e6579788864a6abcac447251d57ee24295faaf27139ca8457918b3e4dcabc7c0d7118543d604b809300ca49c246fc29921151f963f2938a8e9f1bcc27c86cd21e91d1e38e87472722237a3a5c74b0d5e1d3abc6c2e3065e0c7abc5c3cd03355cfe3d58928a9b30454a6c573d8f32305287cd73f21f25cf46585789860e0c6408e578780ce1144025919f0126142ca939652adff5bfc41857858bb22d0abc1d23125be2132bc0c48d243d5076025845100ce0252737c227044239ba9e0c487283948fe0c1923e90ff4f0443f575589025d52b9fc7792e7d329e3cc8ca69aef01446bb56a184965a82afdc4a52bf54a866b692a0aaa30294aa84811806a2042a03c25f280d07062ed81c086e70ce41b9577f890e538ab7ec0512df9361e8748d86ae17124cb8548938a96224aa66ca8929994d465449350ad231a7cb484e1585b63852613c217184d50fe24e943e80fb00d403e528b806a4a2aa1ad5d72869498e00f9262aefb1cac23f577ba78652bc068577988b244fabbbc4471ae95dd622391daaee716d49be541d89464c8c9b2974f098d4c3e4c1933aa54b4a94a0e87ef261d4b8624d805725c24f7abb8c49f013a42944218011246148fe94485a3028a045491f576f90da51a26bec61b093a19ca6bdcf491afa35ec8b05379a8061fdc3f884df115a21d49bc487f90fe4092bb6c9d1287a45ee235917aaed743a46cb48d590ea235443957698936579622195e527a558c602284430ba655a20e0c1c10bee58c2bb3c44f23d54be686980cf25f15d9636685e883a709340e94965894a2592bb1c83d05355d86344883d22515d7e28293e8aebb0fcc814575b88be5d5abacc28913355d5e34e85b526314a8e25092a2aeab116c262575388b2535aba8c1152263111c898574f8d02433a892c5af094e120c892571d890616bc2a484f10af2116421386ed227e0294a1193290c9e5c72ba6c64f24d5475e02591d6ae97126c9c28001263d5d2639e87452051461600f9184ac33094cb0c574789ce0594a0157459f5a062c7b34ff1803e00940494fdf9fbe3fc2ba1c24b04a6401aba0d57505395cfe87c973f2e7b1e64b9e573f8f2232bab9ec79f1a115cee3c98ca4994f1e443cb8ca6acf700fcb3d80aeae7309641298fe0a35f00fc8d78420ae6f173c7754ef18b9a174c778573598a631043028c54a8eb51d4061532f85824cba941c15b25054a3622c969e86ef02840b685490b5e224c23f8377251a16fc21d5733830e4f2c93787fcae6316943bd8a4327862b7ab97c5c72d111a1634282151a9949ee4f9815f24f6224400087f925dd5cb60ab898f12f127963af89e4a4db035c936572b8b8e383a462c16711895ca61f581baae4f383c4b7865d0b015c9693f89f4ae4713c442885df0bb244e498157218b7610eab8fc04b220610a4379971d8b7a17a2b8dc27118f95c66064865e91ab204c85288d4a5c74b8c994571780ce10eca938092ae2b006c03891c108555c4e32984c6ae23186c893570f8d36521aae8c5a928e221d44e1894f2ba15c2e13893a58ec24e92b83c047296d587e129917da2ca1fdc3fa88ad219245f4233961ea7674ecc854570593a246048a356f988a6131aafdc6930991) (q (ReplayFast.packedGroup 6 0xbd45244b6b808e31f25b1c08705ea0cc404481db072e0e5428e8a412ce61bac524c5270b6216bc1718a4907ee018c21c4aa7a59240ba524c40d0d5a0c4c11e9380811b021c1cb839503b61474b39968d07260e1c19882e31492023417e4a4bac32441a046c6c70d9a0124a1a808d010611ec2c04a49a27233da4a3d6230e0e2fe20edc33103b6047228ac22f2fb5076e0438395072e15f46ff83930a1613ac290851508e611ec2a480e30106076a28ac087072a0e5c2be852109d6142c6ff83870afe11ac28a964f027d145623580870726038c04681dba22210e2046c47101070124041920e8113021c1c98395072e55c40449683091e14742bf4089811a0cc40438397070e0e541c980892ce655c417c8661027e04f401283cd0336022c20690df0d220a72046d7e1010e02246628947011a588c1fc83f70a2a076a4a3c087072e0e4c33087c5011259cc2db8693090a199c6a6945a877f1d1c17e420d831646620edc087072e0e4c33097d92ce60e1c1ca80892ae204f4a19820d077e01243a3808303b600bc499d4a501c6135429647478092444404943bf866237fc11e874683e71214499408d8e121612044c08707260cc40f98089037e52cc08e408985c60cc4043839707260be40f9866112760e1c1ca94332fb2100404683131bfe5a0c1df801f00365c240c9811d011210e428887478aa61d1c7d243bf86620efc08e493b863647f2444c4972bc907ce19881f30239155671a82231dcd154e2aa85528e8f1d1c444814d27c507ce0468087072607cc6ff81bf009207ea0a6c151029a3cb2444c88912760484514879d146124ee554879d15412226521879d14951d1e5178aa70242292223eca31143e28cc1e0874683e70cc40438397072619841ca808d062607ccbec968328664f942aa81571dfd0efe1988313011a0c6c1718063234d0836238847d0ccd0236043839707260be4106820f2ce6023421d41f38f8a1032043c33103e6021c189840486ff11c41044349877e0d221b7d4bf11b102ce1b7911e810f0cc45c6837f0166303c444817303e62d8c198823d21de021c041808d03da076c49d8b6b0c16251c0174b6b921200ba49dc93b005d2d8e059888902e60dfc8f393e4967f289436d8a2e819701840654b3ba02244cc8124b398552285a444c0b3181e028444484912ce6519c02480672fc6077c05c460d97a2183462b4b2586524f124b3cb7316d610645c447bf92ce1efa551cb3b167d259e4b3860f23f5259e5c286111671222619880b302ee303ca33811d009a222405a804d03ca5192444c04d0142021401781df01690e8602680b681670dfcbeb83cd07665f9466281f32faa530c1d0846d027a05045fe89672ce6102c36a86eb0dea519c3c780b302fa15442d8930309061f1c13c91ed011a1aa43358279165e32fc43f88890c723c02444caa315d20db444f40b3803e04440b68487092602cc8f6808d111225ac1ef902508d62d8c81e4889890e25ac23583df164a331c59787451112094465fca7114f6182c53b4889997e2222597cae715e6182c56248899112414a592c3df090e3e7a1d0d4c307422ff4b39946700922cbc56a817d164a3e0a7cfd0232042166c97e887d104606ea7c1c04900ce469a5b1d02f11d22d8cbcb8f82997f40b42e684430b4632fa5b1cb6318274bf45bcd4dd10e52d8e4449036965f07cc1d0967328ce259c37a80490dd6102c3e285270b6205f49c08b2583ca02e256ac5490af10e860f983a12c0e5f5c1e6837f198a1622526cb25165e182c5954589945228542c48a328f87168c83247bf98262d8a2c3cb7d16f2183459b43a1afaa5f5c1e6813d08e604e4012833105f61bac4828cc503e6102c49e87c686ff5f5c1e697d502860dfc1d08139027a144401284730a4e10e21d0c143181e161c05083a108de1efc05e801b00425f8a3dfc7c328cd0e8619881f306fe102c3e287bf0b0e293456a92a91a0216c41d04d018926197a526c587149a2b560a194671593013405a4a4d83e629343e1c331255207cc1bf840b0f8a1f0c0f28527270129363198274948311acb7345878b0e05240ae8ed28b0f3be40a38f9e87430e840b09024874340940a48fc686ff07cc20597d7079a3314bea890528ce0cc408e8049028650841d0837f016e02d423681df027a303c03397e286ff530c2aa833105f61bac3e386bb02865084bee8139027a0094239837f0d2217f4be885848a2b14542c2437f84f20dfc811455582862b242aa45859a02161c52685851481161e2c3858915a95f5e19897d6afcb0cc41e597d7afae588a921c29b24860a72bf1c331005e519c024811cafc30f340cb4c0f8662303aaf9c071095257cabefc79d17215f760a194211dad5f6e0df81faafb31f04190568d88de5a321bfc37f15520dac53e437f86fe0dbc5365109a2124082680cadf159e16345214cffaca610e425485ea99971c0c38287c69823096c81741f3866207cc5c6c6eb05f52da65c68ccb0c0a18446084b65971e4e4c59e4193879a064a0f9c33116d207ca59dcb650c0a184459d4b65966a181c5b24cf789ba1cd43694cc58e0a0f3cb1141f383e60b24a3397d922220cc441790af02392bae3cb879d19fd20be1988cf683e72baca3397d905a233140f98ae284570ca4115882f0e192baebed97d9058630545758a60982b) (ReplayFast.packedGroup 6 0x68c1ca8121010e080c0e2863900e602cc0d18393072a0e5c11543298116032c206422b9436285c5188b3f145e28a450c82a9040a1e74115420381060cc488640b38106528428e808707260e541cb834706520b7419883470652021c1c98397253e0e54059811d16da080c1c381cb149204f2194c331010e0e541c980b3068e04745b68203077a072c524852701061bd40438395070e0b8c09e854b0a9a0ca438392b0877b0cc41a38083023a1bd48a485e70106149c0d185bb16d10d263c88a66868f0cc41a3834886df051469f43498a220efc08e434781060cc48868511023a07d42938c27238219fc9b6432983462da216ed68d292d04860c481208407068c0438395142e28bc3088527144506261e582c3081902ce0c480b30f6a1f1428e81a3010e0e1c1cb835b05ba080c46381c706521564684884b19250ca666e8c8d0e424c9c1a4811f2fc22e9a16ecd050ab23362101c18901661ed43e2808707f21e3c28e8387072e0d6c19882e304060b7460a83290ab2335c293860519750ca63e28d030a4e181466842dd8652156460b8c7b1a12324c84b82dd1a050ca65ff8c7119ba323484b8cd705bb19bc4724203810e0e5c28e878f0652149c38686db0dae184465e41898f6a1f1404383f908021e3c0d18395070e0e5c1ad833105c62d5c5c78b9117261b5c38e8189118e080c5a488e50cde2e2c84b86d91679080e04383950f8a068c5c78083182a4e4ca508b3c83130f0437d82dd038e23741a393270efa2d2408f866b2fc20a7459682030416062459e83290be102ce3e28087072a0e1c0598b5701661f14043878f0a3a068c1ca839706b60dbc42788db171e2dbc5c886db223d0dbe05986390f8a068c0438395072e0d6c5c8871d068e2d24090cc1516c902ce043878f06b604841b787470dbe02cc38e911f11b2234c3f081c706921ed43e281a3010e0d6c1de8bb70aae341a1dec78f0db10d1e1de834681670dbc3a386df024202cc3e2808707f21e3c0d18083070e0cc449e8707182a588c101910d023a07140398941045632424a0c2a918d124f66478c908e8f1f140438387072e324c3e28747038e212c04383970f6a1f14684484b810e0e5c1ad872106924c9c08f97e117711d1e1b781210f8a021c3c781a3072e231c5928d048db30ca4386436f8f8a021c28e839719b61f1428e8087070e323409087c50a3a068c66c80870f1e0d6c19486d706de447a090c6390f8a14740908bfe8c7352840414121810e0e1c1cb835b0241155e993811f2fc104863da87c50f1e2fa42ab811f02425f845cb455798324c9c390884f11b64c9460b40b38f6a1f14043878f0a3a0e4c1ca8387072e0d6c2d88557168e311c0e5811f1862317c63080b327224c9a059c6df0165155e19880870726020c88681f5072a02d2295d4c50bd9148e77f8515a02e092c7eb41a3810614ac0438331221a068c08e447d8086457c273965487ef055cb7941a383ea528438182e319ee43d2046c253202d022676c81511e31020e0d18523034637fc04383930662020c1fb811d0a2a08d4290894681070cc408e884b010e0e541c981a31bfe2b2437b808d01120e1c1cb835b06620b8c28a8cc50a3a14843a389410106135407184f9023e440c236813d079a066c89d840d0f1e155c5158a19146228bc36c863908f9155e49e8b2f197e18e42ab8ad68a2b012428a484b811a02244258967171a405a4b3c0870726068c2908cbe9097021c1ca8393034637fc564808d1dfd20be85288068e2f111c75341db8e2e41b20d1cd63011a021c1c9839506622d7c08e8f9316da29cc78c85cd17fa021c1ca8393066204745b6808d1ac629cc7c98f19105e303c1c3839703464f242888a4503b62e145c38b830f8a3cb43c88967198a1ecc11887be83b7068c9e4814515a23b7409e854d109616340ed4a4597622cac5d981451dba2ebc09e87c50a9a212c79687911769068e52281a314552ff66058087072a0e4c198811d16da02346b18a731abe20bc04482e3079a3b9c7858bfd16c5302e0468087072a0e4c198811d1ac629cc7c98b5f14ee2db46054a73810e0e541c98397186a29ca773c087072a0e1c1988f830116007c0c94c35810e0e545af8397186a056c5184c358c72056c5154b71a20e09347724b5f9ac620bc0468089010e0e4c1ca8331023a3e4c6078b5f16db011c05a4b5f9e523c6c273815b16da2dc45af47178b9e3fda059c0b3264a1c5c61a4d63810e0e547738d63105e05945118a2b0c1628ba539ca7d1432156453940cb879a0f2c0654f8387260b8c1fb8f9f05fa1adc46790f49dcf021c1ca8ee702ae28aa773c087072e0e4c4178d63197e02340448f831dce2bca7c1c087072620bc6b18cbf0c16021c1cb8ac50c723e0a5b8c60b16e13e7e11a87469f070234044903c9dcf18e481e4d63866204744178c0e99ef0fe41904c0f86621bac17e8703010e0e4c171874706420fe4adc4bfdab721d1a5c6c253207902f624380bc96e71c2c8274b63ae863ca41268eee927b057c6b141db95d22b3420c8ac6811b021c0ed851d072e0e54520808d004a24f2524c3cd2f16022c206408d83b614440ed9673011a1c1c1dfc5272ca5023604381db011a0f3cb3983310f6a10345b182e3119e0e4c1988527077d0236043967303b614741cb839514820224198808d0dd6))) (q (ReplayFast.packedGroup 6 0x154c05182030d961afc17282e309564c8c16182bd185a0d7c3b78e150d3e191c32a89cb0ee11dbe36586bf0d421a8c3b746018aa6080c300871d857a4c8a300c63302421804352871d05b6080c2a9808b0f6e381238ec55302421b1422793648c03154c09086c50c661b3c35f86010546179a300c3030d7e080c351819d0aa6129c09086c501160c3c171838104821834300925f1b7d183662a8bcf0c063162300c2030aa6022c1878303094e0b8c1c08241061a1b2c09086a30f0e1834101855301160c3c18184a705c60e0412086bf0d46067409086c50f2e18045fc84c11899180618186bf033a5b322a9c1210aa61c742ab40839956180404147bd86061afc0ce8bdb18ee181c63a455385b6373c2a987bd00a2120409086c508b210a425184370fc3141426247bd84061a843de82db0fc240bc3e297771ac11f86390861b0fc245146e547e18d7e080c35086cf0bce0c0c351819d02421b143de8d271a1a17346ba8441157e0b1cb9a455384061a843de82db0fc2154c81787c51b7636248aa8d608aa7080c18181210d8a1afc351819d0d421b3c2f485530fc30c3c101830304821a8435f86cf0bd21a8c0ce81210d8a11645fc47bd84061b3c35f87bd1b0e155c22689f50d4217a23dec2db0406048436786cb0d7e0c3c18683030d8a1ef47028d270d421a8ca1785e71c121e1c0ce8e0d048236bc92f8bf904460b2413284c10ede1b623dec1210d8a080c36786bf061e0c0c3db819d0f7a07142f682410fc209a42e996cc8fc30c3c18187bd038a090402286bf0f6e067418686cb02421e1c362872104061a942e98abf17f25b34ad684c1059209943e28e2d0ede088c36c47bd8f6e080c3f087bd1c2a50bc6dd47e18d4243a46d947c59a521a8469847bd8e42080c09086330c361a948a2942f1a291ede39082030d461a7c694963d1c291c860908de08407080c39093228e8f0a740684721861e0c34090829c8db32fbc60d87950f3e1e84677467f8b3e54c2300caeb19f5101e2299364854711349b242039b86155c3a3945b0e8e1c84187830d02420a8c2ab86cb0d7e0c0c10184071b12343c34e82270f0e06746c6860b17c218045ef84c10f2e2f62203c721061e0c3409082a3080e089c3058a50880f080c3a3830f061a048415185570d961afc1818d331a620a2434e8787033a34dc30084c1150a2a343cb8a8e84071c840908203080e1b64699867f1a1a1b6e30d863d114a22bc85287f92176000405546d9844e015c31c8d651ad2262a203cd8b1a1e1b6469d836f9aba26e2101c747024218cc3538721061e0c3415185570d9e1b2c35f86d105ca0b8c1b781c5040601342e385e70c1659e46d2826b00aa113436d8d0f1af6089c5ee8bd717a62f54302836906ba101c5ef46db9a32089c36d436f82420dbc3db87bd0b9e36f49d886388f7b048431986bf0d9e17a41b78d6917b51ede31986bf0d9e17a46c58d0f0c364514a738d808e8f0484362460b9ad2370a300c60b0c02307c63786530bfe31aa300c6010c0a308c3298c768c1731b46108c790ca6182c63a47218242155c181830f04861c76362945a8dbf121ca37463985121284a3a45f1888a01ea203c7c10f6e2fc20c9cbe317ce0da45f841218be2376c090869b0aad048631c8d19024218e40c98dc30d5a0c0c187824305ca0b8c1138a4f14a6295416d840704d640841ae836914ae1ef453244078d9e1afc2f486df1b65064e31c81210d2e121c181830f04861b3c35f8193080e51bc2f48dad1a3e1b7e2e78a5c880f407436586bf061a0c0c17282e3080e1dbc6f4873f034658b20c9c3030d7e0674243830f04861b2c18682e30dbe51bc203876f0326089c5318a5314ae29941ba879f20511b7e36786bf06de17a45318a5d0c1648442268a58832734dc0c98d228c734ee40904553a4222b8453b8ae5058e181c1e141218aae1a6c6e186970242086cb788de507e60adc937883482431a4c34b86391bb60c3c18683030622154c02495bd2dc23794b0f81208aa736ac34986391bb61afc36785e919861a6c11085528783120c1e046398d2e18e468c8de51a920fcc60e46dba8ea0ac423192cf106919fe2e385cf0b9a345433f8d268db3171c2e785cd1ae2360433fc0512bad18e634d8dc28be31a4c2abc2db1b9d154e908827717910f0e5318a5f0bfe29721e0c45f077f16bc262436f844e364a101c04d2bad068e54d835d1551064e1f4962c824345246eb40f98fee04e445684df2c16190a059c3c301f217c2041cca10f3e3382032d67308ae020c101806503ea07b40494087971e2cf43088b66810b404c1298efa80cb0cc40438203010607d40f6819302420fe405981a3072a0e1c1cb82e3004a021403080632e121c1c0328aa28327021c1c9839516d904e601f8903084104860908087040618e4059808307260e541c383971592064c1e683cf06de009409c81cb0afa142c2c2436f83ea469a0c9c3310652021c1ca839304062b24090808303ea18e405985c7070e0e5c20680652e1200947f895530882148422e857d07ee154c0ab8f2d1e4216b4021956880cb072c2be8521012601940ab836e82430cc40438203010607d431c80b3072a0e1c090850b0a420ca40498ff1032601946628b26877b286c59c8a18868f2decbef8b8e84572df459b861116c1048619880870c72) (q (ReplayFast.packedGroup 6 0x111c9a44a4586762912165c33505961eca63cc15b1e1531de0ab815b1e251f7e1e683cb01a11ee61e582bf08191d2e3dc8a5e85df1d2c3ef82ee98eb47e42ca4435886a11fa162c335058a1012638d4910cc10dce373837298df11744d04c6da75602b2635c06f087d31a60ab8edc98cb055c0a28ed898c71c1c10a831e907f20fcabe4c5b8d1208543464c5984ca514a62ac03d04aa02aa626c48b0851235624d88d5096d312622c848126ad311e3af848f0d3e098cb6f8665253e178490384eb2605310e1f3815d21a930ee1258efa986b404c144903094972dc45258f0085f317b417c4b3b967621fc1288ef696e3292c5b84bd380963eda5e8cbd317a129161058a44986700fca0d4c2d84da371a613c5c72d21308e24d8c329843339c674879f1945307e22b85f728b1305e9a19482982b19f43e54c0fa686506a46cc4df11b1302e852861b1086004485d4769aada1da4275875897fb1c24383843697d3544cab84be7890a20225f1c4852cd92f861258d2a97bf21d41238e0097bb33bc678879f19512f6e34a931c97b30c24182819a97af192c32d847e97ab0c14184812d032d2f4e5e98c3d0f2230ea5e9c7990f2a318a5e8cc67187e1e7c63242dd8ed60b720fec32d066a07f25e7c53b0e7a48825e5d7a522692efe37882fa97731124928488382d609944b746b3848e46da358c03f0ed6525c32f824724151abe35988c70e1a1abc35888828d672374150877d0d6613f2234c53b093a11a25dbc481084d2ece22189009763139c208855d110e222c421885f0c3246dc8af4ba7938621a4980855e972f14ec5394845882221125c8c01b057a437a4cac73d132a5f225c7c59b0a764fc25c6d0c910f225d25c5c22d05a92e1e26f94e0970b186c96646db84a61b6a5bec7f12be92dbe2ca827f0ef21a325b3c24d20212d8611392d496bf51e40c5854301ae4d043fe4b4989ae510a59ed519267d2ce622691ea965f1a5c89e4677893e0a243bd8676965755d40cb4b27890a42f2038c0710bf610ea592c4430fad2b86256856a95a3015c9c587fb217522ae29d918b0e7a167497388aa9553019c22b90ae88fb0bac23e456b8ae215ac2bb89f69547189c34a8d0a9183128c8a288c1048e17cc98d909c951f120466185bb2e092a369ae80cc94ef4eec8494a73813a59622b9c57329e9297e19c819c94a30f3c8944a4987ae4652522c3d72b69248e1d18922943715c42db46eb8dd652724e5c12d06a10436375833305f903f608693a280cb03f40324967af7624a4332494788924c2a4a0c4df2e5524f64ed95c722dd240e0b8943291b721c46e5472190e21c8246cc5c7027121c62ab845310e204842238ac0915f53743f7487185ca346242ac4870f89213e243884b82421f12337c66f27011f1625196f88f6f186c250887085cb0b942ab466f82421afc181941503390b9622f82e50cd6048436286cf0d7e080c3db85ed060619bc09094148e43080c6e542e585b60b943de83111b86022c186819b0e411ef69dc8d5485cb0b6c1728dce8f6f080c6e19701046a0124ade42e58622370c045830d0336080c09082e51b021e1e0c38a4685cb117c188808b061a066c09082e505d2591c0a087871b1655246d3478785d20b94188808b061a066c09096470282029ca7184831bae5eac0af876f82ea2852390c12105ca0ba4b4e845f2c8e05043908d6528a6350c9764721aefe3522337c19d10a918362f996268c1714ec2cd91ac8c03429c9e545e9a14a51e22a9c51f0a321f42232d57f28e50e0622c90b885cf1decb69420385b6080a16fc14102e90b0693c97cf08c9080e09094871b9d0726243967c82430b0416d8dcf0d261b14a2d8121048e0b0410181c913225bf41c08dcb014e4dbc187830305c6090c68c81f9088e171c327922502860b7a160c2031b86072409082531bb50726187830d06060c440e482e72dc2155c0908203048e0c3c181945304860b046d543818406370a173c1c90aae048412382031b563524a29925a83930b6c17381c91b9d0b9e10181212642370a0e4c30305ce1a74186869304060484123830f053a1b140e2823d05ca0b8c20683a90c9e07241c0860a83930b8c3de81c9039a2f4a1c0c2e70d261b141018303061e071411e86bf0d3a0674186829d28aa347c1e142e79bb6080c090824d1b85080e1018d490242155c3508da30aae1a846ed85570d461a8436586bf05ce1db417385570d4204841238dab2dba0b0416585570ede048412382e505c60e9c2ba85570d361b2c18186bf0d46067418687870622047468c8de5022a598450942e78406155c3508121048e0b941718dab05820b2c1d48d4904b63722160c6cf0d7e0b9c17181f703f201442f342038aae0c0c35f86a3033a1a6c36286a10242091c367830f28a650bc12085e908a62fe2090c60105823854101855302421edc16d902104ce028c186831105c612ac46583810c9e191432882df08fe04bc0cb41218582180416d82031c2a1a7c70e83030d7e067418686cb02421e1c36287b72042099c2a9808b0f8a1c8418782411b66088c5e58bd1179e19bc3cc8bbf05862f0a160c6010aa6080c09086cf0d961afc18683030d421a8c25386c51c5a1e1c0ce806d26460a8c21d82c1057a179c220884b0c1a17fcb66484b9886316c62c84c10f2e31223dbc35b0c02) (ReplayFast.packedGroup 6 0x40ba044c157011131de37784f8986b30d47ad4c4b85b638125ffc307211d0b2e165833503121a3a5f7c5ab0b5a41925d3c187245d1ee619a87b896cb4a6c83d4b498dee0bfa4cec707062e0c6c382899c91ab16a446a4ad1844e2b424ecc6ed0bcd1f9611184470fc927561289014924b0c2449241519db6054479047c388de5c7a393c48909e24f8238fd23713a51a2603384572469192e3c192be8ab70ba4070944281d70c1c17d9446810f03ac3b08087009a193c0f7c43502fa28b2075c0eb0c96196c327966c81d7192c043804d0062178c39b868901d641ac83887c31e3d03ae2f1804d010e00c439b80eb1e2e41942ce872681d707bc22080eb10ea586a075c7370c9e197432d85e3009a07d404381ef088203ac02487f11386156c74f815721c5156e39b8165262d03ae78c84970a7616844ba8c8513aa276443a89c3174e03ac2ad468983de1104043804d00621cdc2e3841f10be21dc5a486892c363c8429d859d0e3d1a2679386891e592d260f784410b8e50ea325c0870c9616da38fc4e7282d192e22981ee886b056463b41ef96ca01342f1871f086a192c6a781ee8c97012402684471a1a07ba21ac71f16ca012421a84471a3207ba21ac71f086a16640438031003a178c325865b0e6e07bcbd38e070a72503238fcb65169210d42cc80870092013401885e30e6e171c5f78727088e1c7c7534bef9c76111c78b47278e4e41925b2c64f15812d26024804d0062178c32785c716ca53b439b8b49088655825b2c4350b32021c02480310bc6171c5f78b651d3d2fbe32794ec9783139c9ad915e83df007400d864b0cb65e9c25181ee8e4f14eca06471f82ca139c29d87ac8d13139c29d859b282d10d621a82db0d1210d438f864f0e4e11242cd8cc08e4f1c7c21a8049009a00c42f187370e4e110c5a4ce390f8705943054727886a1c7c024804d0062178c2e387272a6e4c2c71c944f10e91c9e72092171d451c7e21a8087009200c42f1864f0b8e1c7c3938e9f2a6e3ac2393c4491982112424b84af2a9e1f0a38fc43505b61a2638f864b0c9e1a2438387268d1312a43444727803a192c32d8cbb22a21c9ca214435886a021c32d864f2cda40d23d6d34d22bd10d6327859f15b10b4600d801f09fe1374239843883df2d2421c40878c9e196c16887ad03de2f045b48bef0e0e0134325843523c2021c16d81571aa910d600e85770ada10d42964bef8946130a5e0c7ad05a21d543af85db0e060914181833f288624e427f852e8f5b1d543af801f0aca15bc3d68703048a143c18184dd28851eb632781ef05a216bc2ba85990ed60134018801f0bc6171c04387ad221231945b2c4432ad11ebe2b2857524591eb62ba85650ed648b225dc7030a590d56814824f20390b46024801d0bb6178c325865b0cba1bb432785c70f5a0b44255847f1c0644e2168c65b0c96178c00e804906aa11cc8a885db05a2007c2e3864f0dda19743d6875509762f04a2144bb862e5a5a1aac5c70c9e1bb432e865b0c96178c00e80490f5a006c2ed847f1692238489c42d18bc60d54327865d03de0b44026876b2022171c2208ef72026058c9124355803e171c32786ed0cba192c2f1804d00921eb425d875f0ed61c7c0f782a706aa1524916857508162d9481487af1926390a1aac01f0b8e193c376865d0c96178c02487ad09761d542ed8355062e510c89c8bc1927247ca25dc7550bb61bb4381851f288644e428984dc86ab1dac3aa8355054e1d7c20584ba8f5f093c53c44bb8ed6197432585c70c9e1bb42f1801d009a01240fa87ad08821d543af871f03de00c400f87af20522d942b285730aea15bc24a84bb0a1a408426e9443145a553c0ab8d5296cb2d945e082af195a328c3cb8cb09783317461c87a318952d966558bee8f5f1ebc1278f051c660fa41138bec8f5f1ebc7458c31044e2f041ae8bc28f5f0fa461c47ad88821eb4390471f8bc6192c32e86ed0c9e171c648871f088201243d78d2717fe1c823d7c04910e21eb65ff8d188e3f324422087230e0a07d402481ef009a00c400e801b0bb6178c325865b0cba1bb432785c728862d948a884730a961eb48948a5122721b8c1ed83d911be1dc41d3814303de197432782cf088201242f187af19423a046498f670e3e3eb2650c049009a178c71c8ca11e0d1ebe018801d0c96196c32e864f0b8e48943d7841f10c2432427392028f5f01240268e3d19423c2a3d6c7370ec21d7c3d687af02f63b5c84a835f197a3ed482f8f111d2e1c7c3058f7127a2408265eced7244a3be25b2c7230e0a013400f973f12524c143c691c30ec21d7cb1c8c8d02f63b5c5b24c9183de176c3278cc50f5a1ebc3d58c91197a4712648ccc50f5a012402685e30c96196c32e864f0b8e4df465f82db1aaa38146948871088e324265fc65b0e461c140f785db0c9e32fa662c7230e0a07bc2ed865b0c9e1e241868cbfa8861c8c65d973f12521e3465ecc8d16d132ee00e801b095210e426b921a99573064b9e879b0a4a300a650c64f044e07bc5304c93844e29825ffc073054e1b44181830f24b6090c6498d4f044e2f349b7949709f2356c2738bfe9927372c648d20926de525cb584b498e121c9c5a44c8d86261e042fe423184a618e4144800121ad018e64682390462018c9e74c8f9a5a25e2646c04b08ba43d263dc03509ce)))) (q (q (ReplayFast.packedGroup 6 0xbb45a6c15916995616be58d98aaff061cb96557da2c62882abbc0471a61170e2e1854f09ae57ca909c03f29061fcc42f92129c0b457c4468e04aadf1dcc7c052138ba6108427390348f5b139c3d650db807e126c22190db2426553a84ac523212955a6af9831ea1b700fc86d4cd98886126c01f8cd8a1e3166c29d90f125f9554e228919f22b601c48594d0fa32a541c2e382471a1d54ee104823c9b5309b46d45539891e1524861553782b63a9aa8bc5a52a71544e24782ff0dee1d942c050bf82da123c05d4caba17e32aaa7bc271292d34ce1868d3291b3123c32f88d90af153d68a4902aa9c309cca8354d9891e1dac9b788d90cbd472e2e391caa98b138c27488a2a9870fcc2d581b6a97f167479352219bd24882a4ec24b1fa932d6064947499672f441578cb32e7632d2a4cd035253640aa2e1c54f0b86136c0175475acbe153c35e85ec9c634fc41108e308047008c0cc912d26395146b2f847ea89f5d8c3454b018e4a2c043b8544ba5363d2aa1ec0a5250211fa737c22114c125962da896494ab39bc8084a538bbe197417f8a6514a60da452a54358b8600bc26d80e2a7ff4ffc7415417a02a50261248fd4a7ff089c1118fe2a7e3089c2aa53e39e0e30ec77553279e464c9c79353e1a67e3a120aac1551cb94f5e1298e7ca7934f2473e53d1891e189ca8384ad2ec2430a9e7c62b12714ed69da9496a793093c73f53c5934e40429dfc34d0e694eee2768428a763156c8f653abae82437a9d4c15712b94e8e127902698db093c0ae8c6ca7271c2c7b05391a2c64df62058ab2a6df123ca9d536da8864d761369688a6b7181c3d44225844a0fb415b534984da4c9a9a3d1eb0a3247228cac48f0d224652845c01f27ad0b662568c3b056209fc16c908aa68749fc2135341a2923bea96fcf2b25be3c7299ccf0b22923c1a993c6912811075e2d881d697c300f45f05325a2923444b918e58a64305a47eb531b803e48b2986c2551eb14c0627d96849f07189c7c152e7a6d64c3296fd1491c814b7613e8a78a5ab007c94e52d189265ef286cc53b0b36436497e52cf81163d7a964d1cf1e954b062488858a4f318b449c526f8e16404a932c62d0ed1497e7a395471edd2dce5b98f6ca4b733bc72652519ce2173c7505221808e124ca5b921182ee02da907d0e92079482e41d85a310f612e2901c24d049240928fec4db21c147ee110947aa3f31c2c72451e18f822fe28ead0e91cd5449e3a29649224d47461ed92bea36f00e46cc51958c4e47528c1c9e12b652d9e1238c7d16cd34ee2488d3a90a31d7c6658850a2c7435480e83eb202144de4dd89c5254e514289ac79515e144ce2d8875f092209a434f929f0cca332c88fd2f70af10b1606582c4a22b1dac138971b02e200c4b5242d982fe0b62883c32d05ed440e3a285a928e221d44e1894f22c52db6132816b16d92a360308a8c9ea33d446cb8ff88b171d14027848d209210ac26f85c7226e162a87ac16b22dd27063a289c080f3045403c50d7803e4b0286ac3e72eb942f64119448a173011c96e50a78886474284ac03f088634aa847c69504ce1d5c98e4ff187b635c27efc0df28853e7e2ad81409f270d149164f8384e6198a773d44b2d9d33662e9954e8af7560c66c8751127215ea716c289263d38762738e158086110c99e4e0589ce15726ffd2df12e936ce2e782211b6536dea2684ad254e018402391d9019e43a40cb8309020236da6f4d1d90926430c097921e86af1ccc1ab455f8a76166c2af4de189b6510a6e5c26518f9372601b87e48cdb166c3364dc7847e29826dfc6912e4536f61f482b69b77383c26f849312de199c0a196da9b67190c0038375056d2c0635e854e8a6b14dc6d6853485fb1bdc19782fc95fb460c881418b8316127c0aa922e83432bf40d481a503422c026d7c0a50a9a27726d6c6f3222936aea7d945b1986116ca93850b2839369e2e394e68b4f110c2d34af38f2a1e6457940f5830e5cc2078c0f5000a03c26d1d2df291936560ab8d938b4646fa6c3d2d119792a962a494f6842f2a9451683671531084e1098217005d35ee18980710f1935c6894977d0f1135a6ae08ae28dcf1b9c27a943c9acb120422c9772982b30543e8460d80da4c8c255827f0c1a10fa6b1c45127d135862518481089a10e4b8a84369a87114c9f44d3f81460a7a5b3c25716cd34ee0b8947e974f057c5d344bb8e1212ea69bc20b0d1534ce1818871054e1012698c16b2409349e181830d1a4d34b618583170819246e48d868c9a4f21c4153840c9a471c0cb644d1f86160c5c2024d159b2a3c0a687c03f24c933368128fdf199a4efa686c7030e0a1f22683d01505123d72682c30927fd340e195870c951b2a3486f4cff806a5362453c041114d33ee133949892ff124c4bf4cf780ce33fa677c08b1cfd338624297b899bb00fc20f4c1f8952307a5e9c4a32cb91d2e372874a88b7116c5e947b58f6a2942038c4a900e10dde229837699b7590cb1f4cd988da55da66bc5452add229e12a88a6931b00ec4c64cc589125c9a660c15b267132fe01a9516997b1264adf44b1888612c22a0c49d0a81273e01b89ce93d705144f54cbba7ea5612656c479268d10963798424995709249d44ca1827e072a648c03d1845147e28f85788e471b94391876c990b0f2cb404c119df6304480f4085810a) (q (ReplayFast.packedGroup 6 0x31b609282d918d926863e582fd024a4524a9c82d901163ee48258ff5028e060c01e824b044202bc3fb87ef107620b48519579249641ac00a917923290bf63e589a105fa0b6490997931ffd30a661487f493430bf43e582d9024a022c7f19053113b174c90b47cb85b23bf217ec2d905fa1f2c44e8fff1f2e3fd429e979909be5e4244ec2fd113a092c01e87cb05b2072c05787ef0fea428c864950113e6137cbcc92891f7122763e582d9024a022c8298faf2096122c8a384df24d91f2e16c81250c4e12b444e902a85fb049470182d900c2022c25680a30c4e35547908f170916451c4e884512b8247dc6b1850b0b0613b4282927f00e2268476d87250e661cb411e82fd066a052c2cf817507561f2c8b18b5898db022c80a42d9824a022c16c8db724410b6616c81250c4e37bc76a8443212a54e4768803f092e168c8df8c6d298e33f2768d5391daa110c9d68ed0a12b0b640928ed5011647ec2218b7d092e42528fdc44319823bba76ad3511fa52df65be93609bdf022c7e742d9824a0b64655c04725410b6616c963f195522d627986270d2222d42d8819700c223b446f926124e21c3c29b4b2b96560332655c2d9024a32ac584899a9957022c9a8901285b332ac09282d90886570c6f7885f10ee216c43680610116596476a4cab824a0b64655920b2292168c24b8ed900c2115c8fd8970a4173c6476e84970b46358c8fdc4fb102d32ae2a88cab1df53d3626f90f09bdf01142e98443044218542f9845726c932ae245914709be072c87842d991120494030808b095a189c44e901305b220e6aa6948285b354e480982210c4e3c642d484970a764bf443d8873107621b416c86911e3e30ecabc4821aa32520a092c8212e06049405096f5008e12a4033845728b225c4a5285c121c104960928f5d024a208441c97031dfa55247d1483990420494a7a48219042011c9ac806708ae5352410c125206a208409284a919563bb47a6803f107132ae0ad88210ba6268e29d859f1c092086092862713460284249935927724d048a8904b1fea3ddc8328539044220847dc8181029632ac810970b20d637bc4f494c29957052c0c0849f0b3e304e4da95b290434d6482595772042058412483e7030e167c0db882110760ada4d1c1252b8e3c5c7bb8ff520ca12a401e8839a5de20e43f7489d814a019c2459625182647da44cccab22bd04964d19359008e049444c91fb2e065c6c2218fb511123ccc7a484970b4622728fdc125113247ea44ec183113947ee2218417092e5794a258f4e9f6b110cad88f46936b206c40c8813214a4dd244ed3f32b49226624d81250c4e268c24980a122a214e403393d310e621b4a1a487988ae25c241cc45729b904964d1804726b2049441c97032e36452479d8f711e963d9c12485a303060884a1896052b4920e602393590926028416d806726823d2c7bc8f67044221e479d88391ee209c47da48398b5251ec41c881f2b6521e69ac8f672aee3dc4a3d89b525f904964d188790c4e124c05091512292011cb8d97030a724d640338125088225c427d91fb1132168c9e6889d104656cc80f489991324f344368832a3f7126c9498fac824b189c24980a122a24524023971b2e06126c29c91fb24160604418887510e6204c85292d9001a04940a4901ea417482c44c51fba2924d64809487993460b6c9a084930142011c033887904e255dc7dac62722a212a465a86670e4a170a44ccf9523f63ed243cc9a305b64d0431384930142454429c935900ce588c220897109f6126c9e68899112e20ec43c965528e2417c8fd8ff6acab4bf482656239346124c418887310da189c05091510a72019ca1ac45712e213ec9e6c49b030e168c2c853418c4e124c05091510952304c31384930142454402384a900ce114479bc97100e21404a1a4c1393a211445fe92809347304cb8189a32682588c9e68aa30886595479b8f32a79b5c0c9e65659892e168c4189591088213ec4b853cd8886595479993cd1e715956221814727da489468787f10ba6593e43a9627ac363d52b11d3411346589a9a0d3411346304cb8195c71e963cec01e9510a9ab01c485a50db891e189c86d54c7807e34acaa782472e5d436e3b590daa45f16c466d49a398265c0c4d181950886061c22b8a3e9347304cb8181952682126c24780670c4e5354a63844112e213ec4d18aa3245e3e54949c5a3102d48be24d803d2c4606040a388f1245e02a48a8800d0fde14e49495623807a3eb42d195bf8496308a4d1cc1326825c0ca6a94c7088256fc4d18f95028e351c05655bf89361fbc3fa87f1103e21d4adf9623028e235ab11d70305b63ed47de81870b461a443af85b12ab20f7c66d54c789365c0cb278be1298e2a8c7d697452c45593e24d8f95030e588e41881471b39531eb8194c71345315643a8830934700f462a89a3015153568a48c12a6834d04609d4d51826593c01f95572c463d3ab27cc1329aa589e4448ebca9ab304cae38f5a9827304ca6a95432c4d59260ab8d9cac7f110cb16c03f2b5d4f360ae93ccac4f222477756238ba658662218d98a9ab304c254845708862de4a6a4c13ab8e40b422b84a918254c1e97793070fde1104a6e560b8b8210fab03c0452beb110ca99d533214d571e033845712e2122c8a3850b233d5706245943d13a156f65ec949eab5b) (ReplayFast.packedGroup 6 0x8fc01093ff05fa1acc0109035149e189c25488f323ee14e447a803d004218cc33580ab0fee1fbc41690a52a2a298434886530cae297453285cb202a266c60e83b71eba374481d8a7327960a0439c83ef0c4a063418042fd8316008435985ef05f91ace12590148bdf062c010901500da12a42f746b180420554815418b8042062c77e44ef80423bf20c5c021024a062c7414423889e13ba0c5c02102aa00f42548423048e095481086b10c4e1a549c682a70e4240ac24591bd287a3e8c81a8f5d00ae062a358c69509520a5447492bf07b6558c5ed848b2055108e010815520560a9c39086950846110427788b502f610d451644ef891612a4313938d014a50f48fb865f0856109c00d86ef087617dc6f94423807a02ac3f987e704460d8608a807e82ab008477e815505fb04940108e8282ab055401091a910ca1fe4a41901482ab008497491551eb900860108ee500420494735802102aa5c0c25481250c4e0bf411f84ef06c214ac123844905b6125c25a887510e61fc485290e302861ac47d796890d66089c4d388f314b23d2c6b984228d673e44a3c8f468d63093c0a98f9086c31124019848f05b6380c86183610d2214ac123883d0ed62fa47e94361891e430c2a285471c060b6c33586b124fe38a412393b506c11ac62478627241513be092815500420bf411f84492e06189c27786b10d2214ac12386b30ed6436c700964e8d673ebc1278fce8d63112424786b11f5e324c7c88f4702a625d4359922489df112401982db0c4e13bc348895f0a56091c6f3968892bf00cc295883d86aa125c2d087cb82ae46fa295c449006638a2277c0a31c0612a424786270d623e0c2e38cdd10ca1fe49db82470cca4f442fb91e285fb12a424782db0c4e1a54551938d0f96257c123950717b646f43b287551a8e176493f82fd227213bc014801d0a561374218883d2935257e25486270d2a4e3416d92e913721fbc3f890a510ea257c4db88eb04fe1a2c2fb82fd003a24b24dbc44905b6586c6df8f5492bf1f2c97497031e9651e47ca47cba5d22a8c34a84492e0612a42478627082e1f2c1238bdb237a1d942e385ed19ba48942dd885b0d16429413f88eb1e66054c7a447cba5d22a8c2249703137225d43f88f331e9221d40a98d0f2c4d17160c3815d2a2d15a61f485a1136d0bf6254848f0c4e486c8f285df2271008601087cb007a0554010812505fa257c6bc84430b8a1dac7408569092e5c0c16d80ab0fe221d475a8691096e1684734950b1cb13ad6254844117fa123c313865f0bbe1764731d139121a5bd22e2d7030b8935e625482fd02aa5c0c66cc44127d231b6036850116552f86329872692bf0554b818021024a2a8c97485c5ad4600f405587ef1c923ad446b8e5c85fb008409282fd007a125c6958569849639f217ec2fd007a0554b818021024a2a8c2b496a3092e12a43138695271a2a8cb8182db0156257c3f785a10b8a2f849928eb511ad2f866df8e688b8b393c73193fb1d2d15a6551803d19b2429c7228e4d10ca1fe4aea42fd82aa008424781251c06430c97485470a8a58b424b82db17c23a3493f9195203a16849d440218892125c0aa970305fa00dc09288890042171411f93f114b2113c2b445c5804222240aa82fd0952189c34a938d092e5c0c01b82db044615a46df85c52c3621dc3f38c6c8b8b3b3cbd18ee28ad33b14bd18ed88043222417e8d7902aa123c86185450a8e0b6c9748e03014612a4313824727c649fc5f491e30ad217dc9ed80210b8935e60aa8e0305b6123c86185470a8a482409282fd11124ba49f8823f1e0e208478f961b161321ec41d8b09056120863488a6085fb05540929179242608fc22484970952123c16d86271042088c90682fd11e6091cb50847f0ed6536c7b38d7917d1484e0aa91790892125c24790c305b6380c41082fd241a091cb50876b17d2404a906c0371a55482e32f876b1f07123c7c15209a4fe1c9a8bcd2e908922a8ca6d8497006e4c346954155824a0554735815522f23f5a8f4c44919f945e60aa90b71dc919b6224866c9f5f4f147a44a87888a476a4bac057088a00cc9048a8723d1055609281551d0a536c4ba8821092e0bf4111844902aa04947d7823f19fa41327d7c15525d23d7a410c4492c5905564ba812522f205544108e7c8c1700f4adf4155a2f225d401e84a905b604943138695271a3ebc2cd95f51d02122c64882470cc64c74a1e873702aa182a7d7d1791f5e049472451fb89364c1a8e3c8af25dd45e64ba90b78892425624b866c9f5f25d40928faf25d24c8c13f899b1cf93ebe111844912ea0494974823f19fa1124991827f1336476c809497592ea3bfa76ac48b287a15348e34ed189f6163a6f7c5b714b525d64ba81250f96112411192e9047e581c67e8efa97f701b4254936517f636de34090de99fb113c52c49758f9611243e5897510ee1f9c01b822318db4e2c75f4ba782ce5a4a4d0c49b214a21b45b7939a916b122c25486270d2a4e34133908f237a49fc2ec85df09da0b4429547cb824a38ca17ec44917c10b6602b8ba6824b049465582d9024a0bf4a9c87cb134200fc45a978f1f2d22d63e58c6d1342049417e82d929061fbc85187f7105a20ec12580a32dea1514a9c8e0300c212b4110920d2af242dc220801512e201c4a1c962b1b3e3f145a185011169))) (q (ReplayFast.packedGroup 6 0x3d722e1c35d0ad201b4010804f0142124c359456980420284249921b06ba073409280c327fe08fc65a8a5d0ba640aa1f7d16308162cca1aec0c306ba0fbc0e68dcf0c4e12a4010899d0142124c4af921a87df07341ae83c3a05637247ae435d80420284249921b0a9615340e6806d1c060d746d2844f2e490d76a4c84472055030e0e68fd50042028424984a904d22f6c39291bd24360fbc01082a70e424ba42498269237a2f6c37684a90c4e1a549c680a1243637cc94085f70d160d7402b827f093e030c3ff87e70786110421d801b250d0f0e02b90c486bb07347bb97951f01073601081cd0c4e5544092835d078609c463e96890062013c2e38569092e557473845698892125caa793ad1f290f0e1ae81251cd60d7401081cd07865bdc7e943c3892e189caa882db076e11247e7803927a6553c43e85c7104646547e88f8f1fba1684ad9435d8042073448185c30042073409282db076e0f0c11f8e7f04421f94530869106ba088412488890ad23a922e1c021039a049416d83b71cfa0f0e01081cd12060f0a211c507087d0f0e092802105b607341db823f0786112411180210c4e0734aa882db076e00dc3f285ef0846170c80f8a610d2217c49c587e30bd23e822f8c5691efd17be2248223006e17bc2f847e580425bdc0e645f19ece5d1424d8c248bdf00dc3f28f568787112401081cd2dee00840e6806d024a0b6c1db823f0952088c21190130b86324c86f8a4f14b2194c34083c30a2610fa2e1c249203d108e01b95ae876f0284249921b0952189c34a826917b64e34a8391e30bee5d820e6c021076e073409285c3084639d4723849b296e013c70e8e708b4f056c70244238b86073401083b72e16049421194b70062013c2d397b51e9e17c47fb45a7889217bc475885f10ee169c25a849b1ea917be4758449239d108e16d84228b87073401083b7024a170c73a815b21e2139c2f78e708b8700841db92e9039a5c2c092844910425ed42e1900a91eb1d9c333482180420edcb8585b7039a16a422492e9024a08fc70184a904e2189c25c88751042089c47a48e58f22239247ac5a914b5208642e89c305b6124c8e7923f1fc23e44a1e8dba8e671ccc1a9462580722d821dbc3b7039a049473543b791ea00844ed81cd1fae189c254802104d225d44ce8125047e091c47a81cd08920edc410862525f92086050849324360b6c4af4625844e21ec439883b214a1894a3c8f8e8c4b20843124975804223d42cd826908920edc1138247161226fa4afd28123350ede8088167171e137c1db48f5839a3f5c0e6880f1fa523ae7f08f4b107b00d45b046259e8e3d247aa82271b790c063128020839b049401083012e160734b4d883d2c62189474f483d824a008418081cd0c4a581c74046b1822a015c94141cd80420c040e68625809e52da2f7c44f00da013c69880a109261ac490d41cd80420c0416d8423024a0734bd985a30abf11242af89be839b0084180970b024a16dcb85859b05b6108c05084932436189c11f85ef044618940e68cb502d6056c59b41cd84e22f1c2498667180207345f293f917d60fcc8194625a03a11242e1d61b0abf04549f544238142124c90d84a92e1609c43138695211e46f45ed938d2ec21d9c2fb85ed1be61b4c02784d30b8610cc824435d88863a02180c02109260d74180804f24210d7616d8021060218942114301824a0c041ae883d024a0c0411f835d1042157a430c06d10c122d6110901c90c34d94286843e8abf5a6c20585b70abd20f6bda82212c0e3a3239cc4431d191bbe0bb80ba831b06345f546b3a436113c358c4a91e6d172e22793e88b8712a42e1435d86ba1a440928301047e172a1aec125060208fc1ae462593b6194c8cd45ef888a00dca9945cb8b6e102c11185a30abf458c5f544ef82ce37b21aec22314c10c0601081250602028425486270d2a4e34249826924364a7c392866306ba51d40508493243612a434a8269253e1c942a784d3076d0d76249866305b650f474086630b8e0114b0c4301804248640a180210142124c90d84a90c4e1a54134929f0e4a198c37692e90e6e0c041ae83ef8a9e134c65a83b7889e41221aec627271a0b6ca1e8df30b761a2c13f835d09362c4a1aecf7908922e342af4301814212a43138695092609a490d929f0e4a198c20b94750926189c34a82690cc6171c01b8445083e216c85282db014212a49c6921b253e1bb49748df30b761a2c13f830111d63d7a180c037088a107c43090c90e6e157a0a9c3db124100860a980211fa90bf66f9921a831729ac536835d14dd054e277818b004204940a98aa30ed64ffc11f86b1076e23ccb7a82fd049637c41f742fd954612a4313899d1b9e23ccb7a85450a8e1dac532803d2e060c0493f919502ae293c0578a170fde0e642b382fd14ae1e8452d43ef848e26445f443b78042062c3588dcf091e430c2a285471c064822180cd9f24110bf646b8f8682ab5c0c6cf8da12411054e010818b2e0605547d1902104aa00f40a980af0fde235c7ae41558042408412a818b024a055497493ff024a4ba411f848f218615142a38e0305fa048490442fda5d209cc5e641558042408412a803d03165c0c0aa81251d3a3ee411192e92096534c3fb883b1b7a5384835418b831613ba0c6cc070f2a30220c5c12500423a0c35881250316) (q (ReplayFast.packedGroup 6 0xe2c3d8c1cb14590ede2db83b7167e154e5b28ad88683124c06e8021018609b459a8a970cc212a4313938d08da0ec41d48175069604b41a788cb28860d8c371834100de154c27f8b1309b9154e2a991f28683261c3d8834109fe147426e43b7876e2b62344caed15e21e4457744cf82862b641f7c3ef0d110d1e87c8b5e85433a3c223904a81bb0084061826d0cc212a4313938d092611c41538721054208cc0e684cf045a01bc06e80df020a05d4a2180cd075e0ec4397891a85430a9c3908021018609b433084a90c4e4e3424582a1068e463436484d12be60b5c1fe8401177e16dc36e844115b22d941dbcaf10f262bba1a3c021018609b459a84a905420a9c39086610bc2171c313938d0916124c0e08bc308820b5c1fe840114be16dc5ee8bc7076e072c1a384f697bb12a49c682a70e422f74af995b50a612f76254938d021610c4b474bc782ea0e2cb1c4bc380e212a401080c304da0a8415387210c4e4e34a038bbf80de4ab418f4b8f8b4640ea061c02121d2030a5b2c5a316ca41aa5c6c4a900ce2384024917f005e378490d4b77a92219a207ed2710952019c4708049012a25c40ee80fd2b7104a60248405139204a21afc35f204129b6254806711c202948bf82fc91f323dc4ab88f3055223e2535d491122113de27b86b286d329f4535836914d92d7e359850709ed2cfe28386b286fb2a541be8ac48aa7154c66d4b37956644d45774a99953203945064b35803e56a2599c8cd066a1c5a589c51912e12c263c88cea85fb029417e489989520334aba889895e7019c22b80910a2e33da517ca21145e1e645194ae195c22aca345c68b20412b86576879915e11e7e4b495f30a2601c20f7caef15da1e7c55940c3818607bc205843502fa55f2561c067004201248d3418b86e2062a55acc8b19020da465741ef8d2207ba54fc01f2b992a5e6bb82db1896355469497751c212a4601f91ac94b717bc8104a5389724082513c4d709a614c2512d4a5005d287e25487292b452876815903523b612ca4cec5071d5a41aa48bd0e511ee245c4ce49bfaabe2bccb438ab4869329941a48a62936f306c67a8c04933b0d547824991807e378a4bacac30f222b1a46fc19111bd257e5ee8ca719da1e5465248e18e122382493c4a91c062672475c5b71bde2abc1578a74913304842549323019e1a04ab54821acc2557a3f2caaf150a0aac53a437186e20d949ea437195220dc454f4423919a35a4530437580da108c9b2436398b60a6c34641a3aa8a068c1b1837515211f8eb308af08e2f341438b82428e530f6c1eb868c8e2f425c69b46b39e4e41ec90b906a8d17058c0b38f208d1312cc34490650b3a41aa344d225242e1c5a061c17d0185192e3fa881f2ab1106e325922508364a64790464b9e2e419493d8f76896752fc79040c38966030a0e6c4a9039912ce01082630d2a192c25986608c972efc4829404876f37cc09d40c3886a030c1db90208be307b416b45ef8892110c74b456980de1104038924712e105ee01581f68187030c76b817b0ad1073601082630399170e26782d68ad31a54516450d87de308427bc4f7244a425483845078892110c75244f79e3e3cb472180392ac1133e119806f21210fbe2d0859b20e2489479640dd8c4e1a549c68263003e00b406e80e103ee07fca218233045a0a3c32540c38d2a00840be80c30966098c33083ef177e08cc8f644b384c617840f6892705ad0fbe7c98660818705f421a80c3076f12a401082631432073450e837d06ca28c43948a1e85431a5414983b6824b125c32c84b281f72a5c53a837d06ca2b743948aa081870294974802104c648ac34a80fb0542019c11a817d024a1a248f3833123da030a092c021009208d425486270d2a4e34153872104c60704a2381f903ee17840168df302762f6422b8124876f4afc1e782ce8543393471b8e9716ee3a6207dc5a3089210d40be8a23145216dc28685190a4a149c3c78a27144a28bc59f89fb099e340c07d88c7054213f20e6c69505264afc1e782d2824b12a43138695271a049414991d0824b559c0378970818749545df86608043008406180a10926486c2a386272aa2049413881710ed65a240aa835902aa0c141e4910d076105561d783ad065a4432092c1cd024a3a0c0618627004255440e690210a0e0fbc1db81cd0042030c0508493243615142a3856902a90ede010804f039a408409280c3076e4ffc11f80a10926486c2a285470c4e55447018d6d24fe0d5c8ca8e0f22c6102c57084f705fe44021f7c1cd0042030c313955107de40842838fa30ad32d7c7ae43ef8042030c0e69021024a0edc9ff823f07de541ca0b916308162f0a1f7c1cd2056373c22383ee8a0f053c7d143ef839a40840ac80210186189caa88507039a04941db93ff047e0fbc2b4450780da12a405080b1019e0334595919302164e640e143ef839a049401080c3076e4ffc11f849307de380c036875f2b06075c28393a08ad301b4050807128724fa459a81c3294a02c401743b7854e1c841db43c38ba62262180c5d31c09030e09281cd1d06030c1e181cd00425c2c8028fff0142124c90d853902b616ac63d83011fe90f0e01080c3039a170ca5b804f07850d7622391ce818707347ea80210142124c90d835d06ae15a4061919b13b60734810812527fe08fc52945e9830e) (ReplayFast.packedGroup 6 0x7e2032c1751459008e01080c304da01949d285b70045037e254807101bb2ff45df4089895211045fe85688047008406181510042030c044806501ee008c13693a50952037403689251655037601080c304da01949d28023011203dc0ca80df01ba486c52881cb0b11037e044806501ee05d206ec90701ba23ba044c0230042030c03281c10952189c1538695237630bc390938d0bc20e7417e921d0f61008e01080c304da01949d285b7004501be0cc87dd14d5008e032806f01ee0084061826d274a12a43138023203a022433186670ece1d5c06f81a50a9e135caf98a2721de07e488883a3087e4874340814d07790696313802104da199c9d29151003a00ac05081ff029a0e8c4774089818600840448151809a52da044c021018609b4032806f01ee008c9d285e3133a171c04440f78042030c13681c10c4e02945a5921b124e152c2a68a971be6510c47a402380de0084061826d00ca4e9425486270046198c33387670eae037c07b921b0a9e135caf98a2721de444421f867d021f446cb30963b0f462bd207bc01d00561c4c0fd88cd1241008e0378021018609b403293a50952189c2e385e301ee043c3ab80870c9e2ab49c680232886486c26d976102a201b450f925506b20e9c87484ce82a3193c010826d0c4e054412283052ac60d8a0a8cae112421a1c46681a512b22b6207bc02100de030c1368065274a12a42208bfd021e1d5c043864f155a510c011921b09ae134c22080f728be14ba087c02121d205d40e58a3114521e84510406f8042030c1368065274a16dc01090e90042070425486270d2a4e34153872100ca46ec2f082fd018609b49d2806f02a205343138695095200848dd938d054e1c840874151804201948dd85c7018609b49d2922b16be01bc01082a70e4212a43138695271a01948dd80c3021f423ca21891f2436136c25486270d2a4e341538721004209b40e685c281ef1104296406f80421a5403291bb018609b49d2949105ad019601080c304da12a431380650eae196c32a876100de0e5c36e81f918b61a3419a82bf048501be01080c304da01943b3865b0ec2037c32a806f12420734211406f8952189c0328655271a030c32d87570ece124c236802104da070462d806f152e1b4c07b84ff021e3414466978d265610e428c8a9f09b9043e23691ed2222250c26e40f78042030c13680650ece196c3b080df0caa122c570899d0aa5037e19081ad03f101be31380650caa12a43468c5b271a030c3b0865b0eae1d9c245846d0042070433582a705c20a4c390824500de15a418f86d301ee140c06f843909ba14645708b65155e2b6c56f8acf064e0eec35740dd81ba055c0a840dd8b420532032c0210186019434a81f505e203743d9862700ca1a5401080c303ea03741c383950d220c8417886510242124c236826d0952043c8f6813f03964f9206ec0650d2207d4061802105e20bd432886950242122c249826d038212a40e2863303c61c14341867d0dc608640f588cd048615a4635837f294a047c06e85b704b9037606e8b6484bb2a145578a7504ba2a8210cc7050952444410c843f0a0213fc18f87830da5078e03286910b6e01943288021018609b431384a902421a540fa82f1021e444434883210916124c31982a1203a23ac5b285a31132078c993815f20f505360a682a982ae3b8a150cbd112be1b644ac8cb3055e329c3ce8cb683eb019432886950d220084061826d03f223340fa8335081907d603286910b6e189c254806502421a540108651018609b40fc869107521b8c08783070762050c3cf88cd2656122c249863302ea2084ab2901d2486232c0f18b650fc9078e25484410a0e25c4993907b1f0e049627d92a4821f23346828243212e082c34740dd8b422872032c46d08e20084061826d038212a4313938d0cc2178406e82e305e2078c0fa810f070e3214032806f005e049415482a108190aa6254938d0802297c2db86dd0d921094298810726fe5a3a092c627271a316c39a8fdf063d043e01080c304da198406e81f503c607b417882e30b8e12a4313938d0916124c2368471021e049415086e306420eb40a18175055215a439487831f3d0aa62db850d09ee0edc61042a18efe1e04a21806f005e037c26c9568834b29841548a78824b0b8c254938d18b61a3452481250f9a1f24292850f177e10e41e8802505be0eb2092c32121f2407435985a311d5043e01080c304da19842f880dc811313dc044814d18d2485c77140dd8042030c13686610b8e12a4313938d0916124c23880dd152e043c59988cd0e2e0ec41d48307067a0cec0a181250e5e2f540ba88cb0ab6513c14d909108660a8451f8aab034a2822150c2a114f22acc1558a8a8543122c15084490e7104963e48346821f008424980dd152e030c13686610bc2171c2548627271a122c23681c1166a0d041ef8c85069e0ebc1ff877f00de15a4a2183ef09fe57cc63584dd063e1a1c26f8521021e4c8c0bf8a990836168c09242a985522a2a1f7c4a928f90ebe2e385b7081a1b8c1d78143178e2f649918ad90d0e4d9422083ee876f2fbc91284b2869f189c2548341190a124c01080c304da2cd454b86610b8e4e34245846d18b60edc1ff831f12362efc2808519069d246e54b83ff063e01bc1368b350cc21f1c2c18501069f1374a218735069e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c5aa406f92520c1403792a90cbd0e56255806d0b4212743bd887b10e650fc45b886d0be619d421f84671da10e1e4b38c6086ff34f425b43778ed612dc43a87f1276e091c2218e0086d700e422284e726790d9e010903886cb33acb018ca286b3408477682ed00423c943bd8f170f1e0d642e98cf92402321a1b1c60113710d66bdd878512525c620a6c74102990d5e5f6973d18310d3e11f93ff14c10d3662e8c610f22317a1a3cb0108fd0d061a08b4718560d9c618434186820dec1b58c7e86832d5c1b28b50865331743cc8c38864f326c667879919a50c8e4708fed087d0ab65308ab3055a2a2a17ecccf19a61e4466842f58e6627345f942f38f161e1418286b903390bc6701924485df11ccbb0425584aa4c82171c445236d0b7e2d8885085971c246d642bf891e27920b4c30f02d105463bc8150855f12ac43042ab88ba1b9a154c5b519c10a8605084870d2e12b43418ff101a10a6e05297c680bb168c02e42938c662cea12ec09d181508ce2518376845f18cc5b841ff849e310a0f6c44714ed0776221974a838300848fa4189813a1eda0bdca8f28b505a618c893a82a31e6487b414d82d246b2094c30b0636090a07ed08b0df258bc93340f780c20334aba80a300920c2418e8101232607648ba40c38642257a044cc51186e1e54627406f87d22ad2015c7050e5a1b4c26b84d30a65008e4ba8ac48043155c0618023011200843af876b0815008604480c300de019c01184a90042189c01586912a0e32141368128805712a4037806711c2008402480230382189c335840b06b609b49ae94970bc22ddc89c96f5005652244898911081a1ecc1e4891511ca23f2044c0c3004603dc07e814d0ebe02220a6c02300de05343488457245d053607e847b01ee030c0a8802281fb189c01084a90382008cb81806f01ee123c03388e123c64544247854700ce23842a2944312fe012403388e1198e05ccab640f7818612a4037806711c2008402480232e06123c2a881c10c4e19ac1ad826d26ba1dac9d294970bc22ddc89c96f52186065447f88f71222244c1da87dd0dae407444f894b0d062452037c0230042189c03780fd01ee0c0c1868121080a09b4a4b40f78042008c0e084a90c4e05343489195271a03da0a6c021004601bc07e84a90c4e102c136949702f6053418581892739053631380fd08164d742f0826d292e070489c814d2dea062447c417b924a233419a9097059503f624784a90c4e1a541318aa323764e3464295070bc21024119814c80df008cb8180c300de0c44181830d061e0b6c3908d291b3e065c1218227030628d2037c023004207040378691232a1d7c68680f78bc2398a037c0c30046123c01081c10952189c03780fd01ee02248f140f78042008c03780fd0382030c31381ed02a244e42a3848f0cbe24e40bd80f700da226207bc0210046030c03781ed2e0603f40e0862712fe054489c8547127205ec07b819503ba1bac0f2817303fe44a418a811d22c628f4510819f140d07fe0b989bf27ca40a40a482a883bb008401180c300de07b4b8180fd0382189c0a891390a8e24e40bd915301ee0d5c29c847b048e123c32f84a90df2068c3cf902120225a6452d93dd092e294c43d8873107621b40ee81ff0ef219f4a31858e83ff068c81483dd04fe54fa0eec4a91ae2037c29281dc83db008407e81c10bc244e40a8d6f50113458c47f406f8186008c2a880210382189c319835b04da4d743b585e1011244e403796f4811312a418583170e061c1470188e1011226fc02a8e1f2dfe363a037c1c502a2244c47f806f03da23ec370832305dd030e011848f004212a4313869523764e3406141fb990a0d8a0eec5130b09073654d8a1101d22b2a0bdc70f05e61be207bc0210046189c9ae80fd091e46ec8ca81c10952198c33380f70242478c00e802b014207ec4668921122d03f618b80fc829b0704181832d22725bd400e817a81fb12a4313831b1c064e349ce86950535030e01085e1091e07042548627054e30bc390875523c644e4a218939005247ca011c021018603f49a4802323a612a431385b7043207340a6832903ba08d43dc8925081a5e2c1e78a430d1e16140c384311eba3d6c0f1c443157507769a4826d0c4e07e48f68321120a0e1c1ca897f2ae204fc0e58586839b008c22b8021018603f49a482190b6e008c0f182350952019c0ff804904da4f9c47081c128b225c40ee8661039a1a043f2901c83ff00840118049018609b407e934906422bcc0ff41dd8ece1d5c7f641cd8cc219f44af40fd8042070401185e1009203f453680c304da4e9425486270b6e073452f81e3046a08dc0ee8925081a0c341e483cf190a193c254806711c20124313845712e213fca2187351266438210cc5a5171d07d60c381831e7507ae254806711c2115c03894fe839b0084061826d01fa4e942db802300ce01240f181ed03ba07340f58b8d00522464a4a88f1035223fa0f5c757069a0ea20e6c02103d608bc11b84a9039907ae0248121121a45fa0f1cac30045073603388e108ae2efa0d2cce7161233a207ec0210046030c07e804900ce264c32d846d09522384313845700e22efc4b884ff28861e0c9df40fd8046008418283070092019c4c984710952238422b80fc82a323dc47f88f300de0abc80e414d866a36a207bc3210f3e) (ReplayFast.packedGroup 6 0x1694ad58543030654b440c41278516123c2d280e50f1e0084084836520420fac093826920721dec1ac885904810d66247802104d2259c81083590a9205b4984897b2a2643745ec949f16ba30fc1bd8c8286b3408401081590bd206542188422824f0394145810906ca40841f5848f0b4a11c4093826306b2091c01f815d015e1fd440f88292ab1049e14580e5021211c40938549014600841b29021077a0a9c390848f06da355c255847f0c56224c84f944306b10db61b2902102ba123c3c7802112ce1dec1f585a5080a2e4c1c38cb10aea1994684862b06da2dd464a44058042259c56f412786ca40841f585a52212049c12388291dfa00fc32580ae824f0d94884802120420ef424e877b07d6123c2d2878f12ce11ec2028edb0a86060c2ca8431112a4fbc4098b5d187e049c2ba836d196d10163c7849d0ef60d9481083eb08221694010809b1f46123c4b38183080a10c430c93ef0cca15d45ae447b8042259c65493ef175a060c7d1447181ca0a2c084836520423bf41d88f5c8863123c4b38b99166215d43328bbd2bf20db45cf442589f617cc21e44238bd2065421196031741108e2f4819517590ef61f585a51e4a05741d88f8501163aac99d87f5103e04540dd4365a6a636442e38d0b0c5218ac30c848f0f1e00841338967054e1c842d283650ef612741de808b084627c421296d31db5109620884051cca111ca1d4423a6de5b0c16593e8880b150c0c18c74877b1e3c01082a70e420d943bd8d0b0c5218ac247826712ce1dac3ea83bd26de5b0c5fe8938877b17a40ca8bba86cb342c314862b054e1c840108e1b1e4a24e49b792531f850a2e2d2878f0b6e0a2c20280e50f1e16dc1b282690f1e008424989670b4a5b141b3436582120394145902107d61e3c2db85a500420ef42d2802120f23c9429d81610e822a42145c0e50f1e16dc1458021084610943bd85a506ca0fcc80a44258b4a008483c90570a760fcc21297b71e49109629d80211c36124c138815b2b16381444385c72146198433192890ece3f0c0b58cad071a2d62211c5a50f1e412c83483f3077b1dec1b2428b8f1e16dc2d280e50042099c1de877b20f241a41e48f2509264d6414543c98a761694bdb43bd8f1e0d9467583df125252bc6108c71059d0a2e1538721004241e470d8eab0a76056cac5929b1c0a221c22085c7214a5a54a7984ff27d23e12084d02b01cb1e3c01082db02120a9c14583f301ca1dec23885b7077a0f242058cb1083752bc9e188e8879353dc16e97bb06160c5c2068cb0877b16dc15380211206102c65891c327862e8cac497aa81cb04241f9828b054e0b6c3c780e5075e380c16e937c81cb04241f9828b054e16843c7802115b216dc481840b109a21f441183bd174606dc0dc8bd90286487417b80e519010ef60c181871e823dd40b683b782b22d6a1bbd7bb0f0a1cb423f428b82120a9c1d783f305160edc42683ef109a21d43f882a707e60a2c24b85a100420ddc1de82af00424d2a1dec78f06ca101465187790ed6567c0d28ee10672060c20683cd17550dde9db837727450ede08482a7075e00841f9828b07e2215c78e428b8b421e3c0108ad91566249420596032f161dac3448af1148e143c2c68ad282130ef41d781090516123c3c780212036240c3bd90110816458c658878b23865eec4948967076b0c1432f92a908f50a2e3c780211e1e1dec1f883c91d8104261d7848f0f1e0424145826910b2240c120d2870176006c0b6808b09564c8c4658b2b051a4fbc184824105ad0a2e1de810907e2067e0108f028213106c1d7848f05b61e3c010810926b209a44b383b50ef60edc14583eb086232c40c1818712622c840cf8b9302da0454722428b8b421dec675828b1c9a111408a8cd30a4e2c82145c5a1030e0a2c9708d208777220427e43b7a9ee372c16e8475003623821dad359092e168425b887510e621f442e90a510460ed41db83eb0776109472b43bb830e10ca1dbcf7529e63a6a1dac2691b9605c401883b48213106c1d7848f077a1e3c01084230ef60eec1db82632a461e2c8e197bb2c0624a4182865f02123be423dc3eb156911c62d082f38f1e0bca1dbc48f0f1e1dec01083b68777123c1dd4423892e168476684b72f06061c43a887d0002217441184231e2a10ce0ac9516884710441338d0b076a18640b7842288370ebc1de82db0f1e008420d877b08663c1c6f582dd0816458c65891c327862e8cac481831f590b76a7b817104e24bdc16e443380420ef41d7841b07e200842d083bd075e106c3bd848f05b61e3c77d935904d2259c675843308e20fac218817f29a207d2238cf711d2e061c08a8bbb16422f64b31443384d253dc6e58d9102e20b7423a862b0c52006c165894288632eecade8cb0884b0454ac94423a3723b8220dc48f1e3a41449ac82691d4648fc97f8fba880b102c8b18ca287df12ac036877b092e16841f743f18ef6125c2d0806d095612dc1f7c873072a50fc436827f0be623a49bb843e87bb00cc3e5428b892e168425b887310da42943bd878f2f06061c0c2805f17764e6c2ca859717b2527c145853f0e0213f4658888507e2211a1e4c1872d710ef624b85a1294612da1ddc02104ce0ede4b38af0876b3644a5382dc876317140ae930e85e733acb01892905e630821d7c78f0b6e0e8e2d08ad8872f)) (q (ReplayFast.packedGroup 6 0x1fd486487ef0822108c5398165242e139c8c444238b9a55ba1d1c5cd14b90d3e2388ff4865718d42b040098746141c1d1804f125a0d3c00483a3089e0cac82484df13ea45bc4ed8ac115b2050c896851d21e2298450680751d5d0e8e1d1914900120e8c496805108450b6601982d887470e8c1a78009078f125c1e34423847e4e5453043c79e02510481e43a3869e0024195c59b20790ca61288db280130ca428383a28007000c00492e686530e8c027892d07460cac298834f047e113c4fa9049230216ec1e384230b36300c1948b688a630e8c19584d88847089c1108e6a86570e8c027848d069e0caca37892d0845140eb078941224d108e24b844f13ea171c21184b710ea253c1e3960f1cfe20f47ac44238b360f1e7af883d1d090cae1d196f7069e0e8c2468531092e12dc439848d0a6212ac0278d6d1c06028424b84d5089e16dc4fa904926ca4fa42ee8509236617cc27d842319ce1c54392832b19d21b5c38688c711ba0f1c08a8eb2878f21b429d95310a06163c1e3877c8a63135410c43a387460d3c27ed19f0096168c29841d38442173c0e943a3869e161c27e83a31c8513f6485890f092e113c1d185a3109a2b6443a88730b6221b471e853b09fa4daca348e410c3238bc25481871341161e2c3834e8b1316c42d18ad88b0f125c2d185858076303a2b4d3e92c2a23a22b2c16721e1156e2248e5289ab028c2278051085610a42f2802a89a3019c26a84d119ee00ba2a9c11513d514fe11f8a4e8a632b6428e8cc708d6451a1a7c34f206d00ae7018d6d005514b63ae8cda8a434fa4a1c84ff0eb914361768ffe88631af4bb2402b895601b49f493650b06141428585bb005614d21a7c50d086212341a7946f20420f9c7418ab31dd20454506450d8862141e246914713a2276c8ad85072f0d133e246914709da11444e893b9009e028460f84cf15f9032e06589c8841311744fa942d13b645bc02780a100c2279c8eb81e921664d7c10491a12fa511c62e78c0c886311c42868e3b069e014449685211e42167c56c8115086114861a78e3b044e2984227896d225a136c53c450d869e143426f805104a6113c4968521074e3a9cb998f808a4312ac03690df27d209fc282898b15b2167c753450d869e0144496834f00a2094c53c844f12da0784214912d08d6298428682271d4e394445791648a1b243412993e900da437c46595750a0200bc13f81970256262ca9b8a2c88e314848a48f210b3e1434238919e8a1b136c2864521a292148426f8253074e40d2290c2530a1b451c235804b08a210b48ad8a792e2e141e0f49552874f14ec0af859f28050d7e1d3835e8a071274436886f0b2245a46be44fd8c36243c9344201850a080227bc03328191376a47953089b7094c77e44d9889e134e4fa904926ca16ec8c044cfa2c2019c3798971096736bc23dc0670a165294848941c88e3147456c44318a3a2832211c5050a162c62202c44308ae2b021ffc3ff07f2037a1dec5cd2c210ed62279323075f1c9c86793648747113ca76438784a6088484d402b8e4a14143e3872b005611fa118c61b0512128436d82310c0619ca1bdc27714f103de25691d92f7a4a9ca2680f7032d0db6402818886cf00fc12995db28350bce1b3877b004216941794367834a0d9a1a0c48b13a25e1cbcc41a587461e3c1b681a50b6e1dac9c843298a36149482441a58b4200840d2877b05e601bc3c785b722924d1c0108af10f16580ca5797a8834b069424b85a100de1e3c010836d074616dc2b285750ade4d1c662838706f60ca49fc838d1a2a0d041bf8f14865301bc010832886f71974393432989163454194436d804201bc2d0878f15b216dc1b6837b0f1e168456c868906db13c4245836d0a1e14942ef8429033a006c18391c108790e1e245892b0e960b5c32e836c86f7580c0f7436d8a36149421341a580de122c3c7802104ce259c2d082db075e1dac6858d91034a4a7c2ef84f10d121c0c2878525240e137400f8c4c86531e3c194838686cb171ca56428b80720a2a16ec5ad0302196465e428b888a553a0d2c76b034a1c0c0934241a6761fc443a9534824f123c3b582671a164a7c88f410982d650ca072c5b704322b62037c78f00420394145848f024e042412090210816458c16e854902da487485f951306ca1dec03795ad1fc50d96ad6900285bb1e3c8b19021091e008416e90390ef601bc80a42dd891e1e3c01089672b1a169482b8fc32c124a22120c76b22b20b74381842282130424093828b091e1694072878f00420db43bd824106ca4084205916306f601bc1da8f0880df1e3c03743b5a0420574123878f22c6102c2a4848f00420ef4202878b23865eec49483b4880b1e3c2058b5d0aea286c87c8c9f0a521bac2028b16877b00841de437b891e1e3c010896719610d963b5936f2b3e146c1b2824708463bf49bd837a88471e3c18583170e0a103487c4365ab3e4dbc3c7851b26f61dac247802112ce0d9469690f884830394145812702120db477e849d0ef640541208fa286db00841b68f2480df2ae43c591c32f7601ba202c0e919050ef665497bb125223621b6c02120ae0d647e183f31c3638643c7836d048e4df41bdd36f25ee53621b6c3f30f1e0d94810840b049e30e21b2c48f0ed64dbc0b794970cc2335c379920686b356ac4c193ec8483) (q (ReplayFast.packedGroup 6 0x468401742318462157a07bc25901ed180eb208d2b09323dba300c02124bd17c6129813884bb126c97e853b04ba21ca2f4c4992da1178e12982310155135635680210d55133e2e391ae81ef175407b437faf1a0eaa1bcc289207d0d9e21c945d14490b662e68366846308c43fb41e7807a532a04fc09f0012078c0f396f70012407404f81e303ce41545b983751d26413c2d184971bf237ec16c8fb300ba205c2d6905c85b316c482792fb09be38520f3d05520b2170c82a9797209d078e004809f20aa407478682d903c63a4cac38fb306ea16c4278844f227e4d3c0f34375a0aa168c5b9837f209d078e82a85a32292413c2d8845703c50b66004809f20aa3c342d1849720b214ec1ba8e9325e24bcc16c87ef08825dbc7b643758012027c82a90590a76168c1ba904f1e1a416401d842f09be451c23591fb26a23db21bad7b71e19079e66681e684d7112455d409f813e0dd41358009203a123422784d509a507b64f490ac813f0dd413596f7001207b42f18f6b0b460dd4135809f1d22015c08a916f028648ea04fc0090b460dd4135844f13ea171c0c38df7099e416c42697830c36045c43a887310fa004404f8247129e208c7d8896f2c9a05ac0a1901106f206da2f1c1ed04d60dd42e1c44f2092162626f815b21e113f608b84fd21e109ae004901d04d640542e185892099170e38580090b8640522d6c4fb07c909ae004926f00120dd480a901d0ac2404413585c31ece5e0c00885ac8b8716347ab45ad813a574c973426b84d616b47b38e8d030e112496d45ad892e1634aff8e4a84d712a424b872100ce115c1f28c1f11c213fc3ae826b1ece15eea6e94aa84d7125c29d858d08863ed42e68cd1136209ac4228637188915863a2816121b10f960338878878b127c2cf853b21620f14443861b2ee10f160c3853b216205844438891214a21b4bb888232462061406285950c3e06dc02f932d078a0f9227ec2472f350edeb2f89dc86eb00241ba8ef686f75bec760437583da002480e837b06e90dfe0c392e086eb16241ba844f000653b4748437b801240741bd81ec8007057c2d1849729fa46fc86c863700050dee27e858906eb125c2d18375231e41321bac49728810db6a1b895b26250d8e0468a3a869f096451d423b84b232420f6c0092029079e227913f25b903e6383843c81ef03e49db40098012079c81781e703da002407b837f047640cc1bd834f0ec605c42d8857d09be20447d0434fa802170a11dc00903ce0d3c0f6823b0b123ef481485a32306213211dc37f01ee079c0f6800902da08ec20590d5076e40a211dc23b1c06152424880a1095611fc2d88cbb25f616fc1ba434f801207b40f380f706fe0d3c74e902107ce0d8c2a98fb886c74084128816d09220e840b6902104ea05645a3423b847610121a7d401069d08c645b823081ef0d8c0f6837f05b60db42488561289a03dc25591368ac30db40f6837f28020d8c0f380090ac2168c426887d1046407cad98fa08ac30d8c0f6837f05b612440f3800902da168c81985b10af60a7c61a8c7286ff0d8c0f380090b463bec129837e8abf094c96344dbab7207aa1bfc49706fd0db60f695c906d90dee2a48d3a86db079c004836d06f510160ca81f5148d0db612682531dd50d8e004902b03cf1c2c1b18f6103ce0d8c1b686251d0d0f5e2d1957e8713168c2d6436d880a079a1b1d5a103cf40dc38581ed03ce0d8c728836d022a08ec0ca85e91e7a27f40a2838902e2285211dd29d009a08ea1b6c70b1ca200e4763825301561fcc42f836c86c71c2c0f381ed001215841b19401009a4a740ca85e91d060e2408a89fc86c7136c0f3818706c50e268108ee907ce28f21b1c55f06c63a0a11dc491253a05b400f80bb25d643745ec83d7063208ec13a838929720ab21ebc19b2f165e941eb41e7801207b481d870b03ce3d722e2c49f0a86052460943d787ae0ab21dec491243d079e1de80490e16019c22b8093246a17140f3816f20420944aec8a7883cf115c0248067012602942a485b103ce4ebc8bd947e83cf4084a10825114f2085c0f3955b0f0d17160ca85e9148d15ee03385b1183e12a4470857a8abf5e8471d436da12639420f6c00903da0db483690670b8a3a842cd82270abd177622496fe8b8b419c2e28f7b20ce115c836859b092e14ec25b976f10e51716836859b092e14ec0c385ad20e612a425b88730b8a5dc21b6c1ed06da40f22d6cda3286d0db6bcb836c8b1f056c180436da06e07b6004858f205a163c1b6800903da16b42ee92fd10ee1f9c74084492bd1177602685dd25423d6a2eed2fd10e614ec2cd849704ba40c40c397710952171630c89a08b8708fc20785c28b5b163c00485ac8b8711c473845ad9fa6103caef458fab420db22c6c49711c5161e46a8f9a86db00241b6902a869f08fc207834e8ac34ffc11f840f07450db6385836d1eb914c6462888d239d0db61b697a11d050db6004836d2055108e0b387ac86db40d43858f5d0a7617341b690390952115ca6e885b22bd0db6208836d291907b60f68531080a108a298c0091df6108c0048b3d205907b621185310e162c9477f859b25fa21d442e849703da110c9d397cb1c5d14c60048efb0846002412984970a6228ec74f4531892e166c60780331d01141e25494dc88470024815870b1dfa40d429d8253276e) (ReplayFast.packedGroup 6 0x9ae00e82c520b6126478580330892145469540f981f2008eb7b802281f3008c00e80f916363d1c11f8449044633f207cc023163603e400e8555047e47a2011c2c5202e00760118e8100460b1400e804f125a3a1200ec023058a1c8413592e9095e00847428e33003a39541688b1b1c8d0b46aa69312803b2c6c25780210952113c496872717fa006c00e90fd12e210ec28085f722ba49ac1d485990a6a27dc08e8337060a3054894810f1d1509ae39082c500463a14168836d0716028c2558e0304d50e2e1b68e331cae344401d81571b0e5b5c72c436d9c661224257844f09e21c9c89f85c706da4d949f495270a0206948e085bb22ba43f44748307062635ec93581970a92543456a92490812166435282cf21f2091c75c81171d6d0db672b85a306d90b463908023058a3a1424d838b1c66113c49684f10e4e006c00e803105a2026474387170bbe176493f859916861d545208143237d0e2e01182c51d0a38cc1c58e88875300ec24d87ca8477168c11d438b970a2c6c735437d895e008481e407b809e1234254844f0dce27d45fe872a8047008c03d82c509561894816935324b248fc7d0407b80460b14325804f125a17747af402380f6008a1b9c1812f59008e01182c51df64ba477f892d00a21abc75e836f88921a244184023804601ec77d434fad86567cbaf936e859b12646c941278d3e16c4093407b88925872011c023058a01ea152c3192b7509ae496844f0e4e13c416885df2f0901ee1da807a84ab4fa4220965b0c19085e0058f02834b113c1d7407b8e4201ec701903d091612ac03680a3095e113c9b293e90a0213fc32091f7034a3b5438a85f9084e5bbc2c18505060a085c10c826a842f1a7cb7641a5814612ac2278e0327d213fc32091f70a024d94b2f8713119501ee2f4903e80470b1439080230e4201ec2448497042e13c4496844f0e4e44fc00f801b05a203e40d2834f1ea506962e3803306de0964b2581a52a223cca10bc72100f61224278892d089e1c9c89f801f00360b442e385dd1d9a3af430d923f28523aec12b81a51d8501ee7af8eff042e09541238633095e1a942248057006601ec95b931e84ab00cc6e08c22842f085c77f8033080214ac1238449270e19b403d42179dfe085c7b98f8b04b6156cb7442179dfe03e624b8449245212d204cc70901f1008e24b8099004640f424484f1125a113c393801b1e020f742cc82170286119210bc4bb0ed2453cb9041a58a9205bca86813b25d60f4c0cd831d02161d642dd843c8047125c24582170ed613c4496844f0e4e4dbc8e4801b00620b442ef85d90e2e16042cc85b10ace050c8df8449158219140d2960306e60e2c39a80231ad649fa0d2c76b04ce069412a86e3075109565558ac5097221cc8528ac70f2a1ab47674217892e3bfc22484b524523d7a0d2d4a1221a0a941664099834a40f47808497125a014404c8a3a834b125c0d28033042e13c4496844f0e4e472416887170b3246fc51d86f91a2a058c3704217834a125c22791eb006610c422484b51a5621d412a9256834b122c77f837d09e224b422787272392006c16885df0bb20bfc38b85b102e6160487f864f042e069238bc5d90bbe13c424584bb262a49fa2c0c5811482238489c437d9dfe122c278892d089e1c9c8e4801f0bbe0bfc2d187170f5e0df432994ec86fb1124538837d1df11c5e56c864f15a91be6019849b237e058c37c44319ee6536c7f742c5886239f4162843120250b162188551058a170c2279365095e008499186810e2d1cce01781e113b51a5622786948e631b6c4fa471f8d521c5e04f878f01c91c0622783668d671aec4a84641891618ac8da93428b87113cb094561889237fca3c42c58862170c77b82c51ead0f160b086b3078911de85284768863190421885608bd312bc00545618bd21c5c744871f0ac21c0492d45618ac21cba38fc71f04ca25bc0a1849b0b3612dc43a89c3089e412426f91b08e3f126c227904909be1c7a397c4af00423a1a395d1610bca36ba38bce330aa21c5c97e45e98b8617a238fc59b0aa212dc43a89c30aca35440ad951a88ef061c23b86588bd317a4719471790ea1fc49f0436d9caa0db4723447788ee4e6a38acbfd0db5189622786248db7122c2ef86da8e27065c18985fc85eb0d4c39882f48e0309944b78143089e3d3482446f9a9b63f42379c43502fa28c2377d1b305a21b9e22793ba8dc312647a4930d14751b76a6d8fd88db7481ca1e44318c8210c42d4844f2bd918969b2806d01461234027951d209202dc2e0862511951ace39e90d8886310c432041a5895e069481446afa9b63b92356d4791dc510c62ee86ad216e3afa1dbc4a9091a028422789f520922ff421886f3076e4602356c15b022a1124bce887510ee02043f3844f2d3e4a2a320c6411d011a569f48691895631b233ac26909261bba320c6750c811a2608a88770fce2ee233ac675093216a4a38887d104659fa33acf5b0892251c43b87e72d5919063208e808cdb086cb22465b84ae440a32cc53b2ee11946130816b15911906320864b9eb6177602b85dc8c834ba4818453d90e655ca162c49b0cd9069e06b80430a7a052c702915f230e069c88240e589aa0392065c061058a032c04746378e8a1754957863710c6119c3204637a69a4aba31ac1610b3e061c38f948c8c4b)))) (q (q (ReplayFast.packedGroup 6 0x67c07cc18b21d203e4011916d2a8e3d120c5c0f9004645b417c40f9804603e412090e9088a4c2c0c58247217e21dc3f388751026111414592891f1d0a2e10f836084831114985803909324cf426f828b0b8e03e41d78241048e0fbc782875f2ae24c0a0c5c499095601b4222818b21bd0be61d78ebe81f312bc17b880f01f10bde0118445261621dc3f3975085bb00847b1419f895e067a120c44500461264991818b844e09fcae2413b80ba02c4011801d027638cc1ba8e330ed6099c2218e0118a904ee0118e33003a008c058805d03160904221813a8483555c00e418b9c66110c01f84af004209045be8eb10316394c3c785b701e9090601f84af00422df475883f103173acc6138d98827738f49138eae81cf476c742405d8752039c058805d004600740a4813b1cfe554430c816d09224c240c582410b1a391a120c04504ae2eca0c5c4af004212440b69309111239da09dc3a901ce02c402e8023003a39fc248816d2612105c09d8e871cd6095c2ea8e890c3650a209dc49102da4c242a4826912f604ec91692eb07a60d4c17a86b90d8e0be20a4c4ab24b1039e25780e70042008c00e8417076a38cc0ae95252675039e0118e7f003a008c7198e8902ba090202ec3a90162008c00e837b00ba062c724858d0e5d0176390801d004602c41d4837b01ce34846928e6124b6017474d40e79cba062c74484970822039c89981491a2e346c02e4149ab2a3952073c149092e0b7472b80e71d72060440c951685bb0bdc16e8d351a72017216ec14905b90bde72c85a305cd062e974849110b233bc255806d2646232c595828d06a20c2408582f7087e47040c58e8904aa3a1a0c5c2692daa4fbc0c543b58bde0ed21bac44306e90ed66798e3686f7008c1bd801c8753008c742979700390dee72e88151c650dd69138e8685bb0fac16e43638a7639ac2ea874508450b8e9748e4881cf235c72b40b19cfa008e011801d0072105c25780b1092e4e141ba40b18162039c011801d21d212bc0108497088a12d443990a529e6497a058c2e301ce125c1da848f003a00e4222875f267a137cacb8023092e007422280e7096a21d442e95c30162487491f8f908163007424b83b501ce0a2c2e3844500724cf426f875f01424c0c23c957112fe02c41b640e7804612bc0108497076a0074222841706c60dec073875f095e008401c8445096a2f7c3014363804612bc24b83b5003a00e422283632c6e16c43af932300da12ac247802115aa0f721b1d32304fe12bc0108497088a40741b18f0f0b460ea21eed2951655039e073901c876b008c80b880f00390b8e011901d003a105c25780fb8042039e355806e8047007401180e701f60b8a1cac69f0ebe5b542d88665253e332c2bc85bd279d0aee248854902da4a7498d857e81f74d4c24880a325d201b42559323119655d492c828d01f609a405d8197021642248e086852d8e11fa07dd323051a4d4c255925900da55d446592e90922216407d81970202042c84491c1072a168c15d963120190e56255806d2aea232c0cb830905ee042c9f78bf326460954812818b057a2d1207dd323051a4d4c255925900da55d446592e9088a065c080810b2112470407d95cb0577173408a8a0a81f74d4c2488859095601b4aba88cb24b2065c18482f702162fcc9918255204a16c407d82bd05762d1207dd0250b4603ea171c0e700460074390839505c60ebe2d1849707530ebc9ef42e3895e00841718f03092e168c9ef83ef1e090b8e70196df0b8e0b8a1cac01d088a5784b0e8f0086c70e5498540e78046007422280e709220d8c1d48269076a0134a009309290a050c08a82e31062168c91f85c710fa3ce4b6a88232e523d0a1dac26900721114418887510ee020442e87e7083a445426f8115247e488c00683b502da2a944bd87af2d490ed679990991e710ea61b180e7003a105c1da826107510ed600e802301ce0d8c1da804d290a48fc79a43b5882e0ea69cf82e281cf008c00e8445095e0ea46ba8021092e039c16888310b4621d44b087f1048e4cec700815d0ed63dd21d7c8750fe2055c99d40e7807211149cb841d0b46039c91943a98046007401c8445095e125c1b182e31062168c2e3887510f621cc42e88b7113621b420e84df2bc23b2c010848f1d9a174c75e82632daa3b3c3bd95f71d764dbc76183eb0f521e9c2ff87372f8a19c21b1c36300390b16a6287da84d740f407cc021207d008e07c92e904d60074011880f241e0b1481f438b80da232c3488b2b087e17ac8c9436d80da12ac4658b2b0216582c8c940f981f20db401184af00423d821b6c38b06da00721c5c01d1ebe0d8e22296fa81f30d8c00e838b01f23d8a1c5c01d06c60db62229397239d0d8e00e826b06c640f4874836d1f16551c7a7436d9b923f5a1b1d5ff093612647c5426b895e00741b1826b088a00849748d7486c700741b1826a86d746a47ed4363950e40fc168d4a32a690b16aa38fd684d700744078efe81cf039c4ae40f989320daa011d5e1003b007473e8023003a404a011c02301f108be9d68f9c81f3007413580f9163612bc010822f08923f9c11f8a4b04ee088c2278bc4845f2c6c77b822f0a5503e613583b501f109ae00e82c5095e3c2c135802120b2125c1b1426b803a0b1413582d12ece4162168c01d058a416c24c83631e15) (q (ReplayFast.packedGroup 6 0x19c228809912e212bc00182db009648d48ad81032b7204942a884ff198e145c072875d07f23052155c023001212a44cf85f70456019c228809912e20b6c02582ab0597028424689f52092179426884b305950aae01184a90012012c8a48cc70b4605f421a8a28847702842468b4b13ea11ec824422b80460024aa98003801212bc01180210456022c0018f60845700240338451004625c427d84a90456428400184af0046008400491492079000e11d8003045508ee155800900ce08ac228823b246a04441eb423b8476126cb68822a847700248a4822b04763f5a155c009011645247af428b8a02233c0f5422b801208acb72808b1d7e0024145859b0046125c22e84a916f212da145c22b2dca04960928efe84bb0e94b5d422b8012117412e951d046a008c092804b1dfe12a41f2941d0cd214442cd843502fa08aa12ec009095e008c010804b04ba123422e8c1f15f90976257802300423c04004812501163be4011825d092e196c6a08d45078a3af212ec0091d923c4c77782570b9e0f9427d9429109a119c439886d2799082615581ac824b4524004402380124524011401d84a60072015c08b0411008e01183410011008e01581250046125c12092cf001109060c3964910990496120802380460a2c12e800901160494bcc84df24f63d8a092c15f00ce11447c6927b09be451c235812508710976145800904ba5e6426f842e84bb0024045802304ba3d82145c00904aa008c14582f71e5d0a2e004825500460a2c17bc5892f310a2e004808b1d96097623b853c8047008c004825510ae3bfa120c00904aa3bfa011c0230006002412a8f028047125cb688009004609542cd9437048221ca12ac45113ea5e1c824424188ee3afa0c5c06708a25db200ed1650fe221d42d484b708c2118c00e402b895e1c7a011d35100110076004804b22ca057c9bc40098012008c12a8e808013125c2d18023003a00ac2c2800881c71aa404f402b84aa00ac719804f125a168c12a849704820bdc0c58e7f0516038a120c44f04ba095472b82411ca5097612a800900460074744825d1d090bde12a8e8481c7008c00e82a7001218cc16d89db22de09d40b583b6805700ac12a8e32805700ac0368da5091a013c05180090c66113c37393e909a627d4280807b01c61cca171d15d26fd0a2e246946e84ab112401195eb003900ae011801d00120a9c31984af095601b435480a1009e123422784290856027c26993e926ca160c27a85050056433c8e0836706ee23a41838b4b293e1f8a120d04909be27d42e380090b3613f20c5c0090046007425b88751386253c281413b80ea27ea073d2fd20dd002607380091d0d039e004824102765bdc073413b848200240738b1b0012008c00e84af004204ec72088391cf104ee004818b0482039c2578023003a0a9c010825505120a7c09d8a8b17c229a212ac497004600747238e2f0b46305a120c25500120904742804f296e113c82484df0aca39fa12ac00904aa5d9c07342558012062c257802100460074153828b0b360952145ce531c7a39d4bda95031d610956011801d1c9238cc3058e6a84830024073418b80123a1c2578021004600740c580e6827738cc1258e6a81cf008c740400981ce0904027892d01ce090409d800905b609547b0828b0cd601ec257826b0ac23e9a145c00902763d84224805700460074716904284ab04ec00486dd1ec10906011801d001204ec7b089a71e01078e14490428277008c00e82a701ce113c8f58227047e1dd2004c0e703c6013c09d806d01460b6c011801d04820024227807b13ea4fa4a52873280131234027806d0956380c05182db054e12bc35480090f1e0ddc22786e713ea4d94824836722c247042c18b4b0e4a2ffc87c42418276039c26c81e381ce01b4120813b0046007425582a7089e4d940388255048625a419a8db7095e078c22483270d0e437a12ac0e70482008c00e844f0892089c5fd42418276008c00e84af054e1aa40f184970b4212dc1f79042833f0a9c5258277044e14fa0c5c2a70b8504ee011801d054e039c25780210b85039e011902f027643a4073413b8046007409d8efb134e3d6a09dc023205e008c257802120621264011801d1df61124113947310ea21ec43b87f110761f9c871807f264606ac90a40e780460dbc7e940b1a90a529202ec2a7044e371a011c0230b1a0172011c0230315017607384af00ba0a9c01191f880bb008c05882e30046017474440238072008c5b080392be2039c01184af048102d60d58a0280bb02d402e82a701ce12bc3858254816b01740cf828a80bb017409d80b104ca126414580b518fa00c49c240b585ee3a1405a809d0516186c20892e6816b02d412ac2f71c9102d602e813b01620994145825502d602d401886e884ab0a2c348825485170bdc0c54241854e4e4a09dc2411c6604ec24c803f0516168c607428b81ce3a1c120c49901ce12bc222802322da4c2c15388750e161fc44bc95ff1d9507762d88aba833f0a240ee418b81ce3a1a07cc40b1699039e257802101f23a2407380f921d2551c73540e7895e008407c8e89033e039c0c5876b088600fc9858bdf29e1039e073819f81f238ca073c44301f2039a0c5c443027603e471982a7007e4f24a7840f9831643a407c8497088a12bc01084b510ea21741b5418b875e) (ReplayFast.packedGroup 6 0x8c00184af05ba0002011c0230076055c166402381620024655801d0046000ca9a88751386562c7af40b180460b1c00e40238012008c65580230002123c00e84990012110ca9a887310da115c9f484fb0b460fc4ac88f051da61d7c2d8839715a9008e00e8023054e12bc004844308ae2b042d181a680470004247801d004602c413782f8816300240009359000612bc300402380063afa00ec009004632ac00e402384d6000e07384432c3a000c09382a70046039c058849b08864f4c4398cc1018902c6004806708ae0264000826f0142012416d84af00422daca42836708e611d40e085e10bb603ac2fe965309fe02c436990910eaa02543ea850b26061352073c0010316039a001c4af0012049c153818b000200840018f1d08ae110c6608ac10b463cac0d3c1dd09a9049e011800121d2062c01184af0002008400180091e1e3c74131844308ae561466085c71e565b54093418b834e0b440c541a7831654d4439822f0712069c23b9016845f062c221822f0512069c05f84af00020084004829f08ae2a0a117c18b0886069c004802300920004120826f290a08ba120c1a71ded062e0c581a7909a528c0d38241000200249ac82c789623bfa120c1a70886000416d848f0046098c1ca800908ae049c2e39584824f00041318009046a12bc01094b303f217ac1908bf881cf12bc01080032061008e1208127058e008c073976905ed0316852849b095e0004010818706f2031217bc36b058e049c24d84af000200840048ef320120bdc02385a928e234c40c3887d217a3fca1b5c023024e0b1c07384af0002008482d96071fd1039e25780010042000c828906f0b5212bc0008021000600248378f1d01ce2354023818710fa3eec4118d3128924182163c24106d65da41b78127095e000401080091de6011cb8d85a3030e21344f082c686d70dbc2a881270046126c05f84af00020084001800900e64b7c7fd80472e36061c1b5436f824e008c25780010042000c7f4888920a10dae83083e7049230d4962412786d6551c1c4812686d7008c0c5c3890315049e7e78023824e550c0118127001200049ac84af004222247794023824e551c093849b06d60024011800086c31dec0b34127800212bc01080032062069c093849b007a3652093c1a70936000416d8003001236c403384570b46061c4268d9d06c2057c0ae877b1fee3fac0938ffc86c321ec43988b710da059eb5a8166834f00240d3800086a3123c1ca422b8dd6068a0d3d3590039008e9ac8ee480030d4400084432c39000600484af06a2365c0008f61034e0d84011940100020d442218cc12079008e000902502b2008a0d3c001001212bc00181a71ea222241a841a786a25da40008fd88047008c2d1884d030e27844e94023800240641158009095e0d446cb80010046069caa18f6c86d7055c2d197cc834f008c00484af06a2365c96b402386a2110c00080231fce002425783511b2e3db42e995848047002425783511b2e0004001836f06d63b2c0118b6d09ce3cfc9cf81a686d70dbc1a8800906d6011c6e58b6d08860d440008cc1275a3f1a1b7c36f2f2e0d421b7c001001212bc1a88d971ec20d441b5844300120004812836f200e0bb422b8ee715290dbe0048047095e0d446cb8001253a115c0ca8373147d0dae1a8844306a23bc4ac240239d96008c7c4436180023c021a8c003205e000642b80008697183c0ff43418d3243ac64687ce8483126c12042f9af7a0022092c49102490bde2c39008858f569c7f941258a920492155c1b3103a03b20e9c77b1e09059e33884250b2d0006ad08000822f095c27381670c6d00060018009022e0074655845700023d6c426887300060e248168507206100060008009008e500416382aa8003002465580031eb6213443a882700065e0c007800103a50b1e426887d104621ec41d85a30012115c03383e72bde086c04a81112b25045e001801d022e404c115caa90011045e001811720260024001840f08ae022c115859b25fa21cc163939f0b9e537423b84a91ff50b1e023806708ae2b8c56b8093058e515c66341178012011c00182f7092e3f845b3884d0b46173ca148cab10e6045c2338f6710da41440c385ad0b210bde0048003008e12bc045944d032a07d42d18a430b62101435284a9198d074e0e98fd28557000c80f426b80063d6a11dc4e7034d08ae001902c8317000c809412582da15fa011c0471b95007677d8003895e008c0108125014e00742d4855100060f1a00ec4af00460024001866b229209aa001c00926a2002411d91490556000c00e8f5e80070aac004806708a20264257800305b608ac01182cb22b625c491a81032b72452427d84a9133e08ec0258ec90b52331c27f850b092e062c0728ad9228e574440b91610efe19e42368ec31d761d4c1a587348557000c7ab823b801208ac01182db05960aac8a4823b09365b441be42cb8952267c2fb806708a202644b8804b05950aae01184a90012114424d857b047612bc004802300424524794423b8012008c0258125095208ac8ad919f0476094c663818b0b4607a453a423b8012008c092914900ce11444b884fb0952428400190168183520c3f790a50fee20ec12983870442003c15b81a901810496011800908a2019c4b8822b055608ec1558023001212a44cf85f70456))) (q (ReplayFast.packedGroup 6 0x142c28b83410812169440b8cd506ea139ca2683c6838717340f5845700e2307c0e18499000624241f285010952115ca2c8071183e019c4708047051600bc6638091294a145c5b68341088a08643bb86ad19c50cae0c392ba83d7115c0388c1f0386173448483e500ce000c023944d144906060f5818109360ecc7408e871cfa1c4c61987f521921fbc2088e8502ca139c90b832b172d1c4e61987f7115a094c2548483219a1864344950b1cb90ece24d8181014e07ac1d9808529f613eca2d84550952542c8508fa10e2640b2399c4a92142542c8268fad0e27120cb3886790d110ece24d818103d60ecc2f7845509521c4c397c6af20791c4ea2d8455090659c4b1486790c16055c389933a8e57003c64745efa9f613eca2d845509524284aa490591f66120cb3886790c150ece2f78253266e30cc3f790a50fee20ec456825329f61404254806711c2012438f8dd51bb2375c24f8c8f0b9a433411284db030a017c2f8861d0c3e0ecc162471fa8b6115424196712c5219e4305815718661c4e3fa881f2a92061cace8faa8bdf17bc26ec0a709ce13722f7d01728b6120cb3886790c1617ba2e2c5cd235d126e0c081eb05ee0b3425484570d5e012403384570126086c1f292350a1604442548cc705b60b44aa481ff0d920dec9a78444830307ac24d81810b8a3a0422986f989521aba2e2c1eb093606047198e8508a6121cbb984a917fa50041198e7d1cfe3a2c72e81870b4a17120c0c1810df2503c77d46f98952115435745438aa231e42e689a28303503c77f940f28b6115424196712c5219e43058ed31dee3c140c08543028a127c4da959c893707ac24d82f68dd3457c4469296893712a424d8457059a1abea6e9176893710741f284fb08ae019c024800305b60b4424f9401088a056424d83e7253a0dec46b89eb102e20cc4c441eb83d6555474086e90d5e1bc6273927a8dd307acaaa86e18d3612a422994231d091b762e6921683d71abc17b84a900ce238411a8049054e1c8422b8669183e0f940f5807128b248d4280851102220d04364c2c702ae25e40c385a5131d1abe3579555285e38ca357caa905ed1ab639f8745076d1aae2e685cf03811a9626f88aa8d27173c4ca468b814a0d145eb463b8e7a18ea344c0a50a9211fa306c6270042121425280a10c1a11fa342c269284918362b3859a8343068457c860d164519b6188830d0336344a32dc04b0cb516a62e385a88cb702948bf865a8cbf189c01084a50b124e342428cfb04ce5a5417785ad0dda4ac232dc627004212942c4938d0b0e330a32ac4552339193e84182531e55192e7e5954920e5183608881b10c1913f624184fc8c6f094c001460d960a2e840d58b288c170294be0460390a63a62300d6eb028114ae1f3852a8bdf55247ce44dda4f63bda212c4a1030e1374a46414b8296057c217418b884a2e140c543458a961534a21834485ff480417f86f71c1d17ae8b0912a8bd348e44d645e3905e03c22eece71041a396a2e1c5e3209903f6aeb80fc8a5b590c296438b89560e2a1b6c0a306d9032e1cc80ca8a43380c290405d80e6017207ac78f01e916f62d295e68b0b1b242c24233a7ea08ca21dc44d08750b2e9dc82ca85df11e417745b38ac22f6a0b4c30702d116b62b0931c8b5315848dd45a3964e00822d0c5612185166eafd80208b1b42ac01045898d26008214dcbfd053503d633580f48b0f122ca1e45858d8236ba2c1c6552f3d08ce24882328b03094c20e457f853e2a122bdd25119bd15c632f96952349159674685e31d41158624280208ab71294010453f853e28e229ec03700ae087c8f8453589220bfc37886f72b2d14ae1ad8181147220fc54045158c3609448a2450d8072111c56842ab8302035c155443b894610eca72801b2821141e34e913c8a070c642fe938889fb16cca4044d98cd6255c69f828912e50d7e824857122dd0006000835e8973000428644b780021a2a25ac001281112ce00093fe89630004a4e44af8002341a24dc00113a9126600087bc892f0004972447b800259d223bc0012969119600087d288c7000469444618002385a225c00120f911260008e12888b000481044438002355221ec0011e4510c60008e3a885f000476d442b80023c9a212c0011d51108e0009000883b000481b4409800241fa202c00108950fc6000905687df000482943d780023c821e3c00120ed0f160008e10876f000483d43b58002419a1d7c00120c90ea60008eaa872f000483c4395800242021c4c0011ba50df60008fb886f700047d1437580023f021b9c0011f850dbe0008f9686d700047df42f980023f1217bc0011d050b760008dcc85b7000480a42d1800240d2166c00120550b1e000903a84d700047ae4241800240e2117c0011ba107760008ea6838300047fa41a7800240120c5c0011ce5049e0008fd481d7000477640e78002400a062c0011e1102c60008d56804700047c2401d80023612004c0011ed1000e77e800190ae008c00084af0042002400e8443000602c407380c52ed63c0a073c4af00020084b1885a9207d031625780010042330480440b18012000c03080a3003a110c011800105b612bc010848f1c0612ac6558457092e4fa49b2945d096a57942d184fb09fe21cc779886d009256440178ee10a9211fc342920711d21d9409592aa8007) (q (ReplayFast.packedGroup 6 0x49ec26f842908d658841f242cb80be452416841dd8b220774165843129e61ff440986b100c910c602f90f5088a1ac402f844f2092137c1e2811502b201eca7984b90bc50b2e35883d683bb164402f84a9089e0b2c218846303ba013c246904913ea056c24f81870dce137c27a925d110e428c43684650cfe13ec14d42cb8042017c60f8003091a0b2cb82459180be4524227913f29ae03ac2188223022a015ca7987fb03a114b675788af26c10ffe1ff852c830318640c045558816458c53745439c62155224dc0210839126622090c488cf53cc3ff87e70072015c0398447218a4cd49ca8fe6876b00e42239335044e40621d9d09308790e1e208916a83872e5c0e1436b8b121f121a2c4850f890d06131834485171cdc13385b280bf017c01081c188a61632094d1cb0ac5017e094973300bd04a602f828b06d60b342528387090e04a44b286b1076504a602f828b059a121c25280350b5e04a40e083412c510706a7987fd1026070494482011f7907069448fac825300d403980bf0cda1a240e081250c5a1c1c381812913b22afc03c4387806a0e1c03c84830b5e271a1b5c2cd0d36129401a966906d60e1a1d9d04d040241c21c3c6b11e310df682c820121090daebbf8341888201e2194d7a11ded0a2e0ea805e840304540c394f3246e188a0eac039088e01e20e1c8a50c75070634492fb0c5e49e20dec6972829060624f81870b3e14ec5b792c282471c4429b40c18d1205bc9324065a5120daa02fc05f1d02019402f81c30302030473b889d1d5d03060e1806500be060406085cd024609643b98e84824739b41a08e748183017c0e181c10302019406082590baa1dcc37040c18dba39d2032d41f0381017e0e081c30302017c817945b29f613ec22a806501825ce439984a9051642847fb40c180ca53ec254806711c2115405380bf054e1a6ca7182e52c8e132c23785012cee331c2888157003e025c11c88cf051e1ca434686e3028207d40ba8b2c80cb53ec27d945b08aa00ec05384a9017e120cb1494e32e72508c39986792836182c3f787f518ca07d4851881f23fe56747de405f838206042078455038612a4032805f0bde030407bc0f7049625e43fb882d2572323a07bc6af200d03062f7945b08aa12a424194232c5219e4305815726761fbc43694fb09f6030412580f70a725e9c2e9890881ef22ec7e6849f070d0306aa48f9880bf06040e181c100ca103c01d85cd28b617cc060805f2622138c27482590ee6055c07b93130fee20b4a9587d9107622b412c81230c7a0ca416c8221037a187cabc86130df61d2207bc15726261fdc416952b0fea207c456931109c613a412c87731bea061c647800f114e075407492cb0c7a06d430e861f0b4a1d2202fc5cd12f2055c3fb87ef242e46bc456883b214a3f946da8db909d2138c129863d093e323c961861d0c3e08940c2805f04010306241945b09521154a1186790c16055c99d87ef10da1fdc41d88ad00ce23842fb81210b9a2424bd391390daa14e433e96290b5e1544a7d84fb014e19ac1be825901ee5064965817306b60ecc12c899b044203041429579113e33921d9d01d070f061c2d2859086fb120ca2d84a908aa508c33c860b0e3e55247c8434189ce17c20f5c1872b390196254806711c253ec22a82a70d360b94a7184cb2c8e11bc24181eb0a0259dc6638511003e025c11c88cf051e1ca434686e302825a2c053806483d71154a71848308de1a6cb2384cb054e0b94254806711c2103ca7d80a70b9a1404b3b8cc70a22007c04b8239119e0a3c394868d0dc605040ab81751455070617b81c3030207ac0e0428b8e560e1a0e0c3b5038209641f284fb0b9e115c254840f2a160df40ab8c8f2142003c1d788a7088a05bc51541eb883a060420781c303d61734053812704b258ca0f5c18103860a9c39083e50a0213fc60f84570952019c470828b03d6173490b82d0851700ec2e6897902ae1fdc3f791af105a429409382590d9248c4074800f03a907ae03886990b6243aca358cda838706040e181eb1d0206040e181eb051638fc73b84532efe103c11f8e93272a53e2145c181038607ac1a0828b08a61be474243759cea39ec0ad84e70dd10a2e24384a9017e114cbb985af17fa5dfc119840f0b9a0654145823f0b9a103c0c38b951752169445a428b851639ea1a0c181038638cc0f5d40f1df6503ca7d84fb28b6115425481eb093e1abc79484832c52508c79886790b4a182c40b8ede83d7503ca7d84fb081e11540f583410766127c2548375049a173403880bf030e1abc11084990d2e3cb42d29579106a20cc4a7886d2b02119c2c8449988e22ebc5ec823c8767150c78543758d5e3bba1a0c5cd1212516c2fb84a900ce238422a80bf0aa2120cb1494230b5e048433c867d0c165e9c0ca8547227224e436a83410b9a061c5d28ba9176a138c37e849f0822169480e8d671dc609340a288d72372229441988250c3a187cae783290e910d0605f81951dea0a2e0c385a5175107ae2e684a900ce238420794fb08aa0a9c34d94e305ca591c265846f09061404b3b8511012e461411c88cf051e1ca434686e3028205d40e58a2a8387060417b82cd081e070c22b800300e2019c02390b483870f9428084fb0952115ca2c8071183e019c4708499038610f42118047093e174c1458cc70122) (ReplayFast.packedGroup 6 0xa2482640f5ae66019422984a301ea10e4173c055191d03d603284a308a6141407a848509890b8e4ab8d3f0512253207ac065283e03d216ed41f00c903d6285850509fe13ec26f817b00ca114c0ab84a300761d3c27c86bb0dee03d416e85650b8a14b216ec0f500ca114ca2d89b3247a055c03284a30076029c52580af0fde429485081c3a91a405a07ac065292605ec03284530d4603d40ab80650946428483885c5210905ee0328453094612046b087e102f506e65c2903c82f701946b08dab09fe13ec251845317fa055c0538fb727ee006c0288bd30d8a4704a9383072f120b740dc81c3022a05ec2ef86db033a05d457f8afb0c222c0a0bdc11500ae01942298fb700a2055c0bd859924750b7615485b505c5070e03284531f6e01449fb81b90942019425190a11d66070c12dc5a505cd06e625181b88387399c73a8b850a85062e22c847c8313186c0e1416788be59da079c86d214a1284276406586fa01944bc87ef214a5232032c08d00ca090204cd59f0a3a4dba032c189095225e43fa90c900ca059c04c958b05a1026622289790fe6202c3f790a502ae1c8401d854905b6026417683b124620b1c00680f32605059eaa4837a80cb12a44bc87ef10da428c3fb88b70312128439097330316061c232806708ae5e4c16d806504ce0d44aa4816705f1062eb9982f712f21fbc43687f7116e0624250872100ce115c0c582db05a2099c0c3959f06a216641b082c683171bc42544099ae660bdc4bc87f52192019c22b80992b16049c1689235188e0444364418983160b344bc87f7115a10740c4825b2579062620e85cd12f21fdc45687f310be323c007841d08221fe40c4861b00aa12843f7886d116e00ec90b842119ba138c27484412c9a1bfc38d8571030e059c16e87488ae317d42dc41678ef616940b344a9859a062eb9984a9031513b62cf853b030e1964a9792c283175ccc17b818b08ba012c62684df24f60b42254d14905ed062e20e837d031625e43f7861b0cb1062e1689149011a5ccc1d48b1b031511f602885eb09da3eda231c5c320dd0f9601284830e12128c49c86890b7e2f4a1bec08d04810a6e2e3847d03ed085e20e825b0005080622c912a83d75f0c22241e984b2173c6ae80ae83bb085c21e4181ae220f9cac7417b88b23edc5db8537003645745e94151849a12a2046c17b02ae05ec02f81dd08b21294046927b09be3edc01891c6811b017c0ee84a502f605440dc8d65011a06020dcc45909020efa0c0c03b191e25e400687f51186207c7d881eb1f9102360a8817b00be07746b2845903d202340c0858d06fa3aba0c0c08d014a029c02f8d6508b21204252845b0cb613b427a9059210a388c71089d7007607ac23f881b0a9a1fc42f58b63015d02360c3849f00be35940469191015a1fbc3fa90a5103e48c402a81811d6607ac7484181894a11645fe80a50902116cb1284ed09ea307c6f989dc82a3077402f8459094a1a6ca11817b014e02fc0a8819502ea1a6c0c38b2c82a3017c22c815100be1a6c252927b0302137c3f78fb700624bba0a8c05f09021164252869b09861664a118d6502a206e424f818707c906e605282030d36533c24084a51a5e06e475741518c66017c2408459094a1a6c26185992846533c6b2849f030e46447598979191e1fbc3fa805510da207c0db843b0bee25c427d85050a1e165c7db8bb702a2014493541b98c4e47dc2c3854b0a9a15c45db417b80be07746b28459094a05ec0dc829b08c65d4c2c2815b0b220b047e482c104023ec22c8c1451ccd118e22c8481077e072a14dc4a50d365dfca1181ca837306e4231829a8953223c94b446380be0774252845909510a6e0bd81b90aa202fc0ca81870edd06e60bd805f03ba359422c84a50372118cba98585053610c41608fc885373acc748829b1ccd161602780a10902129497695c702ee51bc3e1945115f9118e22c84810b0a0efc2314585882e452499c8edd1e5a0a6e0f588d7103106e602f8d6508b21294a67869b2efe508c231417b82f6056c0bd805f03ba07a414d81b91dfd150e69785848373017c0a192ed030e359474294f31002207c2a191630372056481441b98b4a04540dc454380be4bb42408b4b006a53cc3ff87e700ae0454bda80768537061c24f80bf02f6050cb86805f03ba07a422c8481094a533c34d977f098638f401a8115135a015c3ff87e700ee164414d85431f6d0a6e27684f50a0a0a6a2a1c0510a85164622c912b0a87088c777417b80be07740f48d6508b205ec2c8805f094a150c254d04909be12a22a1c05f090212942d9858d098e12a42f184df1f6e2edc02890fd047e150c49b8a650e7a3c122d9c0a500be1204252869b040616cc2f1862723ee4e342a5854d0db6197ca6f8bb68bc71ac471f45b38b3e061c0c08819110e06d4be481151c850606852886d030219622c8c05f03ba116c26f817b08b21294254c59f0a761574a6e888682f7017c0ee81e902f6017c6b284a88b0b1b6c75744a99d0a4104218c187093e10c2231c187093e3cb471e84318b4a0f9608a85e883d31294b8e417b80be077422d84f509da196ca67914919861164252817b2eaa514c165851d012e07a413a417b80be196c2408d5f1ab616142f5817a859705ac97641dd83ba0b2c0c3849f02ae464417b42cb8596077402f804b08ba))))) (q (q (q (ReplayFast.packedGroup 6 0x128404e86b1285e084c73893591ff1084ea17821326b23f62109c15b285e121c73b853b0b3e09a43508bb0826f0b1430d806301da0834048942f0aa2167c09b8459232e276c42982470b163f4209bc6b100c603b41068091285e0b14250809d026e3f44118940f1ce104de2cf806301da0834048942f18b2214c2ee40638d62061c2cf820d01da024416284a1090e154416c8459232e276cb3b8853048e018c30d81370b1640a2031c5510426024410680ed05b21164b3b919710a61ddca1782ff0406061c162902505da3a1c8228ddd0ef61d040318c8907b62e7216cc59f0a76084c076820d012250bc0ad82d90b6a1a8cb3b81670882103c6f6857a85b30b640ad859f0a760c0481942d982b6061c29d8213058a128404988951386562c48e902e842708340768091036b121c077c6a10f8902d608a80ee8123061c2cf82c50942023410680ed017e0b6414492a30c6a200444b8093012202d42da857e816b40a414f8a39032a2f6449a82132cc602d4540409185b20b140c392a31002207c2cf80ed041a514c22f92ed008e091c0a181b50222024404b8055043618e216cc20d01da503c3588e7c858b0834076808d0d62503c74442858b9e0e120d0c43900364812079c77b14cd03b604680651e06068430d84a101da0a14208820d01e60274a7d84fb065503b610680ed01e50a160d0820d01e602340328f1d29f6128427d859f030e1094a988f07112a059caaa894f1e3e5cdcb59423780ca3c020a8c15b02a104de142886d012503ce07980651df606840dc861b026e0274208909324d2216a112c23721ce424a0c4c84310d2239c4598224826f068403280f31c721734208808d1c8204dc10681891c8616d43519492826f06840328e33065203cc09b41a180ca068478040f3834201942f180f303710a1644388a52d662e1c5e7410d89025ec2079c0f3110e20640c3859f0c361284106845900ca02740ad86b12f9249740da8e4309be044407485b51f6e14dc2978051021a13ec4c092ba834302340d0428180ca3bec2868e3283a70f2c1ec87cc8343167c14080651dee068429d84a1041a0194a468635030e200440f88970b2a1de40e98ef90d3a16d43b0815b28c21f32140c20d04ab1a841a242258ce217fc3d2420d82f6095411285510b3e465c1bd820d05990956140822526b20a14222837d0942023404e841d0462095416642318a76104430d8230850b08945b682818d620bda11bc5cd2c99089616d837d044a18d42224231a4fa2312112c37d05b60a2404680bf044a05ac14f810902b649d2112c37d05b60a2404680bf030e065429f421382d645c20fbd0e902f507cebca82cc837302340d0c0651e0506160328e3282f70194001413780ca3bea09ac98329850386948809280530ba401480e11be64902098c24f05b503de2c082da81db02346d540958d4259c2049c53b26a9019603282e7011a0194a0f80f7012a03dc049806528b625e43f790a5026a4024076831302621b1c2dd8167200e1e1480585cd0ef62ba209ac0f7207e03dc0dc813181ee019404994fb09f6552c15483b081ef0194a7d84fb08aa128c85040f589420d8480e409580ca36ac8164093811a03d404a809312f21fbc85287f7107622b4032848301ee377caaa94fb09f6115425180a703ee127c85092c3030a389c841905b0c9e0a0414290cd0b9a0b6411287190c3a0b142f8409582ae03dc0329555014a255c6d5864b0abe1fbc46b8fa881270194a2d84550092019c04a85bf1366024a04ac06529f61154251945d0092019c017836702ae516cbd38131026e04d404a817b136608dc35d81f30a1e067428b966d0f8206820fbc0651b5653ec27d84550946428483741f382ae019422a8187149905ee33487be812b01946d5815701ea0124aaa945b08aa019c01d80a70b76549c2f389d9012a1bd40888b35048e09e405783ab0fea0f7c40f8187036503d603294fb01ea128c28881f281ef0194a7d84fb08aa128c16e90a112f21fbc85280652aaa070a07ac0490ca903b60328453094651740ab803b033603d44bc87ef0fe64294405885f05f2019ca2d89b30bfa0b740bd823101ee012404a81110a22115c210846308ca12a423e81f705d603b406a800d042642ec4ab44a9a91a416223ec65326311196484926322cd118e2e3841924c613641094421884246ba22bc4e722be10864d580f081ef019422984a3033603d417c82dd02f608c44bc87ef09f603dc15494dd076325e43f7886d214a128418997592a8240721b0c1872a790c4ea468fe481ef25e43f78065094603dca6e90588463019422984a32a961cba0bdc2dd00ca0be4a2d89b300ce03d42518453033605ec05f8633046242bc6ba80970b9a103c28b8a5d0c222b92118c23109ba405a17cc06505cf507cb99806508a625e43f780650946537474242e38b9a485c74240f580ca03d4a0f817b2e6640bc17389790fde019422984a305c6537430d817b00ca114c01d8463215e4b347fb42e381e63a7a0cdd285087103d6b99817b00ca114c2518c8f00aa10e427d80f52a96507c8508e9e81eb01941548c8f00aa2f4c2fe83130f16114c2518503017e066c21c84ff09f64cc4362800d090a03d40bd8bfd02ae061c85082e305f241c480e85af16860a243b288b115aa3ef217cc1870b4a1dec5d68b9b0b5e) (q (ReplayFast.packedGroup 6 0x5e417d8000820f090405f808b22920354015896b0b8e01cc07582db0006472420e825302f503568a480bf009601840518107023250b44b5845d0b8e10a4626846b08de051409b868f0d1a16ec2e0974d005e0b4409380bf0116292c13b800301aa05fc424803d01561fdc456841d0b8e190c3a2837b088a04ac0998154828b02fc0458a4b00e603ac0018185007a02ac0a287f6830b108c073817b82be5ada0a2c41d115a49cc120413780c2022c14b90b482331c1405f8a8900961174214846b1519041e05f8061009611744d484288207040c18c8309017e022c0308119047a31ba081c0bf1512018404580a3239204dc354845d023231bc081853304121e3c04f41038206041c18e83150612012c2169091270504de05f8a89062a0c2422e80de81f3055c0a2842e81eb1dec24e85a52da503ae0468396817f00dc1354045807e011407540b38136092c11782c70a82055c1f985bd2b3a0adc15981bb0e9a087410280b311a502d604582da800b4bbc002803d249a0dba04ec0350169025603684ab0e0102465c0816f0816458c654408d811a3a1404880371ed60fbc6fb82e52992011c0248f0b1fca055c04a912320b1025601b83ef1ed60b946fb94c900923f9422f8047299a41344de84a7014619ac242975b098e0ddc80e85d3093a1dec12d8fb1012a04bc23f86490c8a148c62b4095806e0fbc7b582e51bee53240248fe5299a41342e980471e16055ca2a8b89219e516a048c037259e3a12046ce8505a2019403082a70cd6129ca2a9575053a0854a2d4079894e0722033c4a72239019601b8f5e80c7091c153870b078e0ebc12989db07ad00de03c941f006d015e9a982ba806f019403c84872f6201e40328067285e018c01b8057006a0454a7987ff0fce01dc046923b0b4a088c805408d80c6050c0ac942504ca408a01bc06500f2019c048942f006e02340319009210e3ac462c828520c50246048945318b2091c0319041006e16943bd863f00c6408a048c06500f2019ca17849f006e018c7598e7504b6173c73383850c05019e04e807900ca018c033904d03aa503c7484067817e00dca46828910061ffc41d87e7222e0244033809500ae444a033c0bf013a061c24f806320be07540334091817e52343fe894f006e186c04e807900ca018ca298091048e433482f409d811a018c04e903e817f023409b409d80ca01e4a07809d030e127c0338057006a0454a7987ff0fce01dc0318227202d019e03180371d223a641288066813b019403c848700c6024404a8057006a0454a7982c10ffe1f9c03b80bf006a045402b94f30ffe1f9c04e8076817f2d2c1138fb0813b018cbda4095817e024603c806500c60b2c04887fd10264a247d2409180c6070a033c3e700cd01e607c808d04820194048803700f2104424f861b237251341bd409185ee075403cc0652dee0b32032c17b283e0192033c2892589017e23c86290c56191cb1a4037812a0274048806700be018c03c86a10d3a00dca2992ed2e0e522c329916329ce2ac42e9902c806f00dc05fc0631d0901e601b80631d0a023404e809100ce018c05f93592f5e5c1c14f916308162a041bc9016806f0234a7987ff0fce017c02b8499030a53cc4008897103e061c09b809d0122019c0dc8037203a16942188433094603d40a1901109f6068201bc05f006e027404880670d0a1a840a180788373019c04e869d2829061609b805f022a14f204ec09d012b507c0334091846e019403380950121019603180651dfd024604680651e06019477b806700c6019414482a9030a16bc0488f2c830b2f9c033c17b00be019c20e40f980c60b42033c06305a206e4033808d038a240c22281850a9214d40f183f1057e0f9c17680f883c702fc481808d053e12bc15f840b22c62a020c2c0671206061422241b982e211140b68067030b02fc046829f048212bc16d852b06f5019e13482a70e424d64249808d00ce0ea41a88037022a0e5405d808d028605c40b6844506e60bb41f582aa80cf48649ac817102da11140c287fd0102019a0c2c4a105ee49dc1bd40ed863a0c2c08e8d2280cf0bdc4e7837a80bf019c02f81f70839019e02f806721d203b209bc063207d03b60768067285e018c09b90591d265de41da904e826f061409b9024830b1b7c033413780c640f409b8fa700ce08cc251845317f904de04681e300ce50bc08f80bf011a0a7c29540eda81e019a04ec0632079019e033823681230fcc3bd92c30b4a200c41d88b711360ad49ad867680cf018c0328eff013a019477b967103720a24048804908be027404680bf0946019ca7d945d053e03b40c38195129a0d9a076c1210b5e121405285490d12160c017862b07ca15e2048c0910309027604880650d425a747194091837201cc59c80650502025477b405f824e017c0328ee480bf024402f808d201a018c8038fe7291a1ff4409809d1cee51349448f98813b024402f8063200e5d4c2338ff880bf017cba980631fad017e03180bf00be507c7fb8fe520120a2404e8e752e0e3fbc14f818707ce28e488c8a80813b018c804850d1fc902460da8fd880f3015c03c8115088259ac91d4063826e018c076820d012250bc16284a10aa2056c04e8459239a465c824967710a6137c8078fd10b3e061c3a080932522158a04ec13700c603b41068091058a) (ReplayFast.packedGroup 6 0x428c009880b249a0274144417b9106465a075c0bd0c3603ac0bd820d13b6091c4cb417ba85e06e20b7c2bb285e0822075c177030e02f4135822701d502f603280bd02e205b40c0975302f606e40b7829f03c60f9c2a9416f82f6060405e8171037204de28a826a817b0604ba9813702f6186c0b781c3046e45140268247017905beba9825b026e5d4c0c0816f048e58f20b7c0bd009a0874223816e830305dc0c34137a83e04da0a5c44708a62fda09bc17b02ee071411f86330cd6023416097b5049a58f42298137209227d40a58d612302142428585bb022a2c3c3028b0a82f706049a9826513b604dca17817b011a186c22988c083030604a0f808c8303094413982572c7a0602139d41f05010946a17941f02f506060c0941f026d0606ba9806482ef503c05f416f8426503c2298221030e052e153807323dd03ae1288180816b514c05f40b390da239a00bc6cd2825004e00b80132c19026629d859f0b1d018ebe4901c808b094c0dc402b8e225b8a002c48104b50006062844505ee02fc00097071b2e0d12000c00300c600ac17b800109be02fc04580051b2e292c1669149074e03aa002c003000a018c01582f70002137c06284450c66052c1668045003202d425880ab02724e3c3fb87ef0fea110441d889b103e43244f980eb0a9205bc04c959f057e1664059839502ae0fccace82b702fe086c86b90dc81670b3420881270bae02ca0a5c00300c600ac17b80bf0116452407582db05ee000426f84b1074d0016015800501d603e400182f7229205da002c0030296018c17b800109be14ec002859f0ab90016443889121461fe4002406385ee02fc045800300c603dc0158d97059a4524075800109be0e9a031c2f70006474c031802b01d6057c166800109be09cc99d4063800602fc70182f7018a11140ab800109e613ac8e982cd017e548426f84cf185900ae17b80bf0042365c16680630056000a031c2f7000202fc0108d97059a452426f808b00c654241f742738fea43244f9406385ee02fc00084df0042365c166914902ae018c3fa90c9019727cc1684063817e02b499f8062818b0bdc06280bf000209cc1a581270686012405f95210656032c0588441091e008405f80a300c2000425584d106ce4bd434440cb824e0cac22091eb059a02d40ae80cb0002137c13e432b819600041b0832a81970d0c05f808b01950d861a1800109be000c0ae89908697365c1954343817e0004bb5832b89e20b3213ec34b2cf509ce062812704e602fc1ad827d02c205f419582cd1b2e008418e80ea865702fc045835b23a6234213ec0bf2ed60d12139c0bf0116091c16880cb068604c64ed82cc819704c400140c585ee155c05f827d22920b346cb835b038a00045a4808b018a0ef402392d101960bb454983e705b503160ac80bf04fa45241668d97000213cc27580c50712481a062c001018a15dc1ad80bf011645241668d97091e071426f82730cce171c8d78002818b02fc1ad81c5011609cc05f808b018a0d6c0e2800116920bb45a0427d838a0d6c17b80bf0002022c19583c507de03ac22482490042365c166845d169212e485c815902fa09f45a0432b85ee0cac05f8343068b00ac1664343882e0c72195c2f7017e022c0628161038a0d6c0be8273143105860ae816107ad03161ad96a104920312194d3d926750c7605f832919560c72194c2cd09ce5424001431d83e60bda18ac37b059a167c0c1919886270d0c30042ff8d320a5425690d301a24be40348191171503c617681590082092410f811503a203c40e7880d001e1fa403b41d1822a20ac416880d0fd6426400681d085f7124497f41ed8b3e4a240c181ec806f00dc92d42f9806e4b22174c0372d550b9e01b939e85cb00dc6c442dd806e395216cc0371cad0b2e01b8f7a858b00dc7b642c1806e3daa15dc0371c950ad601b8d82855700dc6c0429f806e3cea14bc0371e690a2601b8e44850b00dc7994281806e3dca135c0371eb1096e01b8f5a846f00dc7a34233806e394a118c0371a21087601b8f4a842700dc7a2420d806e3d22104c0371c8d081601b8e2e83ff00dc75f41f7806e3d8a011c0370045078e01b8f7083af00dc7bf41d5806e3df20e4c0371c9d070e01b8f66837300dc7ab41a1806e3d920c3c0371c91061601b8f5482f700dc7a74179806e3d820a2c0371cb104de01b8f78820f00dc6bf401d806e007207dc0371add035601b8d8c809700dc6c54009806e0022000c001017e012c08380d5026e05f405f808b01aa041c00082cd1b2e04dc0b9854901f64c0c16340fb8f1e03ea09bc0d5028604dc0a2816f000205de166933b0fde0556851928906f5051600082cd00e603ac09b80d5028630a499d4137820e000a06ac107000602d409b844501aa02fc6cb807303fe051407592170c1e476a0a2c001017e022c0eb80fb058d04de00082cd026e01ccbc980ea826f02fc6cb813726de0dea09bc0d527da1fbc08cd0a3251102d605a80be820f32ac05f40d580020b32025c0211b2e0b32000c0bf00c2028c025914901aa041c00097811c1e12344ed91d928de0784017812b02ed040e06286370879000608380d52392040c8a4804b228e1144236846f085a179405f8e0308a2358c2568a890096022c03084db09fe0c14ad188df079a0f6c1e9872922c21cd426a852104f2))) (q (ReplayFast.packedGroup 6 0x1a5c2b58145132a08ca0bdc00705b905de18c8069275505be3bd861b093a154429d859d0e7a277c4f18cf10312254c672414b800e0812085c4f10e2e109a084c4a726c503568b290cb2815012e36786bf009603540b7884b0ac2179c0bb845f021215840bd814a821305dc4258483009615840b7810b014e035409097af0211052e1538121061e0c0c1729521029505ee2e6812115c505de68c80d5061e0c0c153824302de012c42585610906042c05380d50242089c0bb81091c0e16d42cf8c0282ef111c3eb97951c4105be025812109021164854414b847a19ba085c30d061e0c0c188884f2dc104267038e091c1a587c6a740d58096080c6e1887125d20aaa025c12129260c34365878d0b6a042c02580d50ef6042410182aa8217042c18686cb0f1a052c2da8de48297236c2d785b502420c3418182a707e61034ac68e0b1c4a052c27383f3024232720a5c1210da2146c63b90f8824b111c879410b894e048424094e8821304844388d2707e632c2073c4a301cd03c60bc801303ed039e25580be81af113c2ec86ef24fd02260448c3d0f36319a062d0e9006e01f407882db04d2155c02e831505a205641a8837b0042031407380f5034d031606b80c5139e201c851924c81e300dc06283e706b603c48839467022a281a078c03700fa017418a82d1054e0f9c25a80f102121d7c32b806f058d042601b83e706b604240ac8a21000e068c4e588ca82130314039835b054e3ba45e580c5054e01cc25989fe81e30d6c2aa8a6f0ebe441c103836880fb017403e803706b605b42a480f125aa48b2078c0072b320494050c5192ebd02562558e0325c50176003849300ba129ca7384592e26276a02ec04f000e124c05080210dce12ac701844f1ada1cc404a4037806e013ca5b805c81df16d4033409da52a031c59593ab02560844017405d806e11144ed805d000e111401b84a7092653a203cc3d91ae1017632994e6806f001c01b8079088a43a431584930142129c23f872500ba34042c4814b0cce09a452a823f0c6607ac205916314ad017602e803680f318ac24982710eae199c02ed0e9019100de01b805d1206111202ec037000e129cb538007006e129c1e08037000e01742c493fc80bb001c87480371206295411f84a70a0e102c81494ef09260284069805d08fe01e400d93670ada159c2d2818c80f3129c1ee84cc80bb295411f9029081616bc23c84a726ae1324323851f0db100de04e800700fa00dc31384750926034c02e80ef20210176874862700f2017473f4079800e514c324807880bb409c1538073047e089c079805d0d3a40a2069d3050f1a0f64068409d800e01f401b86290c4e11d4a1994b702d6006c26680cd1656042c998843e80fb0c741684037806e1114084800709260284255847f004201b42a7965f0d7a1b4419193310bfa0a940694037800e124c05084a721d211fc03e86bd0d9a152c04e8675204605bc07885ed006e3402078c493000e129c050847f00fa1af4366854b013a19d4811816f098e019c874814b047e2954078416f89ae1b3435e800721d2129c34e8589125e40a40a58785047e29542ce816f0982066a0b7c9b714be0632075d3ab00d2065c3a3409d800e129ca5b801b16560c6407586a1013903ae13890e9092617b4331409d894e16249d5407d8926028400384a708fe01f404e80eb000e153c46580070926129c09780b7003613349d58215080d052e00384a713764bb49ac8061138a04bc1ee40f1898216d4292878508160d5c81440eb800e129c24982690d42430433186650b6a25da05ec08d1d6101f624980a1000e129c23f807d013b50cc0b5854e80fb001c24980a1094e11fc2a7800725d21634220859b21d237a4293823f14aa27fc74c929b1d2d01560ad8c7a806f156c313859b12ca15cc1a3402382b6139cac5888b0fce202c01b40158f6a07ea007c0210045001e05f81b500aa001c04e89030179001e8748055013a06e41358039042604540ac821f04920bb40e880f1000e073c20c800f002a01f205ec447251e019205ac0a1014607fa02ac055016a061a04ec05513b6096a02ac17704de084c138826b037208841378271017e061c1f3823f14ae102c34e805c804f009c14d9110808302fc009c013054e05dc02a81c5047e093405e861b0c660104173840f22e6072410f8a5c8083015405e815b0026114c1268177209227d426f85c724e622a43f3880b030e00de020821f022a4acc04e401380aa071405e81770c6619ac00982bb022a08fc2e78223006e013ca088d610a1614142cf8b06806f070c207814a802703ac05e85510c36004c0bd8853053e167c0fa96d901ea06544aa85b503ad004e135861b02ee02f402a80eb006e045485888871116004c4059098806f15440e4817b13b600dc123859f08b2162a075c055017a056c27392992a3d015605e863301d605bc02a821d050a0b9c11d4055a85e01540dc416f80aa0604a1780bd01d6070c2438b4b20221d140bb822502dd06060bb805502de03ac05e821d046e214c7e881378e8a089202ac177030e015409b80eb04b501560758181042602f40bb8055039208241444055817a01540f6829e8413173411d4055809a028433592b500aa128c22983668303121c5a5821281d703ac10980bd090e05dc5a5946d02864a3492e88871116) (q (ReplayFast.packedGroup 6 0x1fd486481652f91011622c81ff0fea43240b297c9008a137c7db8051224604340c24045aa1207fa004c009038611640b280d70fee22b489182372256171c022927281af01148b240b781361044b069600816b05e405f82a901ae02d401d81f702f202fc05b88cd0f16114c0d0877b04b6111c56340b7890a128c05b40d7816a00ec0fb8179017e121459c823f09460aa405bc1a103320ddc05b81b8816b02d422980be816b05e40798267017e00ec0fb803d03fe1a84242853b0066012c977815f0b3e1fbc8d6886d0e6e1f5433086652eae18ac31480b5093a2ff406b819b2602075a079c0bf02f20aa40d0803d03fe00ec2ce853b0066053413540b7844e03ca05ac411093a14ec04d8843034218640a6866504ce09aa020c551048e099c1749370807b07dc003804102f100ee0c3803b1d0a05440b695e30076046405a82f7016e3a040bd803d08b22edc2e388be82db054408c817b22fa02dc74082f71aca3a2a05bc0b71d0e00ec1718118807705b40a895e305ee543c220815102324494740803b02f624020b6c2f70906129c0b686892ce20bdc33c840682db04640bd908d1cb900f605b8e87031204642788e81007a137c2e685f0817b127420385690be609fcb0b40b582ca02f201ec16d09be062c05e803d0a7602d4bc88e34831700f405b8e9302da3a542788e81016a38d40ab817b10d505b626f811905ee05b46b28e810d2e05eca22941482db062408c817b0096129426f848309e213cc2758e81027234744eb86891cba17340b641898232137c0bd83a71d0905ee01e80b727ae3a1a0b6c03d016e3a4c1ac8eb682a302dc743414fa90e4c8c2408d61089a0624151403d85ee00f4a0f8e84807b061c0a792e90079053e05a81651c6500f605a8e33029e39ac01e80b71d0e07a4744414f816e3a1c744861b016a38cc04d82f7030e129c0518d1d1a32053c7408481031601440cb845918921c94745977b1f6e166439e877b13f2137c234414f85ee02d471980b71d0e489c22096772ca1052e11682d6816f061c05b814b000102de0a7800102f602d471981a71d1605b405b83c9017902de0b68e89034e3a2c3bd85a51cfa02d471980010346054474083591cba055c05b415182a2053a0d3c2a90001068e0008485030e068c396862b022d068e0008187094e034a0bdcb391d0105b60e0800082a32ce4000414f9cd60bdc0a88e7d029e071411f869d1cdd054617b814f030e16d4bdf414f830e053c0a88e7d05ee19ac0e2823f094e121405183771d161dec1108a6682a3095417b414f85ee0704744414b894e114ca824093893a024a0a2c04b271a0bbc2fb8fed1a85046605a8e32822f028c253847e81df0bd40c883d101a102de2d78090816b02d473e80b71d0e06d417b40b7830e02d405b811713b6091c08c80bd028a09940778e890c36265a0a2c0b502323a5430d8117017a02dc0c382f713b6091c0279367028a397c0b5899701dd051608b8119017a02d474a849d0c3602dc0c382f713b6091c02793670286060c8ab88a52cae065c80e411985ee02d408c869b1cf904660c382f7016e12341c04117816e5d4c00040b7816a39f405b81871d0202d408b82f7017a129c08c80ef10a6099484e8e5d003603340bf8cd913dd046608b82f7285e02dc05e83631d01045e0c392c1016a4d4c07782f7297a3a042e68e6b070a3a2a05bc2f71d0202d40c380b701de121c2568e7d285e1a6c73584c9022e16bc74240b7830e121c05a946f1cd639f42ea90d3003602da077ccef202102de24380b5017202dc132817102d63a4411d8e5e816b0a9c0a5849101de0e840b680011cba16bc08c84412a1e051405a84ca8233052c24880ef07420004ba98e8102da39748748e870b9a010c20f811910b503be0778e6a8297052c17b80ef030e053c73b8e7502a23a044ed845929ce065c12390490b8e1a9473d415181de053c73b82f7090e0bdc2e697b106e9053e0c382f7009a43420a5d1d501df03bc0a58e86828b543c0bd40ef81de12440a78151017e051425283be82a3053c077814b054e0544740950f0e150546248835f26ae00020a7c441029e05447408441218e218c3ec85d5030e052c153870b09560714207823f049a03bc5978e8b044211c4aee861709820a8439b8aeb0f2233920a8c2a7038a03bc0a5893c829f03bc0a581c5054e24f40a78e8081df3a140a58e8705ee03bc8b7814302a2369c12689951d15054607782f7032e061a077c2f7030e093474085d502a21104863914310c622b48c58e8b01de1a5c74441519d020bdc2438187094e13140d193b302a1068e2da82f682a317540d1896302a23ae20d1c5d5049a186c8b941978b6a31220a7d1431d11052e0cb8037014e052c062835b29de39740a781a30b12183451641a3814e052c06284a70a0e00dc1ad94ef1d16397407a8e88832f01747408197017a0f0c01b419780ba3a0401b80a7029616842cd858d0a723a142cc844109dd040e372876c81ef03dc08141958096155a0c6c78f09aa2f320c4c8092e9e14145db4181a67644bc898414582f6004c16c40b580020aec05a8e8103060514102848700260b6425284c50b3206048cc8232830316bc00041458002051c1ac8253028a1a5c43582d8816b08c4090800124a602d410289db22de41244fa8013048e050c2e382d9094a) (ReplayFast.packedGroup 6 0x3c408681130e7e1bca089c005011600ec82f96671e250436002808b007641c4b338f2c81e3035c0a780048027114c00980048113114c00280890027129c243816929c64d8c262801301e204bc08b8d4d055d03c600284a7019a034400d82bd213902260028551016a095420392e9094e05a42fe86bb0d8e1db499190cf08a651740a780891a86144470188cb00da02fc045803b01e2111c08683f7020d03c60028551016a095420392e9094e05a42fe86bb0d8e1db499190cf08a651740a780891a86144428288cb1c0601b405f808b0076043408383f70b9a03c42ac8cb8821b1544ba486f2820f001400384a7014a05a40258027063e022c01d83fd05c2014c017812b02660dfc07dca230276285a044c0050096129c052802702d20224701831e81130014a498551016a0954044840726461acc9994089800a524c38e80052926154401380b501ae02fc253825502d202248e084068113001404480f385864c8a044c0050f164c8c13f80051892022c01d840708a617cc079966701f6022460882e1154d03ee83a861b093a19cc45c92f081e73c1439e80f102de3c72078c4470b9a3322044c73d011102d6002804b094e029412a802702d21a8c2da80d5016a038206ac6b70d82590c6cd8cca817f507c12a903d017e029c06a80f1016b00142da84a70d461324237846d0096029412a802702d2434c14a938d004a0c7c875802b05a6097405a40f1800a03542da86a30096129c0528255004e05a46ee80e1863e43ac38891c481ab001405f855104aa009c2538169011600ec0af92f10fea207c06a859901ae1e2c2038d43119617f4287817f0d761b1c0db876d07be26fc82240d7a5d2001206ac255004e0014974878b208a16ac56f877b208502fe002804b094e029412a802702d2022c01d80bf0d461a6c06a878b1e02214ca178013028600142a887770a76167c06b900f06024f0481740d7a04a02bc1f58cb70ef638ac8068115063e088c58a833b17e10356002825505920b0c266801b213a3c0205fc25510aa3c0205ac2d505a608b413d40af8e821cf481240a5800a01a40c780cc81472c7c5868607163901ee6af929b1aa501963a08063893a038498b40438a4a2b82020c8cb000900f677a8f2d01323c7a013c005094e0a440c880d0803b076c2e696a8802700142439367172202ea008c87f05263c02007c0052d9600ea004c06d0009001e051800581e6002403180bf000a00440038589055207fc00e8013001e070a009c07b01e5004600280bf08a603cc004801103fe121ca07977300765e54079806303860b2c0eb853b0b3a0fcc0ad81150e7a25f2008c005017e114c079800900c602d4009803b183e53ec27f933f0fea4324bc980bf08a6070c165801121621a5c2da83ff03c5004e079800900c602fc0de801d02ca4cfc3f987f510be43241ae97c90595001605a80630012004c01d80bf08a65dfc0ff80f3000a0aa40b2803301e6002403180a90fe61fd442f90c9004e111c194841f0b520be2013c0f30012018c0eb8ba728160a2c0f14005817e0024bbf81ff00661a6c07984a500c600f4bbb800505960fdc29d859f0b6a46b439e81d6802702fc229977f03fe1a6c2528bfd007a552ca7d955529c6140420782e72926591c2378cc70a1e007c9c08239119e0a3c394868d07aa05040ba81571705002601e806500c602fc052802703aa00240ff800700260b2a004c0bf0012059c0eb81d500820b2c30d898d04b2555410e4041817e552c0044027801214ec05781ff004e02fc350848502ca026c02184e708be541406b849500822ec2013c0af03fe0594004853b1aea110406a8049046a42bc04b8111004e091c2cf974681ab14ec2cf82e70b4d02be05f80090a76001c24392ed285e050c173845f01ae3812052c063014a002403980bf08be02bc15a810703aa070c165859f02b6004c0ff809b0022094c06a92c70b6a0e9c3a1873b0fde1384b068415135e219c20240af817e5e4c07881fe814b018c12d807b800e5e4c0ff406381e602fc07d8063007602fc22d84df281e02940ff4063816a02fc03d806300a2504426f80a480c702fc03d8d652e1e02fc22680a7006616340b28a4b015e1fd4864810d00c60b12086c0a700e6067a03dc0bf094a07fc003844d2092539cbbf807300f608fc8c085f7087610dc2858113046e088c0864113844e04362cf8115160d01ee05f844d2092137c03d8811052d03ee6d5800881e700f403240a5817e116429d80bf090202942cc937281af166405bc0e7098902d602580be814b02fc25284c4808b599c01d403da83e02fa00ac3832355003e335815b0b56001c00784850c4e07fc4bc87f5219200542738129242d0056003815b07e616ac2ad86270cd6003c1538551007a05d4313855b0cd6003c242894516b62dec00a847e807b001c0ff815b12f21fd440f94bb022a00ec24285ab014a11fc29c937309be116c12d401daf26075a008c1d72c3e0b2a002c005098500260fb80b50c3600f40ff803b0066026c24e8009134a094c4cc87f70fde1fcc3fc87430e7622b445b92690fce0e1c31e86ff082a004420985c7170a011400e8107040203ea022c0331146089c4c58c1d00ee0a1c14183250225002601d81f7007a07fc05a92f103fe02dc00480bf03fe011406b81d70b6a1a8c002966c81af)))) (q (q (ReplayFast.packedGroup 6 0x18bc46f8789054e004c3908055008a001c002848909561a24317806d11be380c2a48445125a1c9c449844f00a245044ee936501be09ec10b870f0cf20d3202dc0590a92016a02cc005000e01040c8802700260a9c390804500aa016405a85b70432122c22281610956113c2e582f502fa47ac27f87150c82109c23f8b4909ea15343b88b4e80b3011401387770026111402a807d00e210241e3874100b101f60138013043101c600980270b6e004c0138045088a1ab415c4059896e05f42db821916fd015605f805504c2004c03e8045088a009c03880830eee0162041c005008a0522038c01300fa107202ac005002601f40228027011600ec17d89db059a015420483c7088e02bcb37405580aa050c00989db059a011401382fb088a173435682d1058e16ac5e040598d5a103c3558ae680ab004c4ed807d008a009c17d8777088a468c207841d0b6e086435686ab19c501160028027054e004c390808b007602d4255806d0082063c022807d26a618940b58651229a08641668055081e0ff404140458026000c00292e90089015e0508004808b015c02c85490026016c02282cc80b7001400384ab125a1c9c99480510c610166002834f00af004c01385b7043201c402b873700b20edcb62839680b30014045803b0a7613da02bc00500e2004c01380a7043216dc02d825f01120edc02b82f31196016406195648113004c0138219000a022c01d92f10fea207cb3f4071800a009c20d405b80260b4400980d504820b3424e8089000900ae0028027002600ac1ca405981e6001202bc0f1078d00ae0058408804f009c2d88057000a009c2d880130116016416684f101da00140098059059a009c015875b0ea20a9c390844f11261c9c958936480b30014013802b0eb61d4405582a700261c8402c80b103ba1a6444986d313ae17dc8a5405981560116002808b00e200ea015c0050156009c2a48013011600ec06e82cd00561a640ee811502ae25e43fa881f008a20a40d94045800a055c045803b12f21fcc40594eb0fce1fbc08a809b082202ac01385b10026599c2238461089648948ee884100fe15042e885c900b6016426f84e304521ad49a7884707c21112015c0050026009c2a480dd059a16c405582a70e42022c01d802b00da01140ee83b3052a237c08a8865088e23a417880df0fda598c2fd95f30a2601fc10d80a2808b001400980ab004e152406e82cd0b6200ac045803b008a111c08a815712f248948ee884106521fcc3fa85c7001a137c21187e71016207c65f934f0afa01fc17584450436422c4658313025a598c5884045800a022c02240dd89e2122492440ab800a009c15387210d3e123c1a882df0c9a12ac3444027800a009c34f8699021901c6b3380dc804f004c0138003002601c416680ab01ab0014009808b0076035497887f310be46a409340d580260b42055c005004e01c405580dd04c60a9c0098721016a0d04045803b059a0354474818f032208b41679665080611140ae80e10d720d94a9440e186a64ec40be813e81ab001413182a700261c841a0802105220a3406a85fd219e1b1cb48835301c208b487582d681c300140c7959a81ab0014146829100da12ac157843f0a020382055c071004e004c002808b00760b34b33800280e3001408980270026045c22780d5020e0a5405a82a70e42172c03888e909f6140417890eb02fe1c44001801305a200140098477011600ec01980ab0fea43243f7886d0a76057c2cf940b0b261cdcadb4117820e004c24d4113800a041c05a82a70e420bfa083c107000a0436009802703ba25e43fa881f083a001403684ab011600ec078859f07ea42b2083c0b5054e1c840838005091612ac22785cb09fe141436d8426820f001c00280d5016a122c15387210956113c2e593650a0213fc32086db23ee109c465854d236606442fc80e081ab1a7c34c802701aa0014009800b04810356009843d01aa0f1a078c00500160e5a06ec01308390356002844b093a0226045803b0b3e4bc42e588cb0fde13ec0bf96be804f02fc002801300fa022c16680270ca2111420e82d10076111c2984027800a009c34c8013059a01f4045803b01aa11140b584010111035620e8241026e0b42044c01300fa103c20e8083800a022c01d82cd0d56020c2238abc810728ac55881af03562b5c2938a0a804f004c03e82a70e42009c05a80d7017e019c04190eb0112001442c826108d651dc0a54089800a0b34045803b0b32015405a82a70e4243ac044831f0e220abc99193310d8e1e343e48737088e0894afe8396817f18940024055878e14ec02a40b59c060012044c00501160a441fd97a8804f0014009807d01aa0a9c390808b00ce020c01390eb05220b54169826121f5020e00284ab02d1019e002818f1195009e00282a70e424ba40704013800a004ca5e86a30b6a019c05a4013800a035c0a78005000e02fc044801308a6543c08680270106035c3c580f1009609542538169011601b470184071a86232c991945d01ba17f48e085110a1e0ff435d86c705c21db4029810721f200bc0a182bd02660eb2041c00508a6543c0788013011202fc0258255004e129c0b48c4901ae132c086878b080e232c99180dd0bfa470415e82c30d761b1c170876d003a5594190808281e3114c00280bf0112004ca8782550eee) (q (ReplayFast.packedGroup 6 0x1cc19b803114dd02166ee8ddb090e011c05c8155015500fe00580ab213a011c0168227012a293a019c00b140200c602680aa804706dc0dc400b8016008c09382470261008e0058247090e427487680bb008e00b401193bd02d600c2011c00b048e4274023802d090e02ec87680151fb240bc9018171004640f2005c10501ee058400a80850066002c81e804b1bba5dd40aa400b81ee16bc2418161001600540428105006603546ee804b007e4114048835901823e9a01fc10501ee05840058015010a00fc01984fd2f1e3e9a048c0f702c2005404281050066035482290430b5e120c03881850b4a0d643bd8fa702ae024206ac0f702c20414019804b01aa0722019c04b04a600cc0e4c02d02a904160828f00830f2fd464b83350135041607b8015010a05846a48d4b020a05560388061037606dc024811d01050416082818e816f06dc05b41058be6069a07fc32f03ca5302047c309020a03fc0aa808f03b2061a0e2c04f0d02063a0e1c0a5019e0c7a0e0c307060a032a0ddc07100c203b208ec1b9148a00ea039c0730239014e0398052813701cc04d409580e6025201dd19d007506e6a32803a811f023c01d4097812e00ea0dbc45f0075046e08d803a808f011c01d4049809200ea030c0610075051606d814481fb4f7407e40bd88a602f2079c0f307fd06d632e868a8183036c060410b8916042a02fc46f00bd06060c0802c831730740164183931600b2077c0ef0315017602e8182835f30ec05441aba26200b20d3c1a1114106963d58722834701c4263408f80c2023a0d0c2270059066e1e78169866a02c20a5c15702d100b6016804f00e6028c054841700b2063c22981a10b1a1a0404a840f2926143c9c0402d814600b424284530295037e05f89be805b00240518071026e013c05484170e420684a0f8059031e114c06f86810bee1a1c0de84cb028e143c018819b05fa068c4ec801f005a07f419341a3828e028cb2382fd0eee068c09f838d15c1068e17e839d15c10686051819f88a604a20cdc4470151066603888bc832f4f0ca578088815302a400a80a28297052c094410d8b1216b2075c0d7013d027609382cc809b01340864011a5a61d7cb57400b80160042002c00b01d60012003c00b000a001c04e40d381a60012077c0ef000902f605e80048323002c9d58004831f101c0024145828a0012084c10900090636005818c81ef002c07b409180160242071c00b01c5062e003904683130014003838a81cb002c0724187800e002ca9d4185800e0dda0c1c4d30009027e005809e81fb001c07e417b965600120bcc00b22c50216005808482ef002c68f416f801627b20b6c00b06a905a60058c7882cf002c4924165800e2f5a0b0c00b149505763ef800482ab001c8c94151800e29220a7c00b0a4505362d0800482974ecc0024149a78e00120a3c00b203904060808004827723b40024137aaea0012099d261000904a600596130009049e002800b0e15046600593690009045e89d80048227543c002410da1a20012083c00b291503cea1c800481e3001c39240cf819e0012076d0df000903860c8800480d701ac002406980d2001206dc4ad00090366005901881af002c26a40d5801637f2068c00b1e150336003847e8197002c14e40c785320012061c0c7000902fe005840a8163002c20640af801609e2055c00b04e902a600590128147002c16d40a1801608f204dc00b048501860308004812b002c11f408b80163fa2017c007005d0226068800481070334002407d899a001203cc00b1e1d01c6253800480db281c555807514ad019600586a6802b1164002806d000a129c24084c7002a133402dd74f26ca001202ccd430009015e002800b2fb644449d54055800a002c0bb4045800a01ac10584cc8067002c6e2402780160c1c49f4019800e00147f8807901a100560028459176e015c624401384ee002e06b80450482002c00280130d29002e0028045004e029c005841d008a0b3400a802700264fb41bd4015808a004c1bd80050fea43240138045059a026c20887ef0a8221b424e8019016a022c01d8033028e060c00a88c30c42036406d822f00b20b1c02a80cb05a213942cf83bb2a61016624e877b0b4a57da02ac2a70e425b7c2e38054802b051c00a4055800a009c04594ad0075013e9918004804f009c022c013006300143488d42804f009c0018005054e1c8400984ab00da232c0b495750056559c9f48441008a0db4018804f059a107400986ab083e055442d4045800e00149748013009a0e2a015c309249d009e06280028027004c02a8003000a01640098045088a009c045803b006600ac01082cd02ba02a43fa881f00b605fcb3395170811016e002894900570014009804508f6022c01d803300aa111402d802b022a0fac05487f5103e16940dd405b800a004c02c82cd004e022c01d805b00ca5e541db406580ca016e0208005000e016c2a484ab091e11fc009804508f601641668445011600ec0bf806f0b06192422395171c02206a032c04100260114222805502c205fc120806505a1016e0098027058d0166003800500b2152402a8013008a009c15387210116016c04a82c7239200ec0018005088a056408a83eb0042125ca1587f5103e06cc0bf81a511d1016e0098027058e0014013806d00b6016424484ab0d12) (ReplayFast.packedGroup 6 0x2bc3ca81cc8173003c03f8071012205d4052804b063e011404b806d07e600b2057ca9d142603a45664069801e028401f878f00fe01c40558703003e01d40118091009600640cb8485019e02c400981c3063e05d403480af00fa020c0f881df02a10286007803f0e0601d4011809100fe012c038878f039602840cb80b10385028603f8071007e1e3c0558703003e012c04d85290a4a02e40aa8097008a028205cc00f00fe01c403a80230122072c0528143007e1e3c0558703003e012c05c804501fe045c18f83ab07a2022205cc02d00fe1e3c03880ab003e026c2928529018100fe007878f00fe01c4055801f00ea008c0488015067a0cfc199803f02860fdc1d586e30136149404b84470342296201fc00f06660c14183878f00fe01c4055801f00ea008c04880af02ea02e404d8525166e12fc01f85890c920334065812f011100fe007833d067e025c03f878f00e202ac0d0803e81730ccc387833d060a1e3c03f807100ea008c04880150032065c3c484850d8e004c2f393dd00fa1a1c0c740af8f1e0eac371809881570ce4026401f801e008c03a8391074a0e6c048807f00e21e3c05580af08da121405c801f017628b457081cb0206029409e80e1017e068453040bf808a0cf488740bb801e1e3c03f8071015611b424280b9003e12fc25e810f0102040c36380bb02020cfc03940bb81f60214012807d2666063a00fc07f009601c403081bb036e020c09b811d003e021409f8a2f2d7a020404b40af80fe01c43c7807500460e6c0558043038a195c032404380fe010cb364023801e01d403f80710f1e02fc01180bb11921ddc24280ab0087010c0d1402380fe01c43c78023015e121c00c40af80461e3c03a807f00e2006424280ae8047003c3c780bf004610d40be809880471e3c05f807f018e1bac040800d00fe008c016848700e200dc1f480ef044e064a063c78f01bd011e080833b00e5008e023802281830fcc03640bb801e23245f187768173003c35b86c10ed902c61ed80c7011102aea5481530111026e04d8ab9156e1e4c557409b81362bdc3d08ade81371e543cd8adc813328cc510879514610246138800c810b003c0a18ca0810301140258703067a00c40aa80a080eb01fc0408a7f010a29bc3ca879b0f3229e453e8a7514f60ee429484c100e902160408a7f00fe01c43c7804d006a0cdc19c807514f61e5c53c84c114e9020603f80710f1e006403f80710f1e29e425e808114de066c026833700e90206007807f14f212fc53a84850f461e8453d81a514f901d65008a4f14e201d404b407f801e1e3c072405f801e0b4202dc0c50019004618583170161003e007802d00220034a0f805b0022027202ec39d017d016e58d80110016016c0078227012a004c0c6405ba83e01741668011009e113c393805b013d0176008812708a60044089812680a7002c500400f801e000201dca75140206c45374011802200ec2d785b101ad00ee05a808500a6017c01d805d091e02dc0a1808080bf01fc042848f00a602dc008869d002a15242a285470242017c01d805d0152050c0088589024205cc9b682270122092c0f387f70fde20ec85182b707e64a247de40919f2a3fec07a8ffc810b123c02980b70022162401d805d00fe152434e8473030a02140ab8015206602a41f985530b4a4d147dd408f8342285a042c48f00a602dc01d805d02ae020699d87f30fce04540d540538076000403f85490a8a151c008812100be1624040808526da014c0c4408580760174000807f08e61114051824f030609fc00480ec810301fc2a280110242113c085407f8022048402f848f01ce0332037c27f009d00eea0f80c480575af4015803b012e0124997405da83e000a02ac2270691004603f8011058e0044051800107e60454559805d1419004602a802100221dacb60806f01ba11cc2a380d280df028c000801101020154010876b2d8216c4037826d012a03243c681d3055902062ab82de80ab00441fc80210b62567c0378399057e11cc02a800500d605ea037c01106b600dc2d8959f01f21dac665848f253e1994330924901ba18ac31485c709be0b3449c91af088500460428177010201fc062806f091e16c400884df09e213ac27982cd1a660b7c90385c70cca091c09c8002810b0204037807f088a0084b6085b1238608ac3e8408180fe028c22283e7017e2aca03fc48f033101beb38875f01460314222806f000210ac0b6816316a61fdc41d81a102f20ada037c2f30ebe15d40379029017e05e40ac8a2080df1d7c2b785af00de05e48e480a3017e000404a912080ef01ac030932b22220cbc04d400780e201f4041804726ce4274003808f029a04bc0bd404d82ba02c201ac15d02d1005e9998065002e048a018c045013500360188127059a123400080a3001602140d0800d088a0134a008b4b05a207b41bd400d806a0f9c15b8835106e02043f3807f00ee1104006904909be33fa042c115000101760b3833700e50136227805c807f01b453387950f32299453180f1020500c6a0f8031009a00fa018c031090e005400586df081e067c4b28033010a40b47e9903302b61a4a042c095005a089c1d14033890e01c40308047010604dc9b380b9011e55ea018d41f00621b7c7ec8015205e026481e4031a04a03641f3808500e2002c08a80330202))) (q (ReplayFast.packedGroup 6 0x20d4000853b0b3e270c4e0802e8073005402480390342173422386150be601c2024c0150c66003405480150066012200ac077002a00f40d08447009e008452c87b9009901de00a8027007b006403b4001807a000203bcce10001005e00b8000806300c40004037806e0002011c0e70045001e003800080eb06540aa8000802306dc000400f8022003c03d4073817a0002038c18f000101b6084800080d7003c0464069837a0002031c0111ab101860ca8c6280bf0654522401d8022003c00e405da82a000202dd7b100010166073810080af039c09b405580223c6a029c4870001006e00d8a6e80a3006c64c404d80362aaa025c011081d012600780111e310016002800f210d011e00d81b2804f0044013404580360aca021c0111dd500ee0088f1c805f004478840298022001478f40258022354a010c453000100662da8000802b006c00a800b03150056006800f000a000400d8015031e114c79885b51e52167c0d08bf5041e061a00ac011088e3c6a008c0150001000e0bf804080030004001802500420062001c0030022017a012c01b001600040c580028037003c014801b00420314000802507ae00640f940258052000408a801b018a0124010818100320b3200dc005005203ac00280290036036c071401b800a00a40718005001e011401d80290002028c1f38445013a00340218175014a01cc198830b008e027c00d812f025a04ac0058025074a004c028804f07be1a0c33d80c3130a1cd4288851d005e078407e4025805200040d08a4e803700a405183e7088a000402180450076011c1ef80890106009400d800b009626141d28a37035229d2025c00f0052028c1f38445013a00340ba80010a3a149c214846d02820e3ca134045801e0014014800d008605d4052809f02421c0c38880e3019e04cc08b813a80770014021802901460f9c222809f07be01141d287bb001600ea022c0430052000408a800f000a00a405183e7088a00340ba811f07c60fb45078a110dae1c3446381c7296228141c7805280870034024804300890126007802902ae056c1eb40458052000408a89fa808700a40008047011d00fe0028f04807b016427f85b500961a5c0794035801e3bfa014c02900e200240c78453009e08540de81908067094c0378182802f003c0db84cb03760054034932f002e063a018c00f009600542da81b702aa1adc36184f9097500a60bc8029006200d40198037801e00147968d6b00e2018404181bb0096005494d8441023a012401e4035800a051c1f38029006200dc006800f000a00d201bc005001e00dc01ad7951e5900c60149793000a003c8204029800a00548194027800a40ca00fc06f0561006622781288007016c0014011a67e1fcc42f835d0599001603f8071003e091c002800b090a04340088061037604dc0b7801900d214a405b401980fe004401481ba802300b43c7807f003e002c2428019000a01c4008803501560152008c02d0f1e01fc00f800b090a00640028011137e026c2928529012a089c0368a650f2a299a008c07f004e004400d807d0053001400f824700fe01c43c7800b090a043400c81c1009a26fa008c011000a007c123807f00e2002c0868057008a018a013c011003e091c03f878f01020c840fc4011803e091c03f800500e21e3c0058485021a178400c80310022006c03e81910382009c3c7819d005100c63c7807f003e002c2428019000a091c0868071008a06b40c8806100620cd44df401180fe01c4002801f048e002c08684850f1e00440c8910b064200fc196804c807f1e3c03f8019005300144df401180fe01c400f800b090a176c2f0806b063606fc017802900fe0a940a44005803e091c03f8071007e002c002806b0636033c0228043037e004402b40438f1e00141838245004e01fc0228319003e002c2428019007e0124016807315c2043c26080c0802301c424280f10096021ca2191fd02c90016007807f00e2007c005848501e21e3c00c8247007e018c49b80050022010a002c00f00fe007c005848500e203c43c78247007e018c49b86ed0032012c0da805d000a057402140638b4601dc0c8405d8b1205343138144807f003c00f807f002a01c402e803f029e0214030808302fe018c03a815f026a4cea03ac00f00c6007c02e814f010a01fc0058737036e163403c8f0280c7003c00f805d001601fc042814f002a00fc39b806300ea06dc2c640638b56007c005815f00fe01c4030808302fe06dc2c68062810b01fc00f800b090a0dac007801f00ba053c2d5802d07e601fc00a803f0f1e02140138118810b01fc0928aae80bb003c03f8071003e002c24280f1048e1e3c84e9425006e006c02e892306b601f48ef837080c714ec0318301011501e603f807100c2020c0bf85bd0166024a03ac00f0e6e01fc038802d00f203440308083029605fc031403f835e3f4a00cc0710031008e0268035066e025a00fc01f00ea008c048807f009601c43c7803f01321c1400c81970dc6121405880130f12055435c86c7010a07140f74085890a11b4048801500e2041c026803507260cdc22980fb010a179c8454099807e007c03f80710f1e26fc0268035066e0d240d08069836e025a01fc01f00ea008c03f80710f1e1c0c055803f014201a404d80990a52149428d839f017204dc030808100da) (q (ReplayFast.packedGroup 4 0x1430480008013002c0548009001e1fdc41d8014800f001c00d801c8013055c0044017a6c20022008c01100423102000c00100222f22009c15f00110016002801118a5000e0018017008d003600d8007001a004a00ac06f0089003e05680088003000400d804f265e0062002c001002a003c030804e80030014000811a802f044400240118036001c02540058036000400380050022005a00dc00100350016010806900090066010805d0009004600c8004801f019c00a8001009e0104002801100560172005c00700150026004800d800e0032004c0050002001c020804f006a0024054802500aa0064008807500d2005c03180430096017c110859f180100260008041009e005400280070012003c00c8011006201a402e801700963bc402c811b00be014403091e0801311040948005088201a2003c03d000b00040048005004e007c0038036803f0014006803e800b0004002801b816a01d2002c001014e0044011801b0b1a001200dc0130016006a002c0272f2600040358004802b002402b4001805a000400a863300150006000802f00720054319802100e217cc0d081a7003e20cc436886f005200cc01d859f00e500a6032806d005100ce029805a805f00cc00a4001802a00cc00a8633001a00e401080710be606840d3801f0052) (ReplayFast.packedGroup 0 0x48001000e005c009898300050006006800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39626 : (runProg 6 (evenMask 217) (s39626,get4 s39626 0) p39626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h38 h47 h52 h56 h72 h74 h80 h85 h99 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s39626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3386,Z7543,(R u1 Z3 1)⟩,⟨Z935,(R (R Z4736 u8 8) u72 72),Z935,Z935⟩,⟨Z1647,Z5397,Z1647,Z1647⟩,⟨(R u52 Z2650 52),Z6489,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3718,Z7817,(R Z167 u8 8)⟩,⟨Z1154,(R (R Z4815 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u101 Z1932 101),(R Z5604 u56 56),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2839,(R (R Z6808 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4010 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z4914,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R Z5863 u56 56),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6968 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4443,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1521,Z5177,Z1521,Z1521⟩,⟨Z2380,Z6130,Z2380,Z2380⟩,⟨Z3246,Z7146,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3473,(R (R Z7580 u21 21) u85 85),(R u65 Z22 65)⟩,⟨(R u52 Z1002 52),(R (R Z4757 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1737 u38 38),Z5426,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2712 37),Z6662,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3799,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1198 u85 85),(R (R Z4842 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),Z5732,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2901,Z6845,Z2901,Z2901⟩⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,⟨Z1394,(R Z5053 u56 56),Z1394,Z1394⟩,⟨(R u108 Z2264 108),Z5985,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3118 57),Z7010,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4538 u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1544,Z5261,Z1544,Z1544⟩,⟨(R u47 Z2443 47),Z6264,(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3280,(R (R Z7322 u21 21) u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3572,(R (R Z7622 u21 21) u85 85),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1039 u116 116),(R (R Z4776 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1818,Z5467,Z1818,Z1818⟩,⟨(R Z2778 u38 38),Z6729,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3839,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1234,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1234,Z1234⟩,⟨Z2054,(R Z5770 u56 56),Z2054,Z2054⟩,⟨(R u121 Z2935 121),Z6889,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z670,Z4166,Z670,Z670⟩,⟨Z1446,Z5089,Z1446,Z1446⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6045,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨Z3174,Z7066,Z3174,Z3174⟩⟩,⟨⟨(R u65 Z866 65),Z4614,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5314,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),(R (R Z6401 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3308,Z7374,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z7695,(R u65 Z115 65)⟩,⟨Z1133,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1879 37),(R Z5505 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2801,Z6768,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4889 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u10 Z2124 10),Z5840,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2953 57),Z6930,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4278,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1503,Z5150,Z1503,Z1503⟩,⟨(R Z2354 u38 38),Z6090,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3199,(R (R Z7104 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z916,Z4670,Z916,Z916⟩,⟨(R u16 Z1609 16),Z5339,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2585,(R (R Z6442 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3341,Z7502,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3413,Z7555,(R u1 Z7 1)⟩,⟨(R u91 Z964 91),(R (R Z4741 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1655 u80 80),Z5402,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2657 52),Z6558,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z182,Z3743,Z182,Z182⟩,⟨Z1158,(R (R Z4821 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1936 101),Z5652,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2853,(R (R Z6816 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4026 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),Z4946,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2252 108),(R Z5871 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6974,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u47 Z737 47),Z4462,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1528,Z5182,Z1528,Z1528⟩,⟨(R u47 Z2392 47),Z6158,(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨(R Z3260 u111 111),Z7160,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R (R Z7587 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u52 Z1009 52),(R (R Z4761 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1760 u97 97),Z5437,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u101 Z2732 101),Z6670,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3813,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1202,(R (R Z4847 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 (R u99 Z1996 99) 101),Z5737,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R Z2908 u116 116),Z6860,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z643,Z4102,Z643,Z643⟩,⟨(R u27 Z1403 27),Z5066,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),Z5998,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3138 121),Z7024,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4554,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1548,Z5292,Z1548,Z1548⟩,⟨(R u16 Z2450 16),(R (R Z6349 u21 21) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3289 u56 56),(R (R Z7330 u21 21) u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7640,(R u65 Z64 65)⟩,⟨Z1106,(R (R Z4781 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u52 Z1837 52),Z5489,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2783,(R (R Z6735 u21 21) u85 85),Z2783,Z2783⟩⟩,⟨⟨Z346,Z3860,Z346,Z346⟩,⟨Z1242,(R (R Z4869 u8 8) u72 72),Z1242,Z1242⟩,⟨(R Z2061 u72 72),Z5777,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2940 121),Z6895,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4182,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1470,(R Z5111 u56 56),Z1470,Z1470⟩,⟨(R u101 Z2311 101),(R (R Z6050 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3181,Z7084,Z3181,Z3181⟩⟩,⟨⟨Z896,Z4630,Z896,Z896⟩,⟨(R u91 Z1580 91),Z5321,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2544 52),(R (R Z6406 u21 21) u85 85),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3312,Z7387,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3661,Z7746,(R u65 Z125 65)⟩,⟨Z1137,(R (R Z4799 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5528 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2805,Z6778,Z2805,Z2805⟩⟩,⟨⟨(R u10 Z475 10),Z3890,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4893 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u10 Z2137 10),(R Z5848 u56 56),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2975 121),Z6948,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z691,Z4310,Z691,Z691⟩,⟨Z1507,Z5154,Z1507,Z1507⟩,⟨Z2361,Z6098,Z2361,Z2361⟩,⟨Z3203,Z7110,Z3203,Z3203⟩⟩,⟨⟨Z922,Z4690,Z922,Z922⟩,⟨Z1621,(R Z5359 u56 56),Z1621,Z1621⟩,⟨(R Z2589 u116 116),Z6450,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3355,Z7510,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R (R Z7567 u21 21) u85 85),(R u1 Z11 1)⟩,⟨(R u91 Z973 91),(R (R Z4749 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5408 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2667 52),Z6606,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z189 u72 72),Z3749,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1182,(R (R Z4826 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1940 101),(R Z5702 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2887,Z6823,Z2887,Z2887⟩⟩,⟨⟨Z565,(R (R Z4038 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1385 91),(R Z4998 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2256 108),Z5960,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3097 108),Z6982,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z764,Z4506,Z764,Z764⟩,⟨Z1535,(R Z5188 u56 56),Z1535,Z1535⟩,⟨(R u47 Z2404 47),Z6237,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3265,Z7308,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R Z7595 u21 21) u85 85),Z35⟩,⟨Z1021,(R (R Z4766 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u99 Z1799 99),(R Z5450 u56 56),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2748 u85 85),Z6717,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4853 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5749 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2917 57),Z6872,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z651,Z4126,Z651,Z651⟩,⟨(R u91 Z1423 91),Z5072,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2272 108),Z6018,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3149 121),Z7035,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4573 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1552,Z5300,Z1552,Z1552⟩,⟨(R u108 Z2473 108),Z6364,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3296,Z7337,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3603,Z7650,(R u65 Z71 65)⟩,⟨Z1110,(R (R Z4785 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u99 Z1848 99),Z5493,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2791,Z6740,Z2791,Z2791⟩⟩,⟨⟨(R Z350 u72 72),Z3868,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1250 u72 72),(R (R Z4877 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2093 121),(R Z5784 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),Z6918,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4210,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1494 u85 85),(R Z5123 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2329,Z6063,Z2329,Z2329⟩,⟨Z3187,Z7092,Z3187,Z3187⟩⟩,⟨⟨Z905,Z4650,Z905,Z905⟩,⟨(R u91 Z1590 91),Z5326,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2555 52),(R (R Z6419 u21 21) u85 85),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3316,(R (R Z7490 u21 21) u85 85),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3670,Z7758,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1141,(R (R Z4803 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1893 101),(R Z5555 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2827 u56 56),Z6796,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z3982 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1344,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1344,Z1344⟩,⟨(R u108 Z2154 108),Z5852,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2979 121),Z6956,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z717,Z4366,Z717,Z717⟩,⟨Z1511,Z5162,Z1511,Z1511⟩,⟨Z2368,Z6114,Z2368,Z2368⟩,⟨Z3207,Z7118,Z3207,Z3207⟩⟩,⟨⟨Z926,(R Z4717 u56 56),Z926,Z926⟩,⟨(R u16 Z1625 16),Z5371,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2593 u116 116),Z6464,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3373,Z7519,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,(R (R Z7575 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z985,(R (R Z4753 u8 8) u72 72),Z985,Z985⟩,⟨Z1726,(R Z5414 u56 56),Z1726,Z1726⟩,⟨Z2700,Z6622,Z2700,Z2700⟩⟩,⟨⟨(R Z193 u72 72),Z3755,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1194,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1194,Z1194⟩,⟨(R u37 Z1961 37),Z5711,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2894,Z6833,Z2894,Z2894⟩⟩,⟨⟨(R u108 Z600 108),Z4062,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1390 91),(R Z5038 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2260 108),(R (R Z5978 u21 21) u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3110 57),Z6995,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4522,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1540,Z5221,Z1540,Z1540⟩,⟨Z2435,Z6249,Z2435,Z2435⟩,⟨Z3271,Z7317,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3548,(R (R Z7610 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z4770 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z5460 u56 56),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2771,Z6721,Z2771,Z2771⟩⟩,⟨⟨(R Z296 u72 72),Z3825,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1228,(R (R Z4858 u8 8) u72 72),Z1228,Z1228⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5755,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),Z6883,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,Z4146,Z665,Z665⟩,⟨(R u91 Z1427 91),Z5082,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,Z6027,Z2276,Z2276⟩,⟨Z3161,Z7057,Z3161,Z3161⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4594,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1559 27),(R Z5308 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2511,Z6379,Z2511,Z2511⟩,⟨Z3303,Z7354,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7675,(R u1 Z90 1)⟩,⟨Z1114,(R (R Z4789 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u108 Z1855 108),Z5500,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2795,Z6747,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z417 1),Z3876,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1254,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1254,Z1254⟩,⟨(R u121 Z2106 121),(R Z5811 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),Z6922,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4250,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R Z1499 u85 85),Z5141,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2348,Z6077,Z2348,Z2348⟩,⟨Z3194,(R (R Z7096 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z910,(R Z4659 u56 56),Z910,Z910⟩,⟨(R u91 Z1597 91),Z5333,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,(R (R Z6427 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3326,(R (R Z7498 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3692,Z7806,(R Z163 u8 8)⟩,⟨(R Z1145 u85 85),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),Z5578,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2833,Z6804,Z2833,Z2833⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3994 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,Z4904,Z1355,Z1355⟩,⟨(R Z2168 u74 74),(R Z5859 u56 56),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2998,(R (R Z6960 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R Z721 u80 80),Z4430,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1515,Z5172,Z1515,Z1515⟩,⟨Z2376,Z6124,Z2376,Z2376⟩,⟨Z3211,Z7131,Z3211,Z3211⟩⟩,⟨⟨Z931,Z4731,Z931,Z931⟩,⟨Z1636,Z5377,Z1636,Z1636⟩,⟨(R u99 Z2636 99),Z6481,(R u99 Z2636 99),(R u99 Z2636 99)⟩,⟨Z3380,Z7528,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z7544,(R u1 Z4 1)⟩,⟨Z936,(R (R Z4737 u8 8) u72 72),Z936,Z936⟩,⟨Z1650,(R Z5399 u56 56),Z1650,Z1650⟩,⟨(R u52 Z2651 52),Z6509,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z175,Z3719,Z7840,Z175⟩,⟨Z1155,(R (R Z4816 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u101 Z1933 101),Z5607,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2841,(R (R Z6810 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4014 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),Z4918,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u99 Z2211 99),(R Z5864 u56 56),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6969 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u47 (R u16 Z728 16) 47),Z4446,(R u47 (R u16 Z728 16) 47),(R u47 (R u16 Z728 16) 47)⟩,⟨Z1525,(R Z5179 u56 56),Z1525,Z1525⟩,⟨Z2381,Z6131,Z2381,Z2381⟩,⟨Z3252,Z7149,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3475,(R (R Z7582 u21 21) u85 85),(R u65 Z24 65)⟩,⟨(R u52 Z1005 52),(R (R Z4758 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1752,Z5428,Z1752,Z1752⟩,⟨(R u37 Z2714 37),Z6664,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3805,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1199,(R (R Z4843 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 (R u99 Z1985 99) 101),(R Z5734 u56 56),(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,⟨Z2905,Z6846,Z2905,Z2905⟩⟩,⟨⟨Z639,Z4090,Z639,Z639⟩,⟨(R u27 Z1395 27),Z5062,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2265 108),Z5986,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3132 121),Z7013,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4542,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1545,(R Z5264 u56 56),Z1545,Z1545⟩,⟨(R u47 (R u16 Z2444 16) 47),Z6270,(R u47 (R u16 Z2444 16) 47),(R u47 (R u16 Z2444 16) 47)⟩,⟨Z3283,(R (R Z7324 u21 21) u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3574,(R (R Z7630 u21 21) u85 85),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1040 u116 116),(R (R Z4777 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1830 52),Z5468,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6730,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3841,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1236,(R (R Z4865 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2058,Z5774,Z2058,Z2058⟩,⟨(R u121 Z2937 121),Z6890,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z671,Z4170,Z671,Z671⟩,⟨Z1447,Z5090,Z1447,Z1447⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6046,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3175,Z7067,Z3175,Z3175⟩⟩,⟨⟨(R Z878 u85 85),Z4618,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),Z5316,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2532 121),(R (R Z6402 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3309,Z7375,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z7721,(R u65 Z116 65)⟩,⟨Z1134,(R (R Z4796 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1880 37),Z5506,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2802,Z6769,Z2802,Z2802⟩⟩,⟨⟨(R Z455 u74 74),Z3883,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u10 Z2126 10),Z5841,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2956 57),Z6931,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4286,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1504,Z5151,Z1504,Z1504⟩,⟨(R Z2355 u38 38),Z6092,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3200,(R (R Z7105 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z918,Z4671,Z918,Z918⟩,⟨(R u16 Z1614 16),Z5341,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2586,(R (R Z6445 u21 21) u85 85),Z2586,Z2586⟩,⟨Z3351,Z7504,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3415,Z7556,(R u1 Z8 1)⟩,⟨(R u91 Z967 91),(R (R Z4745 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1656 u80 80),Z5403,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2661 52),Z6562,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z183,Z3745,Z183,Z183⟩,⟨Z1168,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1168,Z1168⟩,⟨(R u101 Z1937 101),(R Z5659 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2855,(R (R Z6817 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),Z4947,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2253 108),Z5890,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3052,Z6976,Z3052,Z3052⟩⟩,⟨⟨(R u47 Z739 47),Z4466,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1529,(R Z5183 u56 56),Z1529,Z1529⟩,⟨(R u47 Z2398 47),Z6162,(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨(R Z3262 u111 111),Z7161,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R (R Z7589 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z1010,(R (R Z4762 u8 8) u72 72),Z1010,Z1010⟩,⟨(R Z1761 u97 97),(R Z5439 u56 56),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u101 Z2734 101),Z6704,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3814,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1203,(R (R Z4849 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u101 (R u99 Z1997 99) 101),Z5741,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R Z2910 u116 116),Z6861,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z645,(R Z4106 u56 56),Z645,Z645⟩,⟨(R u27 Z1404 27),Z5067,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),Z6005,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3142 121),Z7025,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4558,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1549,(R Z5294 u56 56),Z1549,Z1549⟩,⟨(R u16 Z2451 16),(R (R Z6350 u21 21) u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3291,(R (R Z7331 u21 21) u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7644,(R u65 Z65 65)⟩,⟨Z1107,(R (R Z4782 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z5490 u56 56),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨Z2784,Z6736,Z2784,Z2784⟩⟩,⟨⟨(R Z347 u72 72),Z3861,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1245,(R (R Z4874 u8 8) u72 72),Z1245,Z1245⟩,⟨(R Z2062 u72 72),(R Z5779 u56 56),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2941 121),Z6898,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4186,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1476,Z5115,Z1476,Z1476⟩,⟨(R u101 Z2320 101),(R (R Z6052 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3182,Z7085,Z3182,Z3182⟩⟩,⟨⟨Z898,(R Z4634 u56 56),Z898,Z898⟩,⟨(R u91 Z1584 91),Z5322,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2545 52),(R (R Z6410 u21 21) u85 85),(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3313,Z7395,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,Z7747,(R u65 Z126 65)⟩,⟨Z1138,(R (R Z4800 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u101 Z1889 101),Z5545,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,(R (R Z6793 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z478 10),Z3891,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1307,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2144 108),(R Z5849 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2976 121),Z6949,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z705,Z4318,Z705,Z705⟩,⟨Z1508,Z5156,Z1508,Z1508⟩,⟨Z2362,Z6100,Z2362,Z2362⟩,⟨Z3204,Z7112,Z3204,Z3204⟩⟩,⟨⟨Z923,Z4702,Z923,Z923⟩,⟨(R u16 Z1622 16),Z5366,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2590 u116 116),Z6456,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3357,Z7512,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,(R (R Z7568 u21 21) u85 85),(R u1 Z12 1)⟩,⟨(R u91 Z977 91),(R (R Z4750 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5409,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6608,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3750,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1183,(R (R Z4827 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1941 101),(R Z5703 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2888,Z6826,Z2888,Z2888⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4042 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1387 91),Z5005,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2257 108),Z5966,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3100 u116 116),Z6986,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z771 u80 80),Z4510,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1537,(R Z5189 u56 56),Z1537,Z1537⟩,⟨(R u47 Z2405 47),Z6238,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3267,Z7309,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R (R Z7596 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z1026,(R (R Z4767 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u99 Z1801 99),Z5452,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2753,(R (R Z6718 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨Z293,Z3820,Z293,Z293⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z4855 u8 8) u56 56) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5750,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2924 57),Z6873,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z656,Z4130,Z656,Z656⟩,⟨(R u91 Z1424 91),Z5077,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),Z6022,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3150 121),Z7054,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4582,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨Z2475,Z6370,Z2475,Z2475⟩,⟨Z3299,Z7340,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3604,Z7661,(R Z87 u74 74)⟩,⟨Z1111,(R (R Z4786 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u108 (R u99 Z1849 99) 108),Z5494,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2792,Z6742,Z2792,Z2792⟩⟩,⟨⟨Z352,Z3873,Z352,Z352⟩,⟨(R Z1251 u72 72),(R (R (R Z4879 u8 8) u56 56) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2096 121),(R Z5785 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2945 121),(R (R Z6919 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z679,Z4226,Z679,Z679⟩,⟨(R Z1495 u85 85),Z5127,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2341,Z6064,Z2341,Z2341⟩,⟨Z3188,Z7093,Z3188,Z3188⟩⟩,⟨⟨Z906,Z4654,Z906,Z906⟩,⟨(R u91 Z1591 91),Z5327,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2557 52),(R (R Z6420 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3317,(R (R Z7491 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7766,Z141⟩,⟨(R Z1142 u85 85),(R (R Z4804 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1895 101),(R Z5568 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2829 u56 56),Z6798,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z3986 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1348,(R (R Z4901 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u108 Z2155 108),(R Z5853 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2980 121),Z6957,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4382,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1512,Z5164,Z1512,Z1512⟩,⟨Z2369,Z6116,Z2369,Z2369⟩,⟨Z3208,Z7122,Z3208,Z3208⟩⟩,⟨⟨Z927,(R Z4718 u56 56),Z927,Z927⟩,⟨(R u16 Z1626 16),Z5372,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2594,Z6469,Z2594,Z2594⟩,⟨Z3375,Z7520,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3470,(R (R Z7576 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z989,(R (R Z4754 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1733 u38 38),Z5415,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 Z2703 37),Z6624,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3756,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1195 u85 85),(R (R Z4836 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1962 37),(R Z5713 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2895,Z6837,Z2895,Z2895⟩⟩,⟨⟨(R u108 Z611 108),Z4070,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1391 91),Z5039,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2261 108),(R (R Z5979 u21 21) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3111 57),Z6998,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4526,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1541,Z5234,Z1541,Z1541⟩,⟨(R u47 Z2437 47),Z6250,(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3274,Z7318,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3550,(R (R Z7611 u21 21) u85 85),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1036,(R (R Z4771 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5461,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6723,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z297 u72 72),Z3830,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1229,(R (R Z4861 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2042,(R Z5757 u56 56),Z2042,Z2042⟩,⟨(R u121 Z2932 121),Z6885,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,Z4150,Z666,Z666⟩,⟨(R u91 Z1428 91),Z5083,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6030,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3166,Z7058,Z3166,Z3166⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4598,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1560 27),(R Z5309 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),Z6390,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3304,Z7360,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7676,(R u1 Z91 1)⟩,⟨Z1115,(R (R Z4792 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1857,Z5502,Z1857,Z1857⟩,⟨Z2796,Z6765,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z424 1),Z3879,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4886 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2109 121),(R Z5812 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z6924,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4262,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1500,(R Z5144 u56 56),Z1500,Z1500⟩,⟨(R Z2350 u38 38),Z6078,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3196,(R (R Z7097 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z911,Z4662,Z911,Z911⟩,⟨(R u91 Z1598 91),Z5334,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,(R (R Z6438 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3327,(R (R Z7499 u21 21) u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3694,Z7807,(R Z164 u8 8)⟩,⟨(R Z1146 u85 85),(R (R Z4810 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1902 101),(R Z5582 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2836,Z6805,Z2836,Z2836⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3998 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1356 u74 74),Z4905,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2170,Z5860,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6961 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4434,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1517,(R Z5174 u56 56),Z1517,Z1517⟩,⟨Z2377,Z6126,Z2377,Z2377⟩,⟨(R u47 Z3219 47),Z7134,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z932,(R (R Z4733 u8 8) u72 72),Z932,Z932⟩,⟨Z1641,(R Z5378 u56 56),Z1641,Z1641⟩,⟨(R u99 Z2639 99),Z6483,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3382,Z7529,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,Z7545,(R u1 Z5 1)⟩,⟨(R u27 Z941 27),(R (R Z4739 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1653 u80 80),Z5400,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2655 52),Z6538,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z176,Z3724,Z7841,Z176⟩,⟨Z1156,(R (R Z4819 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u101 Z1934 101),(R Z5634 u56 56),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2845,(R (R Z6812 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4018 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z4930,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2250 108),(R Z5869 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6970 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4450,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1526,Z5180,Z1526,Z1526⟩,⟨(R u47 Z2388 47),Z6137,(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨(R Z3258 u111 111),Z7150,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3488,(R (R Z7585 u21 21) u85 85),(R u65 Z25 65)⟩,⟨(R u52 Z1007 52),(R (R Z4759 u8 8) u72 72),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1755,Z5431,Z1755,Z1755⟩,⟨(R Z2722 u21 21),Z6666,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3810,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1200 u85 85),(R (R (R Z4845 u8 8) u56 56) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1987 101),Z5735,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2906 u116 116),Z6847,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z640,Z4094,Z640,Z640⟩,⟨(R u27 Z1400 27),Z5063,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2266 108),Z5987,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3136 121),Z7014,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4546,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1546,Z5279,Z1546,Z1546⟩,⟨(R u47 (R u16 Z2445 16) 47),Z6282,(R u47 (R u16 Z2445 16) 47),(R u47 (R u16 Z2445 16) 47)⟩,⟨(R Z3285 u56 56),(R (R Z7326 u21 21) u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R (R Z7631 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R Z1041 u116 116),(R (R Z4778 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1831,(R Z5469 u56 56),Z1831,Z1831⟩,⟨Z2780,Z6732,Z2780,Z2780⟩⟩,⟨⟨(R Z324 u8 8),Z3854,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1238,(R (R Z4866 u8 8) u72 72),Z1238,Z1238⟩,⟨(R Z2059 u72 72),(R Z5775 u56 56),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2938 121),Z6891,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4174 u56 56),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R Z1468 u21 21),Z5091,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u101 Z2307 101),Z6047,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3178,(R (R Z7082 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z883,Z4622,Z883,Z883⟩,⟨(R u27 Z1571 27),Z5317,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2537 u97 97),(R (R Z6404 u21 21) u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3310,Z7376,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7742,(R u65 Z117 65)⟩,⟨Z1135,(R (R Z4797 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1881 37),Z5507,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2803,Z6771,Z2803,Z2803⟩⟩,⟨⟨(R u10 Z471 10),Z3886,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4891 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2134,Z5842,Z2134,Z2134⟩,⟨(R u121 Z2973 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4290,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1505,Z5152,Z1505,Z1505⟩,⟨Z2358,Z6094,Z2358,Z2358⟩,⟨Z3201,(R (R Z7106 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z920,Z4674,Z920,Z920⟩,⟨(R u16 Z1618 16),Z5345,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2587,(R (R Z6446 u21 21) u85 85),Z2587,Z2587⟩,⟨Z3352,Z7506,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z7564,(R u1 Z9 1)⟩,⟨(R u91 Z970 91),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1657 u80 80),(R Z5404 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2662 52),Z6566,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z187,Z3746,Z187,Z187⟩,⟨Z1180,(R (R Z4823 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1938 101),(R Z5676 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2856,Z6819,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),(R Z4948 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2254 108),Z5954,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3075 u44 44),Z6979,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u47 Z742 47),Z4474,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1530,Z5184,Z1530,Z1530⟩,⟨(R u47 Z2401 47),Z6166,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨(R Z3263 u111 111),Z7170,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R (R Z7591 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z1016,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1016,Z1016⟩,⟨(R Z1762 u97 97),Z5441,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u101 Z2738 101),Z6706,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3816,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1206,(R (R Z4850 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u101 Z2000 101),(R Z5747 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2911 u116 116),Z6862,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z647,Z4114,Z647,Z647⟩,⟨(R u91 Z1421 91),(R Z5069 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),Z6006,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3143 121),Z7026,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4562,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1550,Z5297,Z1550,Z1550⟩,⟨(R u16 Z2455 16),Z6354,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3293,Z7333,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,Z7646,(R u65 Z67 65)⟩,⟨Z1108,(R (R Z4783 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u99 Z1845 99),Z5491,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2786,Z6737,Z2786,Z2786⟩⟩,⟨⟨(R Z348 u72 72),Z3862,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1248 u72 72),(R (R Z4875 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2063 u72 72),Z5780,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2942 121),Z6899,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4198,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1477,Z5116,Z1477,Z1477⟩,⟨(R u101 Z2322 101),Z6061,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3183,Z7087,Z3183,Z3183⟩⟩,⟨⟨Z901,Z4642,Z901,Z901⟩,⟨(R u91 Z1585 91),(R Z5323 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2553 52),(R (R Z6417 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3314,Z7396,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3666,Z7756,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1139,(R (R Z4801 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1891 101),Z5546,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2821,Z6794,Z2821,Z2821⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z3974 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u10 Z1324 10),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2145 108),Z5850,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2977 121),Z6951,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z706,Z4326,Z706,Z706⟩,⟨Z1509,Z5159,Z1509,Z1509⟩,⟨Z2365,Z6106,Z2365,Z2365⟩,⟨Z3205,Z7115,Z3205,Z3205⟩⟩,⟨⟨Z924,(R Z4710 u56 56),Z924,Z924⟩,⟨(R u16 Z1623 16),(R Z5369 u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2591 u116 116),Z6461,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3359,Z7514,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R (R Z7570 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R (R Z4751 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5412 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R u52 Z2670 52) u56 56),Z6618,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z191,Z3752,Z191,Z191⟩,⟨Z1184,(R (R Z4828 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1958,(R Z5704 u56 56),Z1958,Z1958⟩,⟨Z2889,Z6827,Z2889,Z2889⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),(R (R Z4046 u8 8) u72 72),(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u91 Z1388 91),Z5010,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),Z5974,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3105,Z6990,Z3105,Z3105⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4514,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1538,Z5202,Z1538,Z1538⟩,⟨(R u47 Z2406 47),(R (R Z6241 u21 21) u85 85),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3268,Z7310,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3546,(R (R Z7606 u21 21) u85 85),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1027,(R (R Z4768 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u99 Z1808 99),Z5453,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2758,Z6719,Z2758,Z2758⟩⟩,⟨⟨(R Z294 u72 72),Z3823,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4856 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5751,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),Z6881,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z657,Z4138,Z657,Z657⟩,⟨(R u91 Z1425 91),Z5078,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),Z6025,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3155,(R (R Z7055 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4586,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1554 27),Z5302,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2478 108),Z6377,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3300,Z7343,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7664,Z88⟩,⟨Z1112,(R (R Z4787 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u99 Z1851 99),Z5496,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2793,Z6745,Z2793,Z2793⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R Z1252 u72 72),(R (R Z4882 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2100 121),Z5796,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2946,Z6920,Z2946,Z2946⟩⟩,⟨⟨Z680,Z4227,Z680,Z680⟩,⟨Z1496,Z5131,Z1496,Z1496⟩,⟨Z2342,Z6070,Z2342,Z2342⟩,⟨Z3192,Z7094,Z3192,Z3192⟩⟩,⟨⟨Z908,(R Z4657 u56 56),Z908,Z908⟩,⟨(R u91 Z1592 91),Z5328,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,(R (R Z6425 u21 21) u85 85),Z2560,Z2560⟩,⟨Z3321,(R (R Z7493 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z161,Z3690,Z7768,Z161⟩,⟨(R Z1143 u85 85),(R (R Z4806 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1896 101),Z5572,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2830 u56 56),Z6800,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z3987 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1351,(R (R Z4902 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u108 Z2157 108),Z5854,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2981 121),Z6958,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4414,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1513,Z5165,Z1513,Z1513⟩,⟨Z2371,(R (R Z6117 u21 21) u85 85),Z2371,Z2371⟩,⟨Z3209,Z7126,Z3209,Z3209⟩⟩,⟨⟨Z929,Z4726,Z929,Z929⟩,⟨Z1628,Z5375,Z1628,Z1628⟩,⟨(R u52 Z2595 52),Z6471,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3376,Z7523,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R (R Z7577 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z1000,(R (R Z4755 u8 8) u72 72),Z1000,Z1000⟩,⟨(R Z1734 u38 38),Z5417,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2706 37),Z6626,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3757,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1196 u85 85),(R (R Z4837 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z5721 u56 56),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨Z2899,Z6840,Z2899,Z2899⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4078,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1392 91),(R Z5047 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2262 108),(R (R Z5980 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3112 57),Z6999,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z776 u111 111),Z4530,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1542,Z5245,Z1542,Z1542⟩,⟨(R u47 Z2438 47),Z6254,(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨Z3276,(R (R Z7320 u21 21) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R (R Z7620 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R Z1037 u116 116),(R (R Z4773 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5462,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6725,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z298,Z3833,Z298,Z298⟩,⟨Z1231,(R (R Z4862 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2049,Z5759,Z2049,Z2049⟩,⟨(R u121 Z2933 121),Z6887,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,Z4154,Z668,Z668⟩,⟨(R u91 Z1429 91),(R Z5084 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2285 37),Z6038,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3172,Z7060,Z3172,Z3172⟩⟩,⟨⟨(R u1 Z840 1),Z4602,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1564 27),Z5312,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2519 121),Z6394,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3305,Z7361,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,Z7685,(R u1 Z99 1)⟩,⟨(R Z1117 u21 21),(R (R Z4793 u8 8) u72 72),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u108 Z1859 108),(R Z5503 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2797,(R (R Z6766 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4887 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2112 u97 97),(R Z5813 u56 56),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2950 57),Z6926,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z685 16),Z4266,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1501,Z5147,Z1501,Z1501⟩,⟨(R Z2351 u38 38),Z6079,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3197,(R (R Z7099 u21 21) u85 85),Z3197,Z3197⟩⟩,⟨⟨Z913,Z4666,Z913,Z913⟩,⟨Z1603,Z5335,Z1603,Z1603⟩,⟨Z2577,(R (R Z6440 u21 21) u85 85),Z2577,Z2577⟩,⟨Z3331,(R (R Z7500 u21 21) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z165,Z3696,Z7815,Z165⟩,⟨Z1147,(R (R Z4811 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u101 Z1903 101),Z5587,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2837,(R (R Z6806 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4002 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1357 u74 74),Z4910,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2194 u35 35) u44 44),Z5861,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6963 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4438,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1518,Z5175,Z1518,Z1518⟩,⟨Z2378,Z6128,Z2378,Z2378⟩,⟨Z3233,Z7135,Z3233,Z3233⟩⟩,⟨⟨Z933,(R (R Z4734 u8 8) u72 72),Z933,Z933⟩,⟨Z1643,Z5379,Z1643,Z1643⟩,⟨(R Z2642 u116 116),Z6484,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3384,Z7530,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,Z7554,(R u1 Z6 1)⟩,⟨(R u27 Z945 27),(R (R Z4740 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,Z5401,Z1654,Z1654⟩,⟨(R u52 Z2656 52),Z6546,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z181,Z3742,Z7842,Z181⟩,⟨Z1157,(R (R Z4820 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u101 Z1935 101),(R Z5649 u56 56),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2850,(R (R Z6815 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4022 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z4945,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2251 108),(R Z5870 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6972,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u47 (R u16 Z733 16) 47),(R Z4454 u56 56),(R u47 (R u16 Z733 16) 47),(R u47 (R u16 Z733 16) 47)⟩,⟨Z1527,Z5181,Z1527,Z1527⟩,⟨(R u47 Z2389 47),Z6146,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3259,Z7151,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,(R (R Z7586 u21 21) u85 85),(R u65 Z26 65)⟩,⟨(R u52 Z1008 52),(R (R Z4760 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1759 u97 97),Z5432,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u101 Z2729 101),Z6667,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨Z1201,(R (R Z4846 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1988 101),Z5736,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2907 u116 116),Z6857,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z642,Z4098,Z642,Z642⟩,⟨(R u27 Z1401 27),Z5065,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),Z5990,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3137 121),Z7015,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4550,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1547,(R Z5281 u56 56),Z1547,Z1547⟩,⟨Z2449,Z6286,Z2449,Z2449⟩,⟨(R Z3288 u56 56),(R (R Z7329 u21 21) u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,Z7633,(R u65 Z62 65)⟩,⟨Z1095,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1095,Z1095⟩,⟨(R u52 Z1834 52),(R Z5477 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2781,Z6734,Z2781,Z2781⟩⟩,⟨⟨Z343,Z3858,Z343,Z343⟩,⟨Z1240,(R (R Z4867 u8 8) u72 72),Z1240,Z1240⟩,⟨(R Z2060 u72 72),Z5776,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2939 121),Z6893,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4178,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1469 u21 21),(R Z5098 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2310 101),Z6048,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3180,Z7083,Z3180,Z3180⟩⟩,⟨⟨Z894,Z4626,Z894,Z894⟩,⟨(R u27 Z1572 27),Z5320,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,(R (R Z6405 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3311,Z7385,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3656,Z7745,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1136,(R (R Z4798 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1885 37),Z5508,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,Z6773,Z2804,Z2804⟩⟩,⟨⟨(R u10 Z472 10),Z3887,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4892 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u10 Z2135 10),(R Z5847 u56 56),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2974 121),Z6947,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4306,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1506,(R Z5153 u56 56),Z1506,Z1506⟩,⟨Z2359,Z6097,Z2359,Z2359⟩,⟨Z3202,Z7108,Z3202,Z3202⟩⟩,⟨⟨Z921,Z4686,Z921,Z921⟩,⟨(R u16 Z1620 16),Z5352,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2588 u116 116),Z6449,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3353,Z7509,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,Z7565,(R u1 Z10 1)⟩,⟨(R u91 Z971 91),(R (R Z4748 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1658 u80 80),Z5405,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2663 52),Z6605,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z188 u72 72),Z3747,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1181,(R (R Z4825 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1939 101),(R Z5698 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2858,Z6821,Z2858,Z2858⟩⟩,⟨⟨Z560,(R (R (R Z4035 u8 8) u56 56) u72 72),Z560,Z560⟩,⟨(R u91 Z1384 91),Z4949,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2255 108),Z5958,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3094 108),Z6980,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z761,Z4482,Z761,Z761⟩,⟨Z1534,(R Z5187 u56 56),Z1534,Z1534⟩,⟨(R u47 Z2403 47),Z6168,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3264,(R (R Z7307 u21 21) u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3512,(R (R Z7594 u21 21) u85 85),(R (R u65 Z34 65) u97 97)⟩,⟨Z1018,(R (R Z4765 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1763 u97 97),Z5443,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u101 Z2740 101),Z6713,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3817,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1212,(R (R Z4852 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2011,(R Z5748 u56 56),Z2011,Z2011⟩,⟨(R u57 Z2915 57),Z6871,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z648,Z4118,Z648,Z648⟩,⟨(R u91 Z1422 91),Z5070,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),Z6008,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3144 121),Z7034,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4563,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1551,(R Z5299 u56 56),Z1551,Z1551⟩,⟨(R u108 Z2472 108),Z6362,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3294,Z7335,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,Z7649,(R u65 Z68 65)⟩,⟨Z1109,(R (R Z4784 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5492,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2790,Z6738,Z2790,Z2790⟩⟩,⟨⟨(R Z349 u72 72),Z3866,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1249,(R (R Z4876 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u57 Z2067 57),(R Z5783 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),Z6900,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4206,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1483,Z5120,Z1483,Z1483⟩,⟨(R Z2325 u111 111),Z6062,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3184,Z7089,Z3184,Z3184⟩⟩,⟨⟨Z904,Z4646,Z904,Z904⟩,⟨(R u91 Z1586 91),Z5324,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2554 52),(R (R Z6418 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3315,(R (R Z7489 u21 21) u85 85),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3668,Z7757,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1140,(R (R Z4802 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z1892 101),Z5548,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2824,Z6795,Z2824,Z2824⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z3978 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1329,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1329,Z1329⟩,⟨Z2148,Z5851,Z2148,Z2148⟩,⟨(R u121 Z2978 121),Z6953,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z707,Z4342,Z707,Z707⟩,⟨Z1510,(R Z5161 u56 56),Z1510,Z1510⟩,⟨Z2367,Z6113,Z2367,Z2367⟩,⟨Z3206,Z7116,Z3206,Z3206⟩⟩,⟨⟨Z925,(R Z4714 u56 56),Z925,Z925⟩,⟨Z1624,Z5370,Z1624,Z1624⟩,⟨Z2592,Z6462,Z2592,Z2592⟩,⟨Z3372,Z7516,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,(R (R Z7572 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R (R Z4752 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,(R Z5413 u56 56),Z1712,Z1712⟩,⟨(R (R u52 Z2673 52) u56 56),Z6619,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3754,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,(R (R Z4831 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u47 (R u37 Z1960 37) 47),Z5710,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2893,Z6829,Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4058,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u91 Z1389 91),Z5011,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2259 108),(R (R Z5977 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3106 57),Z6993,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4518,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1539,(R Z5204 u56 56),Z1539,Z1539⟩,⟨(R u47 Z2407 47),(R (R Z6242 u21 21) u85 85),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3270,Z7312,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R (R Z7609 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z1029,(R (R Z4769 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5457,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2762,Z6720,Z2762,Z2762⟩⟩,⟨⟨(R Z295 u72 72),Z3824,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4857 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5752,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),Z6882,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z663,Z4142,Z663,Z663⟩,⟨(R u91 Z1426 91),Z5081,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),Z6026,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3158,Z7056,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4590,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1558 27),(R Z5307 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6378,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3301,Z7347,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z7665,(R u1 Z89 1)⟩,⟨Z1113,(R (R Z4788 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u108 (R u99 Z1853 99) 108),Z5498,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2794,Z6746,Z2794,Z2794⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3875,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1253 u72 72),(R (R Z4883 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2102 121),(R Z5807 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),Z6921,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4234,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R Z1498 u85 85),(R Z5134 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2345,Z6072,Z2345,Z2345⟩,⟨Z3193,(R (R Z7095 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z909,(R Z4658 u56 56),Z909,Z909⟩,⟨(R u91 Z1596 91),Z5330,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2561,(R (R Z6426 u21 21) u85 85),Z2561,Z2561⟩,⟨Z3322,(R (R Z7495 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3691,Z7805,(R Z162 u8 8)⟩,⟨(R Z1144 u85 85),(R (R Z4807 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1897 101),Z5574,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2831 u56 56),Z6803,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z512,(R (R Z3990 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1354 u74 74),(R (R Z4903 u8 8) u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2160,(R Z5857 u56 56),Z2160,Z2160⟩,⟨(R u121 Z2982 121),(R (R Z6959 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4426,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1514,Z5171,Z1514,Z1514⟩,⟨Z2374,(R (R Z6118 u21 21) u85 85),Z2374,Z2374⟩,⟨Z3210,Z7129,Z3210,Z3210⟩⟩,⟨⟨Z930,Z4730,Z930,Z930⟩,⟨Z1634,Z5376,Z1634,Z1634⟩,⟨(R u99 Z2632 99),Z6472,(R u99 Z2632 99),(R u99 Z2632 99)⟩,⟨Z3378,Z7525,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R (R Z7578 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1001,(R (R Z4756 u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1735 u38 38),Z5421,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2708 37),Z6628,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3765,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1197 u85 85),(R (R Z4838 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z5724,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨Z2900,Z6842,Z2900,Z2900⟩⟩,⟨⟨Z618,Z4082,Z618,Z618⟩,⟨(R u91 Z1393 91),(R Z5051 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2263 108),Z5982,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3116 57),Z7000,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 Z778 16),Z4534,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1543,Z5257,Z1543,Z1543⟩,⟨(R u47 (R u16 Z2439 16) 47),Z6262,(R u47 (R u16 Z2439 16) 47),(R u47 (R u16 Z2439 16) 47)⟩,⟨Z3277,(R (R Z7321 u21 21) u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R (R Z7621 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R Z1038 u116 116),(R (R Z4774 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5463,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6728,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z300,Z3835,Z300,Z300⟩,⟨Z1232,(R (R Z4863 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2051,Z5768,Z2051,Z2051⟩,⟨(R u121 Z2934 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z669,Z4162,Z669,Z669⟩,⟨(R u91 Z1430 91),Z5085,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6040,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨Z3173,Z7065,Z3173,Z3173⟩⟩,⟨⟨(R u65 Z859 65),(R Z4606 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z5313,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z6398,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3306,Z7371,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7691,(R u1 Z100 1)⟩,⟨Z1132,(R (R Z4794 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u108 Z1862 108),(R Z5504 u56 56),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2800,Z6767,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4888 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,(R Z5839 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2952 57),Z6929,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4270,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1502,Z5148,Z1502,Z1502⟩,⟨(R Z2353 u38 38),Z6080,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3198,(R (R Z7101 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z914,Z4669,Z914,Z914⟩,⟨Z1606,Z5337,Z1606,Z1606⟩,⟨Z2584,(R (R Z6441 u21 21) u85 85),Z2584,Z2584⟩,⟨Z3339,Z7501,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3716,Z7816,(R Z166 u8 8)⟩,⟨Z1148,(R (R Z4812 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z5594 u56 56),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2838,(R (R Z6807 u21 21) u85 85),Z2838,Z2838⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4006 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1358 u74 74),Z4911,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z5862,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6965 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z724,Z4442,Z724,Z724⟩,⟨Z1520,Z5176,Z1520,Z1520⟩,⟨Z2379,Z6129,Z2379,Z2379⟩,⟨Z3239,Z7136,Z3239,Z3239⟩⟩,⟨⟨Z934,(R (R Z4735 u8 8) u72 72),Z934,Z934⟩,⟨Z1645,(R Z5386 u56 56),Z1645,Z1645⟩,⟨(R u52 Z2649 52),Z6485,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3385,Z7540,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39626 ok39626)
