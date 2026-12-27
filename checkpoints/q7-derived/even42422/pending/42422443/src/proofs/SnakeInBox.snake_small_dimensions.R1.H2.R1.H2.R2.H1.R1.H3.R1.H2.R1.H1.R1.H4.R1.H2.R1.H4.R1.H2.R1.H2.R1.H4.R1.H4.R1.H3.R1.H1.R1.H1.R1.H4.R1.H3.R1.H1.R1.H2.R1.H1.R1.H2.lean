import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978477548462108) (lf 57349) (lf 57349)) (node (lf 828755251310133384) (lf 9297996768450533867548) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6375989263) (lf 1048627) (lf 6375989263) (lf 6375989263)) (node (lf 8255266875) (lf 10335649818) (lf 8255266875) (lf 8255266875))) (node (node (lf 756688309946753156) (lf 1116999922857476160) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1098979476296319140) (lf 9371954888128416448552) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853203) (lf 6936606350433440595976) (lf 14832853203) (lf 14832853203)) (node (lf 3547567) (lf 8117450182627737239578) (lf 3547567) (lf 3547567))) (node (node (lf 101165338640520) (lf 1116979578671136798) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064438813) (lf 9371810782835944980538) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313249) (lf 990866692194926600) (lf 70925010313249) (lf 70925010313249)) (node (lf 3293509) (lf 8191246171619522560036) (lf 3293509) (lf 3293509))) (node (node (lf 53330676293663) (lf 1135033559599251558) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567473) (lf 846775145363636232) (lf 70922862567473) (lf 70922862567473)) (node (lf 13503516619794991923246) (lf 8191237151226128269324) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3252619))) (node (node (node (lf 1597587) (lf 963877533915988008) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 9371909845535072895004) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995625029) (lf 135804584968224) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926889492573) (lf 120957285662756) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 94568470151309) (lf 1135023667417153620) (lf 94568470151309) (lf 94568470151309)) (node (lf 1564839) (lf 9150449846254446313516) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 9127067656) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293455) (lf 90167201529888) (lf 3293455) (lf 3293455))) (node (node (lf 981886983952629915) (lf 1008900884195442732) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557187741) (lf 8412724209487914467392) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520101) (lf 107761535320076) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424597) (lf 120953527566384) (lf 3424597) (lf 3424597))) (node (node (lf 29140078370853) (lf 9150368770466037219352) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 806234502648332300) (lf 1597507) (lf 1597507)) (node (lf 2056403) (lf 9529720846) (lf 2056403) (lf 2056403)) (lf 3383707))) (node (node (node (lf 882795696314450053) (lf 1144021519279570988) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 34637904994319) (lf 8412580075608140677150) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134471) (lf 98417297424420) (lf 14430134471) (lf 14430134471)) (node (lf 139104597278908) (lf 12617351228) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 79724190736521) (lf 1035953271707844708) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 864786790799114286) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520860) (lf 738665108095631368) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3408169) (lf 107759522054176) (lf 3408169) (lf 3408169))) (node (node (lf 121506572230797) (lf 1135006071808557108) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 1144037459110920264) (lf 139100905971869) (lf 139100905971869)) (node (lf 13208400238163494748198) (lf 76969035431948) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293535) (lf 990899678751719492) (lf 3293535) (lf 3293535))) (node (node (lf 125906229502117) (lf 7084261378811794538524) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 806234502782550030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852433461) (lf 846754799298019342) (lf 7852433461) (lf 7852433461)) (lf 107214061830190))) (node (node (node (lf 1122313) (lf 1135014320561684532) (lf 1122313) (lf 1122313)) (node (lf 417811) (lf 9297969753449839362088) (lf 417811) (lf 417811)) (node (lf 16711950489) (lf 108863664521286) (lf 16711950489) (lf 16711950489)) (node (lf 70927023808609) (lf 14899052638) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10671562903) (lf 1116976280136253464) (lf 10671562903) (lf 10671562903)) (node (lf 11585104750433446281242) (lf 9298276001523035996206) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025162911) (lf 999873890375565320) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473719) (lf 8590835744) (lf 3473719) (lf 3473719))) (node (node (lf 122606218076311) (lf 136349106503752) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341855) (lf 9298276029010826690656) (lf 8523341855) (lf 8523341855)) (node (lf 7449976939) (lf 738667312084975628) (lf 7449976939) (lf 7449976939)) (node (lf 3244397) (lf 8590835820) (lf 3244397) (lf 3244397))) (node (node (lf 15503515783) (lf 6862963500321660567580) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 1466416) (lf 745551) (lf 745551)) (node (lf 2040055) (lf 8117414147233648443406) (lf 2040055) (lf 2040055)) (lf 878307490654584856)))) (node (node (node (node (lf 286727) (lf 878307491057238046) (lf 286727) (lf 286727)) (node (lf 15772115117) (lf 8265006121918684200988) (lf 15772115117) (lf 15772115117)) (node (lf 1695887) (lf 806234503587856410) (lf 1695887) (lf 1695887)) (node (lf 16980598971) (lf 393248) (lf 16980598971) (lf 16980598971))) (node (node (lf 1155085) (lf 117660831105096) (lf 1155085) (lf 1155085)) (node (lf 417831) (lf 9298275998224501112872) (lf 417831) (lf 417831)) (node (lf 16846151899) (lf 630578721870413832) (lf 16846151899) (lf 16846151899)) (node (lf 3227913) (lf 990876587665358874) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 837761899331797032) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738221977629) (lf 9150611983537613340730) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321437) (lf 74774173548552) (lf 15101321437) (lf 15101321437)) (node (lf 3227975) (lf 990882085223497764) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293657) (lf 5829873772398985314328) (lf 53330676293657) (lf 53330676293657)) (node (lf 96716463925156082222497824) (lf 990890333439754248) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 958547) (lf 8117459182130410602508) (lf 958547) (lf 958547)) (lf 3449251))) (node (node (node (lf 872488965) (lf 1116999921246863400) (lf 872488965) (lf 872488965)) (node (lf 33538124849165) (lf 9150611967044938924060) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916741) (lf 12013535264) (lf 14295916741) (lf 14295916741)) (node (lf 68726792364093) (lf 12616958000) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9961593097067773902854) (lf 1117010368419266646) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023591) (lf 8265096202707324796972) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 107761266884616) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3490073) (lf 108856349163552) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 1144008873016803372) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021045) (lf 9371954901322555981888) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382426148) (lf 9396125708) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408215) (lf 7382859824) (lf 3408215) (lf 3408215))) (node (node (lf 55528894341157) (lf 8265006119719660945432) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 990890333708189708) (lf 1614019) (lf 1614019)) (node (lf 1728691) (lf 107761669537806) (lf 1728691) (lf 1728691)) (lf 3178881))) (node (node (node (lf 1543626759) (lf 1008913530592428078) (lf 1543626759) (lf 1543626759)) (node (lf 104465350049934) (lf 9298167906335885885470) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430036119) (lf 107764152565808) (lf 14430036119) (lf 14430036119)) (node (lf 70927023726655) (lf 122058944790596) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 79724123619464) (lf 1117019164512288870) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416622745) (lf 9298023799943902789678) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 891787497707929608) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 108858899480608) (lf 3178801) (lf 3178801))) (node (node (lf 120956816408716) (lf 1116994971833925690) (lf 120956816408716) (lf 120956816408716)) (node (lf 9298023808194401697948) (lf 1144050653250650184) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108012517094375590) (lf 990868890009731084) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440993) (lf 990900776921169990) (lf 3440993) (lf 3440993))) (node (node (lf 8412526037914533249156) (lf 9371657643955939688476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56629748359175) (lf 891811142040076302) (lf 56629748359175) (lf 56629748359175)) (node (lf 16712114357) (lf 78073915768846) (lf 16712114357) (lf 16712114357)) (lf 116561319952468))) (node (node (node (lf 9740205143286557491204) (lf 954870335869190202) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466515) (lf 8265006128515753967656) (lf 1466515) (lf 1466515)) (node (lf 136353804877976) (lf 120958292443228) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926889590849) (lf 1048684) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 14429642899) (lf 774704907478728732) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 8265006135112823734324) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 7305757404690416893960) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391803) (lf 999889283538354212) (lf 3391803) (lf 3391803))) (node (node (lf 122606218043535) (lf 1026937272937513044) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 9372063007504822370404) (lf 17114341567) (lf 17114341567)) (node (lf 1925347) (lf 891789696731316236) (lf 1925347) (lf 1925347)) (lf 3162479)) (node (node (lf 26940786647049) (lf 9150359765465805717532) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695939) (lf 13153894451) (lf 1695939) (lf 1695939)) (node (lf 2039929) (lf 990869990595592206) (lf 2039929) (lf 2039929)) (lf 1026927927625547800)))) (node (node (node (node (lf 1106053) (lf 1026927928028200990) (lf 1106053) (lf 1106053)) (node (lf 102266259734690) (lf 9298023790048298139676) (lf 102266259734690) (lf 102266259734690)) (node (lf 1843345) (lf 98417296834592) (lf 1843345) (lf 1843345)) (node (lf 16846250171) (lf 14764703776) (lf 16846250171) (lf 16846250171))) (node (node (lf 9887652997285959254020) (lf 136352529055816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1515699) (lf 7084360466799689891884) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 639585916024897544) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 84670986158106) (lf 3244301) (lf 3244301))) (node (node (lf 87421711769747) (lf 1026913083681701928) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311901) (lf 1135012667535720512) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 7231763265011608305676) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 999889284612472868) (lf 3162443) (lf 3162443))) (node (node (lf 2617548835) (lf 8412417942723020161048) (lf 2617548835) (lf 2617548835)) (node (lf 96718788228421268019740704) (lf 98415418392584) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2056437) (lf 891789700623810572) (lf 2056437) (lf 2056437)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 878300894926897196) (lf 4630618117) (lf 4630618117)) (node (lf 12684992677) (lf 9372080982320913285148) (lf 12684992677) (lf 12684992677)) (node (lf 16443416773) (lf 846775147242684452) (lf 16443416773) (lf 16443416773)) (node (lf 114852565098911132447113276) (lf 14898937904) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 96217938927759) (lf 1035951072684589152) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543157) (lf 6862999539014284247086) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 9127690248) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326235) (lf 7382368288) (lf 3326235) (lf 3326235))) (node (node (lf 51129237069837) (lf 95667175882798) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 9371981922920320254016) (lf 106115557138605) (lf 106115557138605)) (node (lf 125909316706469) (lf 6051225687487578062860) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178845) (lf 882808889648119868) (lf 3178845) (lf 3178845))) (node (node (lf 88255274378863047984037892) (lf 9150593950447406153752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 135799082156044) (lf 1613893) (lf 1613893)) (node (lf 8121131109) (lf 9530343438) (lf 8121131109) (lf 8121131109)) (lf 3342721))) (node (node (node (lf 11208302727) (lf 1144021519413788718) (lf 11208302727) (lf 11208302727)) (node (lf 1369121227842879528) (lf 6641611585233067819048) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711868629) (lf 882808893070671932) (lf 16711868629) (lf 16711868629)) (node (lf 115457101795695841518534718) (lf 120959567364166) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14161207443) (lf 1144050657881211000) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 9298113871936450363438) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 74774172925960) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375413) (lf 120953527566368) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 963875883037933632) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 9371954912317672259668) (lf 1564735) (lf 1564735)) (node (lf 1892521) (lf 76974404141068) (lf 1892521) (lf 1892521)) (node (lf 3539301) (lf 108859034009670) (lf 3539301) (lf 3539301))) (node (node (lf 6912548903) (lf 7822176177757792567324) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768159698950) (lf 98415821045774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547861) (lf 8117306060842591354894) (lf 16443547861) (lf 16443547861)) (lf 126456924602470))) (node (node (node (lf 84122371432581) (lf 1135014320964337722) (lf 84122371432581) (lf 84122371432581)) (node (lf 11363716799950966136882) (lf 9371810772940340330536) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376104027) (lf 135804585099358) (lf 6376104027) (lf 6376104027)) (node (lf 14167680482238421270592) (lf 84669643358234) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1253401) (lf 954848892573876252) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1144013269854912564) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 8191237149027105013768) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277117) (lf 7305757420083579682852) (lf 3277117) (lf 3277117))) (node (node (lf 999903581552459926) (lf 1026943870007279712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 806222407751811080) (lf 12819226783) (lf 12819226783)) (node (lf 1639378441399517284) (lf 76973196312588) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342703)) (node (node (lf 10920724719606218145800) (lf 8264925057125391384604) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925315) (lf 13288128563) (lf 1925315) (lf 1925315)) (node (lf 1693423836756623416) (lf 78073916391438) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 878288799225069596)))) (node (node (node (node (lf 1204359) (lf 878300894658461736) (lf 1204359) (lf 1204359)) (node (lf 128655344124066) (lf 1134992876326420508) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430150867) (lf 107764152565792) (lf 14430150867) (lf 14430150867)) (node (lf 70926889607277) (lf 1048608) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 95118293049477) (lf 1008922877850550356) (lf 95118293049477) (lf 95118293049477)) (node (lf 2023609) (lf 864785691287486508) (lf 2023609) (lf 2023609)) (node (lf 68725718605909) (lf 639585921125171208) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162383) (lf 882795691481792544) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 837764098355052588) (lf 120409073885339) (lf 120409073885339)) (node (lf 95509714830349899919622172) (lf 9371900858127027437632) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772442787) (lf 9395503116) (lf 15772442787) (lf 15772442787)) (node (lf 3293515) (lf 103361341259824) (lf 3293515) (lf 3293515))) (node (node (lf 1859747) (lf 9150359763266782461976) (lf 1859747) (lf 1859747)) (node (lf 106115624304824) (lf 806222408020246540) (lf 106115624304824) (lf 106115624304824)) (node (lf 2056439) (lf 999876091680899084) (lf 2056439) (lf 2056439)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 954870334929666092) (lf 13221568645) (lf 13221568645)) (node (lf 103365704188044) (lf 864777994706092062) (lf 103365704188044) (lf 103365704188044)) (node (lf 12618104422856248672326) (lf 990890335318802468) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139105000128732) (lf 107764756545596) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 927828394321764486) (lf 1135030264486920288) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362543145) (lf 7084387489496965791790) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 8191047997842755108872) (lf 139103322218653) (lf 139103322218653)) (node (lf 3277089) (lf 891820483057057824) (lf 3277089) (lf 3277089))) (node (node (lf 51131384602653) (lf 1144009972528431150) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472877) (lf 1144030862041055304) (lf 139101174472877) (lf 139101174472877)) (node (lf 134705543946405) (lf 8117261023746805940236) (lf 134705543946405) (lf 134705543946405)) (node (lf 3342685) (lf 891820485607211076) (lf 3342685) (lf 3342685))) (node (node (lf 95119098552453) (lf 9372062965723380514840) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 98415686975500) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389566549) (lf 693632411162066958) (lf 8389566549) (lf 8389566549)) (lf 92368640958504))) (node (node (node (lf 13355835527) (lf 954870335466537012) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 9297942731852075089960) (lf 1466419) (lf 1466419)) (node (lf 16711868569) (lf 103366106398780) (lf 16711868569) (lf 16711868569)) (node (lf 140204243140798) (lf 122060555403356) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5838675991) (lf 774702708455473176) (lf 5838675991) (lf 5838675991)) (node (lf 9150449853405299277976) (lf 9371954891426951331886) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664186958) (lf 8117306057544056471560) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3522869) (lf 122053173428256) (lf 3522869) (lf 3522869))) (node (node (lf 34636831121423) (lf 1116998270368809024) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523358271) (lf 9372081013107238862932) (lf 8523358271) (lf 8523358271)) (node (lf 16711983273) (lf 7305649320498383061004) (lf 16711983273) (lf 16711983273)) (node (lf 3457383) (lf 999920072146010204) (lf 3457383) (lf 3457383))) (node (node (lf 15503532199) (lf 9297915703657241051164) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 11006271524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 991351) (lf 738668412804562958) (lf 991351) (lf 991351)) (lf 878294296514854936))) (node (node (node (lf 684626317392527492) (lf 963877535526600768) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 134702859460773) (lf 9298113868637915480104) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087635) (lf 12013535342) (lf 6376087635) (lf 6376087635)) (node (lf 3195139) (lf 84669643489306) (lf 3195139) (lf 3195139))) (node (node (lf 1261038684137005078) (lf 1134992877669023772) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 68723839311931) (lf 9298185932829023305780) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 891787500392595464) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 8117450188125295378468) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749213) (lf 1035953268285292644) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 98415417753608) (lf 1581121) (lf 1581121)) (node (lf 1639378441399468076) (lf 846753703007846412) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3424627)) (node (node (lf 101716168319113) (lf 6862999529118679597084) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 1466476) (lf 6375989319) (lf 6375989319)) (node (lf 8523849851) (lf 103364428267546) (lf 8523849851) (lf 8523849851)) (lf 878307490923020316))))) (node (node (node (node (node (lf 155653) (lf 1116999920441557020) (lf 155653) (lf 155653)) (node (lf 11745468579) (lf 864776895194464284) (lf 11745468579) (lf 11745468579)) (node (lf 7449731087) (lf 1466496) (lf 7449731087) (lf 7449731087)) (node (lf 17114833147) (lf 10335666202) (lf 17114833147) (lf 17114833147))) (node (node (lf 106507) (lf 1135014321366990912) (lf 106507) (lf 106507)) (node (lf 1098981675319574692) (lf 9150611973642008690728) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846135515) (lf 7231754255613330292744) (lf 16846135515) (lf 16846135515)) (node (lf 3383707) (lf 882790197950447642) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 1134993977180651550) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1144016568389795898) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585337444088922144) (lf 990866693402886152) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3342661) (lf 891802893555384356) (lf 3342661) (lf 3342661))) (node (node (lf 35736342732825) (lf 1135043455203901560) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567457) (lf 882803942382665736) (lf 70922862567457) (lf 70922862567457)) (node (lf 13503584176538449985582) (lf 882782500026875916) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3375481))) (node (node (node (lf 1597603) (lf 1008913530189774888) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 9150593952646429409308) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308438262509879364) (lf 12013371424) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926889492541) (lf 11006738468) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 94568470126724) (lf 1144030866671910996) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564823) (lf 9298023798844391161900) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 90169080578056) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326223) (lf 90167335747616) (lf 3326223) (lf 3326223))) (node (node (lf 981886983818403986) (lf 1026915282704957484) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472891) (lf 8486511185782886891584) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918533) (lf 108861046964236) (lf 64328745918533) (lf 64328745918533)) (node (lf 3490133) (lf 120953661784112) (lf 3490133) (lf 3490133))) (node (node (lf 55528357437477) (lf 9371729699350954491928) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 98415686320140) (lf 565315) (lf 565315)) (node (lf 2056371) (lf 90169483231246) (lf 2056371) (lf 2056371)) (lf 3408255))) (node (node (node (lf 1105927) (lf 878300895061114926) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 9371810767442782191646) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134423) (lf 98417297440804) (lf 14430134423) (lf 14430134423)) (node (lf 2089087) (lf 12617367612) (lf 2089087) (lf 2089087))) (node (node (lf 9731956877) (lf 1117018065000661092) (lf 9731956877) (lf 9731956877)) (node (lf 8120639513) (lf 8265006131814288850990) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616763703452) (lf 74770012176392) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3424553) (lf 107760730013728) (lf 3424553) (lf 3424553))) (node (node (lf 121508719730843) (lf 864793392700719162) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 1144039658134208584) (lf 139100905906333) (lf 139100905906333)) (node (lf 13208400242012120989734) (lf 846753699786391564) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3318163) (lf 999906876664299588) (lf 3318163) (lf 3318163))) (node (node (lf 6641602578041397330052) (lf 7895918118056491204636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1112479277443743758) (lf 1630279) (lf 1630279)) (node (lf 16980582645) (lf 891790796242812942) (lf 16980582645) (lf 16980582645)) (lf 107214464483380))) (node (node (node (lf 40134925950981) (lf 1144021519816441908) (lf 40134925950981) (lf 40134925950981)) (node (lf 1482931) (lf 7084387486198430908456) (lf 1482931) (lf 1482931)) (node (lf 136354475983060) (lf 108863664537670) (lf 136354475983060) (lf 136354475983060)) (node (lf 70927023808577) (lf 14899069022) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10268893319) (lf 1134990678645768216) (lf 10268893319) (lf 10268893319)) (node (lf 12819341499) (lf 7084387492795500675124) (lf 12819341499) (lf 12819341499)) (node (lf 140202833862815) (lf 74774038839304) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506487) (lf 846766893926055972) (lf 3506487) (lf 3506487))) (node (node (lf 105014032031887) (lf 138548129792072) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 9372063005305799114848) (lf 12953575611) (lf 12953575611)) (node (lf 7315742819) (lf 738667313292935180) (lf 7315742819) (lf 7315742819)) (lf 3260781)) (node (node (lf 8486285992611741450374) (lf 7084324429206577840156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 974896) (lf 876623) (lf 876623)) (node (lf 2089207) (lf 8117450176030667472910) (lf 2089207) (lf 2089207)) (lf 107212584845336)))) (node (node (node (node (lf 548871) (lf 954870333990141982) (lf 548871) (lf 548871)) (node (lf 12550791331) (lf 8412580074508629049372) (lf 12550791331) (lf 12550791331)) (node (lf 14966972615) (lf 891811142845382682) (lf 14966972615) (lf 14966972615)) (node (lf 17114816747) (lf 12616957984) (lf 17114816747) (lf 17114816747))) (node (node (lf 1206980094170578948) (lf 123158389325896) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 516119) (lf 9372062974519473537064) (lf 516119) (lf 516119)) (node (lf 14967070875) (lf 630578722004631560) (lf 14967070875) (lf 14967070875)) (node (lf 3326217) (lf 999883787054333978) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 864783497096069160) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723839311925) (lf 9298185936127558189114) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 74775381508104) (lf 1843423) (lf 1843423)) (node (lf 3342663) (lf 990882085357715492) (lf 3342663) (lf 3342663))) (node (node (lf 10625612834976808796184) (lf 6198808653873847435288) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228421268288241712) (lf 999897532694511624) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 811091) (lf 8191246158425383026700) (lf 811091) (lf 811091)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 1134999473395925003) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 9298185919634883772444) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330785989) (lf 16576938016) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658419772) (lf 13153894448) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9961593105863866925062) (lf 1135024766928781398) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023575) (lf 9298113870836938735660) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 108860778528776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3162395) (lf 120952453464096) (lf 3162395) (lf 3162395))) (node (node (lf 33537319477275) (lf 810743600102408238) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399599773) (lf 9298185939426093072448) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604253569890156580) (lf 9396142092) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424599) (lf 7305793462074738245692) (lf 3424599) (lf 3424599))) (node (node (lf 55528894275589) (lf 9298023787849274884120) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630403) (lf 1112510063635562508) (lf 1630403) (lf 1630403)) (node (lf 9224480056518695862450) (lf 108861181181966) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3211649))) (node (node (node (lf 2617368583) (lf 1035935128356700206) (lf 2617368583) (lf 2617368583)) (node (lf 26941189365801) (lf 9371954882630858309662) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 12013371440) (lf 122609976533143) (lf 122609976533143)) (node (lf 70927023595583) (lf 13154222148) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 1204243) (lf 1135033563021803622) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 1008901980485648430) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 990866690986475528) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211569) (lf 108859033698336) (lf 3211569) (lf 3211569))) (node (node (lf 120958896808090) (lf 1135009370343440442) (lf 120958896808090) (lf 120958896808090)) (node (lf 9298023808194401632412) (lf 1144052852273938504) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892581) (lf 999876089398689804) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 990900777055387718) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 6641584557038233780252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 990890333842407438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980549861) (lf 738668407435853838) (lf 16980549861) (lf 16980549861)) (lf 117660831580246))) (node (node (node (lf 9740205152082650513412) (lf 1008913531397734458) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482805) (lf 8486367057400671240232) (lf 1482805) (lf 1482805)) (node (lf 136354475983000) (lf 120958292590684) (lf 136354475983000) (lf 136354475983000)) (node (lf 70926889394241) (lf 1048686) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10671546503) (lf 810733704497758236) (lf 10671546503) (lf 10671546503)) (node (lf 12819325083) (lf 9150449850652492824628) (lf 12819325083) (lf 12819325083)) (node (lf 140202699579551) (lf 8117414143935113560072) (lf 140202699579551) (lf 140202699579551)) (node (lf 3440955) (lf 90167201628196) (lf 3440955) (lf 3440955))) (node (node (lf 122608365592719) (lf 1135023663994601556) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 9372081021903331885156) (lf 12819325103) (lf 12819325103)) (node (lf 2056427) (lf 990868890009862156) (lf 2056427) (lf 2056427)) (lf 3211631)) (node (node (lf 31339370061833) (lf 9297933718055750565916) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794255) (lf 13154803780) (lf 1794255) (lf 1794255)) (node (lf 1693423836756623476) (lf 990869990729809934) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 1116999920173121560)))) (node (node (node (node (lf 1204357) (lf 1116999920575774750) (lf 1204357) (lf 1204357)) (node (lf 128654538801314) (lf 9371810766343270563868) (lf 128654538801314) (lf 128654538801314)) (node (lf 15034073232) (lf 16576282656) (lf 15034073232) (lf 15034073232)) (node (lf 16846119099) (lf 14898937888) (lf 16846119099) (lf 16846119099))) (node (node (lf 86321394720901) (lf 138551552344136) (lf 86321394720901) (lf 86321394720901)) (node (lf 1564857) (lf 9297969755648862617644) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 639585917098639368) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 84670986174490) (lf 3260685) (lf 3260685))) (node (node (lf 102815008792731) (lf 1116985076229275688) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661785629) (lf 1144019866924679232) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181475939) (lf 8117206980551277395980) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 999889285820432420) (lf 3195211) (lf 3195211))) (node (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 96718788228420168508112928) (lf 135798813736968) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 2007267) (lf 990868891083964428) (lf 2007267) (lf 2007267)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 878304193461829676) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 6346436652957855711262) (lf 11611185293) (lf 11611185293)) (node (lf 134705007206597) (lf 882803944261713956) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792886373586534460) (lf 884784) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 113810124972175) (lf 1117015860944044099) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 7084360467899201519662) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 9127706632) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490077) (lf 882808885621522464) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569883) (lf 963865987433283630) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138589) (lf 9298276011418640646208) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547845) (lf 693631311650439180) (lf 16443547845) (lf 16443547845)) (node (lf 3195229) (lf 891816087694917692) (lf 3195229) (lf 3195229))) (node (node (lf 88255274414894044227608580) (lf 9298167903037351002136) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042054213) (lf 98415686828044) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121131093) (lf 9530359822) (lf 8121131093) (lf 8121131093)) (lf 107215269134347))) (node (node (node (lf 13355786375) (lf 878304193998700596) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381430828) (lf 7084333443002902364200) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150809) (lf 882808889044140092) (lf 14430150809) (lf 14430150809)) (node (lf 140204511772894) (lf 13288439878) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14161240211) (lf 1144052852273938443) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 8412724199592309817390) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 74775380885512) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391797) (lf 120953661784096) (lf 3391797) (lf 3391797))) (node (node (lf 18144022454295) (lf 1008911879311720512) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362592315) (lf 9150611997831264501844) (lf 4362592315) (lf 4362592315)) (node (lf 16711999657) (lf 738667307924226060) (lf 16711999657) (lf 16711999657)) (node (lf 3359079) (lf 108860241985606) (lf 3359079) (lf 3359079))) (node (node (lf 6912598055) (lf 8264898035527627112476) (lf 6912598055) (lf 6912598055)) (node (lf 1035945575865442498) (lf 98415821193230) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547829) (lf 8191093037137563779086) (lf 16443547829) (lf 16443547829)) (lf 136352529252472))) (node (node (node (lf 92918464454789) (lf 1144021520219095098) (lf 92918464454789) (lf 92918464454789)) (node (lf 11363716797751741530148) (lf 1026913080728682536) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6241869907) (lf 12013387884) (lf 6241869907) (lf 6241869907)) (node (lf 14167680482238152835136) (lf 7231862351899992031258) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 18143619768329) (lf 1008892088102420508) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738222026805) (lf 9150593965840568942644) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 8117459179931387346952) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3350935) (lf 8117414159328276348964) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459918) (lf 1117015862554853472) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325167) (lf 9127223304) (lf 17114325167) (lf 17114325167)) (node (lf 1639370194860933164) (lf 76974404272140) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3482023)) (node (node (lf 92919941079177) (lf 8412499009715336232988) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 13288529990) (lf 1925339) (lf 1925339)) (node (lf 2040053) (lf 10335027226) (lf 2040053) (lf 2040053)) (lf 878296495806578716)))) (node (node (node (node (lf 1335431) (lf 878307491728326696) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1144000075715379228) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 135802839924768) (lf 14430134419) (lf 14430134419)) (node (lf 70926889607261) (lf 11006246948) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 774704907479523460) (lf 1026937276360065108) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1564851) (lf 7822284272944942678060) (lf 1564851) (lf 1564851)) (node (lf 68725718605853) (lf 639585921259388936) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211535) (lf 891802890870751264) (lf 3211535) (lf 3211535))) (node (node (lf 120409073901723) (lf 864785696119324716) (lf 120409073901723) (lf 120409073901723)) (node (lf 95509714830349899516968988) (lf 8265105220901695832128) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8634112179769926238370) (lf 90169349013516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342667) (lf 990899676335603760) (lf 3342667) (lf 3342667))) (node (node (lf 1351717) (lf 7084333434206809341976) (lf 1351717) (lf 1351717)) (node (lf 12953567420) (lf 12013633548) (lf 12953567420) (lf 12953567420)) (node (lf 2023651) (lf 76974404763660) (lf 2023651) (lf 2023651)) (lf 3441021))) (node (node (node (lf 11074117765) (lf 1026927928967725100) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 7822284265248361283614) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 1112510065246175268) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105000128700) (lf 108864268189756) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 927837190414786694) (lf 1144037459110920203) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4362543129) (lf 8412553062806469427246) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 693629116653715464) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227941) (lf 990899676335603744) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569869) (lf 837768496401563700) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 1144031961552699464) (lf 139101174472861) (lf 139101174472861)) (node (lf 1099004218327990436) (lf 693631315676971020) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162463) (lf 891820486949388356) (lf 3162463) (lf 3162463))) (node (node (lf 125905692598437) (lf 9372080980121890029592) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554259650) (lf 135799082319884) (lf 125358554259650) (lf 125358554259650)) (node (lf 8389566517) (lf 693632416530776078) (lf 8389566517) (lf 8389566517)) (lf 107213659177000))) (node (node (node (lf 13355901063) (lf 1008913530995081268) (lf 13355901063) (lf 13355901063)) (node (lf 434227) (lf 9371729708147047514152) (lf 434227) (lf 434227)) (node (lf 16711950549) (lf 891820490371940420) (lf 16711950549) (lf 16711950549)) (node (lf 70927023841401) (lf 14764834908) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 5838659603) (lf 783709907710230552) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 9298185929530488422446) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 8191093033839028895752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 122054381387808) (lf 3359031) (lf 3359031))) (node (node (lf 52229017165839) (lf 1135012668878323776) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341791) (lf 9371954913417183887446) (lf 4228341791) (lf 4228341791)) (node (lf 2039977) (lf 8117306059743079727116) (lf 2039977) (lf 2039977)) (node (lf 3539303) (lf 120953661915228) (lf 3539303) (lf 3539303))) (node (node (lf 15503515811) (lf 9371702679952213475356) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 12013830180) (lf 40136939708425) (lf 40136939708425)) (node (lf 1040503) (lf 990869989521489934) (lf 1040503) (lf 1040503)) (lf 878296495538143256))) (node (node (node (lf 756683911430455428) (lf 1008913531800387648) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 846777897163571364) (lf 8412724196293774934056) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8255168603) (lf 76974940848136) (lf 8255168603) (lf 8255168603)) (node (lf 3252619) (lf 7231970438291049119770) (lf 3252619) (lf 3252619))) (node (node (lf 10330428900450345598984) (lf 1144000076923781148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504365) (lf 8265006138411358617658) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 891787501600555016) (lf 70925010329693) (lf 70925010329693)) (node (lf 3178821) (lf 8191237164420267802660) (lf 3178821) (lf 3178821))) (node (node (lf 53328528793629) (lf 1117018061578109028) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356260913) (lf 135798813097992) (lf 35738356260913) (lf 35738356260913)) (node (lf 69826438324271) (lf 846753703142064140) (lf 69826438324271) (lf 69826438324271)) (lf 3473779)) (node (node (lf 12416524453) (lf 7084360458003596869660) (lf 12416524453) (lf 12416524453)) (node (lf 7449731143) (lf 2023532) (lf 7449731143) (lf 7449731143)) (node (lf 8389615723) (lf 107762474844186) (lf 8389615723) (lf 8389615723)) (lf 107212853280796))))) (node (node (node (node (node (lf 286725) (lf 1135014318951071772) (lf 286725) (lf 286725)) (node (lf 12550791341) (lf 7822284264148849655836) (lf 12550791341) (lf 12550791341)) (node (lf 1695943) (lf 1048695) (lf 1695943) (lf 1695943)) (node (lf 16980599019) (lf 10335813658) (lf 16980599019) (lf 16980599019))) (node (node (lf 122891) (lf 1144021520621748288) (lf 122891) (lf 122891)) (node (lf 516153) (lf 9298185926231953539112) (lf 516153) (lf 516153)) (node (lf 14832853147) (lf 7305541231908302716936) (lf 14832853147) (lf 14832853147)) (node (lf 3178761) (lf 891797395997245466) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 774711504548495400) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 9150593969139103825978) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088905760) (lf 999873891315466248) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3162439) (lf 891802894763343908) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777241) (lf 1144050654458658936) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953509409) (lf 891787497708085256) (lf 35737953509409) (lf 35737953509409)) (node (lf 13503584176538181550126) (lf 882782500161093644) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3408249))) (node (node (node (lf 873787397950718084) (lf 1026927928699289640) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 59927477755949) (lf 9298167905236374257692) (lf 59927477755949) (lf 59927477755949)) (node (lf 1531287651155091538) (lf 16576774176) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 70926889361469) (lf 11006754852) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1171471) (lf 1008923977362178134) (lf 1171471) (lf 1171471)) (node (lf 2023615) (lf 9371810775139363586092) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 9127198728) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3375385) (lf 90168543707168) (lf 3375385) (lf 3375385))) (node (node (lf 981886983952621714) (lf 1116987275252531244) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399665325) (lf 9150593972437638709312) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162274341) (lf 120955675049996) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539285) (lf 122053039210544) (lf 3539285) (lf 3539285))) (node (node (lf 29139809902597) (lf 8264952076524132401176) (lf 29139809902597) (lf 29139809902597)) (node (lf 581699) (lf 882803942651101196) (lf 581699) (lf 581699)) (node (lf 1859795) (lf 9529851918) (lf 1859795) (lf 1859795)) (lf 3441023))) (node (node (node (lf 1006706695) (lf 878307492130979886) (lf 1006706695) (lf 1006706695)) (node (lf 11745419407) (lf 1144001175227007006) (lf 11745419407) (lf 11745419407)) (node (lf 14967038151) (lf 98417297588260) (lf 14967038151) (lf 14967038151)) (node (lf 70927023824991) (lf 12617515068) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 9731956873) (lf 1135032463510175844) (lf 9731956873) (lf 9731956873)) (node (lf 12953526453) (lf 8412580084404233699374) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471708) (lf 846751500763136008) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3457321) (lf 990900775847247904) (lf 3457321) (lf 3457321))) (node (node (lf 121508719730829) (lf 1008908580776837178) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 1144040757645852744) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007367) (lf 882782497342226444) (lf 15504007367) (lf 15504007367)) (node (lf 3342687) (lf 999906876798517316) (lf 3342687) (lf 3342687))) (node (node (lf 8412526040113757855906) (lf 8264852999531353325596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630151028807) (lf 846775145766289422) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712114405) (lf 990869989521358862) (lf 16712114405) (lf 16712114405)) (lf 107215269789760))) (node (node (node (lf 40134926082057) (lf 878307492936286266) (lf 40134926082057) (lf 40134926082057)) (node (lf 1532083) (lf 8412553059507934543912) (lf 1532083) (lf 1532083)) (node (lf 123159665344664) (lf 120958292426844) (lf 123159665344664) (lf 123159665344664)) (node (lf 70927023611969) (lf 14899216478) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14429659287) (lf 1143997877900525592) (lf 14429659287) (lf 14429659287)) (node (lf 12685107355) (lf 8264979113515059462196) (lf 12685107355) (lf 12685107355)) (node (lf 140202699612375) (lf 74774173057032) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522871) (lf 882795691481890852) (lf 3522871) (lf 3522871))) (node (node (lf 122606218076303) (lf 139647641436232) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 9372081019704308629600) (lf 12953575599) (lf 12953575599)) (node (lf 8255283307) (lf 846753699786522636) (lf 8255283307) (lf 8255283307)) (lf 3309933)) (node (node (lf 1384489) (lf 7822194192156302082076) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 2023472) (lf 876635) (lf 876635)) (node (lf 2023655) (lf 882783600880680974) (lf 2023655) (lf 2023655)) (lf 954870333587488792)))) (node (node (node (node (lf 548883) (lf 963877533244899358) (lf 548883) (lf 548883)) (node (lf 15772016803) (lf 8486367050803601473564) (lf 15772016803) (lf 15772016803)) (node (lf 13893165199) (lf 98416626335770) (lf 13893165199) (lf 13893165199)) (node (lf 17114816731) (lf 13153894432) (lf 17114816731) (lf 17114816731))) (node (node (lf 1206988890263601156) (lf 125357412614216) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 319511) (lf 9372080988917983051816) (lf 319511) (lf 319511)) (node (lf 14698569883) (lf 630578723212591112) (lf 14698569883) (lf 14698569883)) (node (lf 3178765) (lf 999883788262293530) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 92368640999464) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221912093) (lf 1008911876090298432) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843421) (lf 74775381524488) (lf 1843421) (lf 1843421)) (node (lf 3408201) (lf 990882086565675044) (lf 3408201) (lf 3408201))) (node (node (lf 10625756967207516225564) (lf 7084252369413516525592) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241696) (lf 1112511162878771208) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 111830139851395718072385586) (lf 891789699281633292) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 1135014319756378152) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 9298275991627431346204) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804037) (lf 98417296932900) (lf 14832804037) (lf 14832804037)) (node (lf 114852675792889672658288700) (lf 13288128560) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9961593105864873598986) (lf 1144031966183538774) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076653869361316282518) (lf 9150593961442522431532) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 120955406614536) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3195163) (lf 122052099309600) (lf 3195163) (lf 3195163))) (node (node (lf 51129505521691) (lf 837765197866680366) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021037) (lf 9371972915721065496640) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789637) (lf 9396289548) (lf 15369789637) (lf 15369789637)) (node (lf 3490135) (lf 8117450201319434911804) (lf 3490135) (lf 3490135))) (node (node (lf 88253503491431971867082756) (lf 9371810764144247308312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 999897532962947084) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 120955809267726) (lf 2007157) (lf 2007157)) (lf 3277185))) (node (node (node (lf 4764852231) (lf 1116999921649516590) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 7084324435803647606824) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 12013387824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634747966) (lf 13154238532) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1812127763) (lf 1144040762276560998) (lf 1812127763) (lf 1812127763)) (node (lf 12953526441) (lf 1135002771931070510) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 999873890375434248) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 108860241657888) (lf 3309873) (lf 3309873))) (node (node (lf 990895282651873420) (lf 105562780532800) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298010295745849426076) (lf 8412724220483030745172) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023721) (lf 76973061963788) (lf 15504023721) (lf 15504023721)) (node (lf 3391845) (lf 999907976175927366) (lf 3391845) (lf 3391845))) (node (node (lf 8412526040113757855876) (lf 6862945485923151052828) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 999897533097164814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980549845) (lf 6936714440123032567822) (lf 16980549845) (lf 16980549845)) (lf 123158389719136))) (node (node (node (lf 84122371432583) (lf 1026927929907249210) (lf 84122371432583) (lf 84122371432583)) (node (lf 11363464596172608782372) (lf 9150449844055423057960) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 136354475966616) (lf 122057804054622) (lf 136354475966616) (lf 136354475966616)) (node (lf 70926620958785) (lf 846761396367786010) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 14429708439) (lf 864776900026302492) (lf 14429708439) (lf 14429708439)) (node (lf 16845856923) (lf 9298023803242437673012) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194702) (lf 846751504118808584) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3506491) (lf 90167335845924) (lf 3506491) (lf 3506491))) (node (node (lf 855771350710796430) (lf 1026938372449140822) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 9372081032898448162936) (lf 12819325087) (lf 12819325087)) (node (lf 68726792478821) (lf 999876089398820876) (lf 68726792478821) (lf 68726792478821)) (lf 3285391)) (node (node (lf 10920724719606218145828) (lf 9371720694350722990108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925327) (lf 13154312260) (lf 1925327) (lf 1925327)) (node (lf 13872528070710259515448) (lf 990869991937769486) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1135014318682636312)))) (node (node (node (node (lf 1335429) (lf 1135014319085289502) (lf 1335429) (lf 1335429)) (node (lf 128655344124076) (lf 1008892084880998428) (lf 128655344124076) (lf 128655344124076)) (node (lf 1728595) (lf 103366105989152) (lf 1728595) (lf 1728595)) (node (lf 9372081034554964132026) (lf 884768) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 95117487743109) (lf 139651063988296) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515687) (lf 7084387488397454164012) (lf 1515687) (lf 1515687)) (node (lf 53332555817045) (lf 8117206978352254140424) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293453) (lf 90163174998048) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 1134999474738790440) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810925) (lf 8265096213702441074752) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 639588121490604044) (lf 15772459235) (lf 15772459235)) (node (lf 3244363) (lf 90168544313380) (lf 3244363) (lf 3244363))) (node (node (lf 15235063971) (lf 8264852997332330070040) (lf 15235063971) (lf 15235063971)) (node (lf 106115624304824) (lf 98415418540040) (lf 106115624304824) (lf 106115624304824)) (node (lf 2007251) (lf 990868891218182156) (lf 2007251) (lf 2007251)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 878307491996762156) (lf 9463472261) (lf 9463472261)) (node (lf 12684992653) (lf 7084306415907579953182) (lf 12684992653) (lf 12684992653)) (node (lf 1098999269653364932) (lf 1112496871106445348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139105067049149) (lf 901168) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 96217938911367) (lf 1117015865977405536) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825639449) (lf 9150395804158429397038) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 9127854088) (lf 139103322218709) (lf 139103322218709)) (node (lf 3178785) (lf 990895278289027104) (lf 3178785) (lf 3178785))) (node (node (lf 33537319477261) (lf 1026916382216585262) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472885) (lf 9372062987713613070400) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443547813) (lf 6936669403027247153164) (lf 16443547813) (lf 16443547813)) (node (lf 3277149) (lf 8117459212916736180292) (lf 3277149) (lf 3277149))) (node (node (lf 95119098552483) (lf 9371954879332323426328) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953868501719538221060) (lf 76973800800268) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121131061) (lf 9530507278) (lf 8121131061) (lf 8121131061)) (lf 107212585435160))) (node (node (node (lf 10134610055) (lf 878307492533633076) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474381430824) (lf 8264925063722461151272) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711950551) (lf 990895284127760444) (lf 16711950551) (lf 16711950551)) (node (lf 140204511772862) (lf 13288456262) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 945853788618670227) (lf 1144052856904466556) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622825) (lf 9150593962542034059310) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451359) (lf 6936714436824497684488) (lf 69825364451359) (lf 69825364451359)) (node (lf 3473717) (lf 120954869743648) (lf 3473717) (lf 3473717))) (node (node (lf 18144022454287) (lf 1026926277821235264) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 9298185950421209350228) (lf 4362592303) (lf 4362592303)) (node (lf 2040037) (lf 6936714439023520940044) (lf 2040037) (lf 2040037)) (node (lf 3408231) (lf 999920070803832924) (lf 3408231) (lf 3408231))) (node (node (lf 11342766243) (lf 8412471988117571960860) (lf 11342766243) (lf 11342766243)) (node (lf 963883583311200390) (lf 78073916481550) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443416757) (lf 738668411462385678) (lf 16443416757) (lf 16443416757)) (lf 138551552508028))) (node (node (node (lf 92919001391241) (lf 107215269199936) (lf 92919001391241) (lf 92919001391241)) (node (lf 103916265447589) (lf 1144006672785145896) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255152219) (lf 16576790636) (lf 8255152219) (lf 8255152219)) (node (lf 14167680481138641207360) (lf 738675008532152346) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 31338296188937) (lf 1026906486611935260) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738222026797) (lf 9298167918430513791028) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 8191246156226359771144) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3440961) (lf 846766897147379748) (lf 3440961) (lf 3440961))) (node (node (lf 999903581552427150) (lf 1135030261064368224) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325151) (lf 12013600776) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441399517228) (lf 7231970430594467725324) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359091)) (node (node (lf 11342766245) (lf 9150368772665060474908) (lf 11342766245) (lf 11342766245)) (node (lf 128657491869890) (lf 16577691740) (lf 128657491869890) (lf 128657491869890)) (node (lf 2039993) (lf 90170288537626) (lf 2039993) (lf 2039993)) (lf 878300893853155356)))) (node (node (node (node (lf 1597575) (lf 107213658587176) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 9150539909450900865052) (lf 33538393350181) (lf 33538393350181)) (node (lf 8043744303020015894674) (lf 108863664209952) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926889558125) (lf 103365099356196) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85771571798148) (lf 1035944475614822484) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466535) (lf 8265006130714777223212) (lf 1466535) (lf 1466535)) (node (lf 68725987057749) (lf 639585922467348488) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244303) (lf 990882084149297184) (lf 3244303) (lf 3244303))) (node (node (lf 837756402579759250) (lf 94567664255020) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187765) (lf 9298122889031309770816) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 9395634188) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 107759387836464) (lf 3375445) (lf 3375445))) (node (node (lf 29139809902627) (lf 8264925054926368129048) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953567416) (lf 16577036300) (lf 12953567416) (lf 12953567416)) (node (lf 2023635) (lf 76974404780044) (lf 2023635) (lf 2023635)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 1116999921515298860) (lf 13221601413) (lf 13221601413)) (node (lf 26941189316623) (lf 7896071241543333707806) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104422856248573974) (lf 999897534573559844) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104999932092) (lf 120958896275516) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 927837191354318991) (lf 1144037459110920259) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120705081) (lf 9150422825756193669166) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520916) (lf 693629116787933192) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3309861) (lf 999906875724562464) (lf 3309861) (lf 3309861))) (node (node (lf 10478164998020239958042) (lf 864790094165835828) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103915996946589) (lf 1117015860944044104) (lf 103915996946589) (lf 103915996946589)) (node (lf 1892455) (lf 693631317019148300) (lf 1892455) (lf 1892455)) (node (lf 3211615) (lf 8191345268403510935620) (lf 3211615) (lf 3211615))) (node (node (lf 125906229469349) (lf 6198817663272125448220) (lf 125906229469349) (lf 125906229469349)) (node (lf 116561454579844) (lf 12013649934) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852564565) (lf 738668406630514702) (lf 7852564565) (lf 7852564565)) (lf 94567664025611))) (node (node (node (lf 13356032135) (lf 1026927929504596020) (lf 13356032135) (lf 13356032135)) (node (lf 483379) (lf 6862999535715749363752) (lf 483379) (lf 483379)) (node (lf 15101239449) (lf 107764152909892) (lf 15101239449) (lf 15101239449)) (node (lf 70927023841377) (lf 14764851292) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 5838725143) (lf 810731505474502680) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751533025091634) (lf 9150620984139798331438) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105785658228184424664121374) (lf 738665113061720072) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408183) (lf 7382859808) (lf 3408183) (lf 3408183))) (node (node (lf 52228882915343) (lf 1144019868133081152) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 9150612004428334268512) (lf 8523341883) (lf 8523341883)) (node (lf 136354878750888) (lf 8191093036038052151308) (lf 136354878750888) (lf 136354878750888)) (node (lf 3178861) (lf 120954869874780) (lf 3178861) (lf 3178861))) (node (node (lf 11745419399) (lf 6420241642551826022428) (lf 11745419399) (lf 11745419399)) (node (lf 180324806475844) (lf 11006828580) (lf 180324806475844) (lf 180324806475844)) (node (lf 974951) (lf 999877188910448654) (lf 974951) (lf 974951)) (lf 878297595049787416))) (node (node (node (lf 756688309476966532) (lf 1026927930309902400) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 9002857885867424759972) (lf 9150593959243499175976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 630578716770140168) (lf 6376087579) (lf 6376087579)) (node (lf 3326211) (lf 8117414153830718210074) (lf 3326211) (lf 3326211))) (node (node (lf 10268893321) (lf 864777999537930270) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504349) (lf 9150449853951027707962) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051105) (lf 8191345235418162102280) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195205) (lf 882795694166409252) (lf 3195205) (lf 3195205))) (node (node (lf 35736342749209) (lf 1135032460087623780) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356162593) (lf 806234502379896840) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438291503) (lf 7305793435686459179020) (lf 69826438291503) (lf 69826438291503)) (lf 3506547)) (node (node (lf 11342749833) (lf 9297969746852769595420) (lf 11342749833) (lf 11342749833)) (node (lf 5302181903) (lf 1466478) (lf 5302181903) (lf 5302181903)) (node (lf 8389615675) (lf 108861986488346) (lf 8389615675) (lf 8389615675)) (lf 954870333855924252))))) (node (node (node (node (node (lf 155655) (lf 1144021518205829148) (lf 155655) (lf 155655)) (node (lf 15772016813) (lf 7896071240443822080028) (lf 15772016813) (lf 15772016813)) (node (lf 1827023) (lf 2023552) (lf 1827023) (lf 1827023)) (node (lf 16980599003) (lf 11006148640) (lf 16980599003) (lf 16980599003))) (node (node (lf 221195) (lf 116561319460936) (lf 221195) (lf 221195)) (node (lf 466967) (lf 9371972902526925963304) (lf 466967) (lf 466967)) (node (lf 14967070931) (lf 8190984947447971807240) (lf 14967070931) (lf 14967070931)) (node (lf 3211529) (lf 891797397205205018) (lf 3211529) (lf 3211529))) (node (node (lf 32437673615379) (lf 783718703803252776) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738221977645) (lf 9298167921729048674362) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321437) (lf 999873891449683976) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 8191345250811324891172) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 1144052853481914492) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862469153) (lf 891787500996575240) (lf 70922862469153) (lf 70922862469153)) (node (lf 1007733) (lf 882782501369053196) (lf 1007733) (lf 1007733)) (lf 3424633))) (node (node (node (lf 1089541) (lf 1116985074618228776) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 9371954881531346681884) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804051) (lf 12013387808) (lf 14832804051) (lf 14832804051)) (node (lf 68727329366109) (lf 11006902308) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9961448981879698046982) (lf 1026938375871692886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1368215) (lf 1144008871808401452) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 103363220307976) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3408153) (lf 107756703318048) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 1135001673762045996) (lf 1286173) (lf 1286173)) (node (lf 103916399665309) (lf 9298167925027583557696) (lf 103916399665309) (lf 103916399665309)) (node (lf 13134604257418382426180) (lf 122055186694156) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359063) (lf 122053173428272) (lf 3359063) (lf 3359063))) (node (node (lf 55528894308389) (lf 9150395792063801491480) (lf 55528894308389) (lf 55528894308389)) (node (lf 811075) (lf 891811141905858572) (lf 811075) (lf 811075)) (node (lf 1859763) (lf 103363622961166) (lf 1859763) (lf 1859763)) (lf 3539327))) (node (node (node (lf 4764803079) (lf 107214061240366) (lf 4764803079) (lf 4764803079)) (node (lf 12819226767) (lf 9150593953745941037086) (lf 12819226767) (lf 12819226767)) (node (lf 14967038103) (lf 103366105989168) (lf 14967038103) (lf 14967038103)) (node (lf 70927023726687) (lf 120959433146436) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 9731940489) (lf 1144039662764933220) (lf 9731940489) (lf 9731940489)) (node (lf 12416622761) (lf 8486367060699206123566) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 882780298318970888) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 999907975236206624) (lf 3522857) (lf 3522857))) (node (node (lf 103364630364300) (lf 1026922979286351930) (lf 103364630364300) (lf 103364630364300)) (node (lf 9298023808194401697964) (lf 1135043453861691464) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15503777959) (lf 891789696731185164) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 8191345269503022563398) (lf 3375457) (lf 3375457))) (node (node (lf 8412490009117514285188) (lf 9297870667660967264284) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 882803942785318926) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712114389) (lf 999877188910317582) (lf 16712114389) (lf 16712114389)) (lf 13087408200))) (node (node (node (lf 9740061028098481635332) (lf 107214866546746) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466531) (lf 9297996775047603634216) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227672) (lf 135804450865244) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889590881) (lf 901228) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10671546515) (lf 756690508969213980) (lf 10671546515) (lf 10671546515)) (node (lf 16845873339) (lf 9297996781644673400884) (lf 16845873339) (lf 16845873339)) (node (lf 122610245099679) (lf 7231970428395444469768) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359035) (lf 990882084149395492) (lf 3359035) (lf 3359035))) (node (node (lf 122608365592731) (lf 1008922874427998292) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575583) (lf 9298276031209849946212) (lf 12953575583) (lf 12953575583)) (node (lf 8255299691) (lf 882782497342357516) (lf 8255299691) (lf 8255299691)) (lf 3342701)) (node (node (lf 26940786663433) (lf 8264916049926136627228) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328519692063621130) (lf 12617932860) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023639) (lf 891790800135438350) (lf 2023639) (lf 2023639)) (lf 1008913529116033048)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913529518686238) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115107) (lf 9150449837458353291292) (lf 15772115107) (lf 15772115107)) (node (lf 14966972559) (lf 98416626352154) (lf 14966972559) (lf 14966972559)) (node (lf 17114816699) (lf 13288128544) (lf 17114816699) (lf 17114816699))) (node (node (lf 1206988891270258698) (lf 126456924258376) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 93696104730989123072213014) (lf 6862999537914772619308) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 78074452492296) (lf 16846119067) (lf 16846119067)) (node (lf 3195149) (lf 84669778198554) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 954855489643642920) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311917) (lf 1116998268757803072) (lf 68723839311917) (lf 68723839311917)) (node (lf 1859683) (lf 78074720927756) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 999889284478255140) (lf 3457353) (lf 3457353))) (node (node (lf 10625756967207516209176) (lf 8264843990133075312664) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268288176160) (lf 98415418376200) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 2023669) (lf 891789699415851020) (lf 2023669) (lf 2023669)) (lf 3539321))) (node (node (node (lf 2483134469) (lf 1144021519011135528) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 9372062967922403770396) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443482325) (lf 135800692277284) (lf 16443482325) (lf 16443482325)) (node (lf 114852675792889672121417788) (lf 14764703792) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87420906365063) (lf 1026943873429831776) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 9298167914032467279916) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 122054918258696) (lf 139103053766869) (lf 139103053766869)) (node (lf 3277083) (lf 7248150560) (lf 3277083) (lf 3277083))) (node (node (lf 33537051025421) (lf 864786795630952494) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 9298194946625347829824) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789605) (lf 693631310576697356) (lf 15369789605) (lf 15369789605)) (node (lf 3539287) (lf 882808888440160316) (lf 3539287) (lf 3539287))) (node (node (lf 88255274414894044227608610) (lf 1143997876692123672) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1859779) (lf 98415686811660) (lf 1859779) (lf 1859779)) (node (lf 8389599349) (lf 122055320911886) (lf 8389599349) (lf 8389599349)) (lf 3309953))) (node (node (node (lf 9597689991) (lf 1135014320159031342) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605737) (lf 8412490009113151242280) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255893) (lf 882808885621522483) (lf 15101255893) (lf 15101255893)) (node (lf 115457138711704186634616894) (lf 13154385988) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 5570256915) (lf 1135043458626453624) (lf 5570256915) (lf 5570256915)) (node (lf 12953526425) (lf 1144009971320029230) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 74774038708232) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326257) (lf 999920069864292384) (lf 3326257) (lf 3326257))) (node (node (lf 120958896808076) (lf 954868683783176256) (lf 120958896808076) (lf 120958896808076)) (node (lf 9298023808193998979228) (lf 9298167936022699835476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2040039) (lf 76973196181516) (lf 2040039) (lf 2040039)) (node (lf 3457381) (lf 999907976310145094) (lf 3457381) (lf 3457381))) (node (node (lf 3154452519) (lf 7084306414808068325404) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821732469624815622) (lf 98415821029390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980549813) (lf 7231862345302922264590) (lf 16980549813) (lf 16980549813)) (lf 125357412974692))) (node (node (node (lf 92918464454791) (lf 1116999922454822970) (lf 92918464454791) (lf 92918464454791)) (node (lf 93091568025198314593337380) (lf 9298023796645367906344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 122057804071006) (lf 1794139) (lf 1794139)) (node (lf 14167680482238421467232) (lf 990876586591125530) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 7895918115861830975622) (lf 85771571232796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150620029082) (lf 9371810779537410097204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 7305793433487435923464) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522875) (lf 7231970443788607258660) (lf 3522875) (lf 3522875))) (node (node (lf 999886538786652302) (lf 1135024763506229334) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325179) (lf 806221308240166920) (lf 17114325179) (lf 17114325179)) (node (lf 68726792429613) (lf 76973062094860) (lf 68726792429613) (lf 68726792429613)) (lf 3309935)) (node (node (lf 10920724715757726105608) (lf 6862972507520915324956) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794243) (lf 16577495108) (lf 1794243) (lf 1794243)) (node (lf 1693419988264583224) (lf 999877191192526862) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 1144021517937393688)))) (node (node (node (node (lf 1597573) (lf 1144021518340046878) (lf 1597573) (lf 1597573)) (node (lf 128655344107682) (lf 1116978477548503068) (lf 128655344107682) (lf 128655344107682)) (node (lf 5839167571) (lf 135802302988320) (lf 5839167571) (lf 5839167571)) (node (lf 2072701) (lf 901152) (lf 2072701) (lf 2072701))) (node (node (lf 95118293082253) (lf 963886881576763476) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515671) (lf 9297996777246626889772) (lf 1515671) (lf 1515671)) (node (lf 68725987057755) (lf 8190993954647226564616) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326221) (lf 846766893925957664) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558611) (lf 1144006673993547816) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723570810909) (lf 9298113881832055013440) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772475619) (lf 84671790792716) (lf 15772475619) (lf 15772475619)) (node (lf 3260747) (lf 882808885621522480) (lf 3260747) (lf 3260747))) (node (node (lf 1368227) (lf 8264916047727113371672) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 135798813884424) (lf 106115624304824) (lf 106115624304824)) (node (lf 2007219) (lf 990868892426141708) (lf 2007219) (lf 2007219)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 107213927022636) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 7084324430306089467934) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 891811143516471332) (lf 1761367) (lf 1761367)) (node (lf 139104664395965) (lf 1048624) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 113811198828687) (lf 1135030259721961539) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 9297969756748374245422) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 7305604282303086018568) (lf 123709890928797) (lf 123709890928797)) (node (lf 3211553) (lf 103361475477536) (lf 3211553) (lf 3211553))) (node (node (lf 51129505521677) (lf 1035923581471342638) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557073053) (lf 9372081002112122585152) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369543845) (lf 7231817308207136849932) (lf 15369543845) (lf 15369543845)) (node (lf 3293533) (lf 8191246189211708604484) (lf 3293533) (lf 3293533))) (node (node (lf 99517413531813) (lf 9298275989428408090648) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 135799082172428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389566565) (lf 6051225688587089690638) (lf 8389566565) (lf 8389566565)) (lf 107212853870620))) (node (node (node (lf 11208351879) (lf 107214463893556) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474381414440) (lf 9150368779262130241576) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255833) (lf 1112510066856788028) (lf 15101255833) (lf 15101255833)) (node (lf 1148555360443547838) (lf 13288603718) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2080579607) (lf 756688309945958424) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 9298167915131978907694) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 7305649318299359805448) (lf 69825364418591) (lf 69825364418591)) (node (lf 3506485) (lf 122053039210528) (lf 3506485) (lf 3506485))) (node (node (lf 52229017165851) (lf 1035933477075992640) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592287) (lf 9298276022413756923988) (lf 4362592287) (lf 4362592287)) (node (lf 1876137) (lf 7231862344203410636812) (lf 1876137) (lf 1876137)) (node (lf 3424615) (lf 999920070938050652) (lf 3424615) (lf 3424615))) (node (node (lf 11745435815) (lf 9150341751067296202780) (lf 11745435815) (lf 11745435815)) (node (lf 1035941177349128326) (lf 1466400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9298276040562678857908) (lf 738668411596603406) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 139651064135806))) (node (node (node (lf 6198790635083801870468) (lf 954870336271843392) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 134702591025317) (lf 8265096200508301541416) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869851) (lf 12013535340) (lf 6241869851) (lf 6241869851)) (node (lf 3162371) (lf 738675008666370074) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345598984) (lf 1116978479159509020) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 9371954894725486215220) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 891787500258377736) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522881) (lf 7305793448880598712356) (lf 3522881) (lf 3522881))) (node (node (lf 18144022470681) (lf 1144037460319125600) (lf 18144022470681) (lf 18144022470681)) (node (lf 9371810785588751483038) (lf 9127780360) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13429788191944845590572) (lf 8117414146134136815628) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391859)) (node (node (lf 11342766217) (lf 9297942725255005323292) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 16577708126) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 10335158298) (lf 2056315) (lf 2056315)) (lf 878304192388087836)))) (node (node (node (node (lf 1335443) (lf 954870334661230632) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8265105201110486532124) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 120958292295712) (lf 1744981) (lf 1744981)) (node (lf 70926889558109) (lf 107763145932836) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 94567664820356) (lf 1117009268907638868) (lf 94567664820356) (lf 94567664820356)) (node (lf 1466519) (lf 8412580083304722071596) (lf 1466519) (lf 1466519)) (node (lf 53332555767837) (lf 84671522357256) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260687) (lf 999889283538255904) (lf 3260687) (lf 3260687))) (node (node (lf 981871590655615122) (lf 954857688666898476) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557187757) (lf 9371909865326282195008) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930162520133) (lf 103363488743436) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391829) (lf 999920069864292400) (lf 3391829) (lf 3391829))) (node (node (lf 55528894275619) (lf 8412499007516312977432) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953551032) (lf 98415686189068) (lf 12953551032) (lf 12953551032)) (node (lf 2056419) (lf 84671925010446) (lf 2056419) (lf 2056419)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 1135014320024813612) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 8265006123018195828766) (lf 61026184060967) (lf 61026184060967)) (node (lf 14967038163) (lf 1112511164757819428) (lf 14967038163) (lf 14967038163)) (node (lf 1139548161054572732) (lf 122058407919676) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 927837191354310790) (lf 1144037463741677664) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825541145) (lf 9297996778346138517550) (lf 3825541145) (lf 3825541145)) (node (lf 1008927827197329564) (lf 693629117995892744) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375401) (lf 107759387836448) (lf 3375401) (lf 3375401))) (node (node (lf 103914386186381) (lf 1026919680751468596) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 1135030259721961544) (lf 139100905971885) (lf 139100905971885)) (node (lf 13208400242012121219110) (lf 738667307118886924) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277151) (lf 990899677409542212) (lf 3277151) (lf 3277151))) (node (node (lf 125905424130181) (lf 6641539521041959993372) (lf 125905424130181) (lf 125905424130181)) (node (lf 125357547602052) (lf 806229005224329230) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564533) (lf 78068547059726) (lf 7852564533) (lf 7852564533)) (lf 95667175841838))) (node (node (node (lf 7305658333200028598407) (lf 1116999922052169780) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 417827) (lf 7084360464600666636328) (lf 417827) (lf 417827)) (node (lf 16711852185) (lf 107764153057348) (lf 16711852185) (lf 16711852185)) (node (lf 70927023841345) (lf 14764998748) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10268893331) (lf 864774701003046936) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 9298194936729743179822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 738665114269679624) (lf 140202833862871) (lf 140202833862871)) (node (lf 3424567) (lf 8590819360) (lf 3424567) (lf 3424567))) (node (node (lf 87421577519247) (lf 123154966773832) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 9298185957018279116896) (lf 4228243487) (lf 4228243487)) (node (lf 1925227) (lf 738667311950757900) (lf 1925227) (lf 1925227)) (node (lf 3195245) (lf 122053173543006) (lf 3195245) (lf 3195245))) (node (node (lf 15503581351) (lf 6641602571436743295004) (lf 15503581351) (lf 15503581351)) (node (lf 180324806475784) (lf 417840) (lf 180324806475784) (lf 180324806475784)) (node (lf 974935) (lf 7231970431693979353102) (lf 974935) (lf 974935)) (lf 878300893584719896))) (node (node (node (lf 756688309946753158) (lf 1035935129564659776) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1098981675520925874) (lf 9298167911833444024360) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967087323) (lf 630578717843881992) (lf 14967087323) (lf 14967087323)) (node (lf 3514795) (lf 846761399723458586) (lf 3514795) (lf 3514795))) (node (node (lf 12416393353) (lf 1008893187614048286) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 9298023806540972556346) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 990866692060708872) (lf 70925010329633) (lf 70925010329633)) (node (lf 3227973) (lf 8117459195324550135844) (lf 3227973) (lf 3227973))) (node (node (lf 53328528793625) (lf 1144039659342381156) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221944865) (lf 98415417884680) (lf 35738221944865) (lf 35738221944865)) (node (lf 13503584176538450182222) (lf 8117450174931155845132) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3539315)) (node (node (lf 12416524425) (lf 7084387479601361141788) (lf 12416524425) (lf 12416524425)) (node (lf 7449862223) (lf 2023534) (lf 7449862223) (lf 7449862223)) (node (lf 8523833403) (lf 120956614574106) (lf 8523833403) (lf 8523833403)) (lf 1008913529384468508))))))
set_option maxRecDepth 524288 in
private def p26914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x432e29685330b55432632385828cf700c411685250cf5431e3048216a18b15842c150c39f5615ca860c03501391a2e379868a810310dc078846480ff01fc0088080877b0ea4216803f077940ce31484a89f23011c81946dd851e16347c886dc839b07ec15641c5839a00540e250bf82be0ab285ec4810b5542ee81185768dcb0a3c37c86e48d5b1e4c35650698ad241a27eac2ad00ae091405f47339faa1cca858c5c30c7540261d480392011405e1d483bc9cfb13cc80b84ec9cdb122c0b290b09a6b39b46a18d35025a35da736ce6d025204dc73e4e6d9d6a04c473650b98d0e1a3e3c9868e98ab315462b82aca16f0e1c310895a9e630ea401f83be9e5b3cb43108f309eeb09947ba50b590f622143308880a16711fc25f50b1823e42be00c80b8a15b183432b4e6f951229fc3308a8c9a73081c1fa4d2f848e0ab2177c26506da0bba099c133026a04ac09c8d38826739bc09d81331a5d39be6a4812f1cdd42ae314895aa15325744a9866112b1429e1f08625214b140425450a384ca0bba850c501164d427e31186291bd9427631186291da9426e3ae85750c463b8284cc37f04a5425e2b585aaa12b064c10b47578f121d5a367c6f30d9d424e20c85aa8eef1ddc2c6509180320492847c01b038d423604b8aa2a11741ec2d550898a3a15ca843c4111299421634990838d72063a840c0c708251d263c387488e571e24395507f8b56145c28a855ca0fb064c0e4507b875e15a41fa50778ad641da83cc04f018a02e283bc5690b5541d61bf818ca0e70ea401c83bea0e3094c0c6823b02a202fa837c0bf02ca051a836c02107e941ae2458120a0d3066410c504d80764132833c3af0b5541961198640a0c7064c10850618326070a530ca6705e6298282fc4fb095141760098122a0b707a46ac4fad84663eb282cc03b0326411a82bc0c31f5941562458124a0a7013c0628f7e86331d8c18c86f18eda1bc234bc6f30d2d414621684bea09f006c05d504d8466028a35cc76d0d7140be10c902f0429412e3c98732a0931d5c3c487a4a08f08cc0e150458b9a18ea821c139095141061d4803d0a6e0efa81fc029207140f6032818ea07700a4046503987c6409a81bc5e70bc613b281ac16b06e602fa819c02900d540c617281208d5f1db4357502f832608e2816c2312057064c0e35029844e409e80f808ca04b15d4811c7650e6d408613482670049407e7c08574835b07a40d646cd8e861b32803c031200d3d960e88f648ecb1d0c3b244f5807e0f02278c4f507d613c280ec3ed07e613ba7e5c5e306de3f2a32bc5e30cad406e01c83c09fd3098c164827e8d331a643c886848e371c6c1f346898f021a223cfcfe90f3d406634d875f8f261d7a80bc0ed02d940562ad846a85bf097408282dea027097416f47a18f421e7a808c47d02ba0432807c2a307394036802808ca0171a6c37ec7930df9402621683bca00f022c1da90058d2e1bcc3815003854e05b2800c5dd1ec91b9e3d086e69fff04c46fd4ffd9c1a34840948dfa9ff734ac0948e029ff33f6413844df8bc6137c32b82a308991dd63ba82709fef11142774ff5884e16aa7f9c5cb0c713fc61b3839c9fb7176415b8fda9fdf172c31d46d98b9e0a02340c6810db109c612d82709fdb178c30186528e3f1e6438f4feb84c60cd416285cf04fd3fa63d087829fcb0b042ec8fe48d8b1dcc36247878f121e1a7f0c5cf1fc10a0e13182829fcf180c31d4fe583e217bc7f1c6c50ee61e2a7f0c263058a09fa7efc5e306d219527eec2c10bb2096c2da81a11fb717bc1378fd98da61e120b9c37502d905be0b782a302e53f5e3478fd58f261ada7e9c59f0c711bde34086f69fa30da41ce4fcf8a1a12fa7e6c50d09791d663b987588eeb3f3407c46838d061dd42c64fcd8d4e1b4e3cc86d29f97183c32b46db8d061b6c14746c38f121b0a3a9c7a10ea53e3e1478f8f0d493f2609b8df29f8f180c2d54fc58ba60a02354c1310252384233fc67f0d513f0e13285e30c1e16aa13ec26304f90a0613182809f833c743108f1a9f7f17f416ec25d05b93ef61e38cee9f77068c0f647278f421c9a7dcc6030ca919060c9821284f7098c13d463d8c82164431e4fb7939e297c17e8a62873f173431f439b873e0a4c1cd4fb594e229a43308a6c9f6700f404e4fb186d2195a7d7c44507a93eb601d809e9f571d8437fc7810dfd10f62ef843c9f5300f41df43d787560f5a7d3c03d013d3e96017821f011a3e8e1288fa18d1e1e4c3654f77817202ec03d807901da0dc41698f768cf70234348867b0dfe0eda7cfc2c507313e7634987358eda1cd27cdc3a30a4a00cc1db4f99833216aa35ec7010e861af27cbc24301550236041808c9f2b00cc0f483db008e01aa055c08501553e4e167839c9f231e643bb47058f221c127c7c7a10db53e360118015077d3e2e02680aa9f1307f403d4f7986ea180c7bc4f878d1a3e163c886988d571e443554f838d5a1e4c34d4f818eca1d0c34a46bb8f021aea7bfc40901750a2e1f68412850f0a1c145838c9efb0d4c12e82f505b93dee20b843a9ef3178c27186569eef17940ec82ac9eeb0dbc30782ee9ee70d5c0c083909ee3178c7b7c1df0a913db622680e508d93dae04b82389ed30ac412d81a9060e09ba7b3c2b105e60e2a7b2c5110a7d3d8e1f881b5037200922f5c5d90bd5) (q (ReplayFast.packedGroup 6 0x4327cecf9d094d473612986cb0d921a3c7c2808d0002029a8e5c129044e023a8e4c3f302360862177c60905dd471e0189188a38b01e403d81d701f9470e2048412a383191c26e51bf8d2e1dc280fd01f012146f602683caa377011c1e551b98062022a104c011003212140a083f50246082405151b785ca048a353c5b10bd5162606c82b501f21a9435387270da610ec2c482708c0f181430383f4a36b02c40ba51b38022006c0e551b18c0618e28d7c5b50bdd46b602c840d017546ae75d86211d7d46a602983d508ae01e28d3c3731f7146961ab838ca3470d047f442ef82260bba8d0c6030cad467e20283bb202e152c00883d6a0bf11c482f516f810a057423e916f01514676017919b845a02328ccc001011540fe81f853ea32f12fc262846f0c2e4656370875d0ae9464e1f6901da03a13b41ba8654a3231b1436a518f890a12fa8c6c3f3097d462e0149189826e022a8c3d0dd0d0946161f384a58e6a12928c1c03f0a6e0f028c0c155015145fe20784eea2fb3e04046517b88ee1c428bccf850d9145de3668256a2eb10040ad80aca2e73e148b151718ec21d9c34486bb0d9e06c412b80090306019a8b7c6a30e35402e01683fd07b63dec80583b6a2db002403550cf87b600b486750a38c12428a8b5c2210ac2459c89a46bd8d7a06c28b4c68b00d5433e7ca8525219d45062449140a2cf1d943715165806614941dc5163809a0ff4054516188920f528afc4db086e0f528aec24301591e5e206805307ae1e5c1ea515b80a645327cbc4031f2d456631085010959455e15b85eca2ab03fc69751538e761cc28a8c4c1097e173430285aaa29f01648a6c3ab0ee5452e307836f0ca945262b590e2a28f1cd41f351458d361d7c8965143a1c244643518738a28315ac1fa513f8b021dbc350513d82aa3dea89dc537039144e601e842d202d44de1ff8580a26b149489651338a0e12f2898c56108de1b82897c697012144b62b0857281fb03fc07e82aca2570ffc3705129876621f2077c0ef1a5f0914697512782d205ac15650e189fa4382892c29302e1448e0ab847d0219448602a8057055942fe0b190be8e331c8c38c4729882e10ec212871f0e511abe23b81550d5e043288fc6db0d7e07c2176c2eb05da195288ec6b90d3d446e02e82aca23310040ad80a8a22f10fc20e5115809a0ff40aa8129222702a47c3808aa22343ec045510f8426085c0eb836b0491443627d84a4a217084c00a80a2a213087c04651078abe0862882c1990a35440e87c8f8aa20310040ae80aca1ff0d941cb50fd858e09f287dd005076d43e634d868f011943de388873ca1eb0ea41fa4195832a151428d50f3859609fa878c483090a428a877c48d0b5543b610f8f95217240ea875c69b0d1e023a874c5d504fd439e3468090a1cb14a43a787148dbf1d6436f50478806411a871c429086216aa870c471094d437e34b808a9f330dac8514119823212342478f99042d03ae30982ee81cf0ab407380eb004943767c280a88d5f1abc34f80a8a1b718842bc50d9877e405c21485d10a5a16aa86bc053004943563108574a1a711141e9467d8cfa1c6a867d0cf076d429e1ed83b4a08f01147cb503f8eee1d52808c4710e351e9e2068059047602fa377c6ef0f4d14e61f284a88a6314c429c85aaa00f1dbc2c04fdb8a7a190c2bf4faf8052022a7bdc04501513dde113903a9edb103402c80be9ecf090c7c54f6582ba1df4736c00701511ebe2b082430b051eb6206805901711e6601d90468f2f013c7bb47938106401a3c8c5e71ed91e26113903e8f0316d47ed467b874619ea3bfc139214d1df604390108ef717747b2477388163eba2a0c5dd0a81150e2ee85428a7f177429f43b587460ed21dcc3a307710ede1d183b68873177c21c443b8bbe10ea3a5c5df1ef517c62ec85f08bdb17642f645ef8bb217ba327c5db0c9d19462ed86508c9b176c32643d1874a0f42170c25d05c1042e043810a821f021c08743cf874a0f3a1e6c3a507990436043810c815b0214056426d84b609b2137c25b04dd09ce12d8272814f021405340a9810a02a21e5c3a507951c861a98f668117020c045408f8106023a048c08301211be62078e6c8ddf1be437746c78df21b1a38bc7890e2d19e63c486788de71e24390467d8de619f2358c6f30d611a8e37986a28e231e4c388400f8f26003a396c74b0e591c8e3a587228d671d2c359474f8ee61d3a387c7730e1d1dde3cc87768ef31e643cb474d8f321d32374c7990dd11d0e3a187ae8edb1db43d647098f021c22370c7910dc119de3c886768ed31e443b4473b8f221cea2c6c77f0b191c663be858c8e2f1de42c647158ef616321f3c71707cd1c4e38a83e68e231c4c1f346e38e320f9a370c71107cd0a3e371828e8dbf1b8414746798dbe0a3a007c679001d19f633e800e8cef19dc0074f8b87fa02147c5501b8752406a7dcc5e31f7113d61d484f49f63178c7d843d987560f621e9c3ab07a5194e2f186528cab178c32a441d875a107232cc5e30cb1035613480d484ff098c13f4f6f8bca3dba2a4c5e50a913da62df8f6887ab0eac1ea451b875e146a1ddc3a907750f061d483c0877f0ea41df444d8bce113283cc40920f13ea61d48fa8a1a3107c25f473f8eda1cfa867c6fd0d0d42f624190bc9fef102c7fb50cd87d612fa3b7c7430edd) (ReplayFast.packedGroup 6 0x29e0aa818d0d6e1ad43568f85015a029c1f080070219486609c9074a42f08c43205215856e09ca909c6290ac2407a908c25d06b61b92907c1d1241b14442a0520b867218f28f5c2e5042941b624782e920d9437e1fe90de81031a44344868d0e0a011c1fd806901020f2a8d4c50b23d5420601a80c7080a46a4840520988ee04b40865033827213f42389032a40f00d4901c235013d47f609a8090a3f300c41da515f885a0eea87ac4710e763e1427e911902b6010c8af50df8e0a3e1402691bd015210dc8e750d183260b9410b4d79880a1e5e2868412879b011c1e647738f2e1dcc6bc9009196540f628484129af31e5c2868d78a073089c0464d799af234ac3b9803d07521e5c1fb8bfd17fe104c7d49017018617442158db30802398c23f90f50a2a45042d54d79805235e404586950eca1dcc3cb842d077a0eec712851d1cce0f8c11685729af31dcc70b879707ee2ff45ff81270252380c24290f5097e10ac2b49150921f049c868490d844e40e23b9ce4d0f2e0fdc286890d1caa104c3b98cb322b6031473184011b651dce1fb87970a1a0eac70b890f083e10bc3b98db30802398c23f844507ea2a6c27783750f13182c32a477387ee1e5c2868e351cd60e1c733802d08260eac5fe8bff00b2030c3b983d71a56398c2a282270f1213fc85e808d23aa185c34a869309821b3435c8127207a095a487c3f70f2e143471a8e6700c2104c5fe8bff23f2398c2008db300b2030c1eb83d51a5615142a7854b08921e242368617020212f416485d7217924363cb850d1c9a0fdc20987970a1a0ff46d980c519660f6c71a80c31a56243420f91d5044e399a486c79707f2398c23f84bd0c2e1e24733479787c639743cb8e5507fa36cc48680c5018632cc6958e171c6a00a409b808b0d2a1d94733822721aa39aa486c7971caa0fe473183f70a16104a3cbc3f717fa2ffc6bc8e63080236cc02c890d018a41e41eb83d50f2e02ec0ef80ed006a00dc11d8371055a34ac7128e63080236cc06280ff00fe07947d28e34921b35e473184011b6601641fb890d121e34ac06183d5089e104a487c90d19663974014920321be107c6bc8e631cba0f8425384fb1cd524366598d791cc610046d98e5d121a030c6958e1724060f8427e918b0d261cd425491fd1ccd24366bc8e63080236cc02c83f707ae2434726854b077524366bc8e63080236cc1fb805907ae39747358e670c4224342a58551240e24441d9890e921b39747358e670c422434903ce350f1207a46958fad1c4924362a8890ca40704dc70b5201826e12a486fd0df0e7135e61d583f722b61114285877307a6016c8fc8d791c6947f63108e6a9af3399c72e83f70a9e11ac73586211c2e04042808387059e2c9c3038d78a3f311141e9850b0a9e47fa7cecf9d011d1d2e06e874aa237016c88d518f8282463a8fac07505a604028f9c6470afd47963c785ee953711fc20584ec949b04bc7b245ad8a1a39a42e785cd0b96170c8fa85ad149a2a6c70a8d2909fe025c0a08e611c0247fc06380c31ca638cc6588db107b600b40aa83fd151e07940f481c51c452a6e9008d28949b172c2e68a4d0776392a526d1e523ea18dc2e585cd0b9e39a428685ad096629323c8c79108c529360448e41073647cc70a8a4d019210248fc4a4d80ea01c454d8a4ca3f347cc09391b90d261ae4078818b02a213fc34886890062398465884ef088a394c54fc04707b601a2526c089240a07147758a4c953702240f29205038a3bac54f8a9b07662a628f2c5c30b9a143423645ad8c6e39042e186370b9617342e78e690a1a47d48f285ad23fa47cc1cd8ae9164a0ad48fc82730336480c7b58a9ca4072ba40d48b209fc707b47f185eea3fb0e6c8f989a8a3cb049c0788e4123fa050470a8d290706063c35b868f2372392c27a83c11c46009c8f251fda3fa480a902d07d0471480e0a3920181260f0472551fd9c8247cc8fe51ff888a118a8fec39b162a2c841d98b0ca3f709cc8fcc6d323f147ce1c191f2884b105c21251f98f0a46ba8fac6370b9a39a428691f4a3ef464413951f5897e3854720838308fe12147308e0109fe04ac0ab8a09138a0d9c0b88297073147ce1c08eae8dbb144436e51f1825246e28f7c059081a0f52502ca03140a0ecc50551ed8bde1d343c2506da0da048a8f5c407082547a621b83fd2379479e0ae8f7aa3cb08a404848ef91de23c41d988f492e3257c4b383b312e1478e2d985eca3b712d46bcc5cd0c712786271831386ea1962180c30d06260c0457149df93c22a544ef82f313c52a564f082f705fa2a42547c045230e01aa4f0c9e1151e0c2454a4aa3a3b635e254bceeb1add2a4e8f18aa315260bcc54b51e3a3c62a5417f8a90a3c70be41858a8ea3c308d41a751df81c6037c01251dd806202328edc2271dd53d963558f8508023d92233c5e70bc2119a888c045009a321278cc03122213bd61338199217935962ea82809aa7354c6b24ee3845e08b47714eeb9dea3c641148eea9deb088c10f8ef49af335546bc91d9843a357a8ebc045014d1e8621790bc8e8f1e843a34589899a16226aac227044208946aa51578b6a455a8eac031201a0ed28e9c04500d544061f980a3002a085a6a9c22b1aa53e0e12991791f151df68808f830ef9437602290dd0d1947461138574a39f05442774e6d9cda))) (q (q (ReplayFast.packedGroup 6 0xf529aac54522094d4e2b08570a30f01148c3434584c609941a250df88fe437a8bec03122f94d468778124a69f010c8a652138276484a9a6c4990dc14d2e34786fd121d4d2625e8ff5885e3fd29a3c13721494d16094815725d1429631090a4a00b00c425e84c1083e049c80253438bb617742bf5341890a050c260533f809e03147c45097843241a484b50d389fa434a99ec3db1f214b2e1fc92caa67742fc7b653398ece1a5c8845337889a11a22b3c56708f61b8299ac5cb0a754cce20c844ca6633e8c81c532f8ad6084a996c2c505593e2601b8f88a6570ffc9655329a04615e2993c64309e14ac621b815125614c9611286290af14c8e30b841f09894c86388876aa63f1d3c294531d881a0f5a98dc5d304fd4c662f0846aa62f3eac2bb53158ac244aa989c61709894c462b083fb0dc145b62b083fb0e211af60168f9b0a4a08840f487030d7a1a2c8b65195844a18a48ca530f86d21962983c501260d4c360a280a0a61710fc2d55309a29a3b62983c3870c4219d2397d2110e5d0c661c083188e33105c38c8424a60b089431493038ac215d2815c03b046640aa3aac7770eaa1dea26dc08708fa43dc26d5301867a072297dc56125f54bfe1b3833707294bf61858fd8a5eb149497a52fb8066149411090c2a5f3098c13381c884f706dc163833d04f507e62af857483e707e40f982aca5ef03841565099844a426297ac56121851e9e12981510f4d4bce095907487b310341ec50af881e05948578124a5e30e1c81990daa5df063c39984aca5db172c7e9853aa32b15848ca4319844a188c18c8574a217051411a910aa5d711f48b5c3a322d54ba61c384ff031944060c99100a5cf141c23f8145097d07360fa81cc8ddf1bbc1ac52e582821214261510185ca08c410844db82ae11f426d5033a5ca095a812d0330c52409282ec23505ca04fc880905d01454b963af86ca824305042428120a597021c96552e38a4a08842b952e1870e095a96fc13909fa40cc3999074a5bb1e8425f863721791e8626087a109894b6e09a818ca5b3140496bc38303194b56027803720413f263548fc91bfd0f662f285e700b20f62969ce110276382a802c091200a0ed2968c5e507b14b3e09b90e0a59b0fec8dd52cb88fa1b82964c47d02ae043a963c26904ca048a962c46f0c860544961c50b09e53fa62e98fe8a1df123c87752c1842e3e6410952bf802e008c0e1528f8bce03b4156434f868e044c1a750c987fe432235ec0330d79484e1179212a2df10048b746af825a1aba08cc3f302312a562e0928e86030c0454a41ad805606b28dec3fd23793f6615b8fd8a44f04b491352858b6217ba8ffc50b23fd47f601491fc9dc7089c77151b586e246d23c0c25b0f014a0615b928486b30d6494052158b6a4852868c23121a1481e0639206a35f0adc8d75117890e445a861d0c3076d40d62079034a57b00f480b51058ad244126b2c2c91ac9468e2e791a2a57726144ae8669130d4ae613f81c4a56f0e1c12952b586ca0922959c2c507394ac623884daa55f15842c0457b8af61372956c4fb2381243e8fc890f23711e4e1d18792835b097c12d81aca26b088489a513388fe44ca8e2c0c523894aae20283d4a5531e1c37552a78046084a860c0c721814a960229118a547172487950d388e212a2833c3ad20cd3f6e205844521a63f6c278514987520fd483d91488a6f14dc79852a1889e0f4a94fc3a508e20fe4370529d8a3a0eea94dc40121e903ae08d80ea8d7b1af41db51bd87b646f2916c15b080213f4238922ca533152c8695297880202a28b4d1690e0544ae238912aa52b087c0485225818e46a28e2c04f20f24714912464d86ba17fc16e86ef0c993f669428fd922ad4a4e22384eea52317f43164d358b7e09c2315c5b70c5504ce0998d348e97133c3a5528f893e1092946c2c10bd918ae2b785fd060618aa945c6e70da107c603281f0a513073c0f652878b7609c2942c5b504dd4a0e2e7827ca503197c86ec5f90c9d3ebe86e8fae814f04b4053527f8ef21e122c1c4030b05466e018919b200a459293ec373234149ee16385d3037a0a0293cc049009619e293bc2cb0b9209f2389c6ff0e2549d63e68024a38b0dc48e25223818e488a939c2571f42023a916d22d09b51d163518744a4e30cdc1cd526f815a49b68bc8252a4d70e043128670a4d304dc047410b82aa04a4056869b0d1e1ab40458003021509d601b827503f2070a933c2510572094a932c21d2131498e0a29240a4c305040515109805e442292fc485236d497631b85aaa49b11fc203924ca06312140a19030a4b701940c552598a1a470a92bc2ad1a5e0b8c108525583d2087c12b51ed85ca0472066c0cd01ae0432293d1ed0a4d494e02c8024a4a3072c2ab81c2a49f09d40fd81c2a49b1424279524ba08e090c92451e78802479a924d17904a1490601d9240a48f08d4051524581863eb2921c03b046e027a920c237014548fe1698200a47b157c2c0523b854e080291cc2c904f5401e29e9006a46f102c86945838b0602aa91ac3f10049461e8c38068a11f004484745838d421dbc2c15233880602aa918c405245f014c1eb522d8e8a1a8c054522b880a104a914c01f0245489e23b8155021d48960278f7ea44700d404f5221886e15fc29e83d2a43f007c108521d9f46023a90dc1412181) (ReplayFast.packedGroup 6 0x259e25184a112cd270e4e189c9143e135c51349c989a6133c51049c3938a270c26689c891e327ac479849d11e127ae47c896b093e25d24f2c9e713d612744f253ef83ae02c49f7523b85a647d403a923aa7c30fcc77584f68e734f8439c542f9c8a50b6310905ea39f191c27d8b40a1bf0f6c86f40a9810a3e1437080a908de473a87cc03121f244629f2c50d27c943ee2429420a10b00b487d903a9597462c09b908495832b045658665159d50ae01a80c1013d50a60ad915c9fef16c42f64d3585fa34d254dc60b0ca506ce0eb824882e717540e5405b8a0e11fc222914d1fee2a6c02d8172835f00ac0334005836600140d754278c264b02a12c5a50b3e12429aed35d0ec5508e2c8859f0a7550861d5840507e9507e1a98355125950761508293040143d6200813721e93d960948f650d1a47c2947c6e70bfd1b662b4863481fb0b1c0db86d880a301fc03d805101f93eee247848d219518ce27784f109123baa317c1cf04963eea2c3c1d7251d0e4e31785870c650e3e13182c705590a161c98285071d2b8e18a830315c52b9e17a830f060e2b9aa0dc295054e0402029c03900a601f29f6c66327d94f5e15d93d6a5970e949654209803a08223d7c4030f5d506609a8be6a27700fc89d49df8b82277a2ffc35d0bfd09de0fd8276a70f12349c35397a7324e5a9c7c031271d46d607091b4a2a30fcc8a85417898e13fc323887b1652194c24194158c160fd29bdc3ff26f5504e34691b8a823122c8a45299880a4a62916d26d1ecd46667eb91b8a1eb43d4916868d2331503e20f9142a81b3e14908540b880202147c286e10016446289bc561226d4c461d29310a2cf15848b3912ca813090c95b54078466488aa02c3871c8947462b091d0a7a308b42b093d0a707064c9c1515d88064572a01c0c324b15006063921aa76b158411693b523394fee2868485085a12f41dd85cb07524fea9ffcfa901914ff61d5840527f7181c31d53f98c4218a47225095846242529fbc02f01194fd61908216a6034c040e34eeb86e61952771cee31dd54fce10f82271e113b967728e4aa7e30dac10b53ef86e20922947c371251d4fb632d8661164d4fae16690fe9a2335f40268d109dcb08b41138ee4a7d3392c6b382211aad492692480aaa7cf0eac0a084850a1a4e1c1fa820922a2145c1eb431389fe191c47f831312ed4f96242934aa7c7031492c5143a59e04dc8a1873900024f8634b9188a7bf090c12953dd9f0a3e5a81ec40720794f6e0b284f2a1cb089c93486950d261d9439a90d507ca4d1a2fdc5130ada17ec8724081883e02029ecc13f248148460aa91628a73023c34a86930eca1cd429c8576a3cb035c90891e4a5fb19a497e53d782fa46924ffc26f232207ba4efc2b504e51d562ee85110ea90c064ef830113fe27e417a89fa93ff0c1c17d89fe81c7038407180b8a7ab196c4ad53d392e625da9e8c621204d4f3e05d8371017117fe2ff82dca30f04c4045441b808a05543578003230d03a620d80e901a94a5e0229296a79b0da41b18614a63b016498e53cb83d23e92929c26704d20eac9294c73848631ca604cb0718114f261328263276227ea9e3c37f0f894f161848a5ca7870dfc41a53c184664efe14e829b04ce09941248210a77b4ef40bf817714114ef64d4817b13194eee1328263127b24f44a182ff12b54ee65c881e9188545e68bc9098a76f242c0d3893ca0ab0ea401e902098db3e1c8dc4c0d84ca09a4606905518d9435e01a90d6a2e745cc346513b84ce098c89d53b59f0215da86bc26704d20eac86b53b382822c1a857c48b215d4e660279398a763284417f89fea75f050c58352c7850a0b72583c485258d2b961328263275e2b9458382f315e92b96132826305f20c2c57253af84ca098c5748afb05fe2c9a9d6c22d233a4eae7c0912ca24704a4355932b001a448a9cdc13927354ea60768f6ca74f08bc9b253a58c8e34b29c3c441270d09de13b853503894e1e06993868edb188c9b286710eda1d8a9d1c165017d40761f68507087e40728bfc48b02ca45fa88bc0d3222d4e86347918aa3d7004c88b504f85ca47ac10883ed209d429623b812d214944be8978766a73f18849a9539d85ca053a9cdc62909594e661d4803920414e5e01c91c4a72b20c40d3883aa727168431d53919a424e3e0178e1ea5eb190c276403380664bd29c6c3e509b93a2609b8e8898eb31cc63a82aca71704a47004c2398463094156535f81c205c292ec0fd03ca01fa31ac63524b9166e2f085e50b1e166c9af538988fe40da9c3c42708394aae02992aaa70b04dc71e4443888610729c1d0c72581437e203850921bd4e06312905ea6ff0fcc261537b88e24dea859c50921653a260948e889ce33b440988e70a4130554904537d82f606148c351c1880611f40ae91c0a6f7191c26c5379826a369a9bbc26304ce070a92fc14324bd4dd618e8398a6e710141eb522985ca47ac10883f324514dc61d7851707e94dbe06c8728a6db04dc710532d84c64cb29b5c1e503894da632d8fd892e7190c85486630cca25ca9b3c26504ce0862802c61720094d9631193029fc70b047f1517da2fa15e29b1c4010dc14d863109302a6bf14ec2ae535d8e6a12aa8c2d12b230a1d749adc3b326a54d662d08638a6af14bc9aa43d58c6a18dc85e85ab084e1104866841d0032)) (q (ReplayFast.packedGroup 6 0x80438f807300de48d49b3471f853a0a44100923120e60a6c2d1865503ca092414f826504c625e44b78c7518f2310c62e8525128e24fc4bd897f123e0adc2da871f0bfd25be49a89eb13de14945e0896f186d27be5e3896f18b527ae5e7896f18c125e66268c2d1892312c292893592f224d42be897e93cb42e499e49d5978244d45e349d1806e4be24e6c38104a5272e61881e91701260628e890092fb1bd43c385f092e30994131897105ee4f124b8c26504c6272c17989cc92df01341fe8243249125b6132826314c2099413182f9061629724b5c62327922bfc17e8aec92d30e041c38c1492cf2e544748b8092971f5c4a4c6630fa5250628e9072924f40e49fb80311865248e6398387239a05440aa815b181919365418a7b150e1984326491f8b46165c14d829104ca098c1788623072e18ec5958af905e62c2a48cc623070229ba480c03b25f123fe5e3913b178123d67c5838124d923c64a082f3129523be5e98bc511d30e049dd45798d2a1bcc3b2841f262615e23cdc4eb06ea03b432b85a108990d7e1af80d70db51e56152839c8e931394856471fa55217ba379c031201a0ee2354c3ad0752130421a46a78c2a419a315c96313020f1c4b7408b85920e6c198808b1f8a0c7427a90628bfb196c48b44f586ca0e721e0c2c10bdd0c1627a8d2083bf3f241828d2481170b240458100823b35cc3108d6e81170e6c198808b023a1754557411d811635941cd82c923ea0404038902c813738340968dfa81170e6c1998331023a0b24080809b12ce022c69282c9023a04041cd83330662026c5ae81df01160cd41e0896b1a410f063108d2c860b34640968d1683bf0474045839b06620ccc16481011a52026e01a809a823b0474164810100e2022c1cd8d2906620ccc051411d8592040403891f5073604742e4902d05010476164810100e201845ae91f50116259c1cd833106660c7419a82f10aba077c7e88411023a17f418289eb13a215bc0d183c10b6227bc53c43c196c2127c5ab43058c561a9c1828a1f16a62c245b485b928690c162d7830514f629945b585eb24fe4a42182c5af058217bc3c2877907822b4c55d8b6b06091a9e5aa8b67150a2b6c2d983c08c5715bc3158b4715122b845ab824b07663c6a315c5b10c5639bc5338a8d0bd64a3c3c1462b8b62068c16089ef0bde2b4456683b30b1517f62fe8a1d0ade28945168a3113b219840d1862a8bfb27545148a2b13e616bc1e0c1cf04963f9208ec33106660cd44f280a31a49022e4b3839b06620ccc19a82c9011604740808b5d078113d672381371c190f061e0841113c90f067088e2f1c8e00c404680c50d2a397472f8dad0d9a5022170ce891ce10476045839b059247d40808071023a40b4711821f1c650476164810100e20e6c8fa8227045a40b470d408b859204041cd833506660cc417083c1023a13e41bc80f1203625249c7808b026e381c1168e14811723e447a88ef011615bc34990831d7d0f0649388e90946247a170c11d26fe259c1cd8333063a0cd417883c111ea25ec4b4894712fa16bc2fe84570d5225b417086eb0de610921e0c2c907360bc419a831d06624dfc353808912ce50fc113822d0ade25ac1e084f51e351a9e4928923124e2aa432d8fd1125104769bf839b06620ccc18e833505e204744f289251246249c49086670e3e2462282c6a70e92141208ec39b06660cd4478811c8e3f49fc35343c19f123b9a08ec9670f2a04741e093f2823b0e6c18e89670f2a1c7c9bf8333066a0b24009811d16ba3a0448088ff1e811c7e1648ff08b171e2c3c2874f0e3e14ac2c584228f2b4dfc1cd8333063a0cd4178897111de25aca1f856f12f625a44a386670b5e17f4182879b0f2a1e1c37392c723c550fe4b38e5aa7e73cfc1138f1aa6ff25142e4839b05920a0401b937f00ea40b29bfc5c907360cc4557c2c912920a02555c2a107392aa64938925123216dc3cd87870bd529e656b849f15a129de030810093cb279453b8aab155d29de25184a11551274653c8a77094212744e84a7994f229fc24f89d89f134fcc6c982211ab529de53b89d29557127c5554919924e246449285af252125ae4b5897d0766258a4b3c39b0662259c18e8335066611749bf82c91f111d5612e857d0ea93e261ce836504293c76a0e839c92cf0e6c1998335098a35941998335063a13041f99094929307f48478f88928b0b2408049039e3a274a478c96711e123fe47f8903020a23cc33388f89207252c333894491ff23fc3338902920323dc4a4810512010d6e33388f685bf0d6c16f543d89a60d8486e4305860a4a423fdc7fb004950d69478795252128762d885bd14393c764ed84d31379285e16485c904fd27de47c88fb0cb623da4fac2c1039e07ba4f7c24b28692776333865d145d18ae3158a17143a28a451689f513d20ecc2b7824b1e3918ae2f582c10f161e14362877903de073c4f989ef13ee18ac4ee4b5f803e08625a6c485097927ae4f5849f09422d524f5cb4d09462d7a4b3c12712ce27aa53bca77094629faa1dc36702e150e63308a30a86f288c512865b144d50d60e78fe2a86750cc7968e40a86718943118f3e95971404565543182664cb627889c31c7d2dae330866716d5077e1b285e503be4cb25aed01b0201288632d8a80943f2da45b3865d16b9272625184a11131) (ReplayFast.packedGroup 6 0x69662f8b8318a206761c081e91035036e2cb85a30c7631046188c450702188c4414095818610242d385a30b2e0a6c14890792732013ca15803521824bfc8108233046a14ec3e780db00f21954622863b0826118404a40db8b46165c14d80790caa18ec2098461012a31dc2928c5e812b25a444088830cb62212037c02913ca0232007cbe100de003a039d3ab207501be037829d0536169c2d185490a9e152c32a809517a22f4c5e780db16e201cc5e8856104ce098c5cc80292076409c34a868d0c42188c3668bcb178a4ebc5df819d178223fc0e483a300224cac8a68bcc833b07a492a865f0cd22a2a06dd0d713a241cc5cc8bc12672275204ac29d0b4e15242a5853d00de0a6c1248291053e025486b89d120e6036c63b8baf1246308a06dc26704ca036c5d98c4318ba249c29286950eca441c2b940db8486100c2b085810ed61a3c3af8927174244d45d240958a9614f4037829d0536092404a8b91172a2e3c12184030ac206742c081a50ed62dbc3af89011f522df489a8b82812b0a6c037829d05220a7c04a8c7518f2036c5d9829d053609241338265277e08642af825904d1036e63c829b053e0a741488c750b4619542a5854f04ca24047d493b9188631742928911123e2994208864c812b0114121894701b6094c0f4809480e72f3c5e985a30b2e0a6c14893bf278208d45e083970c762f140f48918801f01cc0078291053e04020d2c56112fe069204ad0470d361a84347875f0ede40ec04a8c45070e304204ac0950ac21ebc1f18bb9211224021f1c65f2605025663b8baf070200ec720823726ed01ce007829b0b4601bc14e82490b2e0a44133826504c602549df82190abe01cc1218c7318f209641348bb30f3208d49dc83970c7631643118a6e84d32e440149027011a188c34a8c590d9a08c49dc825684b30e1c613407384ca099c14e829b049208642af93bf00de01cc5c88b95171e067411a823116de06965be802f204e4fdc34a86cd0ede094c32f87ae833b2e3c5ca85a30b2e0a6c1488b81072e18ec4bc40738536168c32a80db04a609441bc81e904b2411c34d868f0ebe067420881a518ee3114896898100e506760ce893084b331e495b8c2681b7011414d85a30caa0a74148829f0d961b243af8f85208e475c0558c7518f205441f1840121aa31bc9268c68812b0a6c148839d012a10141eb801104b22f4414e829b0492168c2cb826704ca4efc10c828b01b62f04118896e81b74efc5b8802b01b509665b88bd30536168c32a806f08224efc12c8bc103d209a411a80c884d309941318239178a025c1c08fb684b34be4118855512f5069656081a500ca268c4cd86651339069652d8a530cca295204ac29b053a092414f805f012a4d9a0cec06511b502565e8826704d248d49df8027012a0a2c06dcbcf0b46165c06d8b99046a25ba06dc56117a609941319027011a185c310869511de2f2c3b282310692275489684b72539025604a80c8801f01bc14e829b0492168c1338265246223a449f8655277e08640078bd1179e2f4c5e08bc901b601fc0638b9927ee1a543b289d5128244b206dc26704d2036c145806d00e248d206dc5a70b46165c20884610aba14ec01c901708a6476c4a8862b0cbe4aea007c3f30536168c32a829d049225541218085246201842d3859704b2099413189ef125e01fc4958937125a24e448387bf0572507c17985dd03a217fc37586c324f219e40f78f97034e06940ce869b126a003c29d80db0072405c229893293df090c1328269018e27bc8ae8f6702a230740928155181527be34d86a10d1e1b3412989ef070e31149fb8bb893df30449fb8b9e92ab48c414e829b05220a7c6218c6318ea31e4613838712a2031c5d98239005e44548728c0f275e31a24a8c5a70b2e098c03f93b712ae25344aa83c70a76254401c8453202d24fe14d8291073923a6030806f13a223a449f49eb92560bcc496493f83360a7414d82490b46165c148826504c615541cb863b127e27ac5298ab315722b1c56482b30b7627ba4f5c26504c627cc15c89f5156e2afc5708adf05e616d44f549f58572099413189f515ba2af455a81d105f216ec4ff49f584ca098c33492fd1c8a0be455849f394a2295c97e8a58927f24fc126896d18b2090c5e2493f8536168c32a826504c624fc59a8aef166e2c045988a71058216bc4f7c2ff13d707444ff493f927e27ac4ad8b2f166610442be93ed18f127ae0e7826504c627ac5758afd056616ec17f89fe93d716bc4fa865b0d8e1e3c946493f84ca098c52f8a6314da29bc17f936891d301bc01b823126ed01be2a885a30b2e0a7414d8291053e155c2ad865500de24fc63a8c4d18f225fc1cb863b18b223a41c0862308222cdc9f68b3292ff08c49df49798702188c564493f8aa2155c2ad806f03fa14dc131893f080a0f5c8d9897918922dfc01682311896158471b8c470c46409c9e08ba292f315442ab855b00de098c49f840507ae46cc021829b0b4619540f28291128e25e42088231072e25ee5e98bcf0b46165c31d8bc50702188c5728b370cc22cca4bcc9470536168c2cb829104620e5c4b7c63b11dd251e1218403249124fe2a885570ab601bc0fe829d0536092414f805f04ce099413493bf1ec6086238fc65b0cba2b52039cbb920762e52037c29b053a0924148826704d2)))) (q (q (ReplayFast.packedGroup 6 0x2b3c5538371016246d40b68407022a34e21cfd1a5071a29141a8835506a603845678b03060f044c0b680b112c90bbe0da85b50cda0af48ab81890f0a1e343c786d30cfe1bdc1378285071a0a1c1aa835301f62b3c58181e9040a29d45538f690aae2d0a0dac66d057a2254178830706120c2c1798aa714362d2c58182050c120bbc5678a4522ae1e143c786d30dee3dcc126896514ea025c11c819b036a26bc4ef8b3909760e7a527c30f16960bd41868b03143609a6089836d04d128c6125824d154e2c4c198839a872b0b341ca4a2f86aa0e2a515cb03145308145534a25924e2c0c50fc205159d287612592888e5b23a47708ec30ac2090c2018031220640e47668695200e48ba21ec47f09810a3e2ef828f0e5a10f250bd4150ca90b0e16192849427448405f49ff80ca27ca4fac2b5250d279694582708f134c3c1b4839b066e0ce47c9839d05a21e24272841108d51e263c489e50b2219524f2c41113ca24024f9c5bf034e27fa4f5c5dd13d527be1688fd093d7074c1af49e58d5211b24eacff9235d274609c8d1e9397450484549a38e8a13724cdc355039e0ae488f49818ba215724bfc46d08ca17cc985497da08e090c201913e8c8306ec320497b86fe04d493949798072405a4b8c5e726310fae1f5841280b7453c02d496f83ae18fa4b6c031207125ae7c285610dc2002c7cb49698f424b74213863492cf179c2f283d292af40e47c38f9692ab432c8af495196c62d943348b2882eb0a5c149817492830504061816e92730b4c16a846a926f4fd40514935864e085a0b9c4350a6a05ca499c4710c424432498c1e900561a62497c607208924b627f91c09257074c2be9000924f073c12681ec872317641c886db0f0617c21c8c1e712fa0e42104c05b229a102c10446ef88e21bba491c621265250b248fc41f25392466113912d0eba1d9c7c286971f2e000481c4911844238a2484c22103d2492a483c1d70401240620383f491ff072c0fd90e891df10dc1e948e9844e385246dc56b05ce42523dfc407090e0fd23dcc7b9141e284c3308a088f731ee4517866514451ee6331866d144d1e662e7827e8eef16dc2fd45858802090c32385848e374f3c0b84699808a474c34c8f96894b11c486d862109f612943b146ef810a4d8a33cc179234919362d984170eed039e1b880e68c7f0dc497b462b8b760c2c13745a781b203ea2cbd23b03363f620dcc097029d03de03280f6836b48ec8fa81b50372477a1f1c5c905960a021a2c333142d0a7e2df81a723ee07ba134c32f2145099e1ed83cc84b31584201871a834b01148b7400f97c209640d2800f043609a41108225174230c49df800f0436168c2cb829b05220994131826684d309640d2800f0436168c2cb829b052209941318c41175e087472093bf04cf030c05081450c720e741a34259834a003c113821f1881069600781a5044e2fe20d2c00f0436099c13181a50aae072c01d8b9a834b0694007821b04ce099413181c3038a44ec013803b0a3a15542a58ba5175e2dbc9df8211042e2ecc98e823b0abe2e9c5dc83fb07b60edc38087650ede4e7c2b890c521922ea432d865d175a142459e41a5801e086c01b81fd26ed0676014902681b7125c9884099870e3ed204acfb51cde197c334866b16c5003e5fc8be1001e168c14d82910caa036c1ce80950822026463c8c29033a1a549348258833b15843b2819d27324cfc62f92e3188906763b291d10c2e1b342b08083053a0a441328263172a00a47bb868d0a1a31ac9098e45068e08c40ce82010f72242448b825722561bbc2ff409985220a6c1ce85a30caa169c14e8bd7070e43944ae891b04b21a5436692b70476414c9b391ad0abe152404c8268812b0a4414d839d01b602545f0800f18060694613829f0d2a40ec5bc80c523850a7e2b0829105360e7413282630eca4d848e893a7225a307c30b8c150a3a0d1c1188c1125c6457c60c41a588120a7414d829104ce0a7c1328263070e439412c86950eca1b3495b82570476079482993670422157c1f982690aea15cc0d293a70c2e147492a8bdb046241f462a80110982505c8378e3e84b3472c9fb808f024e50641a28231181230e20d2c6cd256e08ec8298b74810300a41ed808123a9036e04a8b9a813315f44ab4095801e030c204829b053e025411a905d013e004405c91a902e1025614e800f17c2025414880c31f5a08042d3859701323e9c29d8bf901b6272c6188c510a4a293a06dc2910b2e168c14d826504c618ec1cb8a928133003c0618fad01322fe45f0800f012a2f9c2cb829d052208042d1829b04ca098c06d863b072e06741c0896a833b06945ca40db85360a44132826312e20e5c7db4099801e2f8414880c31f5a102414d80db003a026405e820707ea0e5c0ce829d001e2f8404a82910402030c12c83e31396242a1f1c00f01864eea12cc19d053a003c5f08095052208040618be7070225b44b381a583d231120cec5a30b2e12cc31f4099801e2f840618fad01b60a742d3809924a6152404a82910402168c2cb829b016a4bfc32a863b033a06944b68be6834b0994131824d13d6272a0cec19d2776272a0cec26504c6294c5318a6b14be29c4537857d05fe316206dc099053a02541488201018610242d3859720aa02e4810853b25fe1f3c06d81a50a4a2e3c720819d18ed) (q (ReplayFast.packedGroup 6 0x393c007839b093a391410d801723ba1a347c282ed10ea0dfc61584cb0f8e47142088cd301023b82265cda11ece3b82176c00f093a0ea400b83e907b60bb46158cd3238a36843968ede85db086c8ee86950d9a39141bf825312f6079409a849d0d261ae434680831cd60e6c722837f0f8a104443d823b0ff208dc1f88023002e00741218597019201f410c80f1029e051c6f8818b02260bb498884cb249a37ba2cbc23707e2008c00e83e9017e08640898146893b391410d8237075200741f483ab1b223b3479d81350062024434a86930d9a1ae471b839b06fe25ec3e28253047621d47a982431bce031405f8cfb02a2496a20dc32f042d08de1f88023002e12742fd841b248208dc49a81c2883712742cb8e371cd2106c31745fb893a165c71b8e69083617ec317ce45044a08cc41a45fb893a0fc411b9057212a419417181b28b2f0fc41f78023002e0e6c920823706660c8419d92bf03960b341ce82a505360da430a853520cd12761f88023002e12741cd8235126d161e1668f1c893b161c1c6849d1c6e39a420d83ab0b2e3c1466f83db10e9165e1c683ef075e0ea41108525106a21f404b853b0ff2172c2e8888310ee130c2518e5e8b0f106c00b809f013a49c43e2441b9cd2161c0cd849d071a165c7229241046e4f64931812720ae386465a83a10756395c1ed80471b6a30046028e051cbe02141fe921102aa11dc20d86af0d36402c0c480cf20961c4429185fb0951165e71b837f044a0eac766849d19a60e341ed8233106d161e2cb85871c89165e71b849d071a0eac73485971cae17c61ed8cb48b2f12741c680170756165c6698cfb19be3e6c11a905d0df6027c65f8f850186484464e45979c4e1af41c645879c6e0dfc70c44c59e0a0f6c66f449d898a1272294d12910ed1316860922324e238dc06393c71c3112769038e44886710cc17a82f9107d10ce41a8303110510ae215883505f62152215c2f505e620c21a2c3f1068910962128833062a21c2212c2fb05fe20fa1cfc017013e0cdc04e4393802e491a1c8c3ab1cad0e361d48e4e87170a5c807437ba7620bcc1858a0086ab11fc1d484330856272a1a8c59527250d160118216864b008408f832b02490c5e88e9074850b3ffc723427d850a09f409a81391a490c3672282231c6d0c1e5af812285df4af47d4841f0a3a4ca42554001844e251c12180012661014601c8050853f0b4c4b742898a221d5c38b828920010a3630190b0850f0b347e84275832608c413a4285a5a6346213ec27d270a27446bb427da5a6350a139c48b081e4f6a07bc2b50b7e069c139829f0dae0a3433f80f684f70d9c1b280bc84db16cc2f740dd85a2037427a8ace81bb09b406e89af05a2156c53a82bf0aaa153c5a18b4507360e74938831f06620d9c50d8b0315e2291412e8d3513d61b42136c55b05a205ec1cd8aa701ba26bc53a82bf0aaa13d42a78b43159e2d140d1862f04da14443608b4b0e9a16dc2b78528836b16ec0d081b504dd09b615f833515e2068413681b5a32228720bdc2f10735039615a85bb062e1dd206ec4611682037457883450116286c07080e5148a13c459d84cf02f6117c59c8feb093e131476740dd81ba156c53a82b308c22d04168845f0732116459c82f11676170413886d70e462a542128a1b093a0cec5a540dd8ab629d4159846116820d941b38363159e291458181cf08be116406e8b3916761d2c2ef872e81bb035c06e89af08b22cea07dcb4916260af40da8af105de1e2c36280fb04fa2a9c14282f1050e2d2c18882f914362c0c13d923914ea066c4938a1e850f0b2417882bd234603f49418a1b14ea066c17b8a24850b09f455381b515e22d245898b410cda0a1419f8e44850b09f45538b49036a2bc417787850ef22c4c5a0866d169616bc7228325067a2c0c50d84a1252109f607d8b49036a2bc4177878f0dee1e143bc87830dce2c4c5a0866d057a09f41438b4b1c8a0a1450d832716060d4c7df4285830e12841428393049e15bc53a927b16850a1e13e82c904c6468c50d81870cf20e341428a4506aa0d4c1278acf160629d44b78329182d09f6187830d1696468c50d40fb96920bbc3c786f716262d0433682bd04fa29d414380fb154e093c5278f73148903ee143827d14ea2d0458989af03122d240da8af105de1e3433f878b0d8a19b471b82f1057a0dec5188acf12ca0814581825d05ee286c04b823903360c1c1c880fa860f0a3406b81ef148a018405880c8850f09f453a8b41162626bc0c48b4905de1e3c37b866d057a0e34142835506a6093c5158ace84fb2d0458989af03122d240da8af105de1e3c37b82630cda0af4163827d036e2a9c143838d27ae0d545228acf0b0e11aa143c2f1061e1e645a5427d836a2bc41638b41162626bc0c48b4905de1e3c37b878d0cfe19b415e828705e209f42ea846c850f0e34143835501f62b3c030890685df2c4c5a0866d057a17c20dacb4916822c4c336915716922c4c5a082ef135e06d42da866d057a1e143c786d30dee09bc1838a1b030e19e41c68a4506aa0d4c5678b0312ca03848fa8a75034228a2183c78f0dee2d2417789af036a19b415e839f145e3dcc1c58721159e29141a88b0301c20c1a1cfcb49057a16d40da87850da609bc3c786f705de26bc3368895073e06044b28a450b2e038453a824d0342) (ReplayFast.packedGroup 6 0x392c1cc8a5710fa21d42a58a5310fd295e2b781a714ab20d419e885494a718ac1d483ad075614f41e3855d10f2508c26f4a31810218ac5188a51910229163338a4510f5293e40491e50fc1291620887c494630ea40409433145f008c00b85550ab64c0249ac33d12691b0e3618a2b875228a60408fc101020ea41c391aa902b3bf43108ef88ffb0ea41d58f390c423cd2391c3c708aa229a361c3f10d861edc37ac63d0686008c20d46c38ffa286a219c081119e198c46a838987e2008c5124153907e066c04088cf0cc623542f182bd0bb218ac007872311720ebc0118017075a20b40e381c3049e174c8338fc30a9617dc438839104ba0d4c21981d103da1afc36186e70db61bd4809838902a6278440a4a258426287e1f880231dd6183c10b496f87521e3c4b74a1d803a0fa44f080b8943702044d7c723117210443ea4807867a1b06360838707070e0c71446c187521b0475947fd8f6e1ff440389af14360cf493b4a1b935e156c43085c5118a280641689df834e277a4f5c5c70869277e1d48e1e8b8b0ebc1d485c4935f15540118017135e27462ad81c8935f0cf495148078046005c403855512f7156c0e348078f6e0ebc1d4897b100e17162e2853a92f70fc4011893524ed201e3fe88c5107e0fc401188610b7e3da40d486d50e9e084c3c788cb100b144429547fd8f6e0fc4011863d0b8618e43048343042d1fc62e191b08f6f1fc43fa87b710064a8c2f082630b92419c46d83e28fe31edc40187f10c561fe41d483ad056225ec402863d0b860bc421a863923621ff430488070b8209c43fb928f0da125ee3f8808107521fca483c6211c8d1ede31587f9010219b43ff84110f6d1fc631587f901020fbc1d783a9075a00741f48021120e25ec401866d0cc61ffc40385e3234e3de4301800f017e047c3f8863520ce3dd42e787f70fea0bcc73d8ddf02aa3aca4bdc62b0ff2241c04083af075a178428687ff0cca201c49bc00f0c6a0a32483c08107de130440284c30cd2116c40146a987de171c354485d97d618d2420c3f100461af241cc3351f3d1fce72386211c9518ae1f88023002e18ac1cd89370c5608d41cd462b8c560ea404083ef00420e6c3f99271063e0ce40918ffd100a200c32d88070f1220e23f9c85d09ea0b3414c878f0c560e6c00780810752008c00b8907249e20f43f9883f0cb621044b7ceeb284615723f9c3af07520eb419d8635060a1fca493c31f04312176315839b01020fbc010885d24e20c7c19c812310721e2420888308c570b4427a83f1004618ac1ce439f873e0e6a483c3a907e2008c00b8833212a0c74928485d87e24a9a41dc8051006199c3ff483987523ff43db44e389c63f2a41bc3a91ff920ce77293e8850b0a146904831906220cc45f865b117120ce330866711a920c646788d10cba22d23fdc5cd08691f2e404879b10f11e3e1d783ab1edd1e369ca81a1034621723bad0ff04311d2e1e3845510f108de11b88928e5f1cb446a866511711cb6335865f117d1c8e335866d119d19e633c88cf0cda22e2293c5b10a22149a390c8d10cbe233a38bc3751f711bde04088831102196c333888513c221ea36bc6c11e2e0e1c75946c187020e0c75346bd864619fe19c82168cf319a433588b48c5f0fc401190ff072e18ae1b182188bf720b432f882e8be3178c30190668b2f0ac431544c59122224c32d8894893b0e6441643918722232a1ccc81b0cd220a21c8c8c90cd221fa1c6c3f107de0b449e6839885cf216c3328862846f01943f64081810239a2085c15b2225020611b8d2d0752393c0858e37044e0e44018808d05ce1a541ed876519a61274040851d225a3432040c10b07220f6c5ca8b97075602040118017107614941d984c51072072c2ea88db20cd0b9e71b8227010220da085c3ab1cae0e3404083f10752008c109821704760b6c2cb82e71d86379424e83fd05ca042c74142e787e2008c0408213047638dc01882e711d2440c6e442e787e2008c0408213042e0dac16d823b1c6e0fbc1f4849d05ce0b942f88dbb025247c434686ab259237bc2858eeb1cf917c601891152206089c748459787e20204011821704ca005c60391c4871b08dc00b8bbb1772471468a8d5101020fc41f783af00460eb4109821704760b6c7c5838d0d360b9c17286ad1a7a489c6cb8635099714349a4438d9c6e08dc6a88e45071a08946cd449d861a0e3671b80811c8a0e6c9e14081846e34b40408597071a0eb424e84cb07560c940af844d0722005c00e80c50f9601ec3e383c70aa21f421c6ccb5075a020424e859709960eac192815f089a0e4410d838d23ba1a44344803107b62a7c8ea80f1083e1f1c20884648b2f38141c683910436477434886ff0b2e107c8fc83db1c3204a424e82370be2124c0a485fb196917c62cb8e1902520fa472f85f10f6e12dc20945f1893a03141c683910436477434886ff083e17c48fc45979c3204a41c8849d071a165c72f83ef1f9e02041f783431f9917ee06287b68b2f08dc0118017003a008424981490f6e031465a83db0ff5132e0b28324893b0eac72b8e371b6a386410d838d23ba1a347c28031010244548b18f6702a23a4c192c3ef06490bb602690f8810338dc24e8e45043608dc1d48017073602046c38d5117722eec1bf887507b632348e28d151b3a090c91640818752))) (q (q (ReplayFast.packedGroup 6 0x49c00b81bda48e0a120d1c08107521b5c0cfc3af07520eb45f7885c8137041c31583af07520eb4440809b0346217c1848bef17d6067a0d1c1070c5622041d783a9075a098c084886f05ee2fbc0cfc6351c7104262e78609065218ea04dc1070212182404d4153867e085a084c63d020e0ea401180170c723fcc2e788c310be026c19681cb107a06a470f409b8752391c09383ef0042048c04d41078c5602041d783a9075a1edc08381090346067c0a981bd09720e842f1800f0c6a1b5a0dec19b0046005c33c84b7037a12740e4854b072207441928669114221842d98fe307021e020dec5570aa20e440de87510e9a1a043c281ed10be165c46741ed8cd246bc43041bd837a19a445088c50a2216cc29541bd9186233c2db880482a70ea40408109034606f40a982790dad06f61d48081033e1edc083810906de392c0d181bd036e10cc33488c30ade20f20a9c3a90102067c31587b7020e04241b78e4b0346066c1d783ad093a0ae417381c10a96054c1c886690c320744390883d1f86093c43781ed0d7e1b9c7be42e78046005c98086c0833f068c011801705ce156c2aa819e85cf068c51787b68347068c1f181a30212041c3db808107e2008c17386690cc60dbc4038a2511a90dbe04084b906820e62173c1a30212041c3db808106de0b9c25c83998b9e3f9c1d0436f87e2008c49a42e7810204240ddc3250cf1068e08481070f6e18ac04083af07520eb40dd851d05ce0dbc33c8e4b096e175c0d188cf10be1c843118fc3082228741cc8eef034e0f2424e439987520eac0a1814527220f241cc81a71dee3a647398d57222a373a1e4c3f100460f220d1c2e706de02040d1810887930f2410c436f82120b9c3db8107097202041d091a707e2008c7dc836f04310e861d088bf0cc622d21d0c66d0cca2342173c109020e1edc04083a109720b9c211828d0ab6208c332882e8847178408383af075a0f16007863485cf0e842e187b7020e12e40dd851d021202041d482e70b4630cc31d83430f190b9e2e185e1075e0ea41d6863520ce0a3430482e7034e3bbc179886b0cca21ca1d0c1bb074221842ad8a00874306ec08480810cd60e841e289df10b50f160dd89df08221f0a1d0c1bb0b6e0424040866b020e124c3db83a91c9618642ad88191046096c25b8455103e20842ef841708461c7439286830d0214842cb41bb8212041c3db808103760ebc1d484b907424cd4457866d11850e861d783ad0bc217144578665126e231a0ddc109010206ec462866b115e10443e741bb820e0fbc1d783a90a7617142e884bd03760c9620887d28377020408485c5034719a450d4109820e18ac04083ef075e0ea408481a30a7617142e585d30ba221d4440888310aa12f432d85570a9646bc442887f0f16294c0d5c70f07b9068e084810709261edc3158081075e0eb443e800f0346220c25c84bb10f621dc2de81ab1036156c4408661110a178c31a832510aa46bc2c581a9106a3ee47f68239244a50720d5c62b10fa068c44183a91c96003c08481070f6e0ebc1d681ab068606ec31a878d186906ae31587b7020e068c44184bb10ee16f425c887b0212124c1928855034e0e840d5888087430ea4084862b0346220c3db8107097221ec1928855034e3bbc2e1863b0c1221941d0842a864b18ac04085cf24ee18ec44086030cc222120d1c3a91c96042408387b70c5602041d585b70c4618642b78835064a22042ec865b0cce221443d84b710ee0f1440d896f058221140e781a31dde313c29081a710aa48e43f085ef0f061e141af864d0f950f163db83f100460f141958411043228741e4c37303650f1608487b70c560e867b587c4864b18ac1d48e4b0102188c08487b7064a156c40d432583460ea47779277034e21520d1c3a91c96295c70f41098f6e04240d182f10c5621f41d48e4b037621542df8325145e22020ddc341067a220c2b78834834718ac084887d0336041c24987b701020ea40d188830b6e392c311856f106a06ec440866710f612dc43b8325036e206c2c583c0864b21f40cd8023002e21540e492810aa21b5443f874f100906ee0d18109020e0fbc0118017037612f42e390f313a106ee1d483ab010218ac0d188831c96188c795854f10fe1d2c43a41a38212041c24987b70c5612e425d887b034621da0d5c58b235d068e315887d0b7a066c04081a311021984442858b0c0646bc31d85cf10a9068e01180170ab6067e95181c88213041c3db862b010204240cf84b90b9618ec43d8603110a19842aa8880833f18ac4418081075e0ea41d683ab1c96188c30e8f2b18a614d443a85570aaa152c40d888110fe196c33382c103a20f1c442887b10f23f0c3cd8457149e2192084c19b0f6e18ac178810906860cf40dd888310aa206c2dd82b304de1b4c3c28a2f07822202084c7b70c560fc4084819f064e42520cfc88301020fc4011801703861564440865b110a287c320410987e20cbc84a41078f6e1b0c1f8862b020e1bd44414107875202045188815286618ac08385c510fa156c40d81a703462952083c3a9010228c440a87fd286618ac3d983a10756220432d8e4b110a188452c85510aae21fc43a887d078e0f141e4856f0ada21e441a879b067a0cac192880910aa219474081ab033e041c084867c94b318ac04088810cce21ec32d88850752) (ReplayFast.packedGroup 6 0x153c2ad88c100fa20940328723195505de040865d0c86176c1f78017003a0fa41d58177037a047c44c845f08a21f9c2ad88a509da153c411807d01b222c403282bf078e07449078b8519ea1d6c32586e4823f003c08f8643033e118422d88590392069c0f641c988b6115444b8555039207b62ad881e83931f940118017003a0eac0f28065039201f466b83c70a9e22720dec88b08b6221a0bbc0810cba003c08f82d10c86026c1d9888b0a9e156c447881d033e215c0bb8455111105de0d382b301360ecc2db85f9082e05dc34081bb82f609ba0cfc5e107e20fbc2e490670c2a0c7495141778a22176c3ad858d1256096c12e884710ae219c18e90fe823f190c06b809b010206f422d88770aaa21f407ec3b310e9035e04d808106f2035c321865f037a03f422d81078aaa224c45083b31189035e040810701ae26ba083c555020d04263a9877a820f035c462809b020e22e444983b308b62282083c0d711aa153c46588c501360ebc1d6855b105a224c1d988a108be171c3f68fc3031221c40e885dd06a6097422f87ed0576019422888ab01b23e3c2d340e58b8e047a06bc081075e0eac33580e5020e035c08487ff0e5e3dc477585551162164430788af0ab621ac41182f90572074444581ed08be1f9c03289f310b6047e165827f145e0a02084c0d7020e026c22d85550f1e04f422a83731dd6278432c85f70c1e131c230855b023e04241ab819f103e22743f2889702ee21a20cfc3b3104a23043f488a710da05de15c81d101b20f1c12e828e823f2074443888d0fc62224433888f057207442dc80d90bbe105c12e83530db9035e083809b01ae047c22d89e10aaa04f644a88c70766228a08fc0810cd60eac39788490f3622942ad88230572073c126854f0aaa22c4457888b03da0f1c22f920d0fce1d6c36381f081af041c040866b023e2124407855b10460934040872f075e0eb42a788b1111617740f6845f0b8e1f9c7e180d700ca21ac12e899a823f041c08f84110f8d047e22d809b08221f241d985550f9d042640883b31015041e040866903760202072c107023e020433c8669021204f4227885f08ba22a43f5818301b2039208fc127010219e407e811f062219a41f784c3113e128c71e839303bd041e0cf8177024e0b9c083831101020de42a7855b0aaa09b4310861f0946216444e881f11360ac49438511034e4c7c36a426d9c7a478469241ed813622642aa81c1876622ba0cfc127020e0eac0cf89c9094604c4451854f023e115444e88871bfa0f1c44b419f824e0b9c0408e11070e38ba0bbc12705ce17841f883e904c61724951817720ce41b40ef413d87520eb42ea8434821302042868678820f116c354409b81020ea408381270136067c09e82e71c96042448388d48213026c040813d03820ea4083812705ce0424315865f10c20c2471c834905ca07b20e0c107024e026c09e82e70c5602041d487f3110506f639788851106197443d4153910a219442a87e110f20bf40c28588827b06f404d85e1075e0eb41e2809b0b86041c09383ef0752008431d8609024638e46fd812b1c1904261f88023027a04240e081530c79070609e809b04c617841d783ad0c6a4a8a09ec09b033e041c093808107de0704136872d050a04f2136c081033e070404d855b0bf6153c1d48017003a0eac46a88931196199445c846108aa01f411b8fbd115504f61d4819f0382392c1f883ef0136178413185c920ce185408383111e5a0ba409e41c18136178413185c920ce067c08381270c5602041f883ef07520fa444288830cba21ec09e845b1c9641b426186231e59067e04d8107024e0fbc1d783ad0042067c315826d0382220c04d8107024e02041d783a9075a0b9ca1983491f86171c43b84a31c8d09b604d83a90b862fac2f841c18136041c09383ef075209b422f84c31452041c09381c1013609b422f83ef09860ea443088a1061238e4723849f1172047c0f6426d84da041c093809b14560b9e1f784c1050b116c261426d820e0ea43f681831c19070604d8107024e0fbc1d783ad0042067e2e48fc3024604f20bbc3e324824a8a09ec09b020e049c1f192a3248220da082c3a12169026e08381270c5602041f880230136067c44088830cb6199c442887b023e04143078eeb0426070441b4105820e049c315819f0102026c44188810cce21ec32d8885023e0ea472586210c32188c08286f710110416432812707de0ea408282df1d021bb426186b3027a05dc22e87e0833f020404d8107024e005c33c8325033d070611a8f74833f041c0938081013619e407e8837023f0fbc010812309c6047a07ec7210cd2198c46a409b820e049c04083ef0752008404d819f0212048c07e8ffd024e0ea400b80a3067e1b5a07ec2630b9e17c408381270c56020400b88850cc221ec14280a301fa0cfc40d863d05060b0424984b50336070443b887d04da16cc2c542858042041c09383ef0212048c41b41a38bc6180c0079066833f18ac0d18855056e16d40cf863d05e227520cfc0810c56041c17381270752005c14288850cc221ec0cf8e391c1a04d4690832588220272173c3a917d50a1630185e3024e0fbc1d783a9075a008431a90670b9a12fc7bc8e39023e0bf47ba88648347068c0dec63d020e049c1d48017037a18f4083812707de00848db41ed8752)) (q (ReplayFast.packedGroup 6 0x4b8a0f7c00f03de0b0406b41ef83e2068c007887d076607bc43b429181c211aa0f8c00f034607c414880810cf20b062e585f08523003c45783b3113207be0f780d683e3003c04086790cda17c42e685cb01f9072600781f08347003c0e481a305820a440f8c1f101ad0a460d181c910ea222c1488890858321d444588950cca02020e4c1a303920b041b48f93001e17c42e685c308d90b060e481a311160ebc1d68895001e020433088910bc2170c2d5860907e2008c33f839a839301f444941a38822007207ec1c9113d007600e82e703461f2400780fd0b9a17c4160894b01010b9e22d82e6839322441d988c28347107c04d801d05fa11840d181c885fb007417e845505fe068c20f82c1013602043e7813d0766198c44842ff803a03f41d683ab0c06137a0d1c2c10102252407e85cb03450bf620f82e708d10a463368080803b0074040419b875e0ea429d401d803a0a443e2819b0f990a4607e85c305221f32174c34308350b2e1128e14858300743e24291803a1f1407e86650347068c3eb419b8cda1f4a00ec2cb01fa066c3e485cd002e008c00e8021058212d493a8291052618ba148c2cb01fa066c3e485cd01020e5c14882d10be21f4c33087d68597210407e42c187520eb421a42bb8d7a0e6a0f8c5c30be107be2e685f0833703f40f687d7083e026c16580fd075e0ea417387d305820aec2e5853b0a96066c3e387d103e207443c1878b0ea61b140f783db00ca150c3da857d059e13d43e042bb883e0aea173c09b0aaa0722165c41f0f76155c15dc1c901350ae624b8710856b390477191d9152d035e06b807d1105047e03e811f11a90ace26788ac83a712040e942b187e6464a0bdc36902f50abe0168a9e851f0eb43df4285856a09c2136c5d521e509761878ae284b700c41db42378cba50f20cac52f032907c62d983c083db0da47dc407d8c2e01f20e9c5a12039073e1ff8566837b0e948b641b582724b6207ec7d500fb01f404080fd036a0e24418407d80fa020407e81b510620fbc01092710f120e6c41d84c1073e0c7c09181de836b03f403e811f0136003c0da82cd050e154427a839d11a22334428836706c605ec2ec85af03a6205c4398557027a175443182b723ca06f20dac0fd00fa073c0da88290b5e3f441cd82af059e0b1417887d903da20620dac1b5059e3f420dac2370fd60afc1f880231fa20e6c0f882c505e2213442f81b5124e20f211bc5af058208dc7e8839b058a096c2f787850da6104417889f50f85096e17882c50fbe06d43ed87890f6908de16085af1fa20e6c16282f103e2210c0f687dc83e33f4414a83f100463bac30792b5042e1e2450e41ed8bde1e1436989f4839f047c20887d6837b11743f740fd80fa047c04d82d101fa116c2aa81bc83931f3c3e383b30f9107060e0889881fb01f408f80fd13de037207ec07d05a203f40e48555001e178403e811f01360fc41f7813d10c6171c0cf86a683933f4403e40fd80fa0b442aa811f013603f422f81bd9fa204f20ddc2b3036903f603e82d1023e06ec07e8fd10fdd06ee2aa800f0bc2026c1d785910b8e04f44bf8fb081fb01f416884f50aaa003c2f0811f0ab6419c2a7838d05e206ec07e8fd1118d06ee7e8882e81fb0ad403289f3039e0744425407d823e035c04d83af075a221403e885501fa15542a781bb10fa21fc3f082b5037a0ecc43b85c71f86156c432881b05fe07444ff41bd81ae21d207ec08101ae2942072c15d1be501f606b807d11022914040407d81ae01f404d855501ca03f443e407d81ae21d406b87f901360fbc00b801d0aaa06ec2ad887d0fc2206c03e83b300ca21dc22d887b098212840c28cca8377155443e809b08be03f607e887681ef019407b41a187520eb44f541779dd6084a08fc0d70102190c08f883102ee196c44081bb0102196c2fc81c906c6217c2dd8023002e0e6c1ce82f1063e0c84166883d0146200c41481c3037a06843408e1b1c0e346c3ce8137044e18c20e4c0810cb6217c2fc85db07e20fbc011802110de0d741cd8345066e200c09181c910520b3427a821883930e2c17f85bb056607b442681cf03920e741b3881313ca0b7a0e4c25b05260b3c3f592870da20d7c0e486da83db0acc17f825b06ca1e3c27a88c9059e07443f592870da21b9c36d82df0393036440988a909c205c20dec2af059a09bc0d088288377047c06b808102ee196c44083f100460b1427a8219033f0b141b1937482ef067c45080d7110605dc1628081023e190c007809b098a0ecc46285d302f60e720cfc643001e035c44181770baa4acc0bdc3f107de0a941b186a682ef047c46780d71106218415b85b502ee15444658557118a4a143c187850ea61b4c495884f27d60bc41384177905a047c43080d7110605dc41688c5034e233c2da82b7250a1e1436981ba82ef05dc450811f119e21842da82b704b6020432188310a96232c26281d10bb6117422785ef0fda22ac3c180d9078e1d4c36d86490a8505de430817b02ee20b20bdc081023e190c04d8557118a0ecc2624177823e233c2da83c10f0a1b4c15b80d7110605ec138411f8aaa05dc462864301360fbc00b801d07d20eac44983b31142047c2a7855b08be114445c88cb105a01f411b88ab09da13341e38cf482ef1554040865d02ee22bc2308555111a005c00e83ab0fd2) (ReplayFast.packedGroup 6 0x4d522ecc731259d15e62bc91dc80931b343b78f85009107c62b081f08ba7147488245a38746168c82345d18746168ca1440ad8d3602b2184c30920464c922e4c5a31ecd135626a856c886b100421a45c7808a07a410e8946886b00a421a44d58f5e13548ae45c58442358a2dfd1ef25623db22dbd077221d16d60ad92de8b6711c409b84fd1f3916be014920086c3055497941d1a21e4162024c2270ac2090c201891900023e5c3d78f6722ba499c2c081d1241e01241b086de8b4f45742d1c6a304b1165e7518f0b026e35822c8c403227916369a28fd723e1162e54d86530c1a085220dc41b026a46622c4d04b0f55137e8f387452381128e25184de893f11041e943d987b24cea1f8c47507e10e4e244839281df11fc07740f58b6a03d218ac5e3093d07261f981c88043198c01041bb862a06ea142c5c10509119e233897e8adf177c38c456d810a25aa2b3c40527cd0a262ee828881eb03d48fd4209a29e082212cc08504b115661f693e08a9b19845874543967a2c3433180fa8a770b140e244b98972258a297cb41167e196c59e45299496292432d8a468a4339bc32e86671515138e854897327a619b44c244e191f223cc33588ec86b70d6c47c44dfa2364584156430f86060c3c4a144d793da27a433089e686f723b447b866311f50be61bd89f913fa0be44fd4123a576048c9ea895889a724542fe8912899f2b5c38f8ad8898b39bc5108a7c86eb0dd408244c3a86e2774a1c8a2c8973258432d8964895325449f68b610cbe2c92251c5e725a10c2e49e88f105f20c2c49d449f8b9a3f1a12ec49f1526097457682fb15fd127e1bc8ae71525127609c8ca0890f121c534449786ea4682243ca7f0cbe2a02234d10521dd106e0ad8135083510d6022801c88671c6c05c442b8d6e1ad43568f851cd910961bf92da8847056c937441b89fe4b5a1faca37012e23f2072c15b01c90fc6280861b09510fbe27d8e3687d30e1c280818c86370e1c838426b84d60c6a1e8c5a10b2210d21e4c3db005a45a41db43c1845e089c71443af844e32921d6c47f17ee42f2083c1070a910eae29a9076875304dc72d43a1826e39721cfc6251c810e6621b8464872f177c1e84393890e432c8394391822e00921c6c1b304924164815829526350876110821d1c810e261cd833712990e0e20793a286df0b948574365a29641aa1afc595085e1e421aed40d0eb90d5e2138353885e41da1a2c39b161a0cde17b83831c6d0cd623f840f04290c9623881bc864341746e6431da0ba3902189d09f1bc10c46314803d257a0efc20f851d21764e6a184c62920850bfe82e8e1c85fb3d9c121917885ef0dfca0241b5a23a06d2179c08722f50b9e28e8918857b09842484017802e272a15dc017142d0ace00b892e851b005c48040e7802e039a143c01723bd09b600b92d484cb005c8104261802e181a12fc0172281085600b83f4804b005c01240dba04e036c3464131826237ca0f7c2e3048e08520f0c371200609220e4d427042d070601e90d8834700a40168d4482a711b40a9846a8343097c1308676833717541638280830305742008131222505f647491dc82f328e452083b3147505de9de818102fa05e44c741538ba2424a029d2ab246241cc4bc854d08a6014a09ec2351f4d048e32f86631305047e263815b0625042e2b0897c800701341fe86af00064452083c01703b607840124105802e42b4a0a865681fb05c450940d78252035a07bc017080e122c4e540ef802e101c28483f520f640dc8a840d7a1d6484204dc4e92159020605880ee80fb08ac48840218b5e008200ec1370215005e04d8017003a035a010c2bd0bda1e7c1ac401d80fa005c01088cf002e00742e3810500470b441ce40218bd203f200ec01700fa041c07e401781fa0fc41d78023075a17840cd801705a2003c00e86350ee9007600b819b07e2008c9058216802f072404080170bc200741d783ad001e10442aa8635034204f40d140178c7a0a340cd801d07de14342ad855501ee4a8c00b80c3023e12fc22f845107de008409183e909da05bc0f78e3f02ee054c3fc411f8976047a00bc023002e0fc4902821681ef068c2aa855b0c7a208c0e088af08be09b425d87e710b60a1c07b419b84ca18240cd42878ffe1f9c0c1887a833717842e1906682ef05dc3fa82f710a505de18482f30fed04f60e081770a51047e08f8081034604f40e086650a5205ee19d839a82ef199409e4105853605ea07ec0fd02ee047c2e585570336003c040801d0822041415d828705320a941cb833905650aee31e920b05670cd495f40fd82ee0ea41d680fd05760aca161c2430062440a15dc17701fa0aec0078081050e0414160c2990f290aee25a811e850f05dc0408105023e0ebc1d6828685671fec08f42878c6a0e6a0f7c1ef117e0acc40b41ef83de203c266880c83df134c26b88a481fb05dc08f81a302ee04f407e83f1004607bc15d852883df198c040419f80ea48fa0bbc00f03de01f40cf82c1119e05dc43082c51fa105de00e800f05821e241f88023050e183c0bb4287803a1e2403e883f084a0a1c7ee882c833f07bc03e801d06d23e4c3c482e7107e1fb446788c505861e14369819f10c206a490a419f803a1e241f88023033e085a173c01d03de1e241f88023234e084a0f7c01d082207ba0f8d1651f56))))) (q (q (q (ReplayFast.packedGroup 6 0x14c83989792012147420f891922860e842ef410f9c1a385c17390728207382471589792012107c8a18e2e803b040c0c0801d011202947188e09019210d4717850d023e38da081c10f03020074081812e82bb00940ee8248825f0114014895702ba04bc700415da08e1a6c3478223207504be823869b0d1e4424350876f008a00a44ab82430baa43442af90c91cd1043e0c0801d008a00a44ab8e6082070ba40818181003a100c052816f021e38fc709812f02aa3eba087c1030112051c8f3869f0e7e043c705892d1c89043e8f3869b0d5a11f40ae8029025e1d6c087830305f60bd44e389bf1fc22702174c181003a0ba43468f8523ce164470942e9830200a48c38045003a0ba471789571cb50ba604480a50a1a03243b987c1085a405c1f5828b219a005417484bc8ee7029404480c9003a1dcc7248e0d023e393a3b9d1f102fa3822114c471255906066588229006200745b98b77030108a6658801d195e32a46508229194600fc1de9017281e32b2114cb7716e600bc0c0c5f1194900760c08cb3003a398c72e8e4d0452380c3b9815b1c2d1dce242850d17fe2ff43b98f7b1f5e1a6c093934b098212fc1ed85cd084e1f3472a42299eca385a00ec01d196506066598029008a08a43ef81811cc51f7e65982291cc639748f383bd0d363894347919d1ccd08a6701801d1cc6397428683bd085a121470b8e25097e4a940a1869b1c861a3c11491fc803b00a402287731cc6007470b457ba31215ec34647dd9e4a411c7af47db88e611d438a47d995a6267c0c48ac48faf23a416147d58a1a41422bdc73b1f0a100c2bd462b8a12101c23f90370c551e3e21391168c2b45244bc45dd8f1e447488c45658dee41ec30b8ff52265106e714841b1c6d0e5e2ee83968ac7158c2b2903e8af713f4238815b0c2a15ec8ba47d3a85e38fa3e8c42f084e005a315c00f080e18aa3e7cc71080e4e220fcc40708fe44cc0fc82148f9b41dc87d453191b614c23e5c51d273d1f266368f668f8f41ec4b447c5a0e64ffa1acc25306b24312378c32b215e0522135d3050c520dfc3e1876303ca1bc413590588f874c141bf90328f3f10040ad879f2549171608e86210b891f06804850d0192104a0dac1b522c51efe8558e448f77471c0be45398c42140429c4131826e04c2341c3db1e990ad634182b48f6f18f41cd8e37066e42823dac73d20964e023d9c3a320211eae31e839b066e39143d3c62108222c9a3cfc4fd13451dde3bb90d282c3058494947218a021c823cec3db1b111e6e11289cc8f2b0e6c31e8a108f1f056c974478d9c6243d470445958b2a4d623bacf4d21da3c3a17cc2f926591d6e52690e68ea3121410a474d82ee26243a289c0857b0af410a439182a20fa2107c20f0721177e6ca874d0bbe3d2a126c411141227c412689d28e9b3d6c1138d948e97104458a474581e206240c1473382aa056c745439fa7f20e7a099c14d026623b235ac15b25361ad490c472f87820894640472d82aa1c9609690a50e660fa20c1c995147e060c4e24723a40e052a390c3870c424bba38fc28b0cd11c766fb8f651c611c6e0948df6898704dc68e415993ee1044261404b8ac2090c201837f044a0bf484c926f0d961b240ad81590ebe3e143b4857526ca44b47cb92af0f5e147c02590dd20921502024c4710ba100065f48e4b17da246402485f1044e000428e8027271e023c0f28135205a38e236cd2071c8113563b484d48cd3101c33446b3880a259c87786b2845f04d41178623203d034e06986d88e33238420889b08a6314c479847138a4a4e7a37bc40704bd1bd6179869b23011bce982862926b91b0e20386c289ab100c26a46bf805e4f422b3d3b30acd054e4b881528adb100c2b645c9874a172423786be8ddb0f0481d46e584c218e2306cfed0ca6183425e46dd91fe071a362c3a3080602142b086c48dab191c54046c7a0464e7a362c71322c9175670d8e2317ba2f642f842838506173c2ea92e480fb086c986807c87af10141eb92a10022405a1aac35512f110f6284843c8d87142485982b308791b066638ebf12123a62165c2cb26c91aa61218cc71d863acc82386d7059649b225bd2bd096e3eca1aac40706a913be35484ee8d7f158435ec243009a3d9c2c1869d0c861c248f484ec8d6741dca1046a98e2e13b233fc56921a1169e0728df308fa169a2fece290bfa38da318c4850cfd09d623e863081cf00dc0c9824504ea039a353c47f0a0e40dc4b446839aaa354a340c2cb04423a5a33fc14109810ee62b89323077119f68ad8e608cf305ac1238f6c89ab3e1426a467783ca41620fcc61703f118ae12f862a8cd3122c10a46418c8233a2326c1e50ab9192e0948c9e8c931e9c0c54641a0ba32da318c0850ac243dc8e0462fa65637ca27bc44509ed184e0c988db0462184c92b462b885a43648f5895484ef09dc156462581ca4a5a308c5931fa5127624e8ca68c1f1844307461f84fa053c47c461d8332084a30cc40d00b2112422284328c2b11c4a05461384ee16aa22bc45723dd183e30982148c134c1412187670d9e426218bc13909fa056c18b94288c0f12c423645fd8c4618947904579845a15e2111c223044e39022fdc2270de517de2fa855c8be3089c04680498d2a012434645798a4a15e22f6c3a50b91179e01792948bbf45cc04745db9f76) (q (ReplayFast.packedGroup 6 0x1347b385ed015a347c2c1869b08de345c321875f02c213cc89a81671a3607cc01b8d2d0f9640b211ec0011c6e3d9c6c84049800234ac11e815b080200040248d6f28521a7c39f82291b35012611e815b08e210041d180850ac20124388873d045238da11ec47108020e8c00080851a9a353c2b087110ed63504121800b1aa1068622382912525040e0d0840507820004052823d191631fc2b082430206321c285914d088a032402183eb25ea160a081c0010206320c1d183c119161584201808508e20f9c371873f0ede10d4646423d83420f040818001047a36146b38561021614f491b82f51b0108f61e0823d05ce042c174405d80ba151c9b9423d83420f040008d2b0a7a10141e98437246e0e8c0228001010a100c2b0823d1ada11c43d983e70d461cfc919857d07de136211ec53d246e00042d184711a4d06861e08001047a068429e82671916321463f84030ac2090c2c087710d463d9a133c23d034214f41e082670002363c0858d6884cf08f40d0853d07fa0f6c13387070e161a8c19282bf1f150c961e08001010a35c471b857b064a35b215fc24305cd08f600091110782040c0528d851906359c6be89090bda3e5c6ab847708e21a6c69b8d810ebe142c98280c9051643446ba41a18746000488883c10342147415f823d072e1c0437d87651f0a16141ed84f71ae2367486d824b1f150e5e0168001072d0afe1e0800107910686000911107820afc0f281a1047a0f262ea84990eb908f61e08001005a08f437d839785da16446b4423d800244447c283c90b0906860f283a3000244441e080850a46147c28d802d092a3e1438281a10b0a0ff41ed839704ce13dc6b891d31f161a1c11e86fd0a7e0ed43ac84210fb6158c37044f79f0a0f0400080850ac213dc823912b0af635b22c2c0011b1e411c6b44495800216141ed8d8f1ad212546c845858d0a00b48e944958ac21bec3648243092a07e433182548a37000463d44998002322c9ee8c7e857f0004888855d0bd2161428d87010df61c0c3b28f850d16176c24c87051f0a0e8c0008085005a411c0d08bb51b1e0ff41ed91bd04ce0abc7c591d301b21dec15f8241047a1b7a2edc3c1000217548238d8f1b3a0f6c7c590db049629ca2eacc8b273e323228dc585000244441e0851b0b22126624c8c8a8b23000401682ed1b1e36448239019273d16161d183c1000235c463f8d691c6e04742b083db0af635b432384fb0dde1ea4337457b8002029428580c90af6350228dc51b05cd15ee280895e8a37000488883c1092a126664683c1000231f49838f970d461ec224ac001005a411c3508743092a0ed41ed8d91260e351a24ad0470d421d0c34d875f0b4611c401680010766126424a86992606093c33a8d991b22101c28585c8886b11c420284030c8e161427d853d11de13621e0c0011a51040e0008d290002040c69542fb880a467c21484312292176c3594103814a040c2b0840300020bec1e08471086a10146a8864709f6106c39d87692442136227bc001191a411c71b443587820bec2b08001010a351c94f8d5108371cc43ae939f123e24ca205c8bd1fda22da1e0c2fb0002352a17dc2fb08e2000463d93a50f3d0e8623b914721490c0e8a2904685f7000469342f58002361c641864703f10576175820b02b9002e2b090c8800f001c005840305ea001e23b856108061bd412c80070d6248220e8c32703a102b6056800b05eb003435742f3a0ee18742d542ed87b60eda056c15505e602b2174c0011a390b9e0008d2a858715542a78f8d0a3507e602282430b05060620584f6825f023c7c091d0823f0294064903c821f462c00ecfd707d10006000801d01120294081c0c92351034e726862b1cb9000e8a98228800300040188003080a259c955915b086e034c7338e351c2e2ff47318f6521ea380c72e84850a1a508483d855f0ad63fd481486170979034e0008003246214f4955843722b6101406981030f1a38ba081c4030062090c07b867d1c2a15ec72d40d38806000400192310a7a456c9558441080a259c069824301ee19f470a8f652852380435090fb0ede48f207bc96d237e4aba069c00f0a1a10147048e310e3a121487d907b22a2050c20d4003800200c4001850d01ee2f845f28e091c6638b488a804d1bee040c11683c11c36497c9a080d321a1040e2428be523ba43e434a8e310eca040a07bc50d0062043c07b8031009a0b0c3e487d712ae087c111812727162fec5fc8e230cfe25a2087c0311cce385c5ff8bfd1caa25b4113911505da1a547018e630eca122c081c78f080e07e406bc42f002d000e000800301ae399c70b8e5d21ca39aa06bc03101ae03de7298bf117e617c206bc031009a1f243eb89570751000e01883a3010a38d47178e091c6638b42018137222a15848dc8df70d1a3e143708f8b0476484c71491011c36466c292822d093245f2000c103000240244bc80d717c238c47048e2f17ca101c8ad8e2d000650446fb40d7800225e4218842920e6147480480d70206246470a867d1cb639845fd8bf91ca6000c07b8e008003035c71580011c19035e726810312f2398c71a8e1717fe2ff4733840722b6089c8a48e5501ae122c7014103898e040c70a84c70206043c7258979083e450c72d410fa012392a081c01d0206043c08f80011c99047e0ad801d0112) (ReplayFast.packedGroup 6 0x200409f8e868483093c0108a7d104e0ae211ec00d0196033c12190470d421dbc20192af0a7a07cc91b87af0c861b342858407008602943e2855d03ca09541bc837d070a06f423784752586068432793ef23ea1e943c3823d1fee1f6211ecad5031226820ded0470d3602142d181bd1e7507ce35087430d9a1a6c3af8387260e4e7c12a85e90a3a19320c0c4931c8a14043d54155819600342018477025a0554003842b07d239a2067c00d0196033c0038e32819f003424981810a16033c02481c1a0ba37da0dac4eb06c906060218e30821b1b1c8ac404380860124006815b0196100c8ae83170d3e1cfc1148e4520ba38140038e68814f00340538e048207417465f4043801a13f40658049020638a4903905d194a010c6fb4103801a04e40ad80cb080638dc3da8228819f17f43db40cb9c6a39ac0658103008a003402480cf02b617740da812d1c86417470140cf9cce398c285800d070e140402484930c421cb40c08e028197399c72a84050196003402484931cc639ac3968e0320ba13f435a87ab0365032e0e0850b019607742228f508197032c2228e5481970704747800d03e60e1c280850b080e131c23b812d02aa032c1f480a70d6e090482586ad07e2489c08682dd019e1bac374872b0f4610e43288b5b163602a47ef41f39ec20706285800d038211148a692370022153c8ff846b083e03c40ee81f30e5a39aa0f9c00d00923a4c39081270272028c11a8e7e83bb101c334848b038f0ac405484ec8383003402484931ea614041c386210e5a3a140c0d05d073618f45934103801a01240818181038242049128f511ebe3d840ad81b48383040c68440cb801a140409c847702aa0d8435b80cb0855060608180490db232ca081c049020641740c0800d0092031c0d9c4930c7a0e6c19b90b70f7d0606024810320ba00342498ced093a0dfc2da82250c52341c0aed1a9022f18f43ca839b2119040e00680490926040c65e872d1a19040e39190c08197412c3bf40a98912182c10a405f8c8e13ec48b84111501003670a80cb001a385c08180490152045c6608e9f208e042c203850b0d3614f43af923700be4e7c74d851d0b923ea41ed86c0822f02a4065800d1c2e040c4848221199a101c02f93610eba3e143b4856d22ba4b143d740a98196003470b810300922f846098ead1d2a017c37b80a903823a9a054c50b080e040c661802b008a385c2b0840307461494389875d0ec202a437f844505da3aa2065c00d1c2e040c0248471019614747d48e15022e3a542928ea6822f100c04286c122d6168c66040cb9c2a385c2b08471098e00342018103010a017c310864709f64e7c3ae8769262244ac2b6857f0746102c7538ea90a7a0f5a02fce371d4a2424669404389be38da006c049014a08cc8268193001a417402183e508de11c402f838d27e20124119904d001a4174052804307ca11bc238805f071a0dc41b983ed2586384a02fc1270326084c997906307da0b6c08982eb0caa4b0c76b8ead1c7e0c6476d4043809208cc0c98e1700be084c02182431c11017e006819300924134119803b014a08ec0218217022e0572021c049001a417429b8e170206157c02183a31c2a100c04287110dc21a6c3ae80ab008a330c66282cb19a5010e3548ea6801b01248268127032608cc05293c10a6e00ec70b84030206124c6f98477029607441f981c703ea032c91a804303e6418c11d81e1036602ac15183730d46017c0c081dd08ee003412c8e1483e701248268233064e155c8d940cb91b614dc0f981270326032c074823d20c60b8c19381cd039603441d5423d9be6029411d81e1047907763be81dc838f0294024904d0926040c70b85371be611dc0a581d111b6049c0c98233007641641939063047607840e38025019603a411ec77d0ab2077676b8ebd1d5a168c66641c7809208cc8268493014a040c70b85371be611dc0f9814b20b20c9c83193c103a209e483b81930076071c1f681dd04920a8c02f854b093d07460c9823303a242520f9cc1b16f6304c2d18c2482c33b642528ee08207040c76e8049020643040939225240e39047578ed71dbe191c27d93810b1249aa081c0492102040c28e8fa902c2059e1d183a51d71058602481030a3a3ea4912808502c2100c0b38ebd0a4a501c74f41678a3a3ea4912922304361584895875d26c21cc423890c1024e031c76185251d4a490c71b91950fa5058602481030a3a3ea47608525280e3a8a081c049244a420402490c1024e488c10d816102060e9476389231d99058686081272446086c76c89231dc1040e0249223043602142018e1308e2459a024c0ad0092000408181611b0a360c6c38d8108061404323847102b613743a0876f0f5e359a0b0c103015a000469480011a4e34ac201800102b634b420d873b0451040e0818407009200040b08bb1175e059c6c141618206101c024800102c22ecc5db8d8502cf0e4c30a41618206456c2858407015a01242498001014a15840b08d871a2235f46b382431ece17b42c1869f08de190c35c84f3060a0e420b0c5610206456c000907312f214dc28e841f02c215c42e2857282c300043ae87631f0a1cd411e915909863d9c6914049809202b60008d188093000469580490002349c0008d290206456c2858407080600042b08b9d1a3a348c5cd82430c12))) (q (q (ReplayFast.packedGroup 6 0x39620080a70242393471582210486108c056405185b60394028817503f644e4715417580a2039416d812124c606941de8401014e393471c8e0d044a09d2090d1391c3d014607282db0382098c0038bf51c8e4af42148051051e14c471e40518382001c16d80e51c8e3ea493d92bd17ea098c26380a51f8a359414981751c22056c51a89931472019465680c700a1039607282db0382029c1738121034a07ec11e82831c4a328c6fa847d0b4508f616d82e70242069401d823d014e086c11292611c86382c6fc847d0ba108f616d84c7014a0afc0ad8290834b0b6c71481a505b608f4133412185b60b9c05381c104c60294931814507c60b8c71a8be51c3614344b4859305020b2409086c5083e11b2090c145098e11bc23e84c11bee0ca40ba812085c70b6c93180e505c6029a173c0e505b6029c0038e5d1c5e32b448485a3051e388423e8e3d27b237fa072c2db0382001c91190c1067a03941478e3c81cb0b6c06384c7014a500407242db800208ae68c8d1d000208ac69541c18002070468e8001038234ac68c822b809234b20e0c22b014e070416d926305ba0b8e0fd8e25194615840fc86471c4d07ee053822103f602b216ec14521810b6e00382cb240e32b2165c0a7000e39741218909208e388435086cd0cee09520e0c007038238ba072c16f01ca23f20e0c22b014e44e471583a3028a430465280451c6a15848b781c0845708ac71480a70002347c0038e3d1c860ae410d82211c3a41340c99059007605040e481548457029c000822b1a56347411282b9814e4f7c26a86c8845708ac15c828f034b386c11980a7227238ac1d18e350ac200ec9119261194a06946fb42b9814e089414782b9057f385c121840103ce3e0c07280cf1c1d0ae60538225051e100426380a502b6079c7128291a09a05040b783f4851f100405380071cba38bc1128e1104eb056c0f3422b800e08ac70882679c1202b670b80a71212328405691390802029c04294011c1a4bac6f9422b814e08ac00081fb1a3a029c11581fb047a09660038e2e847b029c11581fb227238ac053822b03f638d42b0815b0746149411e80c7194a0906022900b22de38b40678df6847b029c11581fb1c6a35e471680a70a4a0e8c0ad84012016329490d8e371bee13fc13a41fb82b6100400081e71a5610040ad81e7000e397426380a503e632cc063921b02de23f20f9c1e9254a45dc35041e7848649ba0d7c0491cbd029e0038e5b0782079c84080cf00b607cc0538d09199e08f468240a783ce0f04067805b1cc238547338045014e079c0f981e90782033c312869d0d1206bc35086cd01ca029402d816f0a1a090c2e38255028a0de43a241f383ce0f04067805b21023ca46718eaf1cf207cc79241e79c66079c7298e671c2a090c1e080a71ece1a8436681fb196108f60248d0a83f743040a292651c81079e72981e71c6507ce952869f0e7e24b471b41e7814e07a41fe802b078244e47258f9507b61a144988a8f1f0a437c76e815b0fb9077600380011a4906f61558299020225c2024d42904860122053c0a71c45040e0e9828e81a3034422140a79c660f0401d80a5020608cc0c993c1014e143493081c90156055481590590a6a3fa4951827f02a60a4c1c6932e82ab14340c981fb0aae072c36e8799097902ae2cf85692581029e00380ab19fe3d6c82386a10d9a040c72083c11da20dfc12180a71e923d7402482551eaa079494c902a82070f0400392631cb5033e2b380cb880a259a055d4070781029e1e094071962029c29b8e4b000e396c28583db080e11fc10a855f1cce1af471940a79cc214dc725802d07b6029c0038f5b1e423d74823824300923b42053c3fd0782498c2868e150736056c1a28337071228e49be89411405012634f873f0d421dbc201864709fe056c9c690c88087191c006c4ff1651001e00680cf0086032c02480a7015618240038e3f020641749038cb88207010c06580cf001a182471f8007009224240818e8d27b23c4a081c0cf0196411c34e87090d121a843a186cd0d361d7c0858909048600340218387273e4c1c12a85110b6207ac2f787830f161d4c393874f241e14ac2f691bd055e11cc06c843a8157029c0218e60814f01248d49225001a033c0658155014e06f430481810206032c006860900924894121840303ba3d9c055934f0c8107762b086a1200e07ca0dec049244a142c20380cb048600346858cbb0a0219a424581dd0abe111467b804d1ece160c34f86430d724b0c0a892190639029e067804902aa142c0658243001a411c35086cd014e39a41c393df04aa086c0f281e903ce392c0de8445229a4a640ee908f1ce9079e8208e22837b06f42af86691c0106f61d180cb208e1a74384869b008a142c2038243080602142c187110c8611bc2768437237a394a053c0cf0196411c350876f02aa46a4007850b080e090c0068403014a182495787af0a7a190c91b818103e6029c2f085f30aaa1f140de846f09da10fc00b40a7801a032c0678243208e1a843b78403255e14f40f992370f5e158434f86b90d9a1a6c3af86a30a16010c042823d0a3a155c18185710c4e090412a81e704b217ac3c18753014e0ae41d283a70a81029e065824300924174053425981961584201800d0092021413388b3167a0964032849b031d099e15c84a1074a) (ReplayFast.packedGroup 6 0x4b8c3b386970d9e25b41288ba917564972036c23b1afe442434a86cd04a63aec1c38f4080b700e4839855700f5013600085611ba2344c88486950eca44b4971851d20e6378a025c0010096031c9038de1009a18f484f839b12b5013600083811bd9012e01a804f0182099420490532446481c9e78205238a01ec31e83950b1e315c87e830a809330ec9cb8ef8806700cc01ec0011b5900ce65680c520f2414c99f823b18ca319c8e28f09006a364c7d281e500fe03848aa40078002086c65680072446344c1138de8800f086c911907920a63e2413680070446089c63380e6800f086c9118f8904da414c83c8d93175608940738d768003029400380a7006602140008049009600f467e8b890a16101c12f804d043608941108ceb19b249040e8803b0a6e064c1588569249e111c21f810102e6119a026c085007a001c0258001006633f46658d03070e142c0538d010486158420193df03ce3e0c364815119e61da47ed403d8002001c72e80850092000401980a7000e2424026805b1e0e3be461c8c3b007a1bdc86c405b809a000400385371c8d013604280a7021614f40008033000e013491b8e58809b013400080071ca101360538085005a411c34e87090d121a6c37e8033000e0abc8de83db01b20ed41db85230e51012e0428049000200cc00392252102488c7ab8ecf1e8e086c1218f83070e3d62024c1dd00030124025811f0001012e0008407001e141c23f90372352456c02486f720f6040c14691511fea16ac25e84670be6172c2e7863700e201d4036855d028e041c9028f6f041e487a000c0330002349c024d1390096012471c80ad0a0e101c23f80a700fa1584042804d03f2190c276843f121244e4024814524c630cc077404d815a141c23f8407206e489489c804b0092339c5c180e48097012c024807d015a02140539139244a331c10482fd19dd012e1788049010a01f412180a700c2411c35086cd213244e43544049810a01f412180a70ac2100c056847f0a0e00cc2038049044a012c823810b03f2492c181869b0d421a74321875f0d9a1dbc38484ed0aea10dc1ac91bd0f4a1d5c907404b80fa01240258085014e089405692250486082466488f519a5012605680a7244a021403e85610806141c02680d30442242489a80490eba05040a28f8500b63d9c674404d815a029c203808500fa158423f850724c60134823810b03f21a7429e86430e1248dc2768437237a38ea026d263015a029c9128407010a01f4121856108fe141c052820919d201342c18643207a493427686c3088e050404b81e102da0db483140d3815a141c23f8407206e48940698b7d01ca3352069c0ad014e101c042807d0ac211fc283904703f21a7432182090e1213b40078103086e46f4778814501dd01f605680d3041201f2069c08502b6029c09080d3219e38949318e4280fb02b423f8407042a157c09080d3010a029c799814524c64b9c21e807d1e05056e056847f080e08542af92250242034c04280a719da051493192e7087a337403ec41f0c2e088403e412181a602b423f8507006644e43e7840718ba3cbc072c1450f8d034e056800701a6029c0428225015a11fc20382150abe039410481211d96437c84d4121815a029c0728209010a0894178837f207a0e6c361809715320f6c72a40e5814e021411280a7015a48945c8820919f2334423f8407042a157c28380330f9e1bdc83d8ff52266463c30b8cbd06ba15d2056c0331cc602b40428033014e100c2b091390a1a039471f814524c6430466d8cf104420122072d139015a021401980a701ca33c48408ebd05fa3cda072c04b0066384a025c0850096029a056c08501ca090c0538033015a38fc82386a10d9a1e6c84c80331db503960198e62815b021401980a7014a051493180ad18e231bc78891390a1a08840f48f4512d2433c2d285931e9e033c11a81990b6e3b64399816f146502b69318145010a00cc0538561208e042c484869b0a7a30fc61e875f0dfa44e42868efb12d200b42e983b8810b00cc7188be1010a2f8412c840708fe141c81b87d08127071c10a4085880e0964174903d041211fc283913321664b9c8c784ef04c2024c31d80e9088e3fbc2c985f308ce041c8fa855c80fb149498b916480a32ca47f68b268093029c29283a3010a465c20f85731f564592022c66b168100ce000822b015a0144022803324c60cdc7044033808a02b40538e1b1c6a158489c8e2b074600cc292807c808b039470b80e50092011405385610486160c3238e1881cb01240568051070e39ac1c380e524c60cda072c0a71212389a024c0ad00a2012465990c11c2e05141bf8e42809302b40538049194244e4840940102ce169a024c051015a012419b82dd196902b60038e5d1c5e06bc7084051800e02b47178007015a39740008d2500a210040728cad2446384410d827481cb001c0538e5d00023494165904712121a8471086cd27be413411283331c7902b6000822b00a202b4931839a815b44e405380e5015a389470d81211946168c23e82b91bea089417f41219c4a488c10d82b8815b039402880a7024238d411080ad03e632cc911927121810486053852507461584090803300fb031c7048ca502b60902019c0a71af238b403e85610a4a15cc019875d07b64b2c65294011bed048605382210571)) (q (ReplayFast.packedGroup 6 0x3de65880e5036235e4064931d0a7a05bc2168ca9074605741ff8ca50106124c20f8561044e17ec4b680f723aa409c29186950d1a1a4c11d83df0ede1b840e786b91eda1c342bf81510ef2191c26484250c5906c607281b118f507060038137194106c60038ca5083e3284658822721ca06c20dac297266624e20d8c08f1cca16cc68141af811e338c682858d1a1506b61b6811b02e1023e047816e835723cc4a9833b12e9023e65883af011d06960b49292812f064c02b81f5048a078a047ccb11942039404782430192025c81e90e5038d023e65880831942101c652808f000e4394934850b229e343467d868d262211bc23b8c9f02ca09cc054914b0caa035e09280192069023e284840708fe024c65883350abe329404786950eca15d430b91330832003c81b80d6811f328465891cb193e3284934808f000e049c28480d922fe06d413941918cb626ca0c4c42d195106062088b4082eb0ffc1144173965210444ae416f81ca31ea09ec409042903be9658c9e81cb329407780c301ca3eb465140e581de49640038cb101ca04f465480e5194232cc89a8763196a417439a90a5193d039665380d908120884650816f1952104c27c8629027203920b7c0d91942149420491a9082613e41848471195d05760188029195105561139005204d054e9d3913503c2485c052414187461a4437f868d0052020c1fd934d214d048632e82370e8e140a08bc5c30c7104360d5878a8217386409a8d2c82030f6c97d4009801219ac3328a8c81df099c002826481cb0c441f282ee81b7192c63d40cf884e41da063d0af229609ca055c0c32485014632a816b00a1029e204858a814711c4988841a80fb020c09b91b90d2e1eca03ac2270ac2020c01480db1eed019e1b9810480a30dcc05e402b8a9e1e42003c0071a010026538865d14dd00162b0803b03f60144024822103e600ac0f487c3014e44b405192f10eba1d843b187670ed21a2435d87350d9e06b400281b104ae00240c8838506fa019c0c480f300fa0a1436880750db5029e28e85251f52059a051c1e9005608848b8912c80fb12b4253928707c21b449a186da80a301240fd803b0926158402880a3034a04e4314837f044a40940ae807c814707ec01d80a303023eb2051c1fb014600ea028c05103f600ec82e81670ac20e8c107804d010e18848528501070e0e84392873707fe0fec0a8874304560774338850b088a4c9a028c05105e214dc13a81fb007614dc7d4851d257a107c0f3812d021a029a028c0510a6e0742051c225027209aa028c0510a6e0692028c03b03f6124c09c862906fe089408b81b2807700f402880cf018e05140a0850d033208f401d8233032603940554051819e03bc028821b014600ec0cc40efa272033c82681c080a3033c028904d03a10146028904d019e02b2028c50d019e41340d7817501de01440d280a7256e08ec08040518a1a0dfc17880a707361b0c31180a700fa13fc3238050820325a42b4910a81df0e8c2b086cb0d921d7c9818617087a18c403e932b03cd02ae0e480ab02aa40ac0e18535254609fc0a982950526092499740e5807608cc08040cf819e00f489c8166819f042c1d180c70ac204840b9816f219e4b8c072875d0412033c31780ee83e7031c06c4121818e03640248561044207a497187670d9e095c1c3804c821715840038259044207a497187670d9e047c970816c818f481c0fc8fa90a3a4af420f90c1024e488c10d80c700c21584090804b1c5218a42bb87630e6a12ac256847708e213e40f9871f021504860fc806102424024003412183f20b7490392bd083e430409381210de611c491280ee83f3481c17192252446086c2b081fb045640940fc42e385c6059c292940703310b8e0638061000e1e5c1fb90c102824894911821b21020774115820f074a11f4043916685bb3ea428e92bd083e01848049225000e43040939223043644b43b1873521c208aa0cfd41b033d0b6e1ff84710c42191c26c873d20961d7c9ad89328597173437242bf88222cf215cc22125e10a46872804c851f089c02442838e724b3a05bcb07090a0b948189077060e02dc3a8410183260a1c4a2810105a64182000c00126f109d6000832084db0004687426780023262132c0011935098e0008de884b300046ed42438002324a120c0011b6108f60008bbc845700046d7420f8002367a0fdc0011b4107e60008da683e700046dc41e7800236da0f0c0011bc107760008daa83a300046e541c7800232520e0c0011b9d06be0008bc0834b00046e641998002368a0bac001178505ce0008c9082df00046df416d800237b20b3c0011b51056e0008db2825f00046f541218002370208fc0011b89042e0008ddc81df00046e340e78002325a072c0011b8503660008c8e81a700046eb40c180023752056c0011b79029e0008dd8814b00046e8409780023272042c0011bc501f60008dd280eb00045ea4071965a2c4c1d98b1880db18648f7405b844e04ba026c0011b69012e00393e3009300046d24033944e050c1cd83371651001e7178cad0066001c024933f0002012401b8561280e344c0fe85371bc600c48ee90270d2a1d94896851d205a0c4a024c04b009a414c11d824500b601246ad8031011a1a5436682531d3a0e1c786405b809e1024062805b20a608ec9e7856100da) (ReplayFast.packedGroup 6 0x1b2434787690122366c89b8d9c81b710c4234914880eb0eec8398007140601d4507845f131a01942ad89ce80eb280c50583bb1e623ea483980070762036c07289fb00ea04348d740e5800216c450180070762036c4fd91af0f161d3c38783dd078603944c6941b08a6117450391c3078e067c50689cf0a92069c287852a81cb46bc3c286d3056e16c407a827103520bc411c89e281b7036c501407594060eec7989073000e01d44fd80db81ca066c06d407580021024839800714160eec21684311e623ea41d882b701ee263407388ed141a149c2088a090dca284433385051c6e354403a8ee081ef0004204842d086211748e18a09033e1b944e78a11034e199c75240e79406001c0328551139d03966b282c91f8a0eea01cc0010072013c06289792386117403c40db931a01944e740d79d4e23a46a2409380021024284847f0125034e75f83db1d9101b60368000819303f400040c788ae0002060c297224902b6000848b02ca452c06b8fb8814b00a4141408f895a408c2b840878002142c0634085800201540af80b880070ffc001905e80fb0f3c966810880e707a471340538002030c8d4404d936a26cc32f89a880970004857939d0df1012677182b4807f0004a018001001e0cd4207847f0a1240dc2b585691fea42cc01ec1470077000423f840f0a1240dc00783350ad615a426581d30c6900be1138072800b1d340bb8183030a061c4c94001800200f400280db04da09040fd829100910016000803d045600bc0b3815b04820ffc002856103f601f4136402f8456000401e802f011e014c0ee402f807600bc043826c805f107c29b81fb000200f400083a5007e00bc141403f8106029406980c1015a4c542ec403b800225e4047812f07764af480b851d04da00fc05293ad04c5000601d815b0002003c28683bd227210b40de826d07761474299852d217a12f430b8199276a090201dd009000307ec0b3824100021434025822b007609b4002815a8077001c016804901123ddc064868d0d2248ac38286890dfe077415790a707b60fe4078841f073246ea000c00103ba420413680310092090481c86950ede012c115804d0b1a0394107400184820f0c024850d009608ac249815b007615841368031044e40e481386950d1a1a4c30b874322461ae40268085041e4d0400040e5809608ac91890fb0a7a157c0ad804d07fe47ca042c4ff070e191c0c7867301e217a4235846d08321134151838b0cb22ca2025c4070a1211fc81b80850096003c1aa404b82ce012c13680dba44a0212025c15b080e036c003800f0062142423f90370926012c1208561044e159481340db80c20216047815b010a46a43158263000a032206cc56102a90216120815b000a0324136850b011e001c81e828b04b2021408f8f77044e1a540b687650d9a0e1c129823b02a5023e0268241010e09b4147815b048218842b08007010e0674136408782b60014120400781b2039463d80db010e001c0738ca9074605746588083011e32cc6528caf044e4c5487340e79962021c0038ca501b603dc11380e7230633741dd85e70a3a1a543b290db1a1903de11380e70776405c28e8027225e44b206dc1c1010f036c07b8409011e0394650808709f2029c19b839b02f2055c6448c7f19163234640872f0c8e1db20abc179195205740ab8ced1a123394686858d045e327c2af875082af05cc6718e2902ae38da0b9c33709f2039c11191dd0d2a1d940c48d0b0c8e05ca0c4c4f9225a421c1d9874b129d05e604780e5190e341471f8d071cca05740abc561045d021e06d80f701ce023c0728087027a12fc25e81270c2e055c6438d0519c2016c683415781ce12f430b84bf024e15ac2af8ca1011e0cdc1cd865302ae05740bc8ced1a1208bc68641799942010c685805b1c6d055e0728c8b00863232043cca101b60e6c1f580f71952121464f81890906023c32980db066e021c23783f301ca06bc0ab81b1205e02c419b83a301ce039451f8179148613fc268851d191a343418691668363120c240848521e203ac7cc82a31eda113451f8a43099a28f20d7c08f01ca321c6708e3f1cca341c094862300b5036e28680f71952102407380e5036246343a881c31966328464f80db035d070e0478cae8363023c6578143193e049c07b8ca9196606be0728c7b035e158465841af87464caca09418981ca06bc64440f781ee32c20b7c4811dea34bc84b40f782de03dc0478ca5195e327c65091cb0d261ae49a28cb481ef1024077c48527f6050c3ea40e781b203dc0b781c302ba329465890390d1a039c6598561031203ba07bc16f038605746528cb1036240e434680e70106023c5c58b8d1a0e4c44217842708de03da0c4c1b108121d44286842f084e003c0de907681ef41dc09e40e783620624652816f1942039c67b8cf90ac2023c67a83ff044e2e1c5c28083083e0e8c4b685fb0d2a1a34291851f0d9a1dbc0e786e108f21c5467d87590c8e4adc2bf823f2419039e65081b101ee062404780e7194a05bc682822723de106498e8d07171a2e2c20f81f112da336c34a87650d9a15142a38e65274e4adc71f823b2752184a07bc0f704ca01640b78ca51a12089c5c88b93080a06c498e91ef0832070c654896d0d2a1a4c36686b90a8a343427f858d0636327c0938751089e45420e1c42d0361)))) (q (q (ReplayFast.packedGroup 6 0x74c85e850d085a18ac077860d0faa12f42aa8557028e0cec7da41d38072001c02f8119014e07a40e7821f03a20e1c1d485e722ee1a520e8cf771f424b820e7c10d039e34940e8810d0c56349a0e8c10d1a5a017c27f84c7039e046401c8007014e07a408680211a4a1434216860d1a56155c36a41cf821a34b408c8039000e029c0f4810d0042017c28e82b91a51029e08685371a3607440e780a7023214dc02f8039000e008428e812121ca3ddc01786930d724d1478580ef1ced074629b8e26839f029c08c810d0a6e00e400380210a3a073c6b1802f1e29073e08685371a360464053805f001e0084299852d0a6e00e4003851d21ca089c7bb86950eca15cc2af813d075a3882053c5371c450006053800080a3014400041c986de000204bc097000105be0b78000827b04f400041a5834a000205bc0b70001071e9228000815702ac00041c38de200020e0c679000106f61c18000836b192400041b18c2600020d7c5bf000106b61ec8000835310cc00041a7a0ae00020cfc1ef0001066e139800083333f540004191942600020c7c27b0001038e071800083134c740004187a79e00020c2d04f0001060e893800082f347bc0004177a29e00020b9d0bf000105b67b6800082d740d40004169a4b200020b3d1c3000105968d6800082c7495c00041618f5a00020afc6f9000102ee05d800082bb058c00040bf817e000202bc0570001015602a800082b7091400040b5816a00020abc247000103160628000809f013c00040bd817a000205cc0b9000105567bf800082a70594000413982d60002099c169000102be0578000816302c400040b381660002061c0c3000104be206800082431024000405980b2000208cc1191c6d047e7768d711e4608b409b8538823338d4719810d1a3a00042b080210a3a14dc086811902362f84299852d0812047c34a876526a615cc30b822d185e42f410a856b0995047e8ce8e1a823735ac79093ad1dcd0466010805f0072001c28e81190052462434a8765273e38ca08ccd1d021b0004010805f0072001c0618fa71f664af48e1855724e2117411a80e7866e028e46f894d00ca242a047d05b1ad1017e000805f018600e4003810d1a31017e0008039000e043401084090a6e14cc2ab854b263a017c69f8d411a8e35346a78d5103d249648d486e51a92352c310882b0145017e00091c3081200842aa85370072155c2998007257a12dc08c91a90b16017c7558e9d01ce3b5202fc0010a6e1024010851d238613e495e841f1f66049c8d4858b1f4e00e42ab8007011e3abc7508edd1dae017c76f408f843605842b0808f046a4fe208cc4b50dc9043601480210a3a14dc0868e951d5e08b404686950eca15cc2b08eb0821b3854010851d005e385a02fc1e900bd042610d834f009101360268109137619ac4d641098cba19944d540fd936a064438c40f59a5e000206dc39b05ee04ca052c2d70c7d0246000805703ae3dfa040cd6b1c5204e46a04075852a2aaa033c00106ea019c05e40739ab23bfc74d85b31e01008600080a5077610a421883bf00223e34798800f20e6102420881bd20ee4524010819f0aa2405498e910500ea438c05f825f03ae06d4100402180020eec7c683bf002600440529073082206f4040842d081210c43728fa9012205240079149085241dc07a841f1e62001c010845300ea02fc123874902b238dc06d84c700e603964ed89d3131627644de817f0241036e2488e650c1e240c10b821b01f901d600080b101da139c0d68218804300041dd8f8d077e004c00880a520e610440de80810aba10b420484310dca3ea40488149001e4524214907701ea3cc400391ef08d6506c2a4859f284a131c06d80bf05e608642748239063e056403a8e3700e6276c4eb802113b1036e00080b10c650206000800f086210a483b840908a2117c2fa82c321c6183c0409096812300041dd9073014a10440de8409001e4524218842920ee03d4216841f077e009c00880131f1a3cc47d4800701b619a4086810908a2000400790770cd2123c204810d048e195c084823b0a7a104417d85510dca11341c580951c6e3994048821b1546046407241098002091c058823b0a7a104400784090aa2153c23586591f261b9404a8e651386024410d8118812b12a404a86670cc219b459b4095812a19943358b6c812b2ccc32e8b348123024407e84a90212199c32e866b1669024604a80911c6d043600091c9017d042627d84ff1d563b4c6a4805b1da103f671b8e6503d23a9478685b31ac503d600083bb085a3ea413e81df024e41cc0528411037a10a421883bf0022004c7c6800f0812036c072c00101ca02fc07a909681ef0d2c959834c81eb183c08d93710b55039600080b123d9029600083bb085a10c47988fa920e6001c20491c32352116c05386e5014a03d400091a908120efc00880b91efe0eec798800f20e615440eb82010532036c06040a5800210248d491c3014e0eec22d83bf00223dfc11d842d0862107c7988fa920e6001c37280fd01ee029409181590b0e03942ae40a59c6e39940528f0d1f1207a490e40fd9c3200048d480a71c12001c091858709a607a470340f7a6da04dc9e58e2e81eb347468d8d2d01cf07a426940e5800217941dd842d077e00447d4800f0812052420880b9022a4522048c2510d96) (q (ReplayFast.packedGroup 6 0x1640538003018614341d88be10c6a25a40d880f3268250ec074804102da009407a820d059e181c09e4033814e07f400180c300d205e421b8017000a04842c584410312032c28683a31c122f846b68d7107fe13fc323856109b634cc3a88033024e046201dc78115ed00c632e8b0c800b11fc2838053008e001401e84c0800b141c0b4804708fe04f40498103001e00840298175034a07f430b803100761b0c0f190b30232146428a845308a2157406a8005249a02bc09c8025039a0102002c71703da001201dc03b00a6051a018c47f027a157c0fe8053004234640d1803f1d7e035c81340178042042c077850d001e0e8c0fe80171c1200fc68c808311d205f434a868d0eca3b7c6158e651dc21584018930307fe1b8499583db0c2e11bc6f98ecd097a04f49c3835282173b0c00bc017016f008472740178a1a05a40618017024e003c0fe8223021639144b485a50b2604a405b8e048253005c094818e802f005c734402b8a1a00aa00bce370242005c3a8855f03fa1434007802d0446063c113901f0c2e0d5c5a64017802e063e0778d2c802f003c8dc868d1c0a301c735856100b6448c30b8e6508fe040c899842f002d03ae07580be82b715140c440c9854e0aa414a82a102b60322075c21501d640ba018c18f006108de178800301f204c416883310672235c47088dd11c607a49b442339ffa051c18084d71c8907f628681fc825723a409541fb818a07ec03f41f786ee06420cdce45066e16340218e7e832b07dc0fd82ac81b30104012408991ca238432d88e2806302242868031007e07f2018ced71d5a23a4610850d0062020c00781211db24bec2b08e9f218602ec28e903b23aa409c06c868d083e185c1f9846f26223b1c0ca8189217a153c732858b0bae025413c839a831f05f4346850d0062020c1d180d907fe44c2098c18f0739047e257809481f3063c08f40cd84d20d0c108407d8c4213ec23883a307fe473c32385611176461201fc50b1a3200fc023c19b0916054c09082bb229642440b5403f82ee3824474803f02fa1a543b28021008e01ae1ed80d300fa3b12023ce0911d2475484285bd007e05f434886890d1a1c1426380471da63b1403592cc808f382447491d5083e42146f9817d0d221a2434687050d561a543b2813108ee011c764807d9d964d8476640479c12011c1578f9101e203340f5846501f210dc03e86a48457015c0ad81548453065c0e7422385560a6453b8970841f0e2c104c2cf14ed080605189170cbe198c48a891303ff098408b40078242013c0628061006e001c05c41fd818a059a0bfc9bd131605fc4e941b7858e06dc03c41f9954a2a843308a9c817700dc06281f900f50186090804f018a02ea003c07b053e001a020c061008101e60308200800f01e4003407b80f6001a03bc077000d01fe03f800683f707fc00341f783ee001a0fcc1fd000d03fe07f8006806b00d400340c5818a001a01bc037000d013e027800683eb10444b140e5920603920f9c0cb07a907c63ba806883df13ec16d41e7801e132a05bc143016d070e0e1814e83c7101c35341e180b24c22097c12f0945005e20380168343101c0d041dd8d023852028c0510b1502962f080a483a7101c96140ad815a3fb20d2c4070349073e02b81e280f3013c03c407b809e01ea03bc04f00ed02a620380a882eb101c81b416582a641aa09dc0c3013d04d603a838b02c504ae6a08d4d044234fa08fc2cd07390476704918b0d261cd4346873b0d2a1d9409b806902f211242208177031215142a3843701962f8408e937b1e4a4e9c35f8e2903623ba208ecf29285a3c9a08cc51722a1033e2618e2e810301a40bc8441024e000c06180cb17c238a4040812b026a14348a890fb1a65000e034818900da000c82e922b0aa2031c1cd80e71c11000e06780691af238dc0868e2f00d205dc00184c31c11000e034816102a2000c718410d814e3ac47948eed0a4a047a001ce37000605d4310811d0e7a4e847574081810238a409d81351d5503b61cd8122819f01a46bc8be102ca056c0b0817901da4d5c0658441036218f47d680ce81e7025471b40cf80d235e42fe861e80a302a40284069814e38b41ed8069024238dc8d48e351c62191c033896480d74dbc157406980d601a406180a71c5a2f7c5f18e091c5e38cc1ed80470986462c33d87931e321a343488693083e108438286890e6a033c1578e3101e2142c2328e37086e4d1c1f083ca819f462c34987350d1a020c3bb929e80d7030c68e40699c5a3824053802d07b6011c08686870e0e01a403580f303ca011c05383db0926030c68e8bdf0a1a033c6fb871b23e21e4c78c868d083e14742de86ab023211fc71883f925964b241e585130c0215ba08cc0c31a3a029c25f84bd028e0d0c1a081c51c6619ec70d40cf8a1a2f94053812117c212143a881190e061a5c8dc8127098212fc2e680ce823304843a8855f090a1434053808317be0f6c24983a323f2096c48785bd0d1a046439492cd1c6904662de804707f20f341e586e10a2211ec2b7410d814e0f6c70480c30d1e34748f893e51bed03be0618168814f0084715405f87fe459a01cc18309e100260048486804300e400380210a3a04640e7805f1cd200bc735405f804200e4003805f0232029c0e7821f03d20484007810d0a6614b41c381d117f6) (ReplayFast.packedGroup 6 0x8ac006821b0066003c46d808104ee18e203dc005001a086c1c38033034e048406d88db0292077c47680f910723fcc0e24007801a001c00188e9044e01ec00283a880f7001431e8005000e000c03d91b90d2a1b34006821b11d20e1c01988db010e418c31c823b0b96173c9b5825480f7001400680070006089c010807b1e7d021e197832311d901ee0068007000623a41c382270066185c28081370b5e11c403d821b034e005c001407b80423d0a003c033001e02040034033800a003410d8121045600cc09d80a1002200d40bd863d0172061c001805320ba4d7c060807900f638541108e0680f7000c1c380a28067001430b800d004201ec0198003044e23a41c3804910663e2404381370a0205442d781ab02c211c428581f0810f001400688e9004220cc7c4801d8f7604dc00e403380f6048402780b9006605440488087001a38cc1168e1a810f0014006821f11d24db41c391b911da1a4c0a486b9010e4ba41f48f0681230034010883280f7003468e8d1b044234a2035c5210989011e19c839a806704c407c82cf00fd00ae090804f01720184007802100fe03fc2cd863e801b00340908067008e00cc0908123026203e4167807f0066011c090812301f2134c09882cf00f600ac25c8065046e2392023c005006600ac03d82350242178402885f5008e024c01e832b029201ac0ae815706ed01ae0028121046a0524042800f04560ab2023c00d0242019c0028121005601ec11a81df010a01442f08033001e011c230806b009e01fc0c3819480d70014090802b00f608d40ef8085024e17d402885e10066003c0358091036e05cc156834906d602f2035c005000604840288033008e11540bc8461004200ac03d8235060a028c1c38d1902fa1a543b2806b12c6197c4b2409382420034033405185a204c2006c005006600ac03d82350242142c006815f03be024c479813105a20d6a019c005005601ec11a8339068600cc285815f03be23b447986650cda23ec3f888f6806700140908261005601ec11a833900a2045c0408343001e138c1bd81df010a02bc0198060815f001409082610c72164c16581171fe600142ca833f0672003c090822b046202bc02c8189018e061c097855105b102be2a4855d00f202bc14b933680f7001431e812100f60354029806681ab001403d839b024209f40a780670127142c270407b800a0e6c03d827d029e00f203dc39b012603b42ad807b0a9e059c230818901ce03540fa83db1c1d0356002839f1d6a427476840c98122071c03c40938736024c09140af81c60b4c53b409380421b5c1cd855b00f6011c23080a280f700d403d4081800a163c2cc863880a349f424b80bc8097012c0288b510cbe2d3a028c6650cd62d62025cb19162e197458a4047808e25744ad865d12a5011e02389870cd625da023c65f0cca25d201ec8fb11da197c47c403381ea03fc0fd402d87360e2c09f943a8057009c494802d123619943318921124a156c230802a805b048409880f9059e00ae46c8905123a019403f40278242014200bc005080e012c0a480db11da0bc409880f9058a0b4447388eb1fba23da006c1c3000b1434002800103fa088c00680270312003c0908005002e1e844b4826106a218ec015835e802f009c006802d002e062409080050b4a41ec015811f0f2100b60c4800f024200141cd838b058225a42d2859320f61134015846b1f260b3c1b1816e801b00341cd802c801b00340138189001e048400281fd028600b41c592712876113404085e105a204d427a801b017d00b600680270312001400b81fd044600ac3c884bb012900ae00785550be6441483b90bd0279003609380270b3a10542d085a50902109c0f3861706a20cec178814506820d0c1978189002e00340158647005a0014019805b1cc100ce0028d268057005c01680330c8a385c1c384ff16462bec58a8ae90bfe17043758787051246bc59085551649003601580331c2e00b400b8387001900ce0028e628057005c0fe802d00420014019838700562c4c01e805b1b020f6c6c5403d800a07f43418e4a806707f401680211a3223a402d80d3154d00ae016803d002d009e00285e5004e16842d285a90902109c0f384bf06a2050c09080c90a9211040bc4027806617940168005002e07f4007854b0a9e04640908021027a05a42a887510906030c04980950c2e12bc015805926aa07cc2d580eb0b9e16b411d8f99015e086c9028027008e0e043cd86cb0d1e1d7c3768d19260636147fd8a04808f00b400b81fd008e3ddc81386950ac21b3495b8eb6815f005c04a8021005a00149c18301009238fc0238233033615e474b40938a9e003c2f2800503fa0e6c1c5896902b61134040c20908d500ce00b8033027a12cc258854f012a11b41cd9271033e3e4a019c5e507e6145c2b581e7078a17941f985170ad6079c093856b0c760fb4159855f0b86185c016800503fa05a401580c308da03c42d68033008e00a48144047800a38fc00b839b005a35ec68c803d870e010a019c02d002e07f41c08225033a34642ba87630ece1ae436781b4805b001400b81fd014e38240018069005a048428681890b16153c2a58545007a0e6c19b8e290102025415993fd140a12cc2d6813d0066157c117403d83fa01a40c4854500ba153c00281210b1605e422084490196))) (q (q (ReplayFast.packedGroup 6 0x40f2800b1a3223a4762806f1d75001e090800100b200c4006858b02d6001a018c5530311002e00180c500d20e1c0058019800600042088b0d1622199c2ad8b0e8017008400180c500d200040f280c300160064016c22703a1002e002800a804b034c011813700330014012400b8f3a35fa004c2a10321000600180c500160024016800d0bc604840008177015200c409e82bb03420ac4149816b087e006400880330b26041c4c08a7708d900ce007907e80630024005800d005a00040548eeb024213a427280bf08d60154003829314ed00b6285800b00120004006c00308220252005c00b005600340bb8068801b000c006802b08220024016812106d2001a005c003018600340158009261e00c40348e0902da08ec01981271c6a029c1d18e09001614047188037023a35ba005c005014e35ac7908f1f237246fc005403b9dce3c84292811a806f18842b0864707fe002c23888d3264100ce00280030186033c0ac4031a61e000c006802b00121044016c06b006200b40328033006e26ec33389b8806f197433089b68067083c0154031805607a40f5800308220e6c178838b0a5214bc03280fd059e022c7c984f506c6133c1258033006200ec5b1403396c21e0457a403187360bc432d85f915e62ab458285bb04de49c43688a230dce0b7a015c0c50005003600180b100c2000c208800c8047360c1ed8d8c802f04dc087400d9fe20b3c1628009001a005c032802b06ce000c0598023005b00b432e8667169100b65a38661169500ae7f882c5059e005c0328b3f1fe20b14167801700ca000c15f8ff1058a0b3c00b80650006196c0c08367000602cc0114017800602c400b89b3133a26944d881bb0cb6265c3c489b4802f0d9c00180b30162005c4db86611376008e04d82ba802f000c32e8667134226e44d3878903762662006c00900d600141b38ff1059e0e2c010800d02a6195c1e8846c801b11ac27581708013009c007802b00120b444f780231fe213d41b184f120d21bdc0064009805a00ac013800f02421bdc00480071dd6452c0b5906900360864158800d88a211642334009804e000c0628009001a005c278402d8056009c00180c5001e04842f08139000e00240068065009a0b5c2a7803e8057000c0198023004e030c062800f004204842f0865900120034032804d05ae116422f855502f2012c03481e9006e153c2f99105005a0e1c0188417005600fc0cc819101be0104143820b26a20a04002834704ba0534a18403f8162038411482ac805719640018239007e02c4070817105ca00aa01fc1990322015406f820301b100de01986590be6001400180c5004e00cc0118009001a0194026845902f201a416b855508be030c00781210bc2153c8828097055a015407080bf006e236c2d580d1091a077c0a489c3007e28141ed83871d8d00fe0028003018600847258f3d1d7a43946c04037800a4ae40dc827d2546081417c4033804e000c062800f0242178415182a1052615542c5854f0be600dc01e839b006500f60c9823102c500de0028003018a0624034910502ae0a4c01380c3001e04842f080371fe20d8c05f801900364d441088219212e086c93883f3008a077c07281e91c0e006400180c500d200f401f404585260a8c53b403f800a000c0628069004e030c01081df02fe07a470f807307b600fa01ec005004e000c06180c50042107c20e845903be05fc0f48e1f007a00fe06e8a190cba285201ec0650766264201bc003018a0a4c151802700670024006806514ee0132018cb1b163a197458f402d800a000c062802101a63a7474c8ea300fa3a7a015c00500563c2c74e80431e0d00ae01584fb0a023a7a015cb2716462b0c5948afb164216e430d8754804f104400140259e920f6c79f401780ca1164026400d801a2c440188b12801b003459f86651695003632f8044800f04140548654800700140068007006e086c09080170276028400880350172000c029802d004a04fc08981dd043a0cdc4ad839f061e3bca012c005001a00dc10d80170142048409d80110172014c01680350006061c013822b01824d7c03c8086803b00147c48137025a34ec1108d30802f001400680370092007403d821b000e04840a481df0056005c027818701ee452c0124017801a000c01f8387002d00ae003812100ce00964fb80510079007603d822b001a086c01b81210092061417281c902ae019c00e821707e6009484880b8804b003401b804905ca086c115807b030a055c09081c900ce001c07b801d004202d40888085004a0104015401d800a003401b80070242006c00a80b902a20214019813100a20b3c03b800302563e2400e84d303d2346a019c00d000e00dc08483e30065021604280f902120b1c1c7858f050101ee048803780f6003410d8007024200dc0138123026203e429d403780f6003410d8037032625ea01bc12100a2004401b81550172003c1158027014a0014001800d0242156c043c0a3049e080203dc007004e01ec2aa812280f7048403d80f90242003410d9061058a04c203dc027000e00dc0df807b05a20b3c26984b900ca022203dc121026100ce0918007800e003410d803300f6069c68c407b801e003410d822b0066064c0438007034e01ec68e4087800a0a8c152829302c618f203dc00500f618f40028121010a) (ReplayFast.packedGroup 6 0x3c01480c320ba01b200bc01b003e005c00e8021818601b482e81b2802f05dc00d801f1eee04dc34a86cd006208ec0b68151004213f400b4005800a028a007c00f036100e609081a8806f04840714021800a0632000c02100023b0a01ac0011cd500ce002818a80630014129402f80023b32016c0011b2100ae0008e56805300046b140278002389a012c1210171008e01080011b0d007e0008e68803b00046964005800a000400e80190746002c71b83371a5a397c0618053046a02ac7328e271cd211c411085251cd61ef402f401d800200640058e370036471c34a8765003a39a405d8e6b226a389a00ec0190016007400d91c7026e00047328e371cd239ac0bb805b0ac2050472b401d800a000400c800b1cbe000404183a3238e39a434693151cd5006e00080051cbd006600080b6802f0004732401580023a92009c0c5006a480a006c0011c6d002e0008e18801300047704007800a031401a809d0296031402781210172018401a809f013a081c08a821480073914000c005000218f40038231000a001c00080030b9e002a001c005001a00240038001000646cc46d8193022e072c0098017004e0054868910105ca0fcc0588124802f00047f6816b1f71003600280070002172c005c8db0c7100260028037000202042ca8007001e01d41c581b0800f000c06280050006001c010800125da048437285c30aba0b2c0138595005e002c061800f0012185c00c800d003600a400b812b005600742a3801f035a008c15e84fb0abe409c76b401d800a00042ca8790802f0014003802f0012006c0008027001a006409086e50b860b2c2ca800b0f22001401480030042000497681210dca170c2ae80270b2a030c007861700b2151c00e809903d2007c0b681ad02a20af400b855f1f12409c784401f82f2112407a401d824200ca00dc0050002009c006801902421b942e182cb0b2a000c00580c3001e346400d879108c6112402e81e900b20ab404c83670061003600280030186029c704810d001a140408e8d6f00fa35b200cc0050006008400092ed02421b942e1855d0596009c01b80c3052a15240bc843708da03c41678019014e3824086800d0a0204742a1802d1add006600180c30002185c00c8d19025640ec34a87651c2e4c0c70a4019800a000409086e50b860b2c01092ed070e02640f48019003600745658f0a803b0e1c00086170086016c787401b800a000c06180211aae357c6ad8d5d00fa358200cc0050006030c010830526da165c03886471ab900560028003018605240ef87b8801300140108001000e002c00492ed02ee00dc14a85490bed002e040800080130014203800103fe0004004832d06860594023821b0006030c0078021080e00bc0038015003203d40fb82190306157c0e784110f72151c034800b070e026400d8b0d0a9a03ea00dc06903d2000430b802500c6409c6ab83db011d0056004800f080e006c0cb8183040602fa004c005001e00840178007000200249768019003a00dc2ae8015003e041c0ed81c1055900de002861100010076002840703fe0002004c02f000e002400cc0050266000400e8019022d0076002802100024bb4007850b000a101c0998055017e0a9c00080390dca112c2ae85931edd006624481d28013001400e80010012431c08b4009800a0074010800125da16540078407000e000c2ae8411051a1b94165859302ee00642a48f6f00110076002800f080e00bc00382f10002157c30286e5022e058c09a80f50422173c02b81bd039e0cbc00180c30a8e104403487b900160e1c04c801d152207a43c08aa080673fc4018c4f5017d00be000860322963bac8348005000600047f68fb905460a6c149816b0186016403486031dd607b40568007005e0d0c2ca87f1062a29dc0ef824d09f211b2017c0011f720a847f6816b0bc60a8c14d82930036058a003c001000e3fb47dc816b05420a4c03c804e805b07bc6b6400d800a00ec0534007800e0b54169800c805700147688ebb1d3a3b4c292802e804705b40a88179086e005c474808d0d1a1cec0118edd26f63b5a011c8e9011a1a3439d86950eca000430b9361121a06bc0f0400d800a0004001812108220b2c236400783ca00ac003807903aa07640eb800c8033118c2738790801b001415482a1053a04840c8800300420004066800d04360cb42ca92ed212e08642e685c30abe062403484110f7200641c3800b02a61e4200cc003082201a406180210002185c12b86cb0ebe15d4725802500e21534586400d800a000415482a1053a04840c880cd0006030c9148213265e157c08b818900d210443dc800b070e00740fc400b800a000c06180210002185c68c88e90346409c1704007859a01d403c802a8003001c160807507360004166838b127e00ac01e8078800f006400180c5000e01a40068387001614043d34019805a000c062800700d200341c380c30042008c00c402d800603140038069001a002c00081e5005a462c348868900624cf47294031800603140038069001a00040f2802d0042392a006c00b0006031400380690186008400081e51a3223a481d86910d12003475c8f910042000c06280c31a3201a4474903b0d2a1d94760936101a500360038003018a030c68c806911d200040f2806f1c1d002e0028003018a001c03480c30042)) (q (ReplayFast.packedGroup 3 0x240068fa3001d000e006821f0016000c00781371fae00ca003c0010026001a007d1dd0031000e0a88002801308ec004400380060014012400980020182002c0010189000e02780018032000c015800f002e000c034801f000200a401190cf00590006000800300d2006c00f80c3036608d482e80530276004401c8297006e0e2c06480048003000400b800300d2007c01780150202002200bc003002e0064015800f801e00d200bc1c70039003e0018069003e3ddc34a8765003615840a091d080070034005801b003e008400f80030d6e1a3c7bb801c8007005c00f8221044a089c02e815b02f2110422480cb0006) (ReplayFast.packedGroup 0 0xc01380010175000e003801d000a000400d800d043e000c078807f03ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26914 : (runProg 6 (evenMask 217) (s26914,get4 s26914 0) p26914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h56 h74 h80 h85 h102 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4179,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u88 88),Z5136,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1973 37),(R (R (R Z6229 u10 10) u74 74) u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z3123 57),(R (R (R Z7185 u10 10) u74 74) u118 118),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z193 u100 100),Z4544,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1357 u74 74),Z5402,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2307 101),Z6720,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3339,Z7356,Z3339,Z3339⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4781 u8 8),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1508,Z5662,Z1508,Z1508⟩,⟨Z2451,(R Z6872 u119 119),Z2451,Z2451⟩,⟨Z3639,Z7534,Z3639,Z3639⟩⟩,⟨⟨Z787,(R Z4896 u8 8),Z787,Z787⟩,⟨Z1621,Z5986,Z1621,Z1621⟩,⟨(R Z2829 u56 56),Z6996,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4284,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z5171,Z1108,Z1108⟩,⟨Z2122,(R Z6332 u80 80),Z2122,Z2122⟩,⟨Z3172,(R (R Z7209 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4616,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u91 Z1387 91),Z5461,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R (R (R Z6749 u10 10) u74 74) u80 80),Z2345,Z2345⟩,⟨Z3388,(R (R Z7408 u80 80) u118 118),Z3388,Z3388⟩⟩,⟨⟨(R Z668 u69 69),(R Z4806 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1529,Z5732,Z1529,Z1529⟩,⟨Z2548,(R (R Z6907 u10 10) u74 74),Z2548,Z2548⟩,⟨Z3710,(R (R Z7675 u88 88) u118 118),Z3710,Z3710⟩⟩,⟨⟨Z894,Z4976,Z894,Z894⟩,⟨Z1659,Z6046,Z1659,Z1659⟩,⟨(R u121 Z2940 121),(R (R (R Z7038 u10 10) u74 74) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3881⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4368,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1156,Z5262,Z1156,Z1156⟩,⟨(R u108 Z2198 108),(R Z6390 u118 118),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z3210 u118 118) u128 128),(R (R (R Z7245 u10 10) u74 74) u118 118),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨Z380,Z4676,Z380,Z380⟩,⟨(R u27 Z1403 27),(R Z5532 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2379 u102 102),(R Z6779 u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3509,(R (R Z7451 u80 80) u119 119),Z3509,Z3509⟩⟩,⟨⟨Z706,(R Z4836 u8 8),Z706,Z706⟩,⟨Z1545,(R Z5773 u100 100),Z1545,Z1545⟩,⟨(R Z2618 u52 52),(R (R Z6934 u80 80) u88 88),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3755,(R Z7758 u128 128),Z3755,Z3755⟩⟩,⟨⟨Z927,Z5062,Z927,Z927⟩,⟨(R Z1762 u100 100),Z6114,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2956 57),(R Z7071 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5350,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2268 108),(R Z6590 u118 118),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3270,(R (R (R Z7284 u10 10) u74 74) u118 118),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z544 91),(R Z4748 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1472 u21 21),Z5584,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2415,(R Z6824 u88 88),Z2415,Z2415⟩,⟨Z3577,(R (R (R Z7488 u80 80) u119 119) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z763,(R (R Z4865 u8 8) u100 100),Z763,Z763⟩,⟨(R u27 Z1572 27),Z5850,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2703 37),(R Z6957 u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3813,(R (R (R Z7852 u118 118) u119 119) u128 128),Z3813,Z3813⟩⟩,⟨⟨(R u91 Z982 91),Z5090,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),(R (R (R Z6186 u10 10) u74 74) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7122,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4212,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1077 85),Z5141,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6238,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7190 u10 10) u74 74) u80 80) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z247,(R Z4560 u100 100),Z247,Z247⟩,⟨(R u27 Z1368 27),Z5415,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2316 101),(R Z6728 u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3353,(R Z7385 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z634,(R Z4787 u8 8),Z634,Z634⟩,⟨Z1512,Z5695,Z1512,Z1512⟩,⟨(R u104 Z2463 104),(R (R Z6881 u118 118) u119 119),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3645,(R Z7554 u118 118),Z3645,Z3645⟩⟩,⟨⟨Z796,Z4904,Z796,Z796⟩,⟨Z1627,Z6006,Z1627,Z1627⟩,⟨(R u57 Z2917 57),Z7003,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4304,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,Z5180,Z1112,Z1112⟩,⟨(R u108 Z2145 108),(R (R Z6346 u80 80) u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3178,(R (R (R Z7227 u10 10) u74 74) u88 88),Z3178,Z3178⟩⟩,⟨⟨(R Z322 u8 8),Z4640,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1391 91),Z5474,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),(R (R Z6754 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3437,(R (R Z7425 u80 80) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z673,(R Z4812 u8 8),Z673,Z673⟩,⟨Z1533,Z5737,Z1533,Z1533⟩,⟨(R Z2563 u52 52),(R (R (R Z6914 u10 10) u74 74) u118 118),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3718,(R (R (R Z7685 u88 88) u118 118) u119 119),Z3718,Z3718⟩⟩,⟨⟨Z901,Z5005,Z901,Z901⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6078,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2944 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3887⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4396,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1199 u88 88) u119 119),Z5296,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u108 Z2205 108),(R Z6454 u88 88),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3220,(R (R Z7252 u10 10) u74 74),Z3220,Z3220⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4700,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1423 91),Z5540,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2385,(R Z6784 u80 80),Z2385,Z2385⟩,⟨Z3545,(R (R Z7458 u80 80) u118 118),Z3545,Z3545⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4846 u8 8),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1549,(R Z5787 u100 100),Z1549,Z1549⟩,⟨(R Z2646 u119 119),(R Z6940 u80 80),(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3760,(R Z7784 u118 118),Z3760,Z3760⟩⟩,⟨⟨Z933,Z5072,Z933,Z933⟩,⟨Z1775,Z6134,Z1775,Z1775⟩,⟨(R u121 Z2976 121),(R (R Z7081 u80 80) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4480,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5366,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6666 u119 119),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3277,(R (R (R (R Z7291 u10 10) u74 74) u118 118) u128 128),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z554 91),(R Z4753 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1483,Z5601,Z1483,Z1483⟩,⟨Z2424,Z6830,Z2424,Z2424⟩,⟨Z3591,(R Z7507 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z768,(R Z4870 u8 8),Z768,Z768⟩,⟨(R u91 Z1586 91),Z5861,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6973 u88 88),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3818⟩,⟨⟨Z1001,Z5099,Z1001,Z1001⟩,⟨(R u101 Z1894 101),(R (R Z6193 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z3052,(R Z7160 u118 118),Z3052,Z3052⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4232,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5146,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u120 (R u104 Z2057 104) 120),(R Z6294 u80 80),(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u121 Z3149 121),(R (R (R Z7196 u10 10) u74 74) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4580 u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1378 91),Z5432,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,(R Z6733 u80 80),Z2325,Z2325⟩,⟨Z3375,(R (R Z7396 u118 118) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z645,(R Z4793 u8 8),Z645,Z645⟩,⟨Z1516,(R Z5715 u100 100),Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z6891,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3661,(R Z7559 u119 119),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z833 1),Z4915,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1631,(R Z6022 u119 119),Z1631,Z1631⟩,⟨(R u121 Z2931 121),(R Z7008 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1126 85),Z5192,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z2157 108),Z6358,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3183,(R (R (R Z7233 u10 10) u74 74) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z334,Z4656,Z334,Z334⟩,⟨(R u27 Z1395 27),Z5509,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,(R (R (R Z6761 u10 10) u74 74) u118 118),Z2362,Z2362⟩,⟨Z3449,(R (R (R Z7432 u80 80) u88 88) u119 119),Z3449,Z3449⟩⟩,⟨⟨Z680,(R (R Z4816 u8 8) u100 100),Z680,Z680⟩,⟨Z1537,Z5746,Z1537,Z1537⟩,⟨Z2577,Z6918,Z2577,Z2577⟩,⟨Z3742,(R Z7696 u128 128),Z3742,Z3742⟩⟩,⟨⟨Z906,Z5039,Z906,Z906⟩,⟨Z1712,(R Z6092 u118 118),Z1712,Z1712⟩,⟨(R u57 Z2948 57),(R (R (R Z7050 u10 10) u74 74) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3892⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4420,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5327,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),Z6494,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3237,(R (R Z7259 u10 10) u74 74),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z447 65),Z4728,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1427 91),Z5557,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2390,(R (R Z6791 u80 80) u119 119),Z2390,Z2390⟩,⟨Z3563,(R (R Z7476 u80 80) u118 118),Z3563,Z3563⟩⟩,⟨⟨Z724,(R Z4851 u8 8),Z724,Z724⟩,⟨Z1553,Z5801,Z1553,Z1553⟩,⟨(R u120 (R u116 Z2680 116) 120),(R (R Z6945 u80 80) u128 128),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,⟨Z3783,(R (R Z7794 u118 118) u119 119),Z3783,Z3783⟩⟩,⟨⟨(R u27 Z945 27),Z5079,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1791,(R Z6162 u119 119),Z1791,Z1791⟩,⟨(R u121 Z2980 121),Z7089,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z178,Z4508,Z178,Z178⟩,⟨(R Z1330 u10 10),Z5372,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2278 37),(R Z6684 u119 119),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3288 u56 56),(R (R Z7304 u80 80) u118 118),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z565,(R Z4759 u8 8),Z565,Z565⟩,⟨Z1500,(R Z5616 u100 100),Z1500,Z1500⟩,⟨Z2431,Z6843,Z2431,Z2431⟩,⟨Z3602,Z7513,Z3602,Z3602⟩⟩,⟨⟨(R Z773 u80 80),(R Z4883 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1596 91),Z5958,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6980 u88 88) u119 119),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3825⟩,⟨⟨(R Z1014 u52 52),Z5108,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1899 101),(R (R Z6197 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7171 u118 118) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4264,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5155 u100 100),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R Z6310 u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3160,(R (R (R (R Z7201 u10 10) u74 74) u80 80) u128 128),Z3160,Z3160⟩⟩,⟨⟨Z290,Z4596,Z290,Z290⟩,⟨(R u91 Z1382 91),(R Z5454 u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2335,(R Z6745 u118 118),Z2335,Z2335⟩,⟨Z3382,(R Z7401 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4801 u8 8),Z654,Z654⟩,⟨Z1524,Z5724,Z1524,Z1524⟩,⟨(R u121 Z2532 121),(R (R (R Z6902 u10 10) u74 74) u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3668,(R (R Z7640 u88 88) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4963,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6030,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2935 121),(R Z7030 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4336,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z5258 u100 100),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R Z2191 u44 44),Z6378,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R Z7238 u10 10) u74 74),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R Z348 u69 69),Z4668,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u27 Z1399 27),Z5521,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,Z6774,Z2371,Z2371⟩,⟨Z3472,(R Z7444 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z687,(R Z4825 u8 8),Z687,Z687⟩,⟨Z1541,(R Z5760 u100 100),Z1541,Z1541⟩,⟨Z2587,Z6926,Z2587,Z2587⟩,⟨Z3749,(R Z7738 u118 118),Z3749,Z3749⟩⟩,⟨⟨Z921,Z5055,Z921,Z921⟩,⟨(R Z1737 u38 38),(R Z6098 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2952 57),(R Z7056 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z3987 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4436,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z5338,Z1254,Z1254⟩,⟨(R u108 Z2259 108),(R Z6526 u119 119),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R Z7278 u10 10) u74 74),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4736 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1446,Z5571,Z1446,Z1446⟩,⟨Z2403,Z6800,Z2403,Z2403⟩,⟨Z3570,(R (R Z7481 u80 80) u119 119),Z3570,Z3570⟩⟩,⟨⟨Z732,(R Z4856 u8 8),Z732,Z732⟩,⟨(R u27 Z1560 27),Z5816,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2688 116),Z6950,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3789,(R Z7836 u128 128),Z3789,Z3789⟩⟩,⟨⟨(R u91 Z971 91),Z5086,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,(R (R Z6177 u10 10) u74 74),Z1817,Z1817⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7094 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4060⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4524,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1351,Z5388,Z1351,Z1351⟩,⟨(R u37 Z2287 37),(R (R Z6710 u119 119) u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3319,(R (R Z7340 u88 88) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4766 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1504,Z5641,Z1504,Z1504⟩,⟨Z2435,(R Z6854 u119 119),Z2435,Z2435⟩,⟨Z3620,Z7525,Z3620,Z3620⟩⟩,⟨⟨Z780,(R Z4889 u8 8),Z780,Z780⟩,⟨Z1606,(R Z5970 u80 80),Z1606,Z1606⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6989 u118 118),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3837⟩,⟨⟨Z1029,Z5115,Z1029,Z1029⟩,⟨(R u37 Z1969 37),(R (R (R Z6222 u10 10) u74 74) u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3106 57),(R (R Z7177 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4180,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1069 85),(R Z5138 u100 100),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1974 37),(R (R (R Z6230 u10 10) u74 74) u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3132 121),(R (R (R Z7186 u10 10) u74 74) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4548,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1358 u74 74),Z5405,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2310 101),Z6721,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3341,(R Z7361 u128 128),Z3341,Z3341⟩⟩,⟨⟨Z618,(R Z4782 u8 8),Z618,Z618⟩,⟨Z1509,(R Z5671 u100 100),Z1509,Z1509⟩,⟨(R (R Z2460 u40 40) u44 44),(R Z6873 u128 128),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3641,(R Z7537 u119 119),Z3641,Z3641⟩⟩,⟨⟨Z789,(R Z4901 u8 8),Z789,Z789⟩,⟨Z1622,Z5990,Z1622,Z1622⟩,⟨(R Z2830 u56 56),(R Z6998 u118 118),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4288,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1109,Z5175,Z1109,Z1109⟩,⟨(R Z2138 u44 44),(R (R Z6338 u80 80) u118 118),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3173,(R (R (R Z7212 u10 10) u74 74) u118 118),Z3173,Z3173⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4620,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1388 91),Z5462,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R (R Z6750 u10 10) u74 74),Z2348,Z2348⟩,⟨Z3390,(R (R Z7409 u80 80) u119 119),Z3390,Z3390⟩⟩,⟨⟨(R Z669 u69 69),(R Z4807 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1530,Z5733,Z1530,Z1530⟩,⟨Z2558,(R (R Z6908 u10 10) u74 74),Z2558,Z2558⟩,⟨Z3713,(R (R Z7676 u88 88) u119 119),Z3713,Z3713⟩⟩,⟨⟨Z896,Z4978,Z896,Z896⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6054 u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2941 121),(R (R Z7039 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3882⟩⟩,⟨⟨⟨Z88,Z4372,Z88,Z88⟩,⟨Z1158,Z5267,Z1158,Z1158⟩,⟨(R u108 Z2200 108),(R Z6394 u119 119),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3211,(R (R (R Z7246 u10 10) u74 74) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u104 Z383 104),Z4684,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u27 Z1404 27),Z5535,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2380 u102 102),(R (R Z6781 u80 80) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3510,(R (R Z7452 u80 80) u128 128),Z3510,Z3510⟩⟩,⟨⟨Z707,(R Z4838 u8 8),Z707,Z707⟩,⟨Z1546,(R Z5778 u100 100),Z1546,Z1546⟩,⟨(R Z2619 u52 52),(R Z6935 u80 80),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3756,(R Z7760 u118 118),Z3756,Z3756⟩⟩,⟨⟨Z930,Z5065,Z930,Z930⟩,⟨Z1765,Z6116,Z1765,Z1765⟩,⟨(R u121 Z2973 121),(R Z7073 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z157,Z4468,Z157,Z157⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5352,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z6594 u119 119),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3271,(R (R (R Z7285 u10 10) u74 74) u119 119),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z546 91),(R Z4749 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1475 85),Z5587,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2418,(R (R Z6826 u88 88) u118 118),Z2418,Z2418⟩,⟨Z3578,(R Z7501 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z764,(R (R Z4866 u8 8) u100 100),Z764,Z764⟩,⟨(R u91 Z1580 91),Z5851,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2706 37),(R Z6958 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3814⟩,⟨⟨Z985,Z5091,Z985,Z985⟩,⟨(R u37 Z1880 37),(R (R (R Z6187 u10 10) u74 74) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7131,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4220,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1079 85),Z5142,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1995 101),Z6258,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z3142 121),(R (R (R Z7191 u10 10) u74 74) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4564 u100 100),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1372 27),Z5416,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2317 101),(R Z6729 u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3359,(R Z7390 u119 119),Z3359,Z3359⟩⟩,⟨⟨Z639,(R Z4788 u8 8),Z639,Z639⟩,⟨Z1513,Z5696,Z1513,Z1513⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6882 u118 118) u128 128),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3651,(R Z7555 u119 119),Z3651,Z3651⟩⟩,⟨⟨(R Z798 u8 8),Z4905,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1628,Z6010,Z1628,Z1628⟩,⟨(R u57 Z2926 57),Z7004,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4305,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,Z5181,Z1113,Z1113⟩,⟨Z2148,(R (R Z6348 u80 80) u128 128),Z2148,Z2148⟩,⟨Z3180,(R (R (R Z7228 u10 10) u74 74) u88 88),Z3180,Z3180⟩⟩,⟨⟨(R Z323 u8 8),Z4644,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1392 91),Z5479,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),(R (R Z6755 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3441,(R (R Z7428 u80 80) u88 88),Z3441,Z3441⟩⟩,⟨⟨Z674,(R Z4813 u8 8),Z674,Z674⟩,⟨Z1534,Z5741,Z1534,Z1534⟩,⟨(R Z2565 u52 52),(R (R (R Z6915 u10 10) u74 74) u119 119),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3719,Z7688,Z3719,Z3719⟩⟩,⟨⟨Z903,Z5010,Z903,Z903⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6080,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2945 121),(R (R Z7044 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3888⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4404,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1202,Z5297,Z1202,Z1202⟩,⟨Z2214,(R (R Z6482 u88 88) u118 118),Z2214,Z2214⟩,⟨Z3221,(R (R (R Z7254 u10 10) u74 74) u118 118),Z3221,Z3221⟩⟩,⟨⟨Z406,Z4704,Z406,Z406⟩,⟨(R u91 Z1424 91),(R Z5544 u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2386,(R Z6787 u80 80),Z2386,Z2386⟩,⟨Z3546,(R (R Z7459 u80 80) u119 119),Z3546,Z3546⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4847 u8 8),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1550,(R Z5788 u100 100),Z1550,Z1550⟩,⟨(R u120 (R u116 Z2674 116) 120),(R Z6941 u80 80),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,⟨Z3763,(R Z7785 u119 119),Z3763,Z3763⟩⟩,⟨⟨Z934,Z5075,Z934,Z934⟩,⟨Z1787,Z6146,Z1787,Z1787⟩,⟨(R u121 Z2977 121),(R Z7083 u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4488,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1307,Z5368,Z1307,Z1307⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z6670 u128 128),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3280,(R (R (R (R Z7292 u10 10) u74 74) u119 119) u128 128),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z555 91),(R Z4755 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1487 85),Z5605,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2427,Z6833,Z2427,Z2427⟩,⟨Z3593,(R (R Z7509 u88 88) u118 118),Z3593,Z3593⟩⟩,⟨⟨Z770,(R Z4874 u8 8),Z770,Z770⟩,⟨(R u91 Z1590 91),Z5862,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6976 u88 88),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3820⟩,⟨⟨Z1006,Z5100,Z1006,Z1006⟩,⟨(R u101 Z1895 101),(R (R Z6194 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7161 u119 119),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4244,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5147,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),(R (R Z6304 u80 80) u88 88),(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,⟨(R u121 Z3150 121),(R (R (R Z7197 u10 10) u74 74) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z284,(R Z4584 u100 100),Z284,Z284⟩,⟨(R u91 Z1379 91),Z5441,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,(R Z6736 u88 88),Z2329,Z2329⟩,⟨Z3376,(R (R Z7397 u119 119) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z647,(R Z4796 u8 8),Z647,Z647⟩,⟨Z1517,(R Z5716 u100 100),Z1517,Z1517⟩,⟨(R u57 Z2493 57),Z6895,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3663,(R Z7560 u128 128),Z3663,Z3663⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4926,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1632,(R Z6024 u119 119),Z1632,Z1632⟩,⟨(R u121 Z2932 121),(R Z7024 u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1127 85),Z5193,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2160,Z6362,Z2160,Z2160⟩,⟨Z3184,(R (R (R (R Z7235 u10 10) u74 74) u88 88) u118 118),Z3184,Z3184⟩⟩,⟨⟨Z335,Z4663,Z335,Z335⟩,⟨(R u27 Z1396 27),Z5510,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,(R (R (R Z6762 u10 10) u74 74) u119 119),Z2365,Z2365⟩,⟨Z3456,(R Z7434 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z681,(R Z4818 u8 8),Z681,Z681⟩,⟨Z1538,Z5750,Z1538,Z1538⟩,⟨(R u116 Z2581 116),(R Z6920 u88 88),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3743,(R Z7703 u119 119),Z3743,Z3743⟩⟩,⟨⟨Z909,Z5040,Z909,Z909⟩,⟨Z1726,(R Z6094 u119 119),Z1726,Z1726⟩,⟨(R u57 Z2949 57),(R (R (R Z7051 u10 10) u74 74) u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4424,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5329,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),Z6495,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R (R Z7262 u10 10) u74 74) u118 118),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4729,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1428 91),Z5566,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R (R Z6792 u80 80) u128 128),Z2392,Z2392⟩,⟨Z3564,(R (R Z7477 u80 80) u119 119),Z3564,Z3564⟩⟩,⟨⟨Z725,(R Z4852 u8 8),Z725,Z725⟩,⟨(R u27 Z1554 27),Z5804,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2682 116),(R Z6947 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3784,(R (R Z7796 u119 119) u128 128),Z3784,Z3784⟩⟩,⟨⟨(R u27 Z954 27),Z5081,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1812 u100 100),(R Z6166 u128 128),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u121 Z2981 121),Z7090,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4040 u8 8)⟩⟩,⟨⟨⟨Z179,Z4512,Z179,Z179⟩,⟨(R Z1331 u10 10),(R Z5376 u100 100),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2281 37),(R (R Z6702 u118 118) u119 119),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3289 u56 56),Z7310,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z570,(R Z4761 u8 8),Z570,Z570⟩,⟨Z1501,Z5635,Z1501,Z1501⟩,⟨Z2432,Z6850,Z2432,Z2432⟩,⟨Z3613,Z7516,Z3613,Z3613⟩⟩,⟨⟨(R Z774 u80 80),(R Z4886 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1597 91),(R (R Z5961 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6981 u88 88) u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3830⟩,⟨⟨Z1018,Z5109,Z1018,Z1018⟩,⟨(R u101 Z1901 101),(R (R Z6199 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R (R Z7173 u10 10) u74 74) u80 80),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4272,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5156 u100 100),Z1095,Z1095⟩,⟨(R u121 Z2106 121),(R Z6312 u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3161,(R (R (R Z7203 u10 10) u74 74) u88 88),Z3161,Z3161⟩⟩,⟨⟨(R Z294 u69 69),Z4600,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1383 91),Z5455,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2339,(R Z6746 u119 119),Z2339,Z2339⟩,⟨Z3384,(R Z7402 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z660,(R Z4802 u8 8),Z660,Z660⟩,⟨Z1526,Z5725,Z1526,Z1526⟩,⟨Z2537,(R (R Z6903 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3670,(R Z7646 u88 88),Z3670,Z3670⟩⟩,⟨⟨Z883,Z4968,Z883,Z883⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6034 u10 10) u74 74),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2936 121),(R (R Z7035 u118 118) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4348,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5259,Z1148,Z1148⟩,⟨(R Z2193 u44 44),Z6380,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7239 u10 10) u74 74),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R Z349 u69 69),Z4669,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u27 Z1400 27),Z5526,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,(R Z6776 u118 118),Z2374,Z2374⟩,⟨Z3491,(R Z7447 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z691,(R Z4826 u8 8),Z691,Z691⟩,⟨Z1542,(R Z5767 u100 100),Z1542,Z1542⟩,⟨(R Z2592 u118 118),(R Z6929 u118 118),(R Z2592 u118 118),(R Z2592 u118 118)⟩,⟨Z3750,(R Z7740 u128 128),Z3750,Z3750⟩⟩,⟨⟨Z922,Z5056,Z922,Z922⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6100 u128 128),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z2953 57),(R Z7067 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4444,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5339,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2261 108),Z6534,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3265,(R (R (R Z7280 u10 10) u74 74) u118 118),Z3265,Z3265⟩⟩,⟨⟨(R u27 Z528 27),(R Z4737 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1447,Z5575,Z1447,Z1447⟩,⟨Z2404,Z6801,Z2404,Z2404⟩,⟨Z3572,(R (R Z7482 u80 80) u128 128),Z3572,Z3572⟩⟩,⟨⟨Z733,(R Z4857 u8 8),Z733,Z733⟩,⟨(R u27 Z1565 27),Z5822,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6953,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,⟨Z3792,(R (R Z7840 u118 118) u119 119),Z3792,Z3792⟩⟩,⟨⟨(R u91 Z977 91),Z5087,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1822,(R (R Z6178 u10 10) u74 74),Z1822,Z1822⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7112 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4064⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4528,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1354 u74 74),Z5397,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2290 37),(R (R Z6714 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3322,Z7343,Z3322,Z3322⟩⟩,⟨⟨(R Z590 u44 44),(R Z4767 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1505,Z5656,Z1505,Z1505⟩,⟨Z2438,(R Z6855 u128 128),Z2438,Z2438⟩,⟨Z3632,Z7526,Z3632,Z3632⟩⟩,⟨⟨Z781,(R Z4891 u8 8),Z781,Z781⟩,⟨Z1608,(R Z5972 u80 80),Z1608,Z1608⟩,⟨Z2821,(R Z6990 u119 119),Z2821,Z2821⟩,Z3839⟩,⟨⟨(R u116 Z1030 116),Z5116,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1970 37),(R (R (R Z6224 u10 10) u74 74) u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z3110 57),(R (R Z7178 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩,(R Z4152 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4184,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1070 85),Z5139,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R (R Z6231 u10 10) u74 74) u128 128),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z3136 121),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4552,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1363 27),Z5406,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2311 101),Z6722,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3351,(R Z7368 u119 119),Z3351,Z3351⟩⟩,⟨⟨Z621,(R Z4784 u8 8),Z621,Z621⟩,⟨Z1510,Z5690,Z1510,Z1510⟩,⟨(R (R Z2461 u40 40) u44 44),(R Z6875 u118 118),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3642,(R Z7538 u128 128),Z3642,Z3642⟩⟩,⟨⟨Z790,(R Z4902 u8 8),Z790,Z790⟩,⟨Z1623,Z5993,Z1623,Z1623⟩,⟨(R Z2831 u56 56),(R Z6999 u119 119),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4292,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1110,Z5176,Z1110,Z1110⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6340 u80 80) u118 118),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z3174,(R (R (R Z7213 u10 10) u74 74) u119 119),Z3174,Z3174⟩⟩,⟨⟨Z300,Z4624,Z300,Z300⟩,⟨(R u91 Z1389 91),Z5463,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),(R (R (R Z6752 u10 10) u74 74) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3432,(R (R Z7410 u80 80) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R Z670 u69 69),(R Z4810 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1531,Z5735,Z1531,Z1531⟩,⟨Z2560,(R (R Z6911 u10 10) u74 74),Z2560,Z2560⟩,⟨Z3715,(R (R Z7679 u88 88) u118 118),Z3715,Z3715⟩⟩,⟨⟨Z897,Z4984,Z897,Z897⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6062,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2942 121),(R (R (R Z7041 u10 10) u74 74) u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4380,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1186 85),(R Z5276 u100 100),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2201 108),(R Z6398 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3214,(R (R (R Z7247 u10 10) u74 74) u128 128),Z3214,Z3214⟩⟩,⟨⟨(R u104 Z386 104),Z4688,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1421 91),Z5536,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u102 102),(R Z6782 u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3512,(R Z7455 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z717,(R Z4842 u8 8),Z717,Z717⟩,⟨Z1547,(R Z5782 u100 100),Z1547,Z1547⟩,⟨(R u116 Z2623 116),(R Z6936 u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3757,(R Z7761 u119 119),Z3757,Z3757⟩⟩,⟨⟨Z931,Z5066,Z931,Z931⟩,⟨Z1771,Z6126,Z1771,Z1771⟩,⟨(R u121 Z2974 121),(R Z7076 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z161,Z4472,Z161,Z161⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5357,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6662 u118 118),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3274,(R (R (R Z7286 u10 10) u74 74) u128 128),Z3274,Z3274⟩⟩,⟨⟨(R u91 Z548 91),(R Z4750 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1481 85),Z5591,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2420,(R (R Z6827 u88 88) u119 119),Z2420,Z2420⟩,⟨Z3579,(R Z7502 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z765,(R (R Z4867 u8 8) u100 100),Z765,Z765⟩,⟨(R u91 Z1584 91),Z5852,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2708 37),(R Z6971 u88 88),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3816⟩,⟨⟨Z989,Z5093,Z989,Z989⟩,⟨(R u37 Z1885 37),(R (R (R Z6188 u10 10) u74 74) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7136 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4224,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1081 85),Z5143,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1997 101),(R Z6282 u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3143 121),(R (R (R Z7192 u10 10) u74 74) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4568 u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1374 27),Z5417,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2320 101),(R Z6730 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3372,(R Z7391 u128 128),Z3372,Z3372⟩⟩,⟨⟨Z640,(R (R Z4789 u8 8) u100 100),Z640,Z640⟩,⟨Z1514,(R Z5710 u100 100),Z1514,Z1514⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z6883 u119 119) u128 128),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3653,(R Z7556 u128 128),Z3653,Z3653⟩⟩,⟨⟨(R Z801 u8 8),Z4910,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1629,Z6012,Z1629,Z1629⟩,⟨(R u57 Z2929 57),(R Z7006 u118 118),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4308,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5190,Z1114,Z1114⟩,⟨(R u108 Z2154 108),(R Z6354 u88 88),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3181,(R (R (R Z7229 u10 10) u74 74) u88 88),Z3181,Z3181⟩⟩,⟨⟨(R Z324 u8 8),Z4648,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1393 91),Z5491,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),(R (R Z6758 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3443,(R (R Z7429 u80 80) u88 88),Z3443,Z3443⟩⟩,⟨⟨Z675,(R Z4814 u8 8),Z675,Z675⟩,⟨Z1535,Z5742,Z1535,Z1535⟩,⟨(R u116 Z2570 116),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3722,Z7691,Z3722,Z3722⟩⟩,⟨⟨Z904,Z5011,Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6082,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2946,(R (R Z7047 u10 10) u74 74),Z2946,Z2946⟩,Z3890⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4412,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1206,Z5316,Z1206,Z1206⟩,⟨Z2222,(R (R Z6486 u88 88) u119 119),Z2222,Z2222⟩,⟨Z3233,(R (R (R Z7255 u10 10) u74 74) u119 119),Z3233,Z3233⟩⟩,⟨⟨(R u1 Z417 1),Z4708,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1425 91),(R Z5549 u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R Z6788 u80 80),Z2388,Z2388⟩,⟨Z3550,(R (R Z7460 u80 80) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4849 u8 8) u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1551,Z5796,Z1551,Z1551⟩,⟨(R u116 Z2677 116),(R (R Z6943 u80 80) u118 118),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3776,(R Z7788 u118 118),Z3776,Z3776⟩⟩,⟨⟨Z935,Z5076,Z935,Z935⟩,⟨Z1788,Z6150,Z1788,Z1788⟩,⟨(R u121 Z2978 121),Z7084,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4024 u8 8)⟩⟩,⟨⟨⟨Z172,Z4492,Z172,Z172⟩,⟨(R Z1328 u10 10),Z5370,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6678 u118 118),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3283,(R Z7296 u80 80),Z3283,Z3283⟩⟩,⟨⟨(R u91 Z557 91),(R Z4757 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1493 85),Z5606,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2429,(R Z6837 u119 119),Z2429,Z2429⟩,⟨Z3595,(R (R Z7510 u88 88) u119 119),Z3595,Z3595⟩⟩,⟨⟨(R Z771 u80 80),(R Z4877 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1591 91),Z5872,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2758,(R Z6977 u88 88),Z2758,Z2758⟩,Z3823⟩,⟨⟨(R Z1011 u52 52),Z5101,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1896 101),(R (R Z6195 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z3074 u52 52),(R Z7162 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5150 u100 100),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2064,(R Z6306 u80 80),Z2064,Z2064⟩,⟨Z3155,(R (R (R (R Z7199 u10 10) u74 74) u80 80) u118 118),Z3155,Z3155⟩⟩,⟨⟨Z285,(R Z4588 u100 100),Z285,Z285⟩,⟨(R u91 Z1380 91),Z5443,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2330,Z6742,Z2330,Z2330⟩,⟨Z3378,(R (R Z7399 u80 80) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z648,(R Z4797 u8 8),Z648,Z648⟩,⟨Z1518,Z5718,Z1518,Z1518⟩,⟨(R u121 Z2519 121),(R Z6900 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3665,(R (R Z7566 u119 119) u128 128),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z866 65),Z4930,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6026 u128 128),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u121 Z2933 121),(R Z7025 u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4328,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1129 85),Z5197,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2168 u74 74),Z6364,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z3194,(R (R (R (R Z7236 u10 10) u74 74) u88 88) u119 119),Z3194,Z3194⟩⟩,⟨⟨Z343,Z4664,Z343,Z343⟩,⟨(R u27 Z1397 27),Z5518,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,(R (R (R Z6763 u10 10) u74 74) u128 128),Z2367,Z2367⟩,⟨Z3469,(R Z7438 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z685,(R Z4820 u8 8),Z685,Z685⟩,⟨Z1539,Z5751,Z1539,Z1539⟩,⟨(R u116 Z2582 116),Z6921,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3746,Z7735,Z3746,Z3746⟩⟩,⟨⟨Z910,Z5041,Z910,Z910⟩,⟨(R Z1734 u38 38),(R Z6095 u119 119),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2950 57),(R (R (R Z7052 u10 10) u74 74) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4428,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5333,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2255 108),Z6510,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R (R Z7263 u10 10) u74 74) u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R Z455 u74 74),Z4732,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1429 91),Z5569,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2398,Z6795,Z2398,Z2398⟩,⟨Z3568,(R (R Z7478 u80 80) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z726,(R Z4853 u8 8),Z726,Z726⟩,⟨(R u27 Z1558 27),Z5805,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u120 (R u116 Z2684 116) 120),Z6948,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,⟨Z3786,(R Z7834 u118 118),Z3786,Z3786⟩⟩,⟨⟨(R u91 Z964 91),Z5082,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1813 u100 100),(R Z6167 u128 128),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2982 121),(R Z7092 u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z4516 u100 100),Z184,Z184⟩,⟨Z1344,(R Z5381 u100 100),Z1344,Z1344⟩,⟨(R u37 Z2284 37),(R (R Z6704 u118 118) u119 119),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3290 u56 56),(R Z7317 u118 118),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z582,(R Z4762 u8 8),Z582,Z582⟩,⟨Z1502,Z5636,Z1502,Z1502⟩,⟨Z2433,Z6851,Z2433,Z2433⟩,⟨Z3616,(R Z7519 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R Z775 u80 80),(R Z4887 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1598 91),(R (R Z5962 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6982,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3833⟩,⟨⟨(R u116 Z1019 116),Z5112,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z6212 u10 10) u74 74),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7174 u10 10) u74 74),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4276 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,Z5162,Z1106,Z1106⟩,⟨Z2112,(R Z6314 u80 80),Z2112,Z2112⟩,⟨Z3169,(R (R Z7204 u10 10) u74 74),Z3169,Z3169⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4604,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u91 Z1384 91),Z5457,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2341,(R Z6747 u128 128),Z2341,Z2341⟩,⟨Z3385,(R Z7405 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4803 u8 8) u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1527,Z5730,Z1527,Z1527⟩,⟨Z2541,(R (R (R Z6905 u10 10) u74 74) u88 88),Z2541,Z2541⟩,⟨Z3707,(R (R Z7649 u88 88) u118 118),Z3707,Z3707⟩⟩,⟨⟨Z885,Z4972,Z885,Z885⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z6036 u10 10) u74 74),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2937 121),(R (R Z7036 u119 119) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4360,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1154,Z5260,Z1154,Z1154⟩,⟨(R Z2195 u44 44),Z6382,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z7242 u10 10) u74 74),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R Z350 u69 69),Z4671,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u27 Z1401 27),Z5529,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2376 u102 102),(R Z6777 u119 119),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3495,(R Z7448 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z694 u10 10),(R Z4827 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1543,(R Z5771 u100 100),Z1543,Z1543⟩,⟨Z2594,(R Z6931 u128 128),Z2594,Z2594⟩,⟨Z3752,Z7754,Z3752,Z3752⟩⟩,⟨⟨Z924,Z5057,Z924,Z924⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6102 u10 10) u74 74),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z2954 57),(R Z7068 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z3989 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4448,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5340,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2262 108),(R Z6562 u119 119),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3267,(R (R (R Z7281 u10 10) u74 74) u119 119),Z3267,Z3267⟩⟩,⟨⟨(R u27 Z531 27),(R Z4738 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1469 u21 21),Z5578,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2406,(R Z6804 u119 119),Z2406,Z2406⟩,⟨Z3574,(R (R (R Z7486 u80 80) u118 118) u119 119),Z3574,Z3574⟩⟩,⟨⟨Z739,(R Z4858 u8 8),Z739,Z739⟩,⟨(R u27 Z1566 27),Z5840,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6954,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3810,(R (R Z7841 u118 118) u128 128),Z3810,Z3810⟩⟩,⟨⟨(R u91 Z979 91),Z5088,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R Z6179 u10 10) u74 74),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7113 u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4068⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4532,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1355,Z5400,Z1355,Z1355⟩,⟨(R u37 Z2291 37),(R Z6716 u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3327,Z7347,Z3327,Z3327⟩⟩,⟨⟨(R u108 Z600 108),(R Z4773 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1506,Z5660,Z1506,Z1506⟩,⟨Z2439,Z6869,Z2439,Z2439⟩,⟨Z3633,(R Z7528 u118 118),Z3633,Z3633⟩⟩,⟨⟨Z783,(R Z4892 u8 8),Z783,Z783⟩,⟨Z1614,Z5974,Z1614,Z1614⟩,⟨Z2824,Z6992,Z2824,Z2824⟩,Z3840⟩,⟨⟨(R u116 Z1031 116),Z5125,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1971 37),(R (R (R Z6226 u10 10) u74 74) u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z3112 57),(R (R Z7179 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4188,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1072 85),Z5140,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R (R Z6232 u10 10) u74 74) u128 128),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z3137 121),(R (R (R Z7188 u10 10) u74 74) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4556 u100 100),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1365 27),Z5407,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2313 101),Z6726,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3352,(R Z7369 u128 128),Z3352,Z3352⟩⟩,⟨⟨Z630,(R Z4785 u8 8),Z630,Z630⟩,⟨Z1511,Z5691,Z1511,Z1511⟩,⟨(R u108 Z2462 108),(R Z6876 u119 119),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3644,Z7552,Z3644,Z3644⟩⟩,⟨⟨Z793,(R Z4903 u8 8),Z793,Z793⟩,⟨Z1626,Z5995,Z1626,Z1626⟩,⟨(R u57 Z2915 57),(R Z7000 u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3860⟩⟩,⟨⟨⟨Z35,Z4303,Z35,Z35⟩,⟨Z1111,Z5177,Z1111,Z1111⟩,⟨(R u108 Z2144 108),(R (R Z6342 u80 80) u119 119),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3175,(R (R (R Z7214 u10 10) u74 74) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R Z321 u8 8),Z4628,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1390 91),(R Z5472 u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),(R (R Z6753 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3433,(R (R Z7424 u80 80) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z671,(R Z4811 u8 8),Z671,Z671⟩,⟨Z1532,Z5736,Z1532,Z1532⟩,⟨(R Z2562 u52 52),(R (R Z6912 u10 10) u74 74),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3716,(R (R Z7680 u88 88) u119 119),Z3716,Z3716⟩⟩,⟨⟨Z898,Z4988,Z898,Z898⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6066,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2943 121),(R (R Z7042 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4384 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1188 85),Z5295,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2203 108),(R Z6450 u88 88),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3219,(R (R Z7251 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨(R u104 Z392 104),Z4692,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u91 Z1422 91),Z5537,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R Z6783 u80 80),Z2382,Z2382⟩,⟨Z3515,(R Z7456 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4843 u8 8),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1548,(R Z5786 u100 100),Z1548,Z1548⟩,⟨(R u116 Z2630 116),(R Z6937 u80 80),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3758,Z7782,Z3758,Z3758⟩⟩,⟨⟨Z932,Z5071,Z932,Z932⟩,⟨Z1773,Z6130,Z1773,Z1773⟩,⟨(R u121 Z2975 121),(R Z7077 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R (R Z4012 u8 8) u100 100)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4476 u100 100),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5361,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2272 108),(R Z6664 u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3276,(R (R (R (R Z7290 u10 10) u74 74) u118 118) u119 119),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z550 91),(R Z4752 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1482 85),Z5596,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2421,Z6829,Z2421,Z2421⟩,⟨Z3589,(R Z7506 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z766,(R Z4869 u8 8),Z766,Z766⟩,⟨(R u91 Z1585 91),Z5860,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2714 37),(R Z6972 u88 88),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3817⟩,⟨⟨Z995,Z5095,Z995,Z995⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6190 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7144 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4228,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1086 85),Z5145,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u101 Z1999 101),(R Z6286 u119 119),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z3144 121),(R (R (R Z7193 u10 10) u74 74) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4572 u100 100),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1377 27),Z5431,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),(R (R Z6731 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3373,(R (R Z7395 u118 118) u119 119),Z3373,Z3373⟩⟩,⟨⟨Z642,(R Z4790 u8 8),Z642,Z642⟩,⟨Z1515,(R Z5714 u100 100),Z1515,Z1515⟩,⟨Z2488,(R (R Z6884 u10 10) u74 74),Z2488,Z2488⟩,⟨Z3656,(R Z7558 u118 118),Z3656,Z3656⟩⟩,⟨⟨(R Z803 u8 8),Z4914,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1630,(R Z6018 u118 118),Z1630,Z1630⟩,⟨(R u121 Z2930 121),(R Z7007 u119 119),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4312,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,Z5191,Z1115,Z1115⟩,⟨(R u108 Z2155 108),(R Z6356 u88 88),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3182,(R (R (R Z7232 u10 10) u74 74) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z331,Z4652,Z331,Z331⟩,⟨Z1394,Z5492,Z1394,Z1394⟩,⟨Z2361,(R (R Z6759 u10 10) u74 74),Z2361,Z2361⟩,⟨Z3446,(R (R (R Z7431 u80 80) u88 88) u118 118),Z3446,Z3446⟩⟩,⟨⟨Z679,(R Z4815 u8 8),Z679,Z679⟩,⟨Z1536,Z5745,Z1536,Z1536⟩,⟨(R u116 Z2571 116),(R Z6917 u80 80),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3724,(R Z7695 u119 119),Z3724,Z3724⟩⟩,⟨⟨Z905,(R Z5020 u100 100),Z905,Z905⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6090 u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2947 57),(R (R Z7048 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4416,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1212,Z5321,Z1212,Z1212⟩,⟨(R u108 Z2250 108),Z6493,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3234,(R (R (R Z7256 u10 10) u74 74) u128 128),Z3234,Z3234⟩⟩,⟨⟨(R u1 Z424 1),Z4724,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1426 91),(R Z5550 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R (R Z6790 u80 80) u118 118),Z2389,Z2389⟩,⟨Z3551,(R Z7474 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4850 u8 8),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1552,Z5800,Z1552,Z1552⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R Z6944 u80 80) u119 119),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,⟨Z3780,(R Z7789 u119 119),Z3780,Z3780⟩⟩,⟨⟨(R u27 Z941 27),Z5077,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1789,(R Z6158 u118 118),Z1789,Z1789⟩,⟨(R u121 Z2979 121),Z7085,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z173,Z4504,Z173,Z173⟩,⟨Z1329,Z5371,Z1329,Z1329⟩,⟨Z2276,(R Z6682 u119 119),Z2276,Z2276⟩,⟨(R Z3285 u56 56),(R Z7301 u80 80),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z560,(R (R Z4758 u8 8) u100 100),Z560,Z560⟩,⟨Z1496,Z5607,Z1496,Z1496⟩,⟨Z2430,Z6839,Z2430,Z2430⟩,⟨Z3596,Z7512,Z3596,Z3596⟩⟩,⟨⟨(R Z772 u80 80),(R Z4881 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1592 91),Z5954,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2771,(R (R Z6979 u88 88) u118 118),Z2771,Z2771⟩,Z3824⟩,⟨⟨(R Z1013 u52 52),Z5103,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1898 101),(R (R Z6196 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7166 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5154 u100 100),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u57 Z2067 57),(R Z6308 u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3158,(R (R (R (R Z7200 u10 10) u74 74) u80 80) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z287,Z4592,Z287,Z287⟩,⟨(R u91 Z1381 91),Z5452,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2332,Z6743,Z2332,Z2332⟩,⟨Z3380,(R Z7400 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z650,(R Z4798 u8 8),Z650,Z650⟩,⟨Z1519,Z5723,Z1519,Z1519⟩,⟨(R u121 Z2525 121),(R (R Z6901 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3666,(R Z7633 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4959,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6028 u128 128),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2934 121),(R Z7026 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4332 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,Z5211,Z1138,Z1138⟩,⟨Z2170,Z6366,Z2170,Z2170⟩,⟨Z3203,(R (R (R (R Z7237 u10 10) u74 74) u88 88) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z346,Z4667,Z346,Z346⟩,⟨(R u27 Z1398 27),Z5519,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z6770,Z2368,Z2368⟩,⟨Z3470,(R (R Z7442 u80 80) u119 119),Z3470,Z3470⟩⟩,⟨⟨Z686,(R Z4821 u8 8),Z686,Z686⟩,⟨Z1540,Z5752,Z1540,Z1540⟩,⟨(R u116 Z2583 116),Z6922,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3747,Z7736,Z3747,Z3747⟩⟩,⟨⟨Z920,Z5054,Z920,Z920⟩,⟨(R Z1735 u38 38),(R Z6096 u119 119),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2951 57),Z7054,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4432 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5337,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),Z6512,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3260 u128 128),(R (R (R Z7264 u10 10) u74 74) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4735 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1430 91),Z5570,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,Z6797,Z2401,Z2401⟩,⟨Z3569,(R (R Z7480 u80 80) u118 118),Z3569,Z3569⟩⟩,⟨⟨Z728,(R Z4854 u8 8),Z728,Z728⟩,⟨(R u27 Z1559 27),Z5814,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u120 (R u116 Z2686 116) 120),Z6949,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,⟨Z3787,(R Z7835 u119 119),Z3787,Z3787⟩⟩,⟨⟨(R u91 Z967 91),Z5085,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1814 u100 100),(R (R (R Z6174 u10 10) u74 74) u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2998,(R Z7093 u119 119),Z2998,Z2998⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z188,Z4520,Z188,Z188⟩,⟨Z1348,Z5383,Z1348,Z1348⟩,⟨(R u37 Z2285 37),(R (R Z6706 u118 118) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3317,(R Z7318 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R Z586 u10 10),(R Z4765 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1503,Z5637,Z1503,Z1503⟩,⟨Z2434,(R Z6853 u118 118),Z2434,Z2434⟩,⟨Z3619,Z7522,Z3619,Z3619⟩⟩,⟨⟨Z778,(R Z4888 u8 8),Z778,Z778⟩,⟨Z1603,(R (R Z5963 u10 10) u74 74),Z1603,Z1603⟩,⟨(R Z2778 u38 38),Z6986,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3835⟩,⟨⟨(R u116 Z1025 116),Z5113,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1958,(R (R Z6216 u10 10) u74 74),Z1958,Z1958⟩,⟨Z3105,(R (R (R Z7176 u10 10) u74 74) u88 88),Z3105,Z3105⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4280,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5165,Z1107,Z1107⟩,⟨Z2117,(R Z6326 u80 80),Z2117,Z2117⟩,⟨Z3170,(R (R Z7205 u10 10) u74 74),Z3170,Z3170⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4612,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u91 Z1385 91),Z5458,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,(R (R Z6748 u10 10) u74 74),Z2342,Z2342⟩,⟨Z3386,(R Z7406 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z666 u69 69),(R Z4804 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1528,Z5731,Z1528,Z1528⟩,⟨Z2547,(R (R Z6906 u10 10) u74 74),Z2547,Z2547⟩,⟨Z3708,(R Z7673 u88 88),Z3708,Z3708⟩⟩,⟨⟨Z892,Z4973,Z892,Z892⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6042 u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z2939 121),(R (R Z7037 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4364,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,Z5261,Z1155,Z1155⟩,⟨(R u108 Z2197 108),Z6384,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3209 u118 118),(R (R Z7243 u10 10) u74 74),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z352 u69 69),Z4672,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1402 27),Z5530,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2377 u102 102),(R Z6778 u128 128),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3508,(R (R Z7450 u80 80) u118 118),Z3508,Z3508⟩⟩,⟨⟨Z705,(R Z4832 u8 8),Z705,Z705⟩,⟨Z1544,(R Z5772 u100 100),Z1544,Z1544⟩,⟨(R Z2616 u52 52),(R Z6932 u80 80),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3754,(R Z7756 u118 118),Z3754,Z3754⟩⟩,⟨⟨Z925,Z5060,Z925,Z925⟩,⟨(R (R Z1761 u100 100) u102 102),Z6106,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 Z2955 57),(R (R Z7070 u80 80) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z3995 u8 8)⟩⟩,⟨⟨⟨Z139,Z4460,Z139,Z139⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5341,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2265 108),(R Z6566 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3268,(R (R (R Z7282 u10 10) u74 74) u128 128),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z541 91),(R Z4740 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1470,Z5579,Z1470,Z1470⟩,⟨Z2414,(R Z6805 u128 128),Z2414,Z2414⟩,⟨Z3575,(R (R (R Z7487 u80 80) u118 118) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z761,(R (R Z4861 u8 8) u100 100),Z761,Z761⟩,⟨(R u27 Z1570 27),Z5841,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2700,(R Z6956 u118 118),Z2700,Z2700⟩,⟨Z3811,(R (R Z7846 u118 118) u119 119),Z3811,Z3811⟩⟩,⟨⟨(R u91 Z980 91),Z5089,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z6185 u10 10) u74 74) u88 88),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7118,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4072⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4536,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1356 u74 74),Z5401,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2304 101),(R Z6719 u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3337,(R Z7351 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u108 Z611 108),(R Z4777 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1507,Z5661,Z1507,Z1507⟩,⟨Z2445,(R Z6871 u118 118),Z2445,Z2445⟩,⟨Z3635,Z7533,Z3635,Z3635⟩⟩,⟨⟨Z784,(R Z4893 u8 8),Z784,Z784⟩,⟨Z1620,(R Z5982 u88 88),Z1620,Z1620⟩,⟨(R Z2827 u56 56),Z6995,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3841⟩,⟨⟨(R u116 Z1035 116),Z5127,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1972 37),(R (R (R Z6228 u10 10) u74 74) u119 119),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z3118 57),(R (R Z7182 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26914 ok26914)
