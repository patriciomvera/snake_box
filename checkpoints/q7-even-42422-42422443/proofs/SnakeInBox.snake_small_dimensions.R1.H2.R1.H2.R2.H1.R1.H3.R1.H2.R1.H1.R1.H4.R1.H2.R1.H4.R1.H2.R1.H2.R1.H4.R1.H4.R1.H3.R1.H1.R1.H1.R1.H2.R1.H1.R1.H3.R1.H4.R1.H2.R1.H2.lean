import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s34978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 8117450179329202356244) (lf 57349)) (node (lf 88255274414894044227608610) (lf 1135014320561684532) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1056833) (lf 7084324435803647606824) (lf 1056833) (lf 1056833)) (node (lf 15906676909) (lf 1112511166368432188) (lf 15906676909) (lf 15906676909))) (node (node (lf 9740205143286557491204) (lf 3473779) (lf 8707863086577828479002) (lf 9740205143286557491204)) (node (lf 7315365933) (lf 1135023667417153620) (lf 7315365933) (lf 7315365933)) (node (lf 5704933395) (lf 9298113870836938735660) (lf 5704933395) (lf 5704933395)) (node (lf 16980549845) (lf 78074452492296) (lf 16980549845) (lf 16980549845))) (node (node (lf 6641530511650192507012) (lf 774704907143184412) (lf 1153043558988234794) (lf 6641530511650192507012)) (node (lf 516135) (lf 6641611576436974796824) (lf 516135) (lf 516135)) (node (lf 16846135515) (lf 1144019866924875840) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527037) (lf 882790193923571724) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237020685) (lf 1026913083346157608) (lf 9445795937305731367006) (lf 51129237020685)) (node (lf 35738221977645) (lf 7084360458003596869660) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772442787) (lf 135805524606988) (lf 15772442787) (lf 15772442787)) (node (lf 3227913) (lf 693632410759413774) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3162443) (lf 122055723565076) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1116999922454822970) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 7822284270745919422504) (lf 1859779) (lf 1859779)) (node (lf 17114718439) (lf 990900775847247923) (lf 17114718439) (lf 17114718439))) (node (node (lf 1206980094170578948) (lf 3441021) (lf 103365099356196) (lf 1206980094170578948)) (node (lf 7449468967) (lf 136352529055840) (lf 7449468967) (lf 7449468967)) (node (lf 14832804051) (lf 864786792409727022) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259515448) (lf 8191093033839028895752) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429708439) (lf 85771235885084) (lf 130854501072956) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 9372062965723380514840) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839366271999406669852) (lf 1135023662652194900) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358985967) (lf 1153011673150554124) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6375596059) (lf 878307491996762156) (lf 6375596059) (lf 6375596059)) (node (lf 103916399665325) (lf 9298023790048298139676) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497435301) (lf 891794094777851924) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227925) (lf 9445579720543152078862) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3293533) (lf 891797393312661530) (lf 1409392645)) (node (lf 1384489) (lf 1116998270033264704) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1116985074618466344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 1112518865097424988) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 711652313336627224) (lf 122056797306916) (lf 1543675923)) (node (lf 1369129474180087848) (lf 1144040758518464614) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 52232641470535) (lf 8412580087702768582708) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980599003) (lf 108860778528776) (lf 16980599003) (lf 16980599003))) (node (node (lf 85231410240267290920763402) (lf 878300893987373086) (lf 129755526299716) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 6420223628153316507676) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 846751500763291656) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841345) (lf 990899676335603724) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581552459918) (lf 810743599766863918) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808194401697964) (lf 1144000075715575836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108016365720846534) (lf 1112511164086730778) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195173) (lf 9445795893325266255886) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3457383) (lf 8191237158922709663770) (lf 4764803079)) (node (lf 90068884532267570048622602) (lf 136352529055816) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 876611) (lf 8412526040109193527340) (lf 876611) (lf 876611)) (node (lf 2007157) (lf 17180917879) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 963853892469833752) (lf 1062957271447273514) (lf 83417800140907063963435012)) (node (lf 93089501971846011145191444) (lf 9297861658262689251352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16644751572) (lf 1144016568389795898) (lf 16644751572) (lf 16644751572)) (node (lf 114852675792889672658419772) (lf 9529573388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378253) (lf 1144021518340046878) (lf 130855172161606) (lf 1946378253)) (node (lf 855787295844221082) (lf 7822194192156302082076) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139652943790238) (lf 98416625664012) (lf 139652943790238) (lf 139652943790238)) (node (lf 141304224751809) (lf 1153042459476590604) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1297089473536032792) (lf 878304193998700596) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575599) (lf 783713203023888414) (lf 12953575599) (lf 12953575599)) (node (lf 16040943843) (lf 1062939679999754276) (lf 16040943843) (lf 16040943843)) (node (lf 3326257) (lf 90169885884436) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 8781532965983954173972) (lf 155655)) (node (lf 95119098552483) (lf 878307492936286266) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231151800) (lf 8412490009113151242280) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1957999) (lf 1071960072789655603) (lf 1957999) (lf 1957999))) (node (node (lf 10268778631) (lf 3375481) (lf 130852219371546) (lf 10268778631)) (node (lf 59927477723149) (lf 117660831187030) (lf 59927477723149) (lf 59927477723149)) (node (lf 8043744303020015894674) (lf 1116987273641721900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 8191020976244990836744) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957683957892) (lf 878297595318222876) (lf 1071986461069115434) (lf 7822230220957683957892)) (node (lf 1564857) (lf 837753100017549336) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 9372081002112122585152) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131196) (lf 10334978060) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572230805) (lf 1116999921246863400) (lf 140753461313646) (lf 121506572230805)) (node (lf 68723839311917) (lf 7084387479601361141788) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930162520101) (lf 882803942785318926) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195149) (lf 8781343811501069385742) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3293515) (lf 129752305074196) (lf 1204363)) (node (lf 1368103) (lf 105562444988480) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 9150449844055423057960) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140203773485231) (lf 13288529990) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 3408255) (lf 8191237164420267802660) (lf 1171471)) (node (lf 131403384938639) (lf 139651063988320) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 1144009971320029230) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114361) (lf 9445471630853560107016) (lf 16712114361) (lf 16712114361))) (node (node (lf 1677893641) (lf 1035935127148740636) (lf 108864805060676) (lf 1677893641)) (node (lf 3825639449) (lf 6420178592157042720796) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766869) (lf 1135033558256894048) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304358756543) (lf 120952453414924) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375596047) (lf 963877534184423468) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021021) (lf 1134992876326420508) (lf 139100906021021) (lf 139100906021021)) (node (lf 1062975421309026468) (lf 1112511163684077588) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375385) (lf 107761669537806) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3244383) (lf 1062934181702877210) (lf 4630683653)) (node (lf 3825541129) (lf 1144019867797536832) (lf 3825541129) (lf 3825541129)) (node (lf 117661100425350) (lf 9371972902526925963304) (lf 117661100425350) (lf 117661100425350)) (node (lf 2007267) (lf 16577708126) (lf 2007267) (lf 2007267))) (node (node (lf 82814444134824463330082835) (lf 878296495538143256) (lf 130852890460196) (lf 82814444134824463330082835)) (node (lf 167130062749736) (lf 1144050654123114616) (lf 167130062749736) (lf 167130062749736)) (node (lf 12618104419007622332438) (lf 1026919677798645812) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114816699) (lf 8707854069482969071624) (lf 17114816699) (lf 17114816699))) (node (node (lf 85232590957989897410068490) (lf 107212987498526) (lf 9445795923012080205892) (lf 85232590957989897410068490)) (node (lf 16711622809) (lf 7822176177757792567324) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 9127223304) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889590881) (lf 1071964470836232204) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 4362330141) (lf 107214061240366) (lf 4362330141) (lf 4362330141)) (node (lf 9298023808193998979228) (lf 9298275991627431346204) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870067985174806694) (lf 16577151002) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408169) (lf 7231817312605183361044) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9445615755937240875034) (lf 9597689991)) (node (lf 3020251173) (lf 139651063988296) (lf 3020251173) (lf 3020251173)) (node (lf 1925315) (lf 9297996777246626889772) (lf 1925315) (lf 1925315)) (node (lf 8121131061) (lf 738665108095467528) (lf 8121131061) (lf 8121131061))) (node (node (lf 83418980840616371656237060) (lf 1026904287253135384) (lf 13288128554) (lf 83418980840616371656237060)) (node (lf 103916265447589) (lf 711652310450946072) (lf 103916265447589) (lf 103916265447589)) (node (lf 16644735128) (lf 105559559307328) (lf 16644735128) (lf 16644735128)) (node (lf 114852675792886373586534460) (lf 81366679191564) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537051025429) (lf 810740301231980584) (lf 122060555403356) (lf 33537051025429)) (node (lf 1126004372998078618) (lf 9297933718055750565916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338141) (lf 16576233484) (lf 6510338141) (lf 6510338141)) (node (lf 3162371) (lf 1153043558988234764) (lf 3162371) (lf 3162371))) (node (node (lf 6644129827) (lf 107214463893556) (lf 6644129827) (lf 6644129827)) (node (lf 12819325087) (lf 864777994706092062) (lf 12819325087) (lf 12819325087)) (node (lf 68726792478821) (lf 108856349188138) (lf 68726792478821) (lf 68726792478821)) (node (lf 3473717) (lf 990873288056324116) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 8707754996888236507156) (lf 548883)) (node (lf 99517413531813) (lf 954870335869190202) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 7084333443002902364200) (lf 1597507) (lf 1597507)) (node (lf 61029808201775) (lf 999906877402497092) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 11342651529) (lf 3473785) (lf 9445804907121590779930) (lf 11342651529)) (node (lf 15839232173) (lf 1135024763170685014) (lf 15839232173) (lf 15839232173)) (node (lf 64327672045637) (lf 9298185928430976794668) (lf 64327672045637) (lf 64327672045637)) (node (lf 974951) (lf 9445399573259522048008) (lf 974951) (lf 974951))) (node (node (lf 5838675991) (lf 878304192388087836) (lf 8707746011679214305340) (lf 5838675991)) (node (lf 1564851) (lf 9298023787849274884120) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 125351037239368) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 90162772344844) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 120956816408724) (lf 1144021519011135528) (lf 120956816408724) (lf 120956816408724)) (node (lf 68723570810909) (lf 9150422815860589019164) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134604257418382426180) (lf 9530433550) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326221) (lf 8707601871202370748430) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3490133) (lf 9445804903823055896596) (lf 1597587)) (node (lf 11342766243) (lf 963875882702389312) (lf 11342766243) (lf 11342766243)) (node (lf 116561454579844) (lf 1026913080728682536) (lf 116561454579844) (lf 116561454579844)) (node (lf 2105583) (lf 1153030368271532102) (lf 2105583) (lf 2105583))) (node (node (lf 9961593105864873598986) (lf 3309953) (lf 8117459195324550135844) (lf 9961593105864873598986)) (node (lf 130853629116558) (lf 1117018065000661092) (lf 130853629116558) (lf 130853629116558)) (node (lf 16443416773) (lf 1116988373153349678) (lf 16443416773) (lf 16443416773)) (node (lf 8523849851) (lf 1071931485487185928) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893321) (lf 1135014318951071772) (lf 120959433146436) (lf 10268893321)) (node (lf 8120705081) (lf 7822131141761518780444) (lf 8120705081) (lf 8120705081)) (node (lf 138553297944788) (lf 1144052852273938528) (lf 138553297944788) (lf 138553297944788)) (node (lf 140203773386943) (lf 130849266024460) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014032031887) (lf 1026927928967725100) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557073053) (lf 9150539909450900865052) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 16577101844) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 108861181181966) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 8117414153830718210074) (lf 13221568645)) (node (lf 828755251310133384) (lf 117660831105096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 40136939708425) (lf 9372080988917983051816) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 15839158380) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 878300893584719896) (lf 891816085010481194) (lf 10403111059)) (node (lf 417827) (lf 5829873772398985314328) (lf 417827) (lf 417827)) (node (lf 14967038103) (lf 1144013269855109172) (lf 14967038103) (lf 14967038103)) (node (lf 2072701) (lf 9445732839631948070920) (lf 2072701) (lf 2072701))) (node (node (lf 120409073901723) (lf 86870747512862) (lf 8707854103567829532742) (lf 120409073901723)) (node (lf 33539064422427) (lf 8486258964412544385052) (lf 33539064422427) (lf 33539064422427)) (node (lf 105784551419033653416149022) (lf 1062947927477813256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14167680482238421270592) (lf 13288128524) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 6510092319) (lf 107214061436974) (lf 6510092319) (lf 6510092319)) (node (lf 4362592287) (lf 7084306415907579953182) (lf 4362592287) (lf 4362592287)) (node (lf 7315742763) (lf 90163376373796) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 8707556838504631844884) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134610055) (lf 3162479) (lf 8781541976481743814682) (lf 10134610055)) (node (lf 24741897609229) (lf 116561319559252) (lf 24741897609229) (lf 24741897609229)) (node (lf 128657491771530) (lf 9150449846254446313516) (lf 128657491771530) (lf 128657491771530)) (node (lf 7852564565) (lf 891787497707765768) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136283283) (lf 1116976279800709144) (lf 999920069864292394) (lf 117110136283283)) (node (lf 134702859460773) (lf 7084306412609045069848) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255152219) (lf 954868680561950784) (lf 8255152219) (lf 8255152219)) (node (lf 139105067180221) (lf 999880487445102604) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569883) (lf 864783496760524840) (lf 130856648556636) (lf 51131384569883)) (node (lf 35738222026781) (lf 7822203199355556839452) (lf 35738222026781) (lf 35738222026781)) (node (lf 1859683) (lf 135804584968204) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 1071986461069115404) (lf 3318163) (lf 3318163))) (node (node (lf 1017911383462019235) (lf 98965375418420) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325151) (lf 963857187447832606) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441399517228) (lf 122052099334186) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3408183) (lf 1071938082556952596) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 120956211920916) (lf 1138821)) (node (lf 125906229502117) (lf 1026922978950807610) (lf 125906229502117) (lf 125906229502117)) (node (lf 811075) (lf 9371729708147047514152) (lf 811075) (lf 811075)) (node (lf 13503584176538449985582) (lf 16577495108) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 221195) (lf 3219847) (lf 999889283538305060) (lf 221195)) (node (lf 3154468903) (lf 125357412614240) (lf 3154468903) (lf 3154468903)) (node (lf 12544200348022960848916) (lf 9372080991117006307372) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023655) (lf 84671522357256) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 107212853280796) (lf 8191345264005464424508) (lf 10671562903)) (node (lf 1564823) (lf 1116976278525444120) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 1144039658134208584) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138711704186634747966) (lf 999889283538255884) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120958896808084) (lf 837764098019508268) (lf 120958896808084) (lf 120958896808084)) (node (lf 106115557187765) (lf 7822284264148849655836) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681061) (lf 693635709898276884) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293455) (lf 1062927584633110542) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3539287) (lf 90170288537626) (lf 872488965)) (node (lf 15503515811) (lf 1026926277485690944) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 9298113868637915480104) (lf 1630279) (lf 1630279)) (node (lf 958547) (lf 14765416540) (lf 958547) (lf 958547))) (node (node (lf 783713206178758790) (lf 107215269134347) (lf 120957285662756) (lf 783713206178758790)) (node (lf 3154485289) (lf 1144039662764933220) (lf 3154485289) (lf 3154485289)) (node (lf 121510330671253) (lf 9372062977818008420398) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523833403) (lf 8191237149027105013768) (lf 8523833403) (lf 8523833403))) (node (node (lf 12416393353) (lf 774706006654812190) (lf 122058944790596) (lf 12416393353)) (node (lf 12416622761) (lf 9150296715071022415900) (lf 12416622761) (lf 12416622761)) (node (lf 138553297895580) (lf 135798812934152) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445881518900173848766) (lf 990895278289027084) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122608365592719) (lf 1135001673426501676) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 9371909845535072895004) (lf 139100905971885) (lf 139100905971885)) (node (lf 13208400238163494748198) (lf 84665818234906) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178785) (lf 129751902421006) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3457381) (lf 8781496940485470027802) (lf 1105927)) (node (lf 101166412497032) (lf 125353654517832) (lf 101166412497032) (lf 101166412497032)) (node (lf 745551) (lf 8412499018511429255212) (lf 745551) (lf 745551)) (node (lf 2056371) (lf 15973376110) (lf 2056371) (lf 2056371))) (node (node (lf 29138736029715) (lf 878307490654584856) (lf 891820483057057834) (lf 29138736029715)) (node (lf 1466531) (lf 6862891440528599253016) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 864793389479493690) (lf 16711868629) (lf 16711868629)) (node (lf 70926889361469) (lf 8781713103371979554824) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8043618171440365453450) (lf 1116979578335592478) (lf 8707863110767084290118) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 6641602571436743295004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612319) (lf 1153019920025387016) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304359002305) (lf 999920069864292364) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6510092313) (lf 1116999921649516590) (lf 6510092313) (lf 6510092313)) (node (lf 8523341883) (lf 774706003769131038) (lf 8523341883) (lf 8523341883)) (node (lf 7181459499) (lf 11006271524) (lf 7181459499) (lf 7181459499)) (node (lf 3211569) (lf 6936714443421567451156) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 8707854079378573721626) (lf 13356032135)) (node (lf 4094009381) (lf 1035944475614822484) (lf 4094009381) (lf 4094009381)) (node (lf 7449862223) (lf 1135001672419442732) (lf 7449862223) (lf 7449862223)) (node (lf 16712114405) (lf 1062924286097981448) (lf 16712114405) (lf 16712114405))) (node (node (lf 117110136316053) (lf 1143997877564981272) (lf 1153042459476590634) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 6420241640352802766872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 1026926274868412480) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653533) (lf 1153002877057400844) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4093878285) (lf 954870334661230632) (lf 129757271130206) (lf 4093878285)) (node (lf 68723570860085) (lf 9150368772665060474908) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772459235) (lf 2023436) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 81373390077966) (lf 3547567) (lf 3547567))) (node (node (lf 55528357437477) (lf 1035926879670681652) (lf 55528357437477) (lf 55528357437477)) (node (lf 532541) (lf 1134993975838244894) (lf 532541) (lf 532541)) (node (lf 16980484331) (lf 130853897093162) (lf 16980484331) (lf 16980484331)) (node (lf 3359035) (lf 103364025614356) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3326269) (lf 8191237155624174780436) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1144013270727770164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744829) (lf 774711499716657192) (lf 141300197744829) (lf 141300197744829)) (node (lf 16980484269) (lf 12616958003) (lf 16980484269) (lf 16980484269))) (node (node (lf 9740205152082650513412) (lf 3506547) (lf 8781650062872800903194) (lf 9740205152082650513412)) (node (lf 7315234829) (lf 1144030862913814612) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 963864884700430380) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 5682263782215928414216) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822122132367603810436) (lf 774704902311346204) (lf 15838576682) (lf 7822122132367603810436)) (node (lf 319511) (lf 783709904489005080) (lf 319511) (lf 319511)) (node (lf 14832853147) (lf 9298185939426093072448) (lf 14832853147) (lf 14832853147)) (node (lf 139104664395965) (lf 891797393312530444) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 1026927928699289640) (lf 9445804944504986124382) (lf 51131384569877)) (node (lf 35738221977629) (lf 810733701276532764) (lf 35738221977629) (lf 35738221977629)) (node (lf 8634112179769926238370) (lf 140749501890572) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260681) (lf 7231817309306648477710) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3195211) (lf 8707863083279293595668) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1135009370007896122) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 864783493874843688) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 990900777659367494) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206988890263601156) (lf 3539325) (lf 8707709969688055742500) (lf 1206988890263601156)) (node (lf 4228243471) (lf 138547794247776) (lf 4228243471) (lf 4228243471)) (node (lf 14295916741) (lf 8412580084404233699374) (lf 14295916741) (lf 14295916741)) (node (lf 1693419988264583224) (lf 90169080578056) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14429642887) (lf 107212853477404) (lf 140750105870396) (lf 14429642887)) (node (lf 1515577) (lf 9372080980121890029592) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 1144030862041153620) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358985951) (lf 103358119886860) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2080563215) (lf 107213927022636) (lf 2080563215) (lf 2080563215)) (node (lf 103916399665309) (lf 9371810766343270563868) (lf 103916399665309) (lf 103916399665309)) (node (lf 134705543946405) (lf 891794098066341908) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277077) (lf 7305793436785970806798) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3342685) (lf 990876586591207450) (lf 2483134469)) (node (lf 2751782921) (lf 1116999922857476160) (lf 2751782921) (lf 2751782921)) (node (lf 98531217785703672605851654) (lf 1134999473396383784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 111830139851395718072385586) (lf 1071977664975962163) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 878288798956634136) (lf 8707863092075386617892) (lf 1812111379)) (node (lf 167128854790184) (lf 1144040762276560998) (lf 167128854790184) (lf 167128854790184)) (node (lf 47834326425623) (lf 9298023803242437673012) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 8781541966586139164680) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590831888008332066826) (lf 864777999202385950) (lf 130855037943876) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 6641584557038233780252) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 882780298319126536) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808609) (lf 999906875724562444) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 999903581552427150) (lf 878300895061114926) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808194401697948) (lf 9150611967044938924060) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108016365720846502) (lf 10335182874) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227941) (lf 6051225691885624573972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3539303) (lf 107762474844186) (lf 1543626759)) (node (lf 90068884532266470469812234) (lf 138547794247752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 876635) (lf 9297969755648862617644) (lf 876635) (lf 876635)) (node (lf 8389599349) (lf 17181892736) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980732527781374738436) (lf 963877532842246168) (lf 1071964470836232234) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 6862900447727854010392) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14363033752) (lf 1116994970223116346) (lf 14363033752) (lf 14363033752)) (node (lf 114852675792889672658288700) (lf 1152999578522468364) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878299) (lf 774711504212951080) (lf 140750776959046) (lf 4093878299)) (node (lf 1126004373065261234) (lf 774704904257503260) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139652943757470) (lf 98417296834572) (lf 139652943757470) (lf 139652943757470)) (node (lf 17249050817) (lf 14898937868) (lf 17249050817) (lf 17249050817))) (node (node (lf 1335331) (lf 864790093830291508) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 8412499010814847860766) (lf 12953575583) (lf 12953575583)) (node (lf 16846282987) (lf 1071946878650048548) (lf 16846282987) (lf 16846282987)) (node (lf 3375413) (lf 8707601874500905631764) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 9445615752638705991700) (lf 286727)) (node (lf 99517145063587) (lf 102263910105146) (lf 99517145063587) (lf 99517145063587)) (node (lf 140750441922748) (lf 8486276985408123666472) (lf 140750441922748) (lf 140750441922748)) (node (lf 69826438324327) (lf 891820483057057843) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 92919001325703) (lf 3408249) (lf 140747824168986) (lf 92919001325703)) (node (lf 130304812884133) (lf 1026938372113596502) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 1135001672419639340) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 81372987424776) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7822230220957885309060) (lf 810733704162213916) (lf 7305793462074738245692) (lf 7822230220957885309060)) (node (lf 1515687) (lf 9150422813661565763608) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 1144030862041055304) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345000124) (lf 1062934181702746124) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730843) (lf 1134999474403246120) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 7822257242551085383708) (lf 68723839311901) (lf 68723839311901)) (node (lf 64328745918533) (lf 990890333842407438) (lf 64328745918533) (lf 64328745918533)) (node (lf 3244301) (lf 9445426598155821203470) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3342667) (lf 130851816718356) (lf 1335435)) (node (lf 3154452519) (lf 107215269199936) (lf 3154452519) (lf 3154452519)) (node (lf 11953940559313576148996) (lf 9298023796645367906344) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1144045712696983726) (lf 16577511494) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961448981879698046982) (lf 3441023) (lf 107763145932836) (lf 9961448981879698046982)) (node (lf 131404458745999) (lf 1035953267949748324) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804037) (lf 963865984212058158) (lf 14832804037) (lf 14832804037)) (node (lf 17249018041) (lf 999873890375516168) (lf 17249018041) (lf 17249018041))) (node (node (lf 3825410057) (lf 1116978478823964700) (lf 8781541999571487998020) (lf 3825410057)) (node (lf 8120639541) (lf 6862900449926877265948) (lf 8120639541) (lf 8120639541)) (node (lf 121510733455517) (lf 1144040757645852768) (lf 121510733455517) (lf 121510733455517)) (node (lf 140204578824415) (lf 122052099260428) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6375858207) (lf 94567328907308) (lf 6375858207) (lf 6375858207)) (node (lf 106115557138605) (lf 1144000075715379228) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099004218327990436) (lf 9932529684) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408153) (lf 8781532962685419290638) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3277151) (lf 1071941381091835930) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 1144021520621748288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 126457193447558) (lf 9298194933431208296488) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007251) (lf 1062971569863491678) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 783709907374686232) (lf 140748495257636) (lf 10134659219)) (node (lf 1466419) (lf 1144050657881211000) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 1035926877187604532) (lf 14967038163) (lf 14967038163)) (node (lf 16846250171) (lf 9445723832432693313544) (lf 16846250171) (lf 16846250171))) (node (node (lf 87421711769747) (lf 954849991749959710) (lf 9445804930211334963268) (lf 87421711769747)) (node (lf 9150449853405299277976) (lf 7895963154052764991516) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364451359) (lf 12013600776) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590849) (lf 1153029265336860684) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6509813789) (lf 954870335063883822) (lf 6509813789) (lf 6509813789)) (node (lf 1564735) (lf 9372062967922403770396) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 1062934181702950938) (lf 1925227) (lf 1925227)) (node (lf 3457321) (lf 8117261028144852451348) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 8117459189826991996954) (lf 10134560903)) (node (lf 4094009387) (lf 963886877818667092) (lf 4094009387) (lf 4094009387)) (node (lf 1925339) (lf 864785691287486508) (lf 1925339) (lf 1925339)) (node (lf 8389566565) (lf 74769609359368) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516071190675) (lf 1026927927625547800) (lf 1062958370958917674) (lf 99516071190675)) (node (lf 103916265447573) (lf 6346436649659320827928) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 1116998268757803072) (lf 1794139) (lf 1794139)) (node (lf 141304224768221) (lf 846758097832804364) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51129237069845) (lf 878300894658461736) (lf 8707863122861712195676) (lf 51129237069845)) (node (lf 1548349) (lf 9371720694350722990108) (lf 1548349) (lf 1548349)) (node (lf 8657838175) (lf 120958292295692) (lf 8657838175) (lf 8657838175)) (node (lf 3195139) (lf 15838576652) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 954862086377865268) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 7822284265248361283614) (lf 17114325179) (lf 17114325179)) (node (lf 68726792429613) (lf 108859637678122) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506485) (lf 999880487445282836) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 8781541973183208931348) (lf 548899)) (node (lf 95119098552453) (lf 963877535123947578) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 783718700582027304) (lf 565315) (lf 565315)) (node (lf 13503584176538450182222) (lf 13153894451) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 756688309476966532) (lf 3506553) (lf 846766893926006820) (lf 756688309476966532)) (node (lf 129754989961380) (lf 1135024766928781398) (lf 129754989961380) (lf 129754989961380)) (node (lf 51132995510293) (lf 9371972904725949218860) (lf 51132995510293) (lf 51132995510293)) (node (lf 974935) (lf 693629112224530440) (lf 974935) (lf 974935))) (node (node (lf 5838725143) (lf 864776899690758172) (lf 8781532987974186729532) (lf 5838725143)) (node (lf 1466535) (lf 9371810764144247308312) (lf 1466535) (lf 1466535)) (node (lf 68725987057755) (lf 136347495694408) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089087) (lf 846766893925957644) (lf 2089087) (lf 2089087))) (node (node (lf 990895282651873428) (lf 878297596391964716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 95507501207548606221221916) (lf 9297996768450533867548) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13134604257418382426148) (lf 16577052686) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162383) (lf 846754799298101262) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3359063) (lf 6936714446720102334490) (lf 1597603)) (node (lf 11745435815) (lf 963877535526600768) (lf 11745435815) (lf 11745435815)) (node (lf 125357547602052) (lf 1134999473396187176) (lf 125357547602052) (lf 125357547602052)) (node (lf 2105581) (lf 1153030364848906310) (lf 2105581) (lf 2105581))) (node (node (lf 81605370723245044522893318) (lf 107213926793227) (lf 108862657576996) (lf 81605370723245044522893318)) (node (lf 130854635823246) (lf 1135032459752079460) (lf 130854635823246) (lf 130854635823246)) (node (lf 14295802005) (lf 1135002771931267118) (lf 14295802005) (lf 14295802005)) (node (lf 8389615723) (lf 1152996279987814408) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715094446217) (lf 1144000076588236828) (lf 8707854102468317904964) (lf 101715094446217)) (node (lf 8120639529) (lf 7895918118056491204636) (lf 8120639529) (lf 8120639529)) (node (lf 121510666338460) (lf 9372081032898448162936) (lf 121510666338460) (lf 121510666338460)) (node (lf 9445881521099734106334) (lf 140746078633996) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218076303) (lf 1035935128222482476) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472877) (lf 9298113862040845713436) (lf 139101174472877) (lf 139101174472877)) (node (lf 61029808365639) (lf 1062930883168067604) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277083) (lf 120955809267726) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 8191201130125690634266) (lf 11074183301)) (node (lf 101166412513444) (lf 6443040779) (lf 101166412513444) (lf 101166412513444)) (node (lf 180324806475844) (lf 7084333445201925619756) (lf 180324806475844) (lf 180324806475844)) (node (lf 2023603) (lf 15838666860) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 837753102903230488) (lf 990895278289027114) (lf 14161240211)) (node (lf 417811) (lf 6198808653873847435288) (lf 417811) (lf 417811)) (node (lf 14430036119) (lf 9298276004821570879540) (lf 14430036119) (lf 14430036119)) (node (lf 68727732019293) (lf 129751499767816) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6862900449933387776138) (lf 107212987695134) (lf 8781641079862801956934) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 9297915703657241051164) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1062924286836965384) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14167680482238152835136) (lf 1062958370958917644) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 4362313753) (lf 1026916381881040942) (lf 4362313753) (lf 4362313753)) (node (lf 8523358271) (lf 756691605259616286) (lf 8523358271) (lf 8523358271)) (node (lf 7449960547) (lf 1112496871106445348) (lf 7449960547) (lf 7449960547)) (node (lf 3309867) (lf 8781343814799604269076) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3211631) (lf 9445624763136495632410) (lf 11208351879)) (node (lf 33538124898317) (lf 1026937272601968724) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989319) (lf 9298023798844391161900) (lf 6375989319) (lf 6375989319)) (node (lf 7852564533) (lf 990866690986311688) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339658901) (lf 1116999920173121560) (lf 14764703786) (lf 99516339658901)) (node (lf 134702859460757) (lf 756688306724732952) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869851) (lf 9298113881832055013440) (lf 6241869851) (lf 6241869851)) (node (lf 139105067049149) (lf 9932275724) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946329101) (lf 878307491728326696) (lf 140752253354076) (lf 1946329101)) (node (lf 68723839311931) (lf 7895990175650529263644) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 417804) (lf 6913040483) (lf 6913040483)) (node (lf 3326211) (lf 1153051255569743884) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 107214464090164) (lf 1351717) (lf 1351717)) (node (lf 9371810785588751483038) (lf 86867861635102) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13429788191944845590572) (lf 135804584968234) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424567) (lf 1153002877057581076) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 8707854076080038838292) (lf 1204357)) (node (lf 125906229436549) (lf 1026927929907249210) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 7084360464600666636328) (lf 1614019) (lf 1614019)) (node (lf 13503584176538181550126) (lf 1153029268759904324) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 352267) (lf 3375485) (lf 11006197796) (lf 352267)) (node (lf 4228243499) (lf 126453166162016) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879316) (lf 7084360467899201519662) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023639) (lf 8707556831907562078216) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 954848892238331932) (lf 120958896275516) (lf 14429659287)) (node (lf 2023615) (lf 1134990677303361560) (lf 2023615) (lf 2023615)) (node (lf 68725987057693) (lf 1135043453861691464) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634616894) (lf 11006148620) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 837764093187670060) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 864776896805077020) (lf 106115557187757) (lf 106115557187757)) (node (lf 125909316706469) (lf 738671706172063764) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326223) (lf 1152999578522697742) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 8707601877799440515098) (lf 1409359877)) (node (lf 15503581351) (lf 1026927930309902400) (lf 15503581351) (lf 15503581351)) (node (lf 56630151028807) (lf 9371900844932887904296) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007715) (lf 14764925020) (lf 1007715) (lf 1007715))) (node (node (lf 1171593) (lf 125357412614155) (lf 8707854084876131860516) (lf 1171593)) (node (lf 4362461229) (lf 1117019160754192486) (lf 4362461229) (lf 4362461229)) (node (lf 134705007206549) (lf 7084387492795500675124) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255266875) (lf 107761266884616) (lf 8255266875) (lf 8255266875))) (node (node (lf 828746454143238280) (lf 783713205909569566) (lf 8707863109667572662340) (lf 828746454143238280)) (node (lf 12416622745) (lf 9297870667660967264284) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 693629112828510216) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 12616957964) (lf 2105473) (lf 2105473))) (node (node (lf 855771350710796430) (lf 1135014320024813612) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971869) (lf 1026906483659112476) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526599) (lf 98416625795098) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211553) (lf 130851414065166) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1006706695) (lf 3359079) (lf 9445579727140221845530) (lf 1006706695)) (node (lf 32438747504683) (lf 126453166161992) (lf 32438747504683) (lf 32438747504683)) (node (lf 876623) (lf 6862999537914772619308) (lf 876623) (lf 876623)) (node (lf 1859795) (lf 15972884590) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 107212584845336) (lf 990899676335603754) (lf 29139004497941)) (node (lf 1466515) (lf 7084252369413516525592) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 9298023806540972556346) (lf 14430150809) (lf 14430150809)) (node (lf 68727329366109) (lf 9445795890026731372552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618172539877081226) (lf 1116999920575774750) (lf 8781650087062056714310) (lf 8043618172539877081226)) (node (lf 105016045559963) (lf 6862963500321660567580) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579551) (lf 1152996279988445192) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249067257) (lf 14764703756) (lf 17249067257) (lf 17249067257))) (node (node (lf 1297071879068287000) (lf 1135002772938129454) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523341871) (lf 8412490003615593103390) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 12013830180) (lf 16040960235) (lf 16040960235)) (node (lf 3244337) (lf 7231862348601457147924) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3482023) (lf 8781641055673546145818) (lf 1122313)) (node (lf 3020201997) (lf 1117009265149542484) (lf 3020201997) (lf 3020201997)) (node (lf 6375989263) (lf 1144008871808401452) (lf 6375989263) (lf 6375989263)) (node (lf 16712114389) (lf 1071931485486940168) (lf 16712114389) (lf 16712114389))) (node (node (lf 99516339626117) (lf 1144021517937393688) (lf 14898937898) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 774702705234247704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586587) (lf 1035933474257371200) (lf 6107586587) (lf 6107586587)) (node (lf 141304224653501) (lf 738675003700232204) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6241361933) (lf 963862688562855976) (lf 130856782774366) (lf 6241361933)) (node (lf 33539064438813) (lf 9297942725255005323292) (lf 33539064438813) (lf 33539064438813)) (node (lf 15369789603) (lf 129749620252684) (lf 15369789603) (lf 15369789603)) (node (lf 3383707) (lf 8707529813608332689422) (lf 3383707) (lf 3383707))) (node (node (lf 55528894308389) (lf 1116991672963498036) (lf 55528894308389) (lf 55528894308389)) (node (lf 8657575997) (lf 1144001175227203614) (lf 8657575997) (lf 8657575997)) (node (lf 139104127639781) (lf 140746078707754) (lf 139104127639781) (lf 139104127639781)) (node (lf 3391803) (lf 8707709960891962720276) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 107762072190996) (lf 286725)) (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304824) (lf 7895981175048344272936) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104127590573) (lf 12617932860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9740205152083657170950) (lf 3539315) (lf 9445732849527552720922) (lf 9740205152083657170950)) (node (lf 33538124849165) (lf 1144030866671910996) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 9371909854331165917228) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 6051198663690790535176) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309074) (lf 878296495806578716) (lf 15972810794) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 8412499007516312977432) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 9298276011418640646208) (lf 14967070931) (lf 14967070931)) (node (lf 139104127525053) (lf 990876586591076364) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569869) (lf 1035920282600914984) (lf 130857722298476) (lf 51131384569869)) (node (lf 68723839311925) (lf 9297969746852769595420) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 140754065293324) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 84671925010446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3244363) (lf 8781650059574266019860) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1135014320964337722) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 8412580081105698816040) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114718383) (lf 13288128563) (lf 17114718383) (lf 17114718383))) (node (node (lf 1206988891270258698) (lf 3359103) (lf 7305793448880598712356) (lf 1206988891270258698)) (node (lf 7449468943) (lf 138551552344160) (lf 7449468943) (lf 7449468943)) (node (lf 14295916693) (lf 95663954657326) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756623416) (lf 8707601867903835865096) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1253401) (lf 1026906486276390940) (lf 8117459212916736180292) (lf 1253401)) (node (lf 4362543157) (lf 6198817663272125448220) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 9372081013107238862932) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985919) (lf 107756703268876) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6375596055) (lf 954857688331354156) (lf 6375596055) (lf 6375596055)) (node (lf 139100906021045) (lf 954848888547246108) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008066820260036) (lf 990873288056397844) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326229) (lf 8117450176030667472910) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 999883785980166170) (lf 4630618117)) (node (lf 3825541157) (lf 1135012668542779456) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 1144006672785342504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023669) (lf 14899634270) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 756688309610414104) (lf 8781650068370359042084) (lf 1812127763)) (node (lf 167130062766124) (lf 1135043454868357240) (lf 167130062766124) (lf 167130062766124)) (node (lf 52232641372183) (lf 98962489540660) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114816747) (lf 9445624753240890982408) (lf 17114816747) (lf 17114816747))) (node (node (lf 85232590957989897477251082) (lf 878307491057238046) (lf 140750642741316) (lf 85232590957989897477251082)) (node (lf 12416524441) (lf 6862945485923151052828) (lf 12416524441) (lf 12416524441)) (node (lf 53332689936415) (lf 882780301741817864) (lf 53332689936415) (lf 53332689936415)) (node (lf 70927023808577) (lf 13153894412) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140077751713934) (lf 878307492130979886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401632412) (lf 9298185919634883772444) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108012517094375590) (lf 12013748250) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309861) (lf 693635709294297108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 8707745992987516633114) (lf 2617368583)) (node (lf 90068884532267569981440010) (lf 138551552344136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328519692063621130) (lf 7084387488397454164012) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8121131109) (lf 666607512983797768) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980840616371656237074) (lf 83572212629528) (lf 1153029265336860714) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337364) (lf 7084261376612771282968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136353804877976) (lf 9298276008120105762874) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672121417788) (lf 693635708220506124) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6241361947) (lf 878296496611885096) (lf 8781713137456840015942) (lf 6241361947)) (node (lf 9224227824150620029082) (lf 8412490002516081475612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144036915530088606) (lf 135800692178956) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17249018049) (lf 1062971565098647564) (lf 17249018049) (lf 17249018049))) (node (node (lf 2885984291) (lf 878307492533633076) (lf 2885984291) (lf 2885984291)) (node (lf 17114341567) (lf 810734800788160542) (lf 17114341567) (lf 17114341567)) (node (lf 1126030764565946594) (lf 1153011673151234084) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3391797) (lf 9445471637450629873684) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 8117459186528457113620) (lf 548871)) (node (lf 99517413499043) (lf 107214866546746) (lf 99517413499043) (lf 99517413499043)) (node (lf 140750441922744) (lf 9150359772062875484200) (lf 140750441922744) (lf 140750441922744)) (node (lf 69826438324271) (lf 891820486345408580) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268778629) (lf 3424633) (lf 8781713113267584204826) (lf 10268778629)) (node (lf 12617883812) (lf 1026938375871692886) (lf 12617883812) (lf 12617883812)) (node (lf 51132995625029) (lf 1144008871808598060) (lf 51132995625029) (lf 51132995625029)) (node (lf 991351) (lf 8707529810309797806088) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 878300893853155356) (lf 8117450201319434911804) (lf 1237015)) (node (lf 1515671) (lf 864774696171208728) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 117654187327560) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513899808129212) (lf 1071941381091704844) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730837) (lf 1135014319756378152) (lf 121508719730837) (lf 121508719730837)) (node (lf 33538661785629) (lf 837755299040804892) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930162274341) (lf 9529876494) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260685) (lf 7231862345302922264590) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3375445) (lf 140747421515796) (lf 1597579)) (node (lf 6912548903) (lf 954868683447631936) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910645915652) (lf 9371810772940340330536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17248936173) (lf 1071965574978715718) (lf 17248936173) (lf 17248936173))) (node (node (lf 9961593097067773902854) (lf 3539327) (lf 8781532974780047196196) (lf 9961593097067773902854)) (node (lf 104465350049934) (lf 1035953271707844708) (lf 104465350049934) (lf 104465350049934)) (node (lf 16443482325) (lf 1026916379263762478) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315284664) (lf 9127149576) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330428896601853558792) (lf 1116999920441557020) (lf 9445624786226239815748) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 7084261378811794538524) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 1135043453861691488) (lf 139103053766813) (lf 139103053766813)) (node (lf 140204578824383) (lf 344076) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 52228882915343) (lf 107213927219244) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 954848889352650780) (lf 106115557138589) (lf 106115557138589)) (node (lf 9003074083391570215076) (lf 12013699092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162395) (lf 9445615749340171108366) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 1153006175592464410) (lf 10000343173)) (node (lf 92919941079177) (lf 116557561364552) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 9298275998224501112872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007219) (lf 1112518865231642718) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 878297595049787416) (lf 8781713118765142343716) (lf 10403094675)) (node (lf 434227) (lf 1144052853146370172) (lf 434227) (lf 434227)) (node (lf 14430134471) (lf 1116991671688233012) (lf 14430134471) (lf 14430134471)) (node (lf 16846119099) (lf 122054918258696) (lf 16846119099) (lf 16846119099))) (node (node (lf 102815008792731) (lf 954870333990141982) (lf 8191345269503022563398) (lf 102815008792731)) (node (lf 1531963) (lf 756690505747988508) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 9127780360) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889394241) (lf 990900775847247884) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 4362330137) (lf 963877534318641198) (lf 4362330137) (lf 4362330137)) (node (lf 4362592315) (lf 9372080982320913285148) (lf 4362592315) (lf 4362592315)) (node (lf 7449976939) (lf 1062934182441615386) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 8191048004439824875540) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 108861986488346) (lf 11208302727)) (node (lf 3020251149) (lf 963886881576763476) (lf 3020251149) (lf 3020251149)) (node (lf 1794187) (lf 864785692898099244) (lf 1794187) (lf 1794187)) (node (lf 8389566549) (lf 846751500762972168) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626131) (lf 1035911486507892760) (lf 1071965570347876394) (lf 99516339626131)) (node (lf 101716973625493) (lf 6420223625954293252120) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376104027) (lf 1135012667535720512) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768189) (lf 882786895388639244) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 33537051025421) (lf 837761898996252712) (lf 9445732885811436437596) (lf 33537051025421)) (node (lf 35738222026805) (lf 6862972507520915324956) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838173) (lf 135804450734092) (lf 8657838173) (lf 8657838173)) (node (lf 3227907) (lf 15972810764) (lf 3227907) (lf 3227907))) (node (node (lf 15235063971) (lf 954870335466537012) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 864777996316704798) (lf 12819226783) (lf 12819226783)) (node (lf 1639378441399517284) (lf 120952453488682) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522869) (lf 9932455956) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 9445624759837960749076) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 102263910301754) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 9150368779262130241576) (lf 581699) (lf 581699)) (node (lf 13503584176538450182190) (lf 13154803780) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 106507) (lf 3539321) (lf 882795691481841700) (lf 106507)) (node (lf 129754989961380) (lf 1144031966183538774) (lf 129754989961380) (lf 129754989961380)) (node (lf 64327672045589) (lf 9298276000423524368428) (lf 64327672045589) (lf 64327672045589)) (node (lf 2040055) (lf 8117261021547782684680) (lf 2040055) (lf 2040055))) (node (node (lf 84023517438318590189256710) (lf 878307490923020316) (lf 108864268189756) (lf 84023517438318590189256710)) (node (lf 1466519) (lf 83569326751768) (lf 1466519) (lf 1466519)) (node (lf 68725718605909) (lf 138546787385416) (lf 68725718605909) (lf 68725718605909)) (node (lf 70927023726687) (lf 882795691481792524) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 120958896808090) (lf 810742500255236140) (lf 120958896808090) (lf 120958896808090)) (node (lf 95509714830349899919622172) (lf 9371783744745506291740) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13134604253569890156580) (lf 1112518859862933518) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211535) (lf 882783596853936142) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7231862351899992031258) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 105562445185088) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276495052932) (lf 1144006672785145896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17181819116) (lf 1153057307581481030) (lf 17181819116) (lf 17181819116))) (node (node (lf 10671480967) (lf 107214061027339) (lf 9445624768634053771300) (lf 10671480967)) (node (lf 1071961176664227982) (lf 1135032463510175844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 1144009971320225838) (lf 16443416725) (lf 16443416725)) (node (lf 8389615707) (lf 8117414143935113560072) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876937) (lf 1144021518205829148) (lf 8781641078763290329156) (lf 10268876937)) (node (lf 8120639513) (lf 711654509474201628) (lf 8120639513) (lf 8120639513)) (node (lf 138553297944732) (lf 135800021213210) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445881521099734106302) (lf 882808885621522444) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365592731) (lf 1116987274916986924) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472861) (lf 9371900838335818137628) (lf 139101174472861) (lf 139101174472861)) (node (lf 61029808136231) (lf 1062930883906732052) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293467) (lf 122055320911886) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 103364428267546) (lf 13221666949)) (node (lf 92919873962120) (lf 9328918600) (lf 92919873962120) (lf 92919873962120)) (node (lf 1477220814650114056) (lf 783720897994670124) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2056419) (lf 16577822828) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 878304192119652376) (lf 12616957994) (lf 7748434236364146507923)) (node (lf 1482931) (lf 6346382606463792283672) (lf 1482931) (lf 1482931)) (node (lf 122609976631495) (lf 9372062981116543303732) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926889492573) (lf 130851011411976) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043492070650799079562) (lf 1026907585788018718) (lf 9445723866517553774662) (lf 8043492070650799079562)) (node (lf 67623924883483) (lf 9371702679952213475356) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202699612375) (lf 1112518859460280328) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002361) (lf 1071965570347876364) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6509797401) (lf 1026927929101942830) (lf 6509797401) (lf 6509797401)) (node (lf 4228341807) (lf 6420241643651337650206) (lf 4228341807) (lf 4228341807)) (node (lf 8255299691) (lf 990882084149420068) (lf 8255299691) (lf 8255299691)) (node (lf 3326251) (lf 9445426601454356086804) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 8191345245313766752282) (lf 13355835527)) (node (lf 59927477723179) (lf 1026937276360065108) (lf 59927477723179) (lf 59927477723179)) (node (lf 7449731143) (lf 9371810775139363586092) (lf 7449731143) (lf 7449731143)) (node (lf 7852433461) (lf 999873890375270408) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525703317) (lf 1134990678310223896) (lf 1062970465587003434) (lf 117108525703317)) (node (lf 134702322458773) (lf 9150341748868272947224) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087635) (lf 9371900858127027437632) (lf 6376087635) (lf 6376087635)) (node (lf 141304224719069) (lf 1062930883167813644) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4093878293) (lf 107213658587176) (lf 8781713149551467921500) (lf 4093878293)) (node (lf 33539064504365) (lf 783712103512260636) (lf 33539064504365) (lf 33539064504365)) (node (lf 7181475939) (lf 1466380) (lf 7181475939) (lf 7181475939)) (node (lf 3416479) (lf 6051198666989325418510) (lf 3416479) (lf 3416479))) (node (node (lf 55528894275619) (lf 1026919680415924276) (lf 55528894275619) (lf 55528894275619)) (node (lf 1581121) (lf 1144001175227007006) (lf 1581121) (lf 1581121)) (node (lf 1639378441399468076) (lf 417834) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3473719) (lf 7231970434992514236436) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 8781641052375011262484) (lf 1335429)) (node (lf 6641602578041397330052) (lf 1035935129162006586) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 810740298346299432) (lf 1630403) (lf 1630403)) (node (lf 16040943847) (lf 1153029265337278532) (lf 16040943847) (lf 16040943847))) (node (node (lf 1171595) (lf 3391869) (lf 1062939679261016100) (lf 1171595)) (node (lf 3154468879) (lf 126456924258400) (lf 3154468879) (lf 3154468879)) (node (lf 12544308434414017740820) (lf 810743596881182766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 738665108498317320) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 954870333855924252) (lf 122058407919676) (lf 10671546515)) (node (lf 1368215) (lf 1143997876692320280) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 1144050653250650184) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711701987074490430) (lf 1062939679260966924) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2080595991) (lf 878304193461829676) (lf 2080595991) (lf 2080595991)) (node (lf 106115557187741) (lf 8412580074508629049372) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081079493) (lf 81367283351572) (lf 134706081079493) (lf 134706081079493)) (node (lf 3522835) (lf 7231970431693979353102) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483101701) (lf 3195229) (lf 846761396367867930) (lf 2483101701)) (node (lf 15503515783) (lf 1035933476740448320) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 1026913080728879144) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007699) (lf 16577691740) (lf 1007699) (lf 1007699))) (node (node (lf 1163400) (lf 702645114081869848) (lf 8781641061171104284708) (lf 1163400)) (node (lf 4362461225) (lf 1117019164512288870) (lf 4362461225) (lf 4362461225)) (node (lf 9003002017000365523092) (lf 837768493180338228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114833147) (lf 8707745983091911983112) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269787) (lf 783713201077731358) (lf 8781650085962545086532) (lf 1269787)) (node (lf 16711622837) (lf 9371657643955939688476) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 738665109102297096) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023841401) (lf 1071960072789655564) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 999886538786652302) (lf 1144008872681259052) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905906333) (lf 1116978477548699676) (lf 139100905906333) (lf 139100905906333)) (node (lf 127008828350631) (lf 990876586591281178) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277089) (lf 140747018862606) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1543577607) (lf 3408231) (lf 7305793443383040573466) (lf 1543577607)) (node (lf 90067113590792198824411146) (lf 126456924258376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 647179) (lf 7084360466799689891884) (lf 647179) (lf 647179)) (node (lf 1859763) (lf 17180917811) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 954846693215076376) (lf 999906875724562474) (lf 46732801155093)) (node (lf 1482805) (lf 702645111196188696) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 9371810782835944980538) (lf 16711868569) (lf 16711868569)) (node (lf 68726792364093) (lf 9445804897225986129928) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 1134993976845107230) (lf 9445732873716808532038) (lf 1286173)) (node (lf 138001528627387) (lf 7084324429206577840156) (lf 138001528627387) (lf 138001528627387)) (node (lf 139652943790294) (lf 1153057303420731400) (lf 139652943790294) (lf 139652943790294)) (node (lf 17249067201) (lf 1062970465587003404) (lf 17249067201) (lf 17249067201))) (node (node (lf 1297089471254331416) (lf 1135014320159031342) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8523341855) (lf 9371720695450234617886) (lf 8523341855) (lf 8523341855)) (node (lf 15906726115) (lf 11006828580) (lf 15906726115) (lf 15906726115)) (node (lf 3260721) (lf 7305649324896429572116) (lf 3260721) (lf 3260721)))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 9445723842328297963546) (lf 40134926082057)) (node (lf 7315234853) (lf 1117009268907638868) (lf 7315234853) (lf 7315234853)) (node (lf 7449731087) (lf 954857685445673004) (lf 7449731087) (lf 7449731087)) (node (lf 16712114357) (lf 1152996279987568648) (lf 16712114357) (lf 16712114357))) (node (node (lf 117110136348821) (lf 756690508633669660) (lf 1062971565098647594) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 8412490000317058220056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087323) (lf 1116998268757999680) (lf 14967087323) (lf 14967087323)) (node (lf 141304224522429) (lf 84665214124044) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6241624093) (lf 92368305651752) (lf 140752387571806) (lf 6241624093)) (node (lf 68723570860077) (lf 9371729701549977747484) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772475619) (lf 129754385448972) (lf 15772475619) (lf 15772475619)) (node (lf 3178761) (lf 8781316789903305113614) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 1116999922052169780) (lf 55528894341157) (lf 55528894341157)) (node (lf 8657575997) (lf 9298275992726942973982) (lf 8657575997) (lf 8657575997)) (node (lf 139104127639725) (lf 140749501890602) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522875) (lf 8781496937186935144468) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 8707745989688981749780) (lf 90119)) (node (lf 88255274414894044227608580) (lf 864793392365174842) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231151800) (lf 774711501327269928) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1135037413930598572) (lf 12617441340) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9740205152083657170948) (lf 3252619) (lf 129752707727386) (lf 9740205152083657170948)) (node (lf 59926403915789) (lf 117657073090646) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1026915279752134700) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 8117233999950018412552) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230218758660702340) (lf 783712106397941788) (lf 17180917802) (lf 7822230218758660702340)) (node (lf 1515699) (lf 9150368770466037219352) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 9372062987713613070400) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345131228) (lf 999883785980035084) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386186389) (lf 1116985075893731368) (lf 140753327095916) (lf 103914386186389)) (node (lf 35738221912093) (lf 9371756723147742019612) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162520133) (lf 806225706689396750) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178765) (lf 8707556835206096961550) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3260747) (lf 9445732846229017837588) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1144021520219095098) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530236715013) (lf 8486367057400671240232) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407411994799) (lf 13289021510) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 8117450188125295378468) (lf 9887652997285959254020)) (node (lf 61026049810447) (lf 139647305891936) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510330785989) (lf 1135002771931070510) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018101) (lf 8781388844198808289288) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677910025) (lf 1026927927893983260) (lf 8191246189211708604484) (lf 1677910025)) (node (lf 3825639465) (lf 6346391615862070296604) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 9150621006130030886998) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358887647) (lf 108856349114380) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112399) (lf 954870334929666092) (lf 4228112399) (lf 4228112399)) (node (lf 103916399599773) (lf 85768350007324) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008066820260004) (lf 1112510064172433428) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277079) (lf 8191237152325639897102) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3211615) (lf 10335109146) (lf 2483200005)) (node (lf 2751766537) (lf 1135014321366990912) (lf 2751766537) (lf 2751766537)) (node (lf 126458200121538) (lf 9298185926231953539112) (lf 126458200121538) (lf 126458200121538)) (node (lf 2056437) (lf 14899142750) (lf 2056437) (lf 2056437))) (node (node (lf 5570256915) (lf 774702708119928856) (lf 129753378816036) (lf 5570256915)) (node (lf 167130062766120) (lf 1135043458626453624) (lf 167130062766120) (lf 167130062766120)) (node (lf 12618104422856248672278) (lf 1144013269854912564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114816731) (lf 120955406614536) (lf 17114816731) (lf 17114816731))) (node (node (lf 85232590957988797898440714) (lf 86870747316254) (lf 8781713136357328388164) (lf 85232590957988797898440714)) (node (lf 16711622825) (lf 7084306414808068325404) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 999873890375589896) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023611969) (lf 1062957271447273484) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 2080612377) (lf 95666840338478) (lf 2080612377) (lf 2080612377)) (node (lf 9298010295745849426076) (lf 9371972895929856196636) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108016365720617126) (lf 10335739930) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375401) (lf 6936669407425293664276) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 8781532969282489057306) (lf 4764852231)) (node (lf 1417261) (lf 139647305891912) (lf 1417261) (lf 1417261)) (node (lf 1794243) (lf 8412553061706957799468) (lf 1794243) (lf 1794243)) (node (lf 8121131093) (lf 693629111150673928) (lf 8121131093) (lf 8121131093))) (node (node (lf 83418980840616371454885892) (lf 107212585041944) (lf 999907975236206634) (lf 83418980840616371454885892)) (node (lf 93091568007182266614972436) (lf 711652308840333336) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16644751512) (lf 9372062984415078187066) (lf 16644751512) (lf 16644751512)) (node (lf 114852565098911132447113276) (lf 738671705165299724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15944730714125) (lf 878297596123529256) (lf 9445795924111591833670) (lf 15944730714125)) (node (lf 1126003273486450842) (lf 9150359765465805717532) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329693) (lf 12012830732) (lf 70925010329693) (lf 70925010329693)) (node (lf 1157564759124410560) (lf 1071978764487606284) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 2886000675) (lf 98965375221812) (lf 2886000675) (lf 2886000675)) (node (lf 12819325103) (lf 837756398552432670) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 103358119960618) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 882786895388819476) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 108861583835156) (lf 286739)) (node (lf 125906229436579) (lf 954865384912748602) (lf 125906229436579) (lf 125906229436579)) (node (lf 140750441906360) (lf 9297933724652820332584) (lf 140750441906360) (lf 140750441906360)) (node (lf 69826438291503) (lf 999906875724562483) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11342520453) (lf 3449251) (lf 9445795899922336022554) (lf 11342520453)) (node (lf 15839109284) (lf 1117010364661170262) (lf 15839109284) (lf 15839109284)) (node (lf 51132995624981) (lf 9150611975841031946284) (lf 51132995624981) (lf 51132995624981)) (node (lf 1040503) (lf 8781316786604770230280) (lf 1040503) (lf 1040503))) (node (node (lf 2080579607) (lf 837755301926486044) (lf 107764756545596) (lf 2080579607)) (node (lf 2023609) (lf 864774697781821464) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 1144031961552699464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9335178535360133824700) (lf 1153006175592333324) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103364630364308) (lf 1144006673658003496) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570810925) (lf 8412553052910864777244) (lf 68723570810925) (lf 68723570810925)) (node (lf 64328208785445) (lf 12013649934) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293453) (lf 90169483231246) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3391829) (lf 9445795896623801139220) (lf 1335443)) (node (lf 6912598055) (lf 954870336271843392) (lf 6912598055) (lf 6912598055)) (node (lf 125358554259650) (lf 92365419773992) (lf 125358554259650) (lf 125358554259650)) (node (lf 1958125) (lf 1112519963132674118) (lf 1958125) (lf 1958125))) (node (node (lf 9961593105863866925062) (lf 3211649) (lf 9445615761434799013924) (lf 9961593105863866925062)) (node (lf 130854635823270) (lf 1117018061242564708) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832803989) (lf 1035923578652721198) (lf 14832803989) (lf 14832803989)) (node (lf 2056315) (lf 1062924286098227208) (lf 2056315) (lf 2056315))) (node (node (lf 10268893333) (lf 1134992877333479452) (lf 8191345268403510935620) (lf 10268893333)) (node (lf 4362543129) (lf 711654507863588892) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 1144050653250650208) (lf 139103053717661) (lf 139103053717661)) (node (lf 140204578693311) (lf 129749620178956) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 87421577519247) (lf 1026915282369413164) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 8412670146501176623132) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008066820014244) (lf 9933086740) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195163) (lf 8117459183229922230286) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 7231970438291049119770) (lf 11074084997)) (node (lf 101716168319113) (lf 116561319460936) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575395639430) (lf 9372062974519473537064) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056439) (lf 15838576691) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 810731505138958360) (lf 882808885621522474) (lf 14161191059)) (node (lf 483379) (lf 1144052856904466556) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 1135006070466150452) (lf 14967038151) (lf 14967038151)) (node (lf 9372081034554964132026) (lf 8707863076682223829000) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120407194837147) (lf 963877533244899358) (lf 120959567364166) (lf 120407194837147)) (node (lf 34638710399003) (lf 8412471988117571960860) (lf 34638710399003) (lf 34638710399003)) (node (lf 105785658228184424664186958) (lf 16577003528) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926620958785) (lf 999907975236206604) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6509813785) (lf 95666840535086) (lf 6509813785) (lf 6509813785)) (node (lf 4362592303) (lf 6420223629252828135454) (lf 4362592303) (lf 4362592303)) (node (lf 8255283307) (lf 1071941381091909658) (lf 8255283307) (lf 8255283307)) (node (lf 3195179) (lf 84672327663636) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 8707755000186771390490) (lf 13355786375)) (node (lf 7315234859) (lf 116557561462868) (lf 7315234859) (lf 7315234859)) (node (lf 1925259) (lf 8412580083304722071596) (lf 1925259) (lf 1925259)) (node (lf 8389566517) (lf 882780298318807048) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108525670547) (lf 1035935126880305176) (lf 1153030364848504874) (lf 117108525670547)) (node (lf 103915996881045) (lf 6862945483724127797272) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869907) (lf 1144019866924679232) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180253) (lf 990873288056143884) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237069837) (lf 878304193193394216) (lf 129757136912476) (lf 51129237069837)) (node (lf 35738222026797) (lf 783712101901647900) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585337444088922204) (lf 122057803939852) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3252619) (lf 17180917772) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 963869285632622644) (lf 15235080355) (lf 15235080355)) (node (lf 17114325167) (lf 8412580075608140677150) (lf 17114325167) (lf 17114325167)) (node (lf 1639370194860933164) (lf 120958292295722) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3359031) (lf 1062930883167993876) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 8191345242015231868948) (lf 1106053)) (node (lf 125906229469349) (lf 107214866743354) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 9297942731852075089960) (lf 680003) (lf 680003)) (node (lf 13503516619794991923246) (lf 13154312260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 122891) (lf 3187075) (lf 990882084149346340) (lf 122891)) (node (lf 1433647) (lf 125353654517856) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 9372062976718496792620) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2089207) (lf 8191047997842755108872) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 85771235688476) (lf 8781541995173441486908) (lf 10268893331)) (node (lf 1564839) (lf 1143997876692123672) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 139646433230920) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138711704186634747998) (lf 990882084149297164) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 990895282651873428) (lf 878300894926897196) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 95509714830349899516968988) (lf 864776895194464284) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307497681093) (lf 1153019920428040206) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260687) (lf 9529802766) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3424599) (lf 8117306067439661121562) (lf 1089541)) (node (lf 15503532199) (lf 107215269396544) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276495052932) (lf 954855486422417448) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007733) (lf 14764703795) (lf 1007733) (lf 1007733))) (node (node (lf 11745353871) (lf 107214866432011) (lf 8191345250811324891172) (lf 11745353871)) (node (lf 1071961176664227982) (lf 1144039659006836836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 9298276001523035996206) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 103363220307976) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393365) (lf 756691608145297438) (lf 9445723865418042146884) (lf 12416393365)) (node (lf 12953526453) (lf 8412426952121298173980) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703452) (lf 98415417589768) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099733975230) (lf 891816085010481164) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606218043535) (lf 1116999921515298860) (lf 122606218043535) (lf 122606218043535)) (node (lf 103915996946589) (lf 963856088607408156) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400242012121219110) (lf 738675004706947098) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3326235) (lf 8781650056275731136526) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 8707709964190497603610) (lf 13221798021)) (node (lf 101166412513416) (lf 13087014984) (lf 101166412513416) (lf 101166412513416)) (node (lf 180324806475784) (lf 783720899605282860) (lf 180324806475784) (lf 180324806475784)) (node (lf 2056403) (lf 15972810803) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 864774700667502616) (lf 1071960072789655594) (lf 1220629)) (node (lf 1532083) (lf 6641530511643681980440) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 9372080995515052818484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492541) (lf 140746616209416) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618172539944263818) (lf 1026927928028200990) (lf 122059079008326) (lf 8043618172539944263818)) (node (lf 94905178124558541550665770) (lf 6420241642551826022428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245099679) (lf 1152996279987888136) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249067261) (lf 1153030364848504844) (lf 17249067261) (lf 17249067261))) (node (node (lf 6510092317) (lf 1116988374428614702) (lf 6510092317) (lf 6510092317)) (node (lf 4228341791) (lf 7895981169550786134046) (lf 4228341791) (lf 4228341791)) (node (lf 7449960491) (lf 999889283538378788) (lf 7449960491) (lf 7449960491)) (node (lf 3178801) (lf 738671705568083988) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3309935) (lf 120956614574106) (lf 13355901063)) (node (lf 59926403964941) (lf 1035944471856726100) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302181903) (lf 94564443029548) (lf 5302181903) (lf 5302181903)) (node (lf 16980582645) (lf 9126903816) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516071190661) (lf 1135014318682636312) (lf 1071977664975962154) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 9297915701458217795608) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8255168603) (lf 963875879816708160) (lf 8255168603) (lf 8255168603)) (node (lf 141304224719037) (lf 1071938082556772364) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6241361941) (lf 954855489308098600) (lf 9445795936206219739228) (lf 6241361941)) (node (lf 33539064504349) (lf 8412499009715336232988) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504023779) (lf 974860) (lf 15504023779) (lf 15504023779)) (node (lf 3449251) (lf 7305577264003856629774) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 1026927929504596020) (lf 29140078370853) (lf 29140078370853)) (node (lf 532543) (lf 1116979577060327454) (lf 532543) (lf 532543)) (node (lf 15906726117) (lf 1466410) (lf 15906726117) (lf 15906726117)) (node (lf 3522871) (lf 8117414150532183326740) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 9445723839029763080212) (lf 1597573)) (node (lf 8412526040113757855906) (lf 1116994971498381370) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 864783492264230952) (lf 1728707) (lf 1728707)) (node (lf 17114718443) (lf 1153057307447263300) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269899) (lf 3416479) (lf 7231970443788607258660) (lf 1269899)) (node (lf 7449468971) (lf 136348770959456) (lf 7449468971) (lf 7449468971)) (node (lf 12544308438262509764628) (lf 7822284274044454305838) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693423836756623476) (lf 7231862342004387381256) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 129754989428796) (lf 14429642899)) (node (lf 2023575) (lf 9298275989428408090648) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861204) (lf 1144052852273938504) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457101795695841518534718) (lf 1071946878649925644) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080595983) (lf 864785695783780396) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472891) (lf 9150449837458353291292) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081079461) (lf 98416223141908) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195157) (lf 103363622961166) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 882790193923702810) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 1035935129564659776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56629748359175) (lf 1035920280117837864) (lf 56629748359175) (lf 56629748359175)) (node (lf 1007667) (lf 1062970470351863900) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 878287699444989976) (lf 9445723847825856102436) (lf 1204243)) (node (lf 4362444841) (lf 1135033563021803622) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 9297996781644673400884) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 8191246156226359771144) (lf 16980599019) (lf 16980599019))) (node (node (lf 32437673631771) (lf 810734803673841694) (lf 9445732872617296904260) (lf 32437673631771)) (node (lf 12953526441) (lf 6346436651858344083484) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034719) (lf 135798813179912) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023841377) (lf 891820483057057804) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999903581552459926) (lf 1144021519279570988) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7084401006900703232156) (lf 1134992876326617116) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143297191) (lf 990876588403556378) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326241) (lf 8781713106670514438158) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2617319431) (lf 3424615) (lf 8117450182627737239578) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 136348770959432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 745539) (lf 810742497369554988) (lf 745539) (lf 745539)) (node (lf 9224480056518695862450) (lf 17181335680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 13153894442) (lf 46732801187861)) (node (lf 33538930286613) (lf 9150287705672744402968) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711852185) (lf 102261024423994) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658419804) (lf 78068144259084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378261) (lf 1135014319085289502) (lf 129755660517446) (lf 1946378261)) (node (lf 138001394393243) (lf 774704902646890524) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610177982622) (lf 98415820259340) (lf 122610177982622) (lf 122610177982622)) (node (lf 17249050873) (lf 1071977664975962124) (lf 17249050873) (lf 17249050873))) (node (node (lf 1297089473536049180) (lf 1144021519413788718) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575611) (lf 6641611579735509680158) (lf 12953575611) (lf 12953575611)) (node (lf 16846266603) (lf 16577232932) (lf 16846266603) (lf 16846266603)) (node (lf 3309873) (lf 8117306064141126238228) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 122056126218266) (lf 9740061028098481635332)) (node (lf 4094009357) (lf 1135023663659057236) (lf 4094009357) (lf 4094009357)) (node (lf 5839167571) (lf 8412670155297269645356) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 5460875831733246869512) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136283269) (lf 878294296783290396) (lf 1071978764487606314) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 9150359763266782461976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853203) (lf 1135012667535917120) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 846761396367736844) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537050976269) (lf 107213658783784) (lf 8781713150650979549278) (lf 33537050976269)) (node (lf 68723570860061) (lf 6862999529118679597084) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504007331) (lf 129750358917132) (lf 15504007331) (lf 15504007331)) (node (lf 3211529) (lf 9445399576558056931342) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 1135006071473012788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532537) (lf 9372062969021915398174) (lf 532537) (lf 532537)) (node (lf 16980484325) (lf 140746079264810) (lf 16980484325) (lf 16980484325)) (node (lf 3277117) (lf 7305793440084505690132) (lf 3277117) (lf 3277117)))))))
set_option maxRecDepth 524288 in
private def p34978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8400c80930892232c4a3807d1296261451e8a0b0446261c51c498580fa00840168449061a0c2c184846d013e02744c2855d038a27bc5058a9b0e8e2b02505c5770b8927be16e802b0032088c04f809d1d023a647668ea3035a07ec4aa498783f63a8a4c2c30b12f6076454d497b8c42171a4a5c43d1d81251e51481d914a9232e46b91f511ca1d1c47c86bd0e6a189415e88ca927f227c3f24605861a0c2404f809d037516be3648736856f1dec3f7830485671a5415986ad056e0d241a1896d0042006404985af0d2a1ab419e834900520064083893f13e229bc472860514a924fe34a86ad0692138c19e8343061a0c2404f809d12f6251c4f188cf0e8e043c5019203127d251e00c80290d2a1ab419e8349020e0d0c4a38a2d11ae28a4302c0dd0c09251e00c80290d2a1ab419e8349020e0c34184809f013a1d1c4c2810f128e252c9018a82930b1d1c1a483090d2a23e435e87370ab623060e888c090b7229c42d4947821e03744a3860514cd251e35e87370ab618144a3497b80520064083846d013e02748fa8531021e237447080dd12f629144ae8747038a156c566497b8e9a145c4c28a2891c329fc3a68a2c91bb27fc3a689e2856725b42368021003219dc33d867d056627ac4f789ff09ba024c4f389f10a62233c03e85171d8d0ace015867d003219e4111867b0cee25b423680290042238426e80930a62041c159897b11ba29cc52681fb00fa3a8a4bdc97b03f623a45598a5901ba145c4c2c07d1d0d25ee4bd88d391a623d24bdc0dd1fbe3a1428b897780fa298a476c02b00421cd439b86250c42134490448e1805619f400c8679044619ec33b896d08da29ac5458a9103f62a1c29888d38a2e42e215bc34306920adc2d7c4d9146223840ec8a86856f16bc1a48343056e237451681d914dd16be19e83490686233c4f181d913e10ade0148019067a0d2408382b70d2223b406e8dae856f25b446988ed01ba00a400c833d0692041c1a18021012625dc00c80210692024c4b6897b11a623b406e8029067a041c186830b06121a5404f809d005a0adc32a85c523b207140ec8a55130a254215bc309060e027c1b4896d11a623b4185809d03b228542d7822b139e188c15b48ed86920d0c184869511ae23b447291f50e8e23e435e86210e69261603e8e7e92f700a400c833d0692041c01088d311da0374049860514b5234e0148019067a0d24083834306120c1c04f822d12f616bc4c288d323ea1b0c1b4498581ba0d241848307013e008400c80930c0a2954505874706d21b24533497b86920d0c010801911ae037404989779452181603e8e8a8b5f19d416683490d520d0c191802d00320f341b683050fde1dec3f182e505c603740f981f703f6231c474843123ea18142d7496d930e1a544be896d12e247dc33b86ad06920764462496d92fa1a5404f802b00420d0c35686470c9a198433c86770cf619f44c0898b12ee25a439f82cd131e0f9439b873506d214ec312862112da261411f86b70d2215cc190810d09a225ec23f91b5232d486611d86230b8d485e33b86aca42b0f9435e9213822e1cda908c2130ef2218a907c6bd0cbd045e236809f013a00b401580210032157c08b81ba9d071a1c17e4e7f813e027473f8e89035a3a0a159c019005a10cc4728a6f152e27c452a842503f60aca906c0db1fb1482e0dd855ea41308fc190520782f63b92902c16102ca3bba901c55b0389480654f846d148233743a686972401465616b9194a4032b1435e87330e6a0fc42af51ff85ae1a5c364865ea3fb47f40fc81f713e947f64d781fb132947ee51c81f9133d47e616a82f885fb0b5417e51f7931625c43a6897ca3eb239447a874d11ad47ce010801923e304d404951ef87aa096c8f6c6b706af0b3c1ab51958d9246528f5c2770ba217c28f4c8a710653a7e35e8734856701f474f42b185620c5c15947a390ea1e8a8f3c50302a90bde16a82f68e231c44323870ca3cb0b5c3618366a3c719542d351e185ae0d822d4c699047215fc2e1440f8b5219242d7440b881e0c2420551df985a308c3a18c28a3bb1a142d251db868a095a8ecc4cf089121a6434880d910e20328ebc317080d112e20e844a99bb2b2454f874714810f3e1e783d507b6337212cc2370b8d095612a830b04b1045e08c81170abe11b401a51d5847615dc2e151d3808609ec05191d18586473e3c488990fb1097e04d825ea39b225c3e6476f81461e2c3b7880d0855472e3c691c990ea20fa8e3c4130b1a012c21547d38cfe197a3b8c7710fa547162ed8470a38720443e2c84d0f891f3e44c87cea3830a9405751bf815e467e8cf87cea37b1424238519b8086466c051c095014546ee025824708a2018404151b98bae0a7c12f40af812e02ba8dbc341081946d632188352367227c43f4815912e20528d8c5d10bdd46be18287e3114e1fba8d6c12903b946ae019801d086546a63e688970f0d469e03380aea34b1e1c3c9c8970f25468e44b87aca3431ebc8cfc8990f294676436884d0f1d466e101878b0f87221c3e151998a2e19b4371485190a621428cbc47f098d46561f58368a3270fac36483648b9308ec2e44cc186560cc46605191846e170a8c7c4d7023613a28c6c5730b25462e19282cd03fa0e041714d278d221a4c69342138ae616da104c209042600d234fc68d0d3d) (ReplayFast.packedGroup 6 0x242e08b869d0566139423685310a66027c0c7894706d60ed4562890b1c031d3c46b8a49089e37ce0e7894285ff0b5417f4dc186ea2372159c117095e12b41594ac58e861d1451a490b921625f2560c625056120ce04f82d710652aee35e87089537027c7ec903302ce3c4a547ca7b137910de54d843694f7180c14842b388da027c159818f0a6a47945478a7b1576102c54d4abb813e063c4f888e51242285406d83771dd605847e34a7b813e063c16a82fb066e29ec54dc7430e9e29244cf86bd0c061c22547c09f08da063c29a802b0032099c54782d505fe0bec110833714f61d0c3a78a490d7a17fc3844a8f84ce027c236818f0a6a47940158019043a2a3c4be89f111ca24840fb88cf24192a3e04f818f0e9e102c52248cf871a0dd448742b3856614bc46788c512fa075447e48cf86d61a3419988cf15062a3c4f888e512420b3433480db05ca1f943ba888b0d452a3e3a78a45076624040ea88c695070ebc1dc8a55933e1d3c4d548cf919e0ebc52a8a7b91ca28d453bc1d3124129563a78a4591ae075448948cf86d6233c485c8dd13e1233e46e88cf03aa242a159c36b08da14d437383b1056627fc1d6898493ff25f43a4898a930b23744b6c9f10e9227fa46ec3330d1a0b3433481f70f571a8c1718777927e222a373c43715461d2c51a44378e921d3c52242b393561d244dc4117813e00ac00c896d056610dc4fd82cd064e1eac2888985022e2a7c46e84af0a5e12ac0c78ac506d619bc3a68a4107620e744da821d143e07dc35b82e30fce1ddc45086e70bce17ac2078aae91bb2a7c478846d013e00a400c81070a62063c1da88dc822f1eac4c2846d013e295408b818f14df12bc29841178f562954159843713f62b144b6846d0056006453789b5043a07dc54f85310e7e1d3426d8ac914820f9408b8a738ad64302537c98507620acc52a8ac514821d3454f4a558566261404f809d153e29541da8a4119ba07444ac8a678232297e1f881ba94ab027c4c2818f026a27aa4f7c0290032275e2578108930b0acc495809f013a2a7c0ea81cb03ae23c44ac8a41023207061f181ba837b06f418c81c08f570acc04f87ab032224ac4c38a9f013e15b44c24987813e27bc4c347ab94aa0acc21b89fb12da027c015801914be47cc3d589d7032a03d41de88f1136a087403e81f71d45275e4b682b3086e295452f87ab08da027c04e8029003224ac08084db025e2a7c53384db1482480466e8625057a275a533ca670aba06f4535c1cb12b1299e34b92148f5727ec0148019158a19bc3d58101026e2a7c39f874d1592234c52047ab81ae0c9c166809f013a065407a836b11e20b9403e87e50eea1eac096810d0222043c54789590376113c1f18cdc94ab0acc21b89fb14f629548f989ea94c7077452dc78914b322643dd4a55813e064449580df240a3f3a526c67f0bfe1694507c6550e0d113e1f8844e94173f1c0b78ff693f31a0c3854987813e261a4f7d205240d261e9028fca886f0acc21b8a7b08da27ac8f9898693d7027405e49e7a0ee05847ad4987928e24ac29989870a322a7a4c3c09f2032261683b81671eb5251e236809f0322063c1dd853090670f7c1b0443785662a7c21b8a8f09b623c441988dd83b22902419c2b3086e2a3c26d88f1153e0be4562873f15920f9422781cf12b1113e04f809d0242480a17cc3370d120b54015801905f110de1598a9f05aa11b404f84bf086e0c6c327869706d215745648cdd143e1cfc2a08ac51be637041d783511c0110de1598a9f0d120b540158019086e0cdc2278ac90e7e2b1417cc3af05f20bec25787110bfe180c110444f889e23c41f28a9f10660eb40ea892a90670cdc203444f87ca0cdc25f868905aa00b401080f9022e0bec52f84490e720eac1cc86210c4a26d450f8abb13ae096c21e90e8886f12fc54f868905aa00b40108a4119ba48043a686210c4a2b1455d844f13ae1af421b883311e203e417d8a5f07720e9421e89b5143e096c874483383b22a7a21bc4bf08da027c04e8309061a251a159c96d005a008400c8695056612fc41988cb086e137c33d844913ce233c04986ad13e201f418583431296278c4fc87470b8e18845014437919620cc15984bf0d2a11b404f809d13e210dc33c86ad06120c341a189e311ba1d1c4c28a02886f12fc21b486190f6218221bc8cb13ea00b400c843713e227ac34a846d09c6279c1a484250d5a19dc4ff853111c3145c89848cb8d2a19f419e86ac906700ac16e80190d2a232c3568679044619ec33b86610c9a191c4b68327059a0acc349809f11c2261c4198a7f14e61cfc0fd8a8307ca0da439a8a0f0c1218841bc8a7705c608b490887ec906725b4159869511961ab433086790cee19ec01582dd0032088c4c388e1005a10dc323883315661cfc55b88d387ca1032419c46d0a6212fc34a81fb13de20cc531873f14ce0f94909483383f60c9c16e80290032041c46982cd0d26044406e82e71fbe1f8c2b3877b1065261e0168019086e261a470c02d003210dc470898794de2a5c0fd89ef14a923864c3802d003210dc3a688e1156607ec53189ef884a42aa4c3c46d0a6200b400c8437145a28d451c8a4503f6145c8538425145121f63bd887d0c8520ce4199196930b1af44a3d20b0e6d232e1a4834306160c2416e82b3097e1a544b6802d0056)) (q (ReplayFast.packedGroup 6 0x27061a28091027526f635e869705aa1a0c1dd865f0e0e160c29984ab042e103a21bc9bd0e9e28e421b89e2937b27c454b84378cd207f421b49b9822e263c17c809f013a113c0dd89a58232139a4acc9210e9e244a478c117131e027c04e8a9f134a0be452089b912b20fc40dd811903b223c24dcc117131e2a7c4d281d1148126d6250865e935719fc2ff8706934b045c4c78197067e0ed44958a9f081a0f8c535499f87c6103221bc4370f571a3419587aa8eeb11b43ba4933926624aa4c3c65f09ae1bcc27384e1026a12f23bac4a10a65065e0cb88cb022e065c16a83390d060bec3ba86bd130e1c2c4ccc4af09d1265650f8a070e9e28520cbc117032e263e34a8347242d25c618b830904ad258e2368029003225c20cbc1170eea1b9c0cb846d005200644b189718a660424462892112261d3c4954963832e27ac04f80290032063c419c135020d1dd620582f9932a33720cbc09f032e14bc0ca41978d02027c8f28117005600640cb87750d7a1c2c38489ef1066287c4fd892b06ee17fc3018aaf05f226d2419c69710651dd608b877519ba233e34a8833868e1ab23bac117067e1dd43f2c6950d591dd619f846d013e2a7c50f89fb12562b241bb840707c625642b08547027e414a0cbc6810816065a373c33f07ca101a0cbc9950d7a1c2c4f78197086f27c43a789e2832f265435e8709013e47940158019086e28544908a3506da17fc3018225152e065c4d54437813e479401580190e9e10dc4898267119e17fc51c82f9844a065e0fe8a9a822f027c08b868d032e1b9c17c874f106626544b886bd0666258c8f28a07130e278c33486a311161dd43f289991226263c1bb868111ba10da4ccc6690e9e027c8f28a07059e25c4199818f032a035c52a81f705cd263e51689e308da00a400c89130a6604241bb851901be3fda4c3c46d05aa1a0c19d82fb0e1603cc07c853292c71b9c08b8833132a1af434b82f90e9e25c40cb846d005a00ac010801912c6278c16a868306760eec54183b9122627fc29984a1095e136c32f82fd1462112451482210aee28f421e900f02e63d424b1c36b06661a34166866911ba1a8c4cf888b0c061dd43f282e303e60a3a419c11705f21b9c0cb898710661d0c4c7840b14060dac1d9896285f31b9c08b899905f21b9c4cc8833875e102a17cc97d13e2269441982f9142a37044d549a586d60ecc46e89aa9333045c4be8995146a0af447c89ce932b2b147e1498b83063c12373c197022e1b9c566898787ca46da4bbc02d0032136c218495d92421d2449748c592ba261a3f6c3eb11891de63bc87ec85cb0b34172496d80f604ea4b4c6970d7a1cca417c89f105d257604f895c92c723744de495d82e6057c0bb8f0492970b541d783370d060bea47ac07d129523b645388888f9721ec3e548c7881a0c2c15648c5813e0b5c36483688fdf3ca40b28efc8ef7024c05e470d860a1fbc3bd88890d450be6148802b00320ace30082230519065e08b802b00320acc462819712fa23944d5833305f22a1c38686e707ca23e44e7822b118e0a4414684070c020cdc11148c79546198c373868d06d60eac1d8839b12da248450a82cd01b60f548d782e48e1b26ac17c88e512fa00ac01480190d7a180c38687071506251c33f89f1124204041118a9701b607ec4b442f9959a2a9c17c8ac4832f231415981170e921d0c52488c7032e27044de83b3151d231e4c5896305f30ecc3018710832f29241f281170e922314159868d013e0ccc0cb89b911ea23e44ed822b05f225dc46388ed0f521dec3f7830507aa288c16b839b06c123b604f812d03aa035c0c8892e918f027c16582cd059e25b451183ab06c10be6088810f1522113c4ae419794921af446282b3022e1a7401580290032065c272868105f21c2c3838947076617fc0808901118e08744ca91fd01b63f820cbca4907ca1a5c35e8735118a0acc08b844f11da065c340862f0e0d23b61f2869705aa0cdc4764197813e00ac0148019020e266438881970c0617fc4d28901043a26548fe80df1fc1266604f8947073e0ecc4d28901133224e44ca80df0a3204fc7e54a49822e1d3c3a188c505661b9c4cf8a490c061af438683bd1489231608b88c5158a29dc7e1ca490e9e2a9a53bc117118a1b9c15986bd13fe25f44728a351d0a27c4341870b077629da446c88f11193a161c088dc93ff045c3738267013e1d3c4b889ff13c623741b5837523ca281a4ffc3330d7a1a5c346846d05aa1a0c38385e70bfe47ec51c86650d46222c3ba88570b2615c42b9865f147a188439a873307e22616265855e918b045c46289ff08160dac4c28acd066e234a543c111021e2a1c2278950959b2704553873d154527063a48743159923e604e8ac0918b045c159840b06d6099c0158019076a0ebc10e88c5138200640148101126623e43a188e51d0a27c247cc8f914063a1606d81f712d124ce49087431265270634b83e50d7a1cd446e8625057227024b4c09f1fbe3f0c0b78ee6918b006401482b308160ed41d78101118a23f44b480db130d3806850827f1e35242e33f870a8567045c34e846d056614cc272890b031a102c5628e01158a239451a8aa7089e39fe0e689509217045c159846d0a6214cc04f890b128e063a52ac02b00321d3c21b899f0d0619fc37f82230525251e1da83bd14a9) (ReplayFast.packedGroup 6 0x45e39d81169a4f1a34693484b90ea212a4bec09502ce030c4be80a6a503202c3bf52698a0249a243bc84d10ed49fe04a85d104ee28d293ec7150c3110c6028841b095610c293dc053044149e602282870b1a1dba035c06b00da0c8293bc5cd0c3149d62758530a4e721a42f74785900a1e12938c4bf024a138a937c67f0e1149b620d84ab00ae10c2935c6dd0a4546ce0308a90844f0c1432191b30fe1087e113801d043d49a627f865ea4cf0014005807e8f5b1eb444b87b903bd499600f8470a4c71dc43da47f7860a201c3fb47af91321eba930c02f020d497e455888d0d3d49762918a5983c220f652c883c9e73106c21848d791ae157277fd0511dfe059479c505182c205ec82852558506495292dc77f0f1322643c452598836015c21952578802448a92ac26f1e45337604f8cdca3270b5c8c95253946e292c3a18a42907f20fc43a880ea4a31b1c39b524f8dba17c2926d1cf05912a7e01c8a9ea4973134621874318a1492681484932281491e8e782c4a47b0f8c91e81c2a48b0d04915813a86cb0b5c1f48364a48705e40b1817d1e0949062b68522a47f0b5c1b2523d861a101291dc65f242a1084238523980f602f291bc3f9058948d61fd839490bf223c42f47e1900a1f82916c017245948ce241865e90ff21fc3215231819a0422917c025044148b6012821c88bb1174052479f804e11c2043c8990f3d02160438001010948ae18c8404a44b106c9128530a4531e343de81e0a44f11e48ab5225896e129c90b522381ce1e8644387a0a4431eb444b8808906f223c41b521f84660aba1b1c2d706c548760ed921b8f5a225c3dc47bf900a1efa90bc471242b178c2f0865ea4270fe40ef5211802e00941488220a41b106c0288432a41704a401d80c301c12aee27e903315761582904c03108e1481e3618362a40b11c4901c4210cbd48061a88394a3fb0d0420251fb8ace148a8fbc2ed020d26f622e84591379291620d8a44a3eb122c08347ff90ea1ffa8f3c28104fe3d4a3c8c8050f211ef643a87bca3cb1f6416247cd8f9a225c3eb51b5913220f2829c85f111e22aa819c4fd1fb31c9c2b04fc78d021c227e1c17d0a4539fe04f80cd23cd37ce01c8ac89b8310041624cdd819a14240aa4acd8072028a564c45b151d159634d86970ac92b1634d86970ab92a9e189865d0b852a8e1278092953f02843c38789112e22643d6877f028600240414a9b85ba088a548c03901051ece0b08a41018625f237bc8750f651bb637686f70cbd2a3e52f80a2950f12cc0814a838dba0a240c285f1233a029253bc86d108129ae16d82d90069297e8ce85f094ab091c0ff4a498c4a1d9a3efc84d0fbd24de0228936948b015425c8430948302540208173014128f61168212946b0104053919d0bdd21b6426886c9463015c21a4a2d88d6157a514c61f08e116be34b83eb0b5d1cde34b87369447014421a4a1f85aa03cc19d82fa86c30b5c1b0495d83ca466a415c82b08c90d861f48360886f027421b4781910e1e02495c95d12552856177825491db122c29848a591da2292503c79510cf226443341978e76065a356c09f013a1ab24f7c0f50321244e09a80bc91af04840dd48bd9226076445e48c1918227bc51a48c1940e230446b4a0783b237ca501c4e709c61d6c4ffc67b119d0706236809f013a15842ae84d10381231e1f2875d08190d6604e83e1118d04fe167813f06b127ee0b289f1859e0d624f1c30d061206ea453c8a71149276e27c81ad0285273e18c840c937b030c0a149b991ca028a405c899101525f60a18951a3461e1a49bc0a1085223963c8880510251ab61f682ad063a06ea227c44f013e0064010809d0d5a0af405e809312fa04c40e88a5f126d1ab647c809f0032008404e80bd0126273c09881d114be24ea227c69708da027c00c8029013a23941a388cb0d5a19ec05e80910a62138c083844f118a06444a888bc8fcf223c3f3499581ba0b923fcc8a70ff1239604e80bd0122139c2278951118223924a8c1cd03b22542352c68d0d49261e11982ad0612094a4bdc16f1f91258e11b85c4886f0f8421b49479dda05847e449439dee05847e9493381ba4012478c77705c910de11982ac85f31a5490b4197832e045c015801905f20cfc1d983af086e23c431a4437832e0be41d783b3022e0cfc0158019086e23c62ff822504a61eae18b840c8eeb0b3433487aa886f045c17c8197075e0ed41d9833f131e11bc016802b0032103418b83e507c2094c499862b044a19fc2bb85a5086212cc25588c485f323c408b898f032e11bc016802b0042006417c86970d7a1fb44dc830906220c5c18c83f1128625ec21b8731128e0efc4b18603051e1a043838257042a112c21987750b06261a4a3c117032e23c44c782f913720fc44a18319077a276a21bc117032e23c44c782f90fda26544dc83f112860b3c1b589bd077e251c21b85ff0c6926f6301863492f71a5c236862112f625a44acc4cf0abd250e1dd8959137a28d40e58942937b1d3c0e48950937300ac016846d08de045c0cb898f05f21af434b87350c421cdc4dc855f099626f426888f113b60ef44b184db13c61d3c4f7ce7f11c9278e5228a34937b1af434b82d50d0626f432f85ff0b05276e08b898f05f21fb44ca82cf0d7a23c40cb836b077e251c21b867f0bfe1c1c297818d09d2))) (q (q (ReplayFast.packedGroup 6 0x1e629c5c19f231d4aee04c841500ce067c00a92ba8aff08e42bf81f0a71316349c3c5cd0bdd4dc6028841b241a3ce42cb92db26e24b62098c13902620c829c2c4fd0a6614d425684a1240b1bbc9899204a70706843d9538188f21e9a9bfc33b05f54df62128a3aa6f700bc05f822305ba03829bcc2a905560c829bbc4a926254dd627e8532a6e706dc0dc8320a5ab15a496a53718a1a11c29b7c2bd180d4db60c480cd02b14dae23881590d960d8a9b4c19b01714d9e1078034a6cb0c240df5363834213e40a1530182e64c0499851f7826e47da9b0c5d704bd4d7e03880730641208e4188822a6bb11fc263849b105e20d29adc05509663ce295ec4f3033e4af40a15359804a088a8ded21523794d5e09b812f06414d568cf80b0a6a710748e25351a68a4d3e0ee934d8f7a1e5a8f8c04d23e14d2e03c8320a68b11ec9a25349833e26f405653478186038a9a2c1a901594d0e0669341809a12bc09a8102a67f132c244533d80ce11dc0cf8161267702b48d280a0a6730a9c05853378bb646f604f91bca66b0fa44025333a62e0282998c12901014cbe11983e705694cb62b3851ea6570d4c1aa8226a653239494553278f461e32992c27b01454c8e0d68880a6434c548d3531f867e094a98ec47b035a02c298dc20b00694c66080868902054c5e472842aa62b1e543c480a2a627177c2ee865ea623030c0b38874a537175c0f2929aa61f025413685d7159a1e44415530da4d2197c2ef8470a6171fcc4235309883611c2543c055150d4c1e0178220a4f7168492c410ba4f60bea082c10b00360412982c27b048e2b3492d8a90a607142c32f5301a4b6028297fc27b2376496c56652fd8302124c44352fb8f0e1e4c97052f98926038a97bd1a5234d223e3c787870ee21e4c44752f5801602ba979c04303ca029c978d1a910a54bbe2498428a5db4b84975c7950f120292974c3390d120bea973c787014d4b962bb85c2a5c7164c42c8820a5c30a748d352df88b6097a51ec47d054e28f2182c86106094a7623e929ca5bb1bdc23252db8bbe177496cc4a30962197a96bc4f3028d4b562768520a5a7204c968c79101414b3e3c380a0a59b205440452cb8d021c2a964c48b01c54ac695892c0a58f002c05552c5890a0352961c7270ab94b06061816b02854afe3c980aca57b1bdc3cb80aca5771e5405652b98d0a12f295bc6d50be94ad634285aca56717a429252b1a4424a2a957c1e504bd4ab634285a6a5571b542f852a9899e111a953c7cf012e174414e87f30026097a952d281085546fe14e91bf13b54a8e2288428a53f4a7c12f52a19076148294fc7d510554a7602d91c090bb215c42e529b854e097a94cc4ed10554a5e03a9295852e02e2949c1eb00694a462798144915b1ff4456528f83020104053528d8b36168c32f528b892610b2944c6790aee169a943c8770c2d4a1627980c3028d49e60668154a40f00e405051b980aa12e421a519789f222028c7c05b015937ce1418acc947b016c0574a3580ea02e24edc5d1053a09824bec561126f1b241f5836291630a948d3489f835a21d444ec009015922662e682a50c31225e00580b2911f02bc005825e910f025449b47b381321eca442c09514691dbe022876e91071a6c8c74881808225f243fc2831be521ee209927890eb02644ed48718d2228f212ec09b04b9098e04d826284271a4410945b98d2216e22dbc6910b6d10a6209842884cb026c132426181360982429c09b237110b6209842c8857104c21544c78d26131a403c693232d1a8634686a08d471a3435144c98d26132238dc68f0e351c76347871c8e2f1a3c38b471f8d1e1c7a38cc68f0e31052604c8148828302640a041478132051a0a2c0990289111620a84448887105422141438132050a058c09701610b8616682e085c70b3417142e7859a0b9a055c097015502ce04b80b2815b025c0564441882a1102050c0950141029604a80a4814f0254053480585ae481a064c80701911ff640387fc8f3b223c3ce4773900a1dca401c80510051f5640287d48f6f20143db47a5900a1e923cdc8050f351fce44c87f2802b226400a47c191321f02418c8531061207e429881e90b321ec42c481d90f6207242bc89f10fd213644f889c908b227c42b47fb913e1fea414c84d116120064268800822b21d408a476d910e1db23d3c8970f4d1da644b8768904f225c4384825912e2112321c8850c85208e4418642904322043214465904e11923fac82508c91fce41184648fe320a423247a790421192182c7f506091e763f983048ed71fc418241158f4e0452064c79d019100563b580148ee71dcc00a476d8eda00523b4c7690029486604f809d0379469e23b8097234d288e20d8a2292c71a644b14e9f8d2e3a7a518c41b1461475634c92188dcf1d7437351918d32475212cc69904b1055e04f815682a7027c0a94159813e05620adc09f02b5111e20e84468173027405c47338d2e1cca1b4c2d706d10d9e16b83668e6b1a5c39a4155813e0552244c41f09111ce634b873881ab0b6c06a42fb85aa0bea2e2c6990b89172634c85c88b831a642e0518b8ce6462a553c6992321170e34c85c28b8f1a642e3444d883a1132224c41d0891160e2108582885f106c2174435883610d2219c41b086507c616c81f089af1a6c26b46538ca62a9a941c75f131d) (ReplayFast.packedGroup 6 0x52a2a7ec4690069068e03181a3015953ee33e8a1ea22343847a38273222148be00b922ea9f31e6443b8618a9ef00942d4844aa9eb185c3eac7d510f153ce037844aa9e315dc2e054ef909e1e6c05654eda3a20292a75c6d9072911867a3826d21c1117e22f801108c253a41a887b50ee2098aa74c35102e2051a055c19f03be1eec3dc87af0f2602c405584590012050aa73c17d24255396177821ca9c7061c66e54e182de050aa6fc29d015d53762cf85990cbd536e36e85cd14bd536611694d78ae616e2a6ac3b30e21534e03a85bb0895482604f850d06be4822a68c78b0f021e1c40a806108ea49c604092710881533e13680a2a99b17342ea92e2a997088410f81ed05e2197aa64c0990ba209d41a884650fe21bdc3b88147001e50f2a63c4f302ca050a935c17d0ad213b493554c582f2029aa61c045085121762b985cf10ba084a9dfc4ed104a1e4c2b49345035201649df54c188d617e429b444380c2110a2f6c6d10bd952fe14180a295930a0c56454bd8d8a506a41fc429107e147aa5dc649097952e60bd92d18a464b4442154b78cb619242bb843309795166a2c80a6a96b254405054b380ea4ec2a58c17b0c735164052449f89fa4fea24cc49f0c721262a57c113100d52b628b866d093d4d2e358871680ef01dc9a554ab913e1e1aa54c4fd0ab9529e09a84e8a94b220c27054a380c2114404054a180be0adaa4fc47508810076017801d020d498602992610449527623f849aa9330f8ca4c549b883a11c2386c2430e192e760b09432973301d42244b97972e2e642128b9ca9330d042045497884a4502904d20902b1525600b9358a9271ddc173549180a6041ca47c02f044552360d6918ea9171c1438185a4a913063408254878cce1a82632cf8f1f5216347dc438da51a28c21bdc387071a0dec65d4c5d98ca0ddc5ac836d16b90dde632837106ee3172a3cd47922060a2486a547984ee09cc88f49d785aa0b6c4eb4c6981860104a3c814698cb2d6c62d838318c9318ea438c7318c60db46345487a90e31941bc8c5ca90f0dcc1c28c5aa90b150c9ae547581f251d2a41c0450145520637e8538a8ff16347a2489fa3461e4c23d889ea8fb016c0338e70a6670114999547b823e00d2a3cc6f728ef1e3405354758d120bf2851c27f04f6428aa39cf1b0b1a3daaa38c84d115151be3bc8642a8db0a0c13e82811e2551ae33493aaa8d31de445154678ff2226aa32c045137210a2a31c07708954c7602981008edf104c3b751a1858a4fb48d34875a63a468443a51d9883a4ecc8ec807501794afe02d92bf0f0d518614185f0a8bf22740a1545d82de13cc0a1545b830250eca2cd1cb0a41515e2798522a783026c9e0545589b21122963c26f053a0b143ec87d70f9e1e4c96393baa8a70b143ec87d70f121e4c051800101554e461529390a8a30584a27c2830149513614e909aa8970114a0254498e2a154aa23c79110f1297e52f80a6a58313cc96048039006210aa22c715178104ce099944385d60402a20c26d04b950fe3c7879901460004056543d8ba2098aa1dc04103020282a1cd0c70ba2426aa1bc061088150d60b79433808a0282959c413008a124c0c080a10f0e1e2c3c687a7101a4724959842ca863232c10e542f8cca1a7aa16c623285708ec2e146c18a12055a35fc6bf0d8211c2a14c0b70385509e1ed8718a84b005c0128224a8470a7c13054218cd21a8aa0fc6b913e150763588718a83728a439a54198776287aa0bc14d06c9505635e8736a3f713b48fd53df812e06b427c93df0159504e27e8470a823010ca07c2870145503600080a08f931fec3e4540b945a15741f8873490e3217443847cb8f961fa29cfd39f24f1502642287c8a66300ec9985407807250160bd80a0a80713cc29054018eda1e2a9ffc65b0bc912de2ef85dd096e129c32f52bb81864aea9fec19f01592576138895ca603018401c9300a7f71be429853f983ca080a9fbc0390bde467405153f589e61fca9f9c04101454fc60e482c4a7df0b0c05893ed8f261f5a551c13315454fae23d81a90161485e20e9216a7d31e4c9e353e78046024a9f2c50903852a6e2c28a9aa7c7129432f49db84de016c4ed829d0ee21e6405553e184de11dc8df53df8f3620aa66ec1b319b94f0e34393c2a50f4a1c3f853dd8016020a8ddc451007e46ea9b4c29726d14c2e9858550a47f1b0c91f53db824a041a9e9c0990ba220ac3db87d527a5470e8e18202a7b300d40768224a59b4b3421552a58046041a8ddd1bb0b1a4a929ebc00900fd4f562bb865ea7a74ebc0a153d190da1fc29e7c78510554f363fb8894a797012c2c6842ca79317443d353c780ce11dc05653c589a611229e1c21923f14f062e887f2a77f154425f8448a77b0a9405853bb8ba209bc12f53b9853a4ede2e8825ea76b056499a8154a76701bc9d8c41d23b14ebe007825ea38311f48e053ad8daa15b429353ab86561a829d4c31d055d4e9640788130f461e149d280e2a5030124030845125014e9e29a85330d021afc32f53a5801202029d1c0c326c54e8636483eb0e694a06998928125dd4e7e1f48158a5df0124977539d909a1b829cdc0790b86111a9a8c1a90ad24d429ccc50d0a164e5a3d2c7a510554e5e2cb859d0cbd4e564339386a7274b549a2879b10854e460cf847d271f02c430b938d90ee)) (q (ReplayFast.packedGroup 6 0xa9c94d526384d6498a1bdc16f29c10dde1bd8376a64713e49914c6982ce31a29f0c06727c14bce13692f295070254541555f8076557a52ac03d14a91dde1958776886f19ac21b445f8026117aa62c6650d4550a601c94c48267013409952fd87da50a2945c41325f9032616980c891af012494547ed8fda235aaa9c32b2aa555361e9954caa7b0f64a9e542186565082a0fc3d9283d4cfe282933ea50b05ac9425273a4e610aaabec1b907de02e2a3ac33b28e950663419418aaf719e44675441a88237d2992c0452649042e085821e9c4b370c7129579813e140ca4d51a9a352098a9a1c1892685510602294412352533aab1c33708194c96992827b0f1e1f14ab1557789da1542abac0b10c1a154aab9c567289155c61439562a5af05bc96b5443826e510aaabc27f2aad55be34385a4aadb09b46ce556b82de50d44a892d785a60b3c96b540185a60b440229401286555a6026841d013e0334a7b8034aacf15dc55355658f461e345205223808a0b4c166943b0926488aa72c05329c94ca602293292875558e16882cd00860812a20c2cf05a20a74a2052238302488c3c555618826221aaafc2d3059a557609480e09cff062473f4a5585a20b3452a555b85a20b3402181feaaaf0b3c166817907f20e4a9c4c27d2711551e27e8530aa6f140c0c58536a9d315a4276945aa8e30a948e947d18262024a3e1c7c30fa14a1e23c9286a79b496c04253ab81d600d29d1c05b26894d1e2768522a5bf21f444d86e2a52711c4901c41f2405490e0af93a2a38721f444d505b82523e860af93469dff15cc410c82110b21652771c07f0016080a76fc41509da11cc3d34ab789da1492559c47b277d2abe0288f389557470c2154a97835211ec2b484ed29d12a2e14e92df29bd29ee276938094cf09ec05348ad87b21ae41ab88ad0e311ddeaa9877728d528e606681529433107403c929293eb13442af46298c5211c24e9c6b70dc5235e236809f013a48641f488d6935f19cc17242ad8cd60ab24c0d2431dfd25562a194ae924b037c28c949c91f31a2407c937e91d31994469c3330d4110de1c7835983fa0b8a156c5eb0d6e0df4370410d821a0d6421b8a38821b04345598359147229ec15689ae90670cc4352444f895e0bea1acc359021a1d8c55942ad952e0aec15689d2886f2a5c0868ab303ae0ab449289d3077a0aec4d741c587b254da086c10d06b207143ae8a38838b2a5caae8a97021a027c04e81d114ce2552086ca97038a274c0868a39055b0744aab41c5952e07140868a39013a076405e809111d107164c0810d057a28e2086cab70d1e0d6439d81c513a60f6c086832306860d0419b833f0c0a2abc47489f51302255433186a1059a08ac08793cc838b2adc35883590e76027c04e843707c226043b28aaf05620ab433183330c120c743508889114e1c6438b83dd0a76551a086cab707b61ac436883590e76027c04e8765152e2abc331810d13020ccc3508889114e1c6c29d85470a82255454583e302420712086c3590eca2abc54b873b021a27d4227925f284d1ab60488256889f11bc04e829f054a183c76f8aab046e094c10889af0c0e0a0c7cc410d87b61a3c1ac873b013e0274166832b2756222445387190e360a8429d8547056e255408683e303890d661ac81971566113c55b873f152d113e1ac8117089e0cfc469444f86b2065c2278a3886b30d641b5840b07f228e21acc09f013a20cc1ac8ee302c23e2a1acc833220e0a744e983590d5a28e40e4895490673e848839471135e24941db83bd2a4a27d45598a39064a19bc419829d13a6286417181f3051e179c47c4a19874e28641e687e30ff2557caad4833924a027c00c8029013a3b8c05e84331f5a0114a19878b101a10b4245905b1066064282dc46d0a613e86883809f013a3e8482d829d13a6557e0cf9556aabb0764474555b874e0ef450c954f1565556626f8100a8e3441c1368f6e91f3027415888f90c122adc1e986b1283a51c437055578d5a2552aaac66f05c9554e33482e2aaa303cc0c7554f8d6e27c2aa6c7412a971ac438d43e787ce0da2aa4c277257f028c3c7886d23d5481e95f9206aa8f07144aa40ab82ca02aaaa2d1cd2346098412e8463001e051aaa1c6a10dc64d56426888aa53711f49aa929aa9f311f4a7c540f808a503c47293caaa831bbca6e54e189e653844a880a4aa7f1bf429a553d8d721c6aa9dc3390d0e085c17e55398c5e0a42a9bc6b90a8e1c6aa96d52d0285230690c88c0aa6b030c0735533867a0beaa98c33d0cfa47e2a97c0c7044d1ffe3ff878caa5b11640564939a43224e2a95c8a70f8d4bb63c0807e94ff09dc053492f84da4bb248dc91b0a32146c53f491b9236145c4975529858a473c0535527895e138aa77c2c9239e0292a74d4ef0aa1498e279835129d2498ca1155258762102aa91c0b127da0b12a90c17b0149547e161832d058954760f28852aa37010c99255198e06197aa8bc4fd0ac15456123827b05910d6e1ad82aea9430314087814280bb0174a50551380ba01faa88c5350a6611c438186f30952480aa87d29d054a542aa46c47b2919543614e94df2a174fb416155098cbe48542109412aa0f11a4315550582ee46b2a75c3fb29d5508e2eb9422aa07172c30b5501863a094217bc33b05ed2a8e0278aa2a9f353e405754ff899e) (q (ReplayFast.packedGroup 6 0x1b1c39a45d38ba65332b00c7591d3d57fe47c82fb0d0614e2afec3e1080d57ee34a84e6abf321a42f955f78b9a29ea52cc56924d605f452c521d8342487492153dd82ea038a8e3c5cd08ea1e9a555c5cd08ea1fca3c2c03f238e163413e824710262aac3c293dca74b00fc09492ef092605dc9d247dd8f7a1f72afac3e50e71579e25295e6abe712bcacb55098dd61bd4a8455f18d960d9aaf7c1a109f2154aaf6c1632bd70d4437d55e9819a06faaf3c0cf267d390e0cd81cd1c8557960f68582abc7174413785f096b3026c5ac4e439c8628d2af0c3f92ba14c9614f9324abbf090411155dd89165242961c4cb2585576e37a8530abb3100438a8750904711fc411949cabaf17342f855d59d6e1b7476355d3844600bc08455d1853e09ac162486190c22242ae7c2ed29214636177949090ab4634109885b10a94f6e0ee80bf27b549ce2e69272ab9b564440855cb8b1a5642ae4c3b704454ea618c93a8ab8f47349dd55c587c60ec420255c38cb61692ae0c3850eed49ce025858d04fa49caadfc2d505b2088aadec003298d56ee2e585f0ab730b5416c864d0cba169411155b7862e06fa127c24f049a0c82adac52123eb02fc8fa429b85320a6c3b555b3830e0562ad8c3e3064156be15f82bb182556b608c8320ab570a0491b55a9831a14caad3c26f1e5956962799360a64b09ac99250518bae4142acfc55b0ecd5676162819b252d5666017821cab2f0bbca445595855628d2ac9c3ef07c21d9aac8c86d23615636140924ea36309bc8d8556d89e655b2ac4c1e1107a149a95bc84110da4adaac3c12924861ed43d895818f8a3b8e3c08ee2aadb05942904851855606e405c456f90a215baab5c4010ad6077aa64cedf254313b42b4817709264a82068c0d102b553063898618a883140c29b538182ea07829b6c1a109f2154296ec09909f24b74921536790ce1f629b0c16329914c961fc816306a20b14aa287d6a60f05dc983530b819a061c98e530789264b5294ac50302ad488e2768569261534d604c8d34a3531424ac351198b1a09f42f75051853e185a7fbc3e30809389620082c89c1305f42b4926b107a484a6fdcdf10a661c0c9344df59be21bd49344df18a6a14e425692689bdb05e40ef4de78a064db21fec3fd03bd378e0b9816102f63f2a6ebc21b26cd375600d93069ba30664ac381949b9f06cc05c802302b5113634c869b00ea11326dcd4c10c0d36de0ae817902e6414488c8cdd1fed367605388e50851366e27984ed1d2d351e34c844c9a8307949b04d3d82f64b5269dc475286d34d627c87a696b313b42eb93808df713e40d0814485970b6c16b81588293510437d82cb04ce0b4c16782d1008a104c04a80a30f1e1e1c3b8880123461da402c8df52352097423185cb052e02ec05c819b02922d6469a80611c492d661678df52352118c1658267008a028c3c391a305a6104c04a82d10ed201643c7877104ba0a5c05c819b029202ec3e2828b16b234ec52a8db696b3366437dc04505a20b2c13380a30f1e20043b886fb16b2214caab862f1c1134d6aab8d408df70114209809505a20b4c165826701461e1c3b480590f1a1ef43c787710f8a0b3c1458e372ad637d4429825d052e02ec05c819b1a6a06cc37d8a551a7534d669a8a550c5e378a69ac17b1a7a351caad8569057a077a5accb591bcd0b2e165944096b30114ac648ed814e1ffc1c946fb9baa55ac6db42cb808a565402286fb0b0a2d6438293251b3223b42cf85991b3602843c3878b23462034216848b1b3a1c141658d351b4b49a42984d9d89160b4c1679275028d366e6cc8d9b2352175c31781611b9d366e0b08db891db01146db81612b1202840d0878b1bae203427e88ed085936663828c5b8316140c29a4b59ab2e1bec2c2809d059e0114ac8878b101a10b42458b591c6e488c62d8d99030e367494a826d2352053c0a685cb133a11c26ccd5a51b55316e91186fb0b0a4c946cd818719ba375c2b48dd104da2d8a5acc6fb0b0a011499295910f1620346d2842c8df71bec38295928df70b3c166959f0df65604ad3956b244636dc6cc82ef2b3209b48d48b5918b6172c1d486068df756443c7878d0ee247246f6922302f6564c16782cd0df637c41d48187077655b462d4df18da256741368dfb1b3a47ec66e8df0ab4f0114ac080a10f0e468c16982cf1b7a051c23191a92b31390e14b82c69bdb0b446f6826d10a618bc72155a3819a061cad14da5891605740bd8da51baa569606695a380a656861778108ab3f0b3c166827b2b2638dc0bd959d07520eec62d559d859e0b345ac83a516b5564e30385cb2b25566e2869302ab3336e4ab58decab2f370cab58e36ab2b56347015593a35237d2ac8c045299e512c6f6529585a60b3c16880450826025413694cf0f1e1e1c3b8876904ba016494a51a9859e0b44022826d2352533aac7c46b0c0d563613f95570ffe028aac5c01f00660872ac4c2d3059e01140b094b502810ba6174821eab0f03340ad51f98d0e47e2ac2c6470caa16aa6d2c17b02e63692ac1c69b02420c821e4c3c1029a0f22ac0c17b02c236f293ec47924f955fe0bd9332a88351046c654e185de087a555c04b1555536e14494daa7bf11ec9ef52bb88ee4aea9a4c15f26914af60b292bca563012495851bf84de46fa953c26f254d249633a8924a537) (ReplayFast.packedGroup 6 0x4d6c855570588a2476485954d181763a8c3c5880d26b6476485590b30c5e10a4864848b29a15c0e85c95eb8e0a551a9c2cf1b2d7a0684af5924326c63f8400197010f1a1ef49c25701a8665bdc8558a45217157ae0d096bd23461ee49c2d56b240b18cc8654e019e36428490290c11c025c044a895eaa40b0a3485096bd027a48140ca8e0107f22d74319840aa40b04f46ef8ddb013a4e14902818ea59304a49645701a8525bfe05d8ea2abd75af4af5909aad7b058478d55c18072029aa1ac19f278d221e0b78095082650d444396bd26654b163b287e498bb1d2cae047cb85c61f2c12542e78652037417348718d2215cc438437798ba0ddc9628b7f06de2e02962c38106ea2e220a5c05305de089208ec5dd0b0503be08e814b01de4b12113c48d044d5bf620d9412adf75bec7ad817320315bee0bb817b1de54d66027935901255be635c8356adef05bc05056218ada588208fc487023e0352b7ac26d2a41176e2ed90e2ade701d4225479f813a1e7c05c56f1800a214ab77c4af02095bb616c82d500a6088ab75c26d2c815ba62ed9412adcf0b6416a85a104455b963f284e88f9b1f3416156d7813a5b5a6b0cd5f033e3582b71c7e711555b8614583c0a7db4fb416056df84da37dab6ec3f913412b6e56d81cf038e2e6a56dcb0f03962b6a9f2d3ed2b5535be8d294329ac3066c16b82db1abe35840d4815b0a1235ba165c311062a0b5c16d815327ca0b2ab6dd3e90f0d5b661898311060e0c54b24561f895e587ab6bc069109d5b565d0837917115b360c596ccac3f013409a961eada719bc4e956d1827a0642b67c0c325795b3628182caad97058483553ff82c24ffab07c17902c2413aad9c78728954ffe8d1960f00224d8a2f6c0cd06be56ca247c4ab091e551a24ac65727fd123e2f6842e865b29043c691c90f7a1e2c3d087810f0e05cc04a803b0252173469e856914f64d1c247849503c2106400680110da621f403f80e10fc60cb417156c98afa170ab63c6870cbd5b160ee9577104a1ee2b61c1771e815b062668488ad7f04a407456bd8f0e19c424685d30f4d4b369669436ad77063429b54f184b253c42d48220a40b027490256b982c2417a902c4fd158a13f425795e72a8e1bfc902448981a61222affc33b2bfd5ade0d980b8ad6b132ca0556a1ad421e2ab59c5090366157ab58c0d3267d17b62c285ec908f068492184f9108d465e0d09196ad5f114498056ad836646a2a7ac0cd2b654db62798165248129ae98996788f6f1edc921484f8836014453547b7a6da1edc4274d418bae53d46a056ab9e8a0a1c85556a9932e07ec4d856a7808601047ed53f984ea4fe26b3cd691ace0c82423c7af108e154ab52c47925b95a8e2318552ad4320342165619ac321e9ab4fc1631e7559f60bd967c850b0a1484d82732141282e505816d030a3f2a9a0c18d268136de0bd8db6ad3b05ec80b53fb895e4feab4dc119037d546637e8c5a8de71bcca8c56998c921792b4bcfed092643ca74ac17b02c23a520a0c141028a003c2318262a0af05840bc9056ad2b4f940ac5693876e041a7fdc17302f23fea244c4a1091122760cf889d298d5a462579480ad1f12bc299568d873a056a142c271050a4352b45c06f08915a262788522ad0f01bc04988cf09d15a1622c845b028e003c13156838db247eab40c46b0a6d59062eb9640acff1b64293567d82c241e2b3dc135261559e63828606a89311f427c81ad289136e63828db8acef06a49e3567580de47c2b39d19f04c1587e16d961eace343ec9d990e8a4f3061c93c5641808a5902b37c2d505b20872b36c47d0161133e28493b1099e256403b83f10ab959ae0cf88809d0f05ec0b98e869d6b05e40bd8eb49d6317447585441884215f423853359cfe379c99a9440acd34edc8744a3d947a43ea1cbc6d1072d584e16a9612accf090410f56658dfa063ab31ca5b01415986453871aacbf03348fb53f986a250f400781408f871f0c9fc565d88a2453ab2dcead08a243a26cec6d11b39596636b95d6acaf3b5cb2ac45122c5594e2c690ca91cb4a3c47288d6aca33adc2289114ac9f11ec3d3564d9196088a232c4650a4b4724292564b8cae1c1ab24cd4f1a960c82b23c27705123e4ab22c6d702fe297ab21c5cd27ed590623e963f854e223e44780a2ac7b566c0ad563b81461e3c3c387710f264bd49db54db830a536a28ac5150f4d4b9e1a8816d2a8a4b9ab1cc531136b12b44da563782f64902b1ac161034255aa920c6d524814f6eb0d81a127b5367602285310a6a122c0ae8d9ca6170bbc985544183125102aeec5852bb94f3612393cd2a3558cea6c954d0c2958c60bd93478ad24d1ab17c3f9072d373e2848dceac5b063429c4cdd83123372af4c2dd043d52060c694808197032caf4562b87be0e7c402562983021b5452f562788a246ca8fbc05323ed58962398d34ac471e3c43b9050a96b0584a5a961aac4310040f0561f85aa041a2eac5d509ee1e9ab0ec50302b5586e0b09362a3a34744a5f56198a7a184ab0bc1352be5266609a8998ac2b40a40b39086ac270cdc190561184da440a84ec27b04da4272958c4f325614a1e04c84f9250d583e23c8d34ac1b0d3436883c2ac1712d417a8106ac1312fc0cd9576ac0f13cc249816b0a41581634d86970ac54f2604d93c8ac074f0479654cdaafa))))) (q (q (q (ReplayFast.packedGroup 6 0x6c9bd53a788d64e9a9dfc6c508e14ef62488854a717091c01c951b23361e2c00592eca70b296ca194fd9a77e2a5c3c3940c835b14240d98fd881670a7423d81ad254e4f4c3ca800d01654d4623d80970f261e9c0069344a613173423c8616a38f10548e34a8b8002001454552d38b9a4f449c350cb8b9a5182864c47d2779431e3119190a18309dcb1f50b98a0612ac298842f0cfe49b404f93090bfe221a859c6d50dba448a84ec283213942ae31882b0a1475724110509b8c4a0fbc39a5039a8fe3c527f0c67f141e16b27c7c28321453c6e13d828321753a8e1f682b49c030fb4ac14ddf8e7a1d0c67f4ddd867e57f240fc81f1125376e21291309a6b0114b5080a6913b0114969842c891f542c057445b853a4fb4a6f432d82ee4d420d5cf1b065a42e444e90ab28961e1c3c9832d217206ac7c7848f2182116c0d493c7277e42ca44ec89d03563e3c69a8ea300b60cb485c848f218250ec6ecc7870f264d1269ac32d2172123c86081ab1f1e014479c848b24e10cb6196804500825af242bc0792d910cb624790c103563e3c0d48e0108b61e54a2680b0835706ac855809d1bbe376c19690b9148a12ac7f0842f02e6161442b90c70bee16742cb92692611215e93f909a865b06ac85580bb1d46123c8608dd91bba05ec2b494070f1a1ef48e48d3d09163ce402a8fe1025258840f090cb07f218c48648633065a431a0d5c1ab02f642e40b981611fc240e42b8c4af27b906ae20980bb1d4600e404a848f2182116ca1987870f161e34412880d239234d485c84ed0f4e123c86084ed1d46116c6ec8ddd270a1484291866d091a1acc971842b08a242ccb798b9904aa12fc2a8819b034a06ac51a823b285a188c9728571187a215c12482430ed54e162478569218134d69c58fe128661e1c8d1841301763a8c01c848f2182116c25793dd207234d49ee9039091e43049b1938528714f7628181890a654e2ea19878d0f7a1e1c8d180bb1d46027424790c127164f7492196af025240e485981dd0a061074b79819b08e228d4313c62704765b229eec78f10ee1e1c20980bb1d46025424790c108b615acb5790cb216618c431996f32192431c2d885cd2c314e2ea19878d2392123c8609307217149c669e817b2726210c00092058f2250122f6c50d0bd938063c494cf213522769ad8fe0910f15e42d3448f891e3c6a24fc2a50589123e2478ea3093e431c22d80bb1f1e227444390aa913b123c75180bb1f1e127c863828308b601449068f390d0a169c2bb94f32166019c44e80af0f2a1e24b809521217122762478ea3017651347c74887ae26426c25bc283053a58ea247c49f218e0a0c56687870f161e04406848f2156205401c807b017a5c14902848b08b652cc859806124e1123e24f90c705062b343c7886d0f0e01ec04a841b017a02748ec90b3082a221c86485cd270e471c25b85f1091e16142759039217210bc23881b30a2612cc5168fe1051e136c0948afa910f127c863863121964ab485c96fd0b96123a25bc4150f1e21b43c3849f218e02542e691c7091e13cc85c449f893e40e425b90b909e658dc3c391a30f261e3c3b8845b113a3e3c05d8ea31e3618bc864909b04da4c3c0098852896f127c81c96370f0e1e4c22d909b096e3e3c0cf829d016112de27e88872156127c81c8ddf1bb6027498484b72bd63802443d4d1093e40e4b1b87870f264f74751888708a242cca59929d1f1d221eb1b87870f26127c81c93dd1d461e2c406845b1bb23774902848b27163e3c7008f1b110e5c0a9eec45b01763e3c0cf93bca40b530c78d449fae223f8478d8041093e3e3c84d920529a14d4e1d38198a40b116c2eb82a704da223a24fd7111fc258dc3c687bd093e366485c80bb2df63a8c09496212409127e84d93530a12127c2b0893721433744360449fa142426c9a997111fc258dc3c587a12dfe142404f803b0252158449b815b004600c405f957d266e11c49ee85df0916127c39a53538a12027cb1b87870f26066c0d993531f1d5c46284809f2c6e1e1c3c9971129c649e47c7909b03364d4ab88c509013e58dc3c3879321365c447c793532e2b066cb8a535388b602c49e382a721664d4c86457158a1225f48d457118a125ab40d9897cac6f58dc85c8f1b2dea426ab1bd7112e2658dc8555713808a3c6ab1bcf1b007258dab88cf1b014602840ae9711280a42e2b88c4fd0a6a1c141425371813e4dc2b87c29f04da5bd4b86c401248d5c2e3ef82c4ae13122caa3488789e6221aac6c5cd2b195c1e0d98560ae030a0c05193f3008a5af67f08a45215558de2188ea2a55b0a0ca90878f0f1a21b48e492ab08c658da22dc45b1f1e11f486480bd255a18bc86352ad88b63e3c23b90b308fa4324a7985bb1e3618c486585e7050648948558045297e1e3c3ef944d1b812b26137829d25564d9c6e0487f88024b1a22dc87f21823c6cb5e90c701763a8c01c94bf0f1a1ef43c7886d050611e4864845b0c62432c56486d7255658d436890a12172316c81c5225a41a4ab4557487fa9665af4863809d1bbe376c859847308ea43048648631219602ec78d8ea310fe0a0c36886d5217213f4aa39225091642ac2289464ad7b5af4859847529a15af6a5990c108f2534631790c8a5c715d42f486b325c54e16b5e8f1b01863f84b809385218202ec75194d12e0a) (ReplayFast.packedGroup 6 0x22444458859105e52b424b80d70c820bdc0f9859496e72d542a38b24964f0cec5d68b8d177e19c45938b578422094a316cbb10c5a2d22593cb35177a2d343168bc094632f344748bbf0d5a2f22469c33b07264f0c0c1955102e22ccc1f192e72e4623e433e953111a60bea48dc91b1241234e29c813509ba28c42b187ff22723b348b48ba508a202f451a9156906f2dc45948b6d16fa2dec5bb8b750ce2151c39f954b0d5a22ac5bc883712aa13745b9462d859e1a34115833311a6222445382b7034a552a1c9cb3d25ce05c40c195512e462d5cba388f92e5e0e4c135827f057214e43168f290a2e2d4c04891da8d5b1d0cba24393872623e459e817103065544b9192e716ae5cbc3388b3307c60f2c59386ad2e922d8c5b48b6b0e7a151cb8e4b5791f21ab486a8b6916c22dac5ad8b5716ce1adc39e9713113646645b15255a4aa447a356c76508150e4e0c1955102e24b9cb918b3d07265cc447c833b2e762ddc5b282b90d5a2d3ab9dd1f9042e2ee486acf3b04da43525dccb6916c22dac5ad8b5716ce2cfc336873d2e2622244694393830655440b88b3d17720cec8fc821702e2060caa88b3307c65c8c1fa82dd2e7613742b187ff1ec641fc87d827f06a20e4ab9dc40b11f22cf40b881832aa25cbc59983e307964b9cb9197432e755d265c88bc906fa2d9ab9dc73b2e8e5cecba48b5305722da2ba4d749164e2dac2a38b62ae930df415c8b44ae8f2db45bd837d16ad5ceeb8e973b16da0df45bd57438cce19b45e4573bae3a5cec5c8837d17915cee34f82b911122d145aa88a72a795c765b48b6b16ce497caa54b3b8666521a4a5c7490e7e2f2a474cbbf1676151c5e6462d971a5cec5df4455a8f23dac1408f3a830723e40c194192e3a0e36281853083070cec59e8b3307c628e417d86870cfa23e40a980d302ae143418d82d505ee0e34281894b0d8205c4b9181830ffe135c21c89c1081604ec39d807b0c5a23a45de8bad17762e9c22a8b4c91d3151c5988b2f166e2cec40fc5171bb518b65e58bb517562f1c5aa8455884a23a440f845483072cf459983e302ae054c011833b14720bec32488f901a6143418d82d505ee0e34281894b0d825d0cb808183081618b42e1418387ea04940c157458d3e2966452953c8307447452c902122d2060c8bc574386760bec33e88f909c129668879139226229648a0417182ba2ccc1f18b3d11f2102c0b88a3913021d8c29c574182c605e477e4a0b9416447a0b8c40b16660f8c59e833b05f619f409d86490c9623e42708171110618c42e194f2abff002c94f417182ba57fc3608170ae7f30dc28e8c42a5cf0cec1f0840484e709cc973573d87c606fab9dc37d16c55ce63a18bccae6f2ef45df97358e7a2f02b90c33b2e415cce0f58220a0af119c2994a0ba0ae282ab98c7651195430623e85cd218105c60b88ff99ff23cec0c0911aae5f2d845c5837d176552be2a694aeae5b51cc7a2569f8302401282ad0552d3e3c2282ac16102f241525d4c273051243825d2cba51752145c5d3572b87c62f12b94c5630ffe4472b93c41b2e4b17fc2d257238d2e0f94b094bc5978a06eab90c0f302755c7e511813aae3b03cc0cc561d833258740c74a0b82c63c2a4c5cf3504ea3c920b8ca0b13163b940b88eee931705a44c54a0b82fe282ab8dc73d18895c6639f8c4ead2b2e345c8874317292f16b4a815297732f145c7837d16c92ede28e851b14e12cf61ef8b338676101242ac60f10a91ffe3ff8b33176e15345e04b338a8e150c5dc47ff966a2ccc2a08b3c87270e4c3ff80a483071b740c1849317655c5e5b18b690a2e2d82b80c44b09ad4eae07b93aa846b08d4b804ea3846602dc7515501868a27040489500ae271ae43fc88a7281a0a7ca134a0394061572b88c625055d5c162f18470a40b481442151fb8daa47ea7ecc47b1fb14c56022931526894c5e01f9317159948a6a03817b24514f063e793c1053e004c9dd570383524322b80c23100695bfe36287329b7306346dc56fd88262d628e2c09d23894e76334946b273a222a103c03d00fd0806103800504015be60d582471d8d5b9e2c69130ada7169432385e4a3c7191c8f156c18cb6195428756bd8352067c83f56a7a246422c1a89106ad4307ec0d5563f862e0c2412852938dde17e437f929292fb14248d4927912f958ee23d817b1fb158de0b0889f0f0e2e72531c1a102c2298c5ce562589ae139a959c09509da11ec9595619892653a2b05c4ad2a8d57f615580b88abf157c2b18507213557ae34284bd0cb64772a33c6b70dc2519c4f84e0183f63172374d1872ca64512372c2331c0118de37286370dd1113e19e844e99770f8c0e14c85842254c2641c38f06fa32ea5eec66917b323c4a354bd797ae320c5ec854d19192f5e6428bd70a822f72642c5430a8e321265fc36f07120e0465f55c986160c749ad813aaa3b106c2cb930caa2301440378092aa173adca68c2470355532e2c681aa9bbf1d146ef54b386f25b4aa30c4152c495136029960a913311f444c543984d25472962c34325894e7e066939e8ceb015cb7342e78cea0b9aa06c3d92df1122627f84888a17142cb6053ed808a5a9a97ec11925f94f660c695108e1b1a34386485d8b1621729b5c09f26d54cae167932a953f026454f529f81364a7a9e9d5bf29954f4602993d8a6f7)) (q (ReplayFast.packedGroup 6 0xeac19d81251382136c09d808d2e665c8c0d28499086a406c6d382832c260f8c2b18bd7202d1266b918f291eba35b4137961307c6158c5eb8f58886b0b7402081732aca03a20d2c171075603ac07c89c128ea0cec09d808d2e66375426d848b011607c41d68399024a069405d972a834b5c8c1d6839905ba054c2b181a51692378c3ff8da92046584c9568403204d0696b91856307560eb41d786ad0ffe3cac7b28d7104de584c0d284031ed1069636a856d191503de2e88ac881d712640d280f7086a05c417780eb03e20eac1d683af11a63dac0d58f4504fa226c63f851d16c9234e0d280f702e20bbc21a80eb03e2234c78a947f1e8d234e0f880eb02e2069417794728933069409a88d302e2069417780eb011607c41d584991e2e39cc5a282471811234e0d280f7086a05c417780eb011607c44694903a2665b9c85348d39eba3d042c68f16913731e4640842519211ab60bb81651dc90ab613e8b38834b0cec0b883ad075607c404580eb2e3e1ab40d28f5d1e8e3bd4249817716c10696356833b027602344e080eb011607c40b883ab075a0e641d782ad09ba226c1f183e507c206947ae81771de906962b18b2f03490ab6356833b2e3e03ac04581f102e20eb41cc83af1eba3d1c77a849302ee0ab45d746ad81d6569c356489b8d2a19f45ab96128d5b05c419d971f01d6022c1d583ad1eb63bcc7a296fb09262d8217bd35513a503ae045817107560eb41d783f50676049417b80eb2e3e5bec356482fad3e05cc80046ad96be2d945b48b61014a10943c691310f7a145c0f040eb85ee022c0f8817107560eb407b82ef093203ac21a86ad02f645ba356cb5f16ca525c5b0449981220952075c0f7086a05c406b82f711a6022c1d583ad07320ebc1b5833b093205ec0b882f305de03ac07b83ad07320cec09282d51c7a06ac4f396e72716027c51c8b3d1d8e0f8c44d4499814a2d9c5af8b6516d22d845ad8903167e1e1c33284250d6e0ccc35188c71112222c5b587f9114e20bc39e83d9281a1c6ca0e8b5909310bde0f8817105ee0bbc84e42f785ee07c419d812505ba5c7c1419029008249243564b4980821ab217bc08b03e245bc13b90f2855b2ecc5c58bb105ee0ab49aa942e8c8322444458859105e1654320849691a705c45a7833b02760bbc26e808b03e20eac1d68399075e2db41f183e5080628e42b1909d16662f5c4698b4896db0cec3b2840c96af5ccc17e4b4f8cfa1a5404581f102e20eac1d68399075e0cec26e813505fa013c0488dd52e665c8cb0983e307c2100c0a985631bc61ffc0d28b2f16932ccc5b18b6916d61cfc8b64b2f85722cba599d71716922ccc6454b498a3a146c63e4b37969e2cdc28d851716912d3e61c8c430a322d4a5a5c7490e7e325a5a2cf1b1eba09f478b4b3da9ea17b49814b3984de3c4259bd73f16992cce28c8c8088df11bca7e4b3188da119c01a4b2f96aa2d145a98b4f16822c945a5825b0bd6153487e4a1582e6401244dc42105aa584c03581ef00690f5eb1f840c811705c41d683af067614e407c808b02750e4e1269732811705c41d683af0a7251d402780f9075612841c9846d08ce13ac281850109fa035404593d31af236c472493831b910e4e0b883ad075e14d2045c04f01164c6a0f8c17107560eb41d7958f0a6a07c419d8171075e0e641d683ab142a563ca7a815902ae0f8cb09864505fa0f5c6ea41f193ce05c41d783ab142a5c8c16a833b2b1e226c597808901220ebc1d586df11d220dc1d6839906d64834319862f0176181cb9885cb0bba5b24a7981f10726136c3ff8f6321f63ed4497915687270cec20683e107262cdc04d8b3316612cdeb4b90de966709b45dc41f185de07c49d54b2f87c6560c2ae81be93cf279c597817b1e112156117885496633d6c7a28f511de653247b14b2f82ca279a593c11f01aa1214270489b942a05c419d813b05de09441d783ab0732563ca7a80f91b720bcc0759723075a0fd416a81ab164e0c6c1f1860726264cfc5978b291e12059444d4b2fadf245a44f38b7316992ca613d951b2e2e1e3c74a87df2a292c9eb98833b027603e4b098a318d36138250ac317067618cc206491984f63d1248bcf1704d23ca2474c46f0c0d234e7ac816120e9226eb8b81ab04d23cb241bc4690c0d1b7eac785608d5b0604a1d932701d11a36022862da99e09b492643d781220f5a1c9cbb307262d821ebc1710676285409d439397160bdc5b8825b220d05c619d8171062e101209fc3d7027d07162a383dd2a9506965948b6d07ae20da0c1c917123200d20b8c1710ec6102a0b8c1832aa205c459983e32e462cf447c833b07264f0c46981a503890f2e44d89d2838b2e3c59b8bc7175e2f0c5dd85472e861ab20d2c8d3030655440b88b3307c65c8c59e88f9038a0694b4a8a3112965cd45de42f7975a1d245d841a591f205c40c1955111a606940e2c6650ce22ec20d2c8f9167a5c8c59983cb07c605c40c1955107264b9c19d93c3106e234c5938b5711f2069434681c50dbe2ce20e2c8f9038a2e2c3168bb2838b1b7c5c88bc90d6e071428b82f711511b7e34f86ad11122e4c453954a8d1b2f2c5da8b95179a1a7c28b86b711160bde42686df0bce0a420d2c8e916e608ac17b854717962e54346869f06660b3c44481a5056d0bde47c8b3116722cbc28b869f084a) (q (ReplayFast.packedGroup 6 0x129ca8e45bf80f216fc2254b5b853e35025abd623299d1f363e69438969f174413a924e967748342bb9224967309b4b7894ce966f025cb2743d1859a0f448d78a069667146c1c8c39101be126a597c3351653198caa14b2786861f92545c3e524a128e617780532ba528c648780532a610fb61f695ac940f19bc1c282e282170cf433e810b2a6126e6283855c923754040f9877680ab041c02a80530b55243e33e953286c305341b049078cfa0cf417e4123824651ea173c67105ce165442c87e892030ea491f449b8cda0b943f587791062228c24d863d0dc523f600280a68ceb040c08382ef0329196604d85d708ea20aa25ccab30f0d11be2e6847d1055100e13896408627122c69a408b81165b7c6ba41578a26471a045c1570116194cb79840282af0c4432c808b097218cc39a840306260c1c18a840d017635d412b8e272c9223f40ab867508de385402996af1b5923f6183864d0fca397c3ffc40123bd11be23795be897312e4728465d8ad255da2f2c7150ad62fea25ccd75080602ec6a58403011602ec32c865d0bca12e46f9878f10da17bc2c287710f0e025404e8313060e0b6416a865304ae5bcc72c8df71c4e50e48e381ab09d6499411145a780721ffc051446f8c0259ba201c4030116194a201c08b06260c441838315080639646c79649253a1e543c48acd1ae9100ea798403011639646c78e27035637dca1c87710f3222c2201c4030b4e013cb3786010b0a363c728846f1ae9100e0458313060e0904329825729e639646c784031c4d123e152847d091d231639e873f19611ffe92d96268b4f013cadf457b809210b225cc5d10b9a37e2201c06708ee0a9424743ad8a361b8a10dc401180105c68d88a0729bd022e318862f02e2394404582410436100c25c829d05861f643eb87890f9e1e4c1d644b99b2e4ab42008d8b0c5a01040228d87148a3622201c2d71bfa4ab42008def05921f643c48a4128a2367c6f38dba84370c4c1888307062a100a045c1710c5e18c410d8e5106260c4418382d9062a0b542bd804f2b72088c2c28f390116100e6c18d5f1ac210049638d668117022c8d8840310de365c3c892ad27e6362c25c8d86811737f4956808a8af706ac0b8862f04363944326865d0b4e48346ba8d8f1c2a1634237c4031bed086e318862f02e2086c7284403a36221944378793239a1e441d6ca8b297d086e6c796d900b635d46f9878f0f0e21b410d91a30f2617c43688e5f25561b5c71c8e052d9a3714a468e4509fa14d40c693491b5905c6317817087331f641c9c7cf255d05c6326831306220c1c31887e502e20e6405d82572b720e4a1ccc0bb0c9a19740b885a51ca20c1c1898257006e193431887e51cbe352c6ba8df71c2a2b342e8878f0f162a3c43687a10daa1b5c88c8e391c0a06acb6696ed1b8a36b406181671b5a352c183831502764b242744171860e193431887e506260c44b6b825702e2015c1c9c157051e3034603840d18021d3c72f41719ca210cc0b8821b8ba237da0b8d6d70b0a352c9fb8d7482af5344b6c408b886237ba035c33b07ea05c41d78399075a0eac1c9806b02ae04ec07c82ef01160f5c20688ad07c628e410d87ff2df2279c59f421b96662cdc0d589e716523dbc15c891a81170cec0b8808b0d0e0e4c035813b01f20bbc51880bd013a100c487961300e64eac2bd935b0b55083e2aa925082af01ac0b883ad075e0cec29c80f9027502263a486a480d70e4c045817107560eb41cc83af08de2cbc17782170112055c035809d08da54fc46288fd12020ae4855890682af085c177873b0d0e0dac01884672a7e2cf40ac81a5167224744968931122223fcba18b3b0a2e0bda035c08902e22cbc177808b0436083c1c983af024a0b7401a806b0ca20354518848b18b635e471e8b491b6101ae597808b041e086c044803502e211bc201833b07320eb40458393165e0bbc10d820f042e1a1c16a8b2701a6055c32a806b017642aa0abcb2701a6100c32f850d02ae02ec4dc81c30c6615742d284db1e7126e6069865f0a1a1c8c0e18156925709bc1418f24921f106c21085aa9137058482146c1808a26e4216406b8d0e0b549ea806a88df022419d846f02e22cbc177839301161a1c1d68399075e0b54206831b07c6226c487853909c21b040d2490f890a243c06a489b8436083c0a98b310a6a0692237c33b02e22cbc177846f0116086c107889b0d0e0eac1d683af115a02244958b31167a375c47e89070572240259ec41f083614d425e4b39924624846eb492b87320bbc34383ad05aa121406a890f0819246e5ba8b7b0e922de2487c31b07c64a540ab84bd0a1a4a32237c33b02e22cbc177839301161a1c1d583ad07320ebc16a88ad0112138434d840d07c60f94487846f023e1b0624386c102ae14349ea970088df086c107868705aa11ba487c5391236243c48389011256096c87c446f9bae11bc5988ac8965f022c19d81351d0501ae16a961300d608fa443c5f7110d2b263679202922f1424a7a48d382c205cc7e248ad87c21032351c3330d45226e04581352a7520be30788ac8fff245c356c27b04da425a28ed6cb1e991266b5c8f40886b0f9439b439381161a1c96241f1905e5b0c77641a59bc61ab4782815f1ddd05ae7808f4102d63bb2075c04f0725022e07580f928ea122c04581f102e2) (ReplayFast.packedGroup 6 0x19dc3aa8708875b198c35883ac8d530c2418580b718fe0ad429d8609269519f619f88c689371b0c38744978a125c1a204c39d282d0fb63b08b2685bf043c9624113829a0da2087c6a7021e0b7c0898cee85bf19f4663810f162e0ca433d8d0b01ba19dc68f83851a2e145c3a6849a821f345c1f68bf5021e0744677410f8cf6342c33e8cc707da2fd433b8d1f0d4e345c28b84dd1a1e1984087948501be2eac4aa88350ff624fc2a185630cf234644f58ca905be10dca928c7a85bf0b7c88e952512210fb635386a907da267c67743ed8cf6342c1f681190cee347c33e8cc70cf234641928385140e26bc0fd80d7138230d21f6c11909ba343c23f86771a3e1a9c68b85170d5219e468c867d198e198432686950fc61fac3bc87f91062228c492949d092e2eac06b813b00f624a40988229081232a44f583ed19de30d419283850f95102620489298d4e19f466386771a3e0f8c1f48cef19c224a4a59440982321aa435386791a3219f466386771a3e193434a840919de0e1449486372ca60af41278c3488135264204836b12230e744888c7a82270d0c58b8113133e2fd2089c1cf1a2d043e0878113162e137468749eb87c2251e1a1840c92530d2417c8d170e9a347a48fc68909d124060a683e912010d861d38360922347bc67048ff89fa14d244ac6690e862f623cfc67b164d18169df941a89cb00a400c8100886b4d7c05c432380fa1f2a0e5c8ff121a07ec49340db87ca1d74206833f01b646dc19181cb151610d4afa86c50c4a28a43cf8027003e1dea0e5c3e50eba34d46cf83b1076646dc06d840d067e0d0c19181cb0aaa139a0e5c1cb08d252f20e5c471004e007c0e580930c8e02f484d879e8647008400c809313d5072e2388031003e13a40808b3c81b7367c1d8839b0eba0f94206830d0c0a072c30f80db178a32ec018855908e1036e0e586250c420f943ae840d0c0a0d0c19f8323061a036c8db8d9f07660ec41cd8d3509ca1cdc2ac855b1b9e349c44a8b089213251c0b98910912b189431082cf145214d4018801f02020694494891f117e24246c7890d02220f5444a4b0987ca1d746cf83b1236e103418681cb09ca1cdc2ac8605068628a4479892d03aa2a823e5c67303f61f2a488c15f1e01139630f872b1655072e1f2875d081a0d0c8db8d9f07660ec469a95f50e6a2c242ac855b0c8e00c400f84e481b72c2c0e583e50eba10343028323236e367c1d8839b06d634d448880da965748240df491187ca1d740e5840d16160c8c8db8d9f07620e6c1b58d35161223544f08d8b1221036e39b87350ab2036c46a8a2881b7036c5bf81d51979036e33480db16552e3644594209657187c488847096170f943ae840d068646dc6cf83b107362c2c5c881d519c52c2636286c707ca1d74206860508e12b8e1a188c683970f943ae91b71b3e0ec41cd8b0903962b640e78b2a839707540e58ae29613367c1cd83b1171a2f9c0e38b089b3f1d742054d9786f21dd26c7c22d045e2d02272c101167a13926c5c66901b7036c47894209a6b0cdc1d5840698b3278c7fb4bdb9e123cec9858ef295f315b4b3f44a9895212ec91d49ff87f205e4a7744b785060a7425b89878ba20014000825f233e537a1ccc1ab081e0e644c386310122361c4ff80bb051e0ab4120808b17b62be4a3991031a6a31925edcd870c6227fc04594cb15f3321c57e81cf03b22f6c6378121067e1eacad849878f8602a44c382ad01220a3c2078d8b18b22be462b81d9039e514cb964d8b853a437a3e1c0bb1f510e66156824101761f0c8a08d8b1f1a3e547d585d1053e0e626c5c7c3228218d420782411b160ab40478091051e369c6cb4d8b855a367c6c590ad215211f46c781a927dd367e9d98d8b214a019c24790ac9b17362ca3f47c38176103c15682411b3e36a46328f911f323efc02587c3287136a61568da9230a51ccb2091029b5302ec15882ad04820a3c62c82a5219a3dc469a91089b3f18d420782ad2996367c0478091051e369e64389b115fa04340ea81d916ca31bc19f876504a613a407782349b3f532c156828f1b2f321c5ed8091039e2bf26c7c29d054a438a6c5cd3528e2438a059c4f901650ab684e82ad1ed536262b084d693ff138c4ff84e69b0f1a6cafd4d838f1e546a1f6c23307d935c602294be9acf078caef4a6b851629aa6b0d1b916e64a326afc5010d7e14da2ddc5bb29e5352e3c985cd0f4e00348e04d419be237ec25086f29a6b0a748e94d318d361a6422346fd8e0a1bf431a4c91a97e46948e041678302059c83b4c8b84f64e2a640cd2f1a621d2c6804c7f861a0c240e14c7d81be0b9263cc7490a2e52ca5eec5fb08e12f36b49810297970cdc19f822297872ecc145883697730a2c0a54bb586562f725d9c6f10e02480a5d8c4ed0daa4cb21ccc39905852d6e1348b5a975f1afc7e3427184e24a6a5d6c56b28912e96117860f042522563fb889528412e8e08d9700900b201449b8766972b19ac35985750c852e3e284815497171734b524b7d85064e1c432886f0f261e448e08001297d2dee13e82472a1d2b0605b8ac088130ec42044b798a0e1c8c2b04b77a50a488446b4b73819e014c0c682ef095204225b8c50508e12db65b58b9f17461d0c5cd4b6b96d62f2c3a38bbc96d71d143a78bc096cf19ac9714b6188f60a9438a861a894f)))) (q (q (ReplayFast.packedGroup 6 0x4b02516c1b30155273e20e8e351c62099c24294830f0e468c41a84670842107ca32848b139e455437995370a6e551c839818d22ba490c80a49cf883a1214022826729061e2c406842b0b0a519424589bd0f0220d4019801f00624bbc80a8bcd017604947628085279a090485a90a3147126f62bd8fbd04ce1214a4187870f26011441a933d278e066c84580ab88ce02aa4acc4670ac12516377895303b2251226ac41b1e96387c70d817b02c205cc4ac913720d2402c90184d5097654da4c2c92f1f59256620d8f4b08d205740b0920920d124960339314906b3dbc242840b224620d41fc8a2a906b54e413394830f1e1f7c89183f9058a15ec8c4912307f2114415295d11f3602ec759480f92c625ca1ebc33f07ad1fb634482fe8f6327941bc8a0886fb4df4517436f86fa0dbc1b989ba86fb26841be8a468e5f1cbc4d0837513c91cbe1b7836d132d1bbe0e781cd146d0e3e377899d071e2892377c37506f226ea2bdc41d22c51356210841b083e386c70f86f2890b106c8a2437f883a595a1aec67f0b490b6e48a8a0906fe291a132c00f0016468c3c982da82ab0274283970481a70c344e740d1adaa0db41c28b92815700c40aa83a702b501560558f630b423d142c280551de603447ad88d7101e472498340d18b4212142cc948b1af2167c6ba92690b0a01540689638815735e46ba85850b42167c2cc8055090a0344a6e86ef1e12034c05589251eb502ae3778f09090a35e42c285a10b3e166402a80d101a635d490194dd0af609947968ef31e8a235c404879306ba3d1404f81b301550996796809f069a3bcc7a2819b171e05740c58f5b0926235c40791c90e5e116423182651dc202ae05d8b71266e39dc26a8f6d1ea2114405542659e8a235c404879310221dc414e92f504c91cbe290856d161515ee2bd8f090ddf35e46ba85850b42167c2cc8055090a0344a6e85050dde066c4c244d589aa28b2377cd791aea16142d0859f0b32015424280d129ba3bcc7a292b11eb6522c25095468af73cb46bc8d750b0a16842cf859900aa121406894dd0a0a480c7798f4501a60564b1e818b033606cc7ad88d710121e4c1aec35d266e3db21aecee1054e59b2068c28b1e8a3bcc0248d791aea177c3788f2d06ba15ec7ad849311ae202440787930f4647249838f630a0e1b3c391872b0e5e3dbc3778f092df615b429084590f6258f4068801b005e02fc07180e702520b7473b824f04391ec67b6819b03664ce477046ef8ada581a2bdc35d0de2177c7798d791aea49a436786ef1ec615ec6cc8f088ddf1c4c3958f6d1e5a175c7a28ef30de25c2402485351b320574784829f085a20444048877234618644de8475033625647a8435d9e5a1bc432b8ef31af23d146ba834d0d9a0d74364835f1e122ddc7ad857b1ec614d41ce95170c5e18cc3f6930d13723db47b784d1053e10040dd80b7138915ee6bc8d750af6122c6d2457ba4861ec4406857b1e8912162ff8f3b00aa3bcc0ba85a11e8a16142428f5b0926235c40791c915f22c2a242cd790b32167c6ba92690b4201542c285310a6a063c04f8b17106a3b843778f51083a526c98685df090a249241ac18f013e5acc24b81b3090647fc98680312c391bbe7a28ef30092019c23b8d791aea49a4298848b106a1bba595c73f29f12c5e02a8d790b32167c6ba92690a6a063c04f85311ec6128498984070ad62c2e3198f6e906b1e54405842c880f3cec1fc949b1ea23bcc0ba80ad1dc202ec2388e77146e04a492288e6815b11cc03381a9015a4d3490940ab9ea211d404d85d71ea23d1473b803f082610ac41a8809097e3b7c3d38f6309e65acc7844055815639dc0298d790b423d146ba85990b3e17fc30086331ede0154228862f1ea253dc2008b911eb62c2c58b92e52ace0c2c18b8a1929ca101c0668f2d1e7626040ca826b16b92c5e22592a9088e5bcc02c8f63097e2a5c7704b0b8042045c553844a80ab18cc7b780551af235d42b5856d1ec62cac7ad40558b423d140558e77007e1614215880f239218cc7b784010bfe35e46ba8055091612bc2528f5b29ba2c2c2f68f0913ce500a02ac0ab1cee18cc7b7862f1eda20243c9929d1dc2027440787bd234610042ff85f71af235d42cc859f1b4a3d6c02a8b0b024a568c4f381e080ab035c6bc8d750b32167c7ad8b0b06d60bbc9858bdb00aa279c01880bf019e11c49b194dd0a0e3d8a585cf6f162e3cea584d57b28611bbea6f8f2c815735d46bc86ef165602ac7ad46ef81761bbc7ad8f63026a3b845858b091ea11bbe2cc859f0dde2eaa584c067035215a49e3879716121ef417794e71e752c2eb3a94f3049a2c2a5d5cd791aea2e469348a6e8ddf35d46bc81350b3e1664257926927f61bbca6e80cf00aa232ca534b2b895e579caa09546815704d406b80bb0c663b843178f6f0bfe3db42b68401054a02ac7848bdb26162c5e36c840b19fd2c2e31792e4961315a4276805301ae06a49a287950f2e46d43d787bd29ce2f6c0b295b526c525ee95291f085b7067ca9640d385b6034ca6e416782ce25ec8004a8b9ff205e40be81751ddd27ae2a185471a1d255600b84cd089124a628394dc924b26d499f491184fe448a41acf511cee4b347a2483184da4c5a3fdc107179a54c2247c283091e0a9400091d08fd7376452047618c061d7c388470f8d7a) (ReplayFast.packedGroup 6 0x7e40628915142a28b449689230e9a1d1c49889350cee1af43834a2d86fe245451680c4942b0dfc48a80c5142a24b4516c74f124528561bf8915125607e40628421083e1a544918747126a022c379870e9257119c29a4461925611824c5c9ad12fe0ae44e84837ad564502407c421083a2c5a1bfc37f08151a8e888898b04ee2ea4867416b931a2ad4b508a0082cf059c0b543efa7b244c21bfc41b03f245041f7837f07663d1420d81f92282031423392ad0a6a44c21bfc41b1e8a0dfc482827721bd0dfe20d8e151c3228540b0817b20c644c42f6837f0976480a1f7c41b03f24504062846707620ed486f83ef0ada44c42988f45095a09dc59389bb0e9226da1f7c41b21be07e48a08f4504ee26b20fcc62f0d46031420d914307de3ea4152841d2252019c70a8e1903f2102c5d989dd21be175c59589d087df0fbc120841d0842170401380330d4608fc062841b2286385470c81f90172102c06983e317660c8486f8343053e27744ec874913a11a8e0fc83e187c20abc185840c8b5716ac3518aa90e7a2a92351c7430e922b3a2d5cac715961cfc55043a18d0212f20fcc1f90b560a2c51683ef03560e844f281fb0c0228ea1d0ca2d083607e42d58f4508ce00c41d083b7122a05640b090628b5707e451683ef0482031420d808b1c322ecc41b8a470b5616420fcca2d03f2268420d880e83f328b43018a47018a164446581f88b931a8c52142b38842107431185c883f30fbc1208033003e0aca0fbd6a903ee07e44fb4b7796ee2b3c3a38aa496ef1d343a08aa892332e34422cac70e9e2a92373c3352989135686d829d1f490fbe20d8e151c32031437383ef1766180c8878b7707f626821f7c6e707de20dc26a8699aaf616aa26ac0c509aa10042c8cb91148513562008a4687df1b9c1f786990bce03143008919068e0ce426a8845158e2ad450086690ae616425c8c749146d2e363a5874d1541211606286e70d320fbc3008919068e135419c85e7145a28ec2b989e5148619bc2c8c591108a2e32516c401018924660628973131a1d344bf46e787de03141a1833f13121b9c4c6873d1322036c1f7833f066e106c019801f12ca087448c81aa8dcf180c5bb896487df1a6420d8e151c3203141f78bb3221e0fec3018b7712ca26844d98a2d1bba1b9c8a189930c1e26fa5bbc41b1c2a38645d9880fa21e09ac86f43ef901e18bc1f7841b1c2a3864062846908ce107c2008b770816103418b83df04a61b3ca6e8bc296ef0314584ca4b148e1cfc51b43ef8836450c06283ef0cfa10044e28967853e437a1f7c3ef243d203e34c841b018a009c2008973081a231c45683e32a0e259c05c88308d330314210841d0b6217044b185c506160c5c34c86211612103440746998b62106c70a8e19018a2ecc34c910f07f6203a58bc6210b811a66210841d0d3217145d9830b23ad203e210841d101e28fa584c98d0e822642531c6970d7a480a503c325140d28b66ee86e72a0d273e28b8922937b43641368f3e8b57108420d8033003e50c433c85aa930b00cc00f8b089063450c86f82a71f511936183864d0fc9135655f8abd0e9628fa242cabf05372a4c21e9128818b106c8a28f6f0116135420e9657090a03142348ed71cc6461c14d8bb30c0e161441891068af706a499d44859ede121426a841d2cae0a0c06289a289ab15ec7b7829b09aa441c7b7883501763ef241ac26d008a20d226acf6f0836135487280bb130920d614e93208ed711dc25b46598f5e1f3c9fc429b9222031414d91228acb007c0188135030e17b498c92028537102cb6e412f867e22b2062cf6f0cb20a6c41a89bd018a28b4133848529061e348e484211aba3564768812f1a7a3b2c0c58d40825f20d44de80c5145a0a6c7688d591aba02ac0cd8267090a520c3c687bd003e00c4245837f1d9605ec24985691d2204bc0ee437f8842107c3799536853720d44e78267090a520c3c58781008a007c01884512d5e528ca32812509162f3481640c5818a422a097c1251799031606289bd0176121413394830f162034245837f298503160b08485018a04bc14d84670a6620d423385648cb302ec4de4565877a14c214dc9cf137a121480f96af01763b2a097c51103222474249902c818b05844e789bd04ce1214a41878d0f7a1e2c3c08791008a20d41b58411003e00c406b8bcd024a528c3b586c1123a0ef41db83b1074e063409a8a8113da28bc5088d5d1ab6355c765866b064a0b941e684f30aca04bc09b87e3127e074432c87f906f6272c8f680c505351dae242804504ce520c3c58781139e007c0188835179a0494a5184670842107c3b58b171aba3b2c6ac8a62962f007c0188835026a2f32531c6f32d751dae242804504ce520c3c58781139e0494a5189bd0f1a1ef43c8848d0922159428b8135090a099ca4187910f1a1ef44de89cf008a1e2c3c081252946159423381610ad22c5c56284f30f0e468c96b80d70f1e1dc43e2886d106a0dac20880271ab6356409781370cb202e40cd937325220dec0ed822907fe003c06283f70ed624fc75982e52656176412f82bd03fe47ac754828b1db519666ac86588acb13cc0b0812508ce104401381dd14c6066c05c8b170aca04d46ac812f026e19669bc8eb30cb23b7258bc1351da1273e20e8485137a273c05d96569617581c57ccfa1039e)) (q (ReplayFast.packedGroup 6 0x1a621bccb270647059c32680df0842107c525884513ca1644173880f0ff628ec51f88d9065221ac2128a2f0cf647fc4678a0912e60de4116832290d719345154591818a19342c848458c9a232c5218b910189147620e851c8ff70b9c51d80df09be28bc2128a2a8c83106c20f867b097908563008215081d05ae234846706360f7c564416782ce031438985aa82cf0b9c0b582e7018a1cfc54c80c50e7e059c320879f14e11906062873f0c82037a0b3c71302ce03123f4ca81084a2ad2326c7e905ce19340b5ca6511962ad406f8033003e1094540867b119e088c0b5469994d22ae42128a848c9b1fa4062874d0c9a1fec54c82e785ce1a623fdc58512fe00cc00f88cb04465a844f9464d818a1d3406f957b119e2a6433d8a710c83109452b42e78c020b9a29bc9b1084a269a1d2c9d5084a272a1bfc957084a2532178c421083a29744b189748527109454c41f98836107c34484bc81bf03141bf853701be059a0b4c76b1fcd059e5bb8b0881bf059c06f86950842107c17880df0cee0e94149815d03f2119c20d80310e121b0c0ac864102e63cd40b48f008c833fd47e4816d1dd9059e06f8677074a0a4c0ae81f908d2106c38887072412059a1d2c3a501be0a4c0ae801f0062556408445378a6e037c33b85c98c9a298a29bc0df05260574233801f00620e9432084df0a6e04242e44641852605741d2801f0062040449585c98526106c0f843a59196037e06285c91232172414983a501be03121d2c5c90ff60e9432047fb8b921fa648c80c48b930dfc0628a430b920dfc52187fb0116298c34187e8874b0a4c0ae801f00620e9442247fb818a0dfc227c44f24a517265c88a46874b07e41d2829306fe031416a868314c61fec16a868314c600c40ae846702b2106c3a28a2706e2172416a868314c6106c1dc82ef106e26fa3f4c29302ba007c01887e9108b0424257829302ba007c01881090d020dfc0fc80c50e0e1af422787fa8fd30a4c1bf81f90836107c32089e5065619a43f4871106d65084445893f18fa0e8451747e9818a0dfc149808b0fd21fee5258743146d1fa635e869702ba119c90186810a65190606284210836107c3208681097a113c34b86bd011626d2320c293083607c4149815d20ad0e9634186c3074a1c222e4d04f02c23cd206fc15d08ce106c00f8031089e2a8434b86bd0116480c34086830a66042453e89fd0a32037c80045ad8842106cab742e78842106c173444f889e2aa43a28aa0889f1d3c3a38aca85e319343794293818a1004149429b95321d3c558429383f2106c178840f05e20a6c288893506fe07e40628421083e28ec045844f148e14bc51b8a2f0ce20a4c4b9928314861d0c52586970de61fa44f294210c8207f414a89a085270dfc51d844f148e07e420d914101160bc414d89350842107c14983bd0b5a1bcc0fb8dd285270dfc49a829b089e291c2978a2f0ce228dc17885110fd227940fd82930b92290a149c41b05e20dfc2278a47146e1fa44f281fb213e07e433b87090d862824149872e8fd30dfc0fc80c50d0654c43848a430d7a1d0c525444f86fe07e4178841b228217ac14789a085e324d401982f1003e113c851836b06fe28ec14d81f908ce106c8a085ad13ca089433983bd0fd2290c467867b0a6116b61dd83b7148e17ac4d0444f86fe03142d68a47089e16423f4ca3b03e61084019801f083a2794111955312c61fa451f88590ae61652227c5ad05e20a6c2338033003e14c433d844f119e088a2d6c2f10536144449a837f0a5e28dc517837f147607cc019801f0b5a290c4c7964c8b5b19c41bf81f90b5a03122e4c641284116b63a18a4b0c821af4a1087090d062792178c1f90842106c178835d06fe07e40628a470836450436b910e85e307cc49a837f03f2108420d836b05e20ef41db8215148e27944b9866f064e0b8c49f888b0b4a19e42e442f1926a0a6c0c5837f03f2108420d85ad0ff60bc42d247fb948e0314019801f07820874abd8a430e7a465452545ad8842106ca45429b926a0dfc0fc841b0066007c14d85ad148e1c441dd83bd108a0dfc2d68a4703f21c441de8b8d13410a6e14d85ad83f2031420d91410daa106c898429b926a07e420d8033003e0a6c2d6871107760ef43fd8845949a08923fdc1f90e220ef4062841b106e26dc3a789ac8b5b0a6c42280c4890b1a1c2d6429b926a21ac4c2829b090a0edca9844858536280450a88cf0836007c018867b1502121447b87fb12651216210841b083a13744b1848514c9285650081f9142a2ad420d898d03f6429c062856d15492856210841b14590a6e0fc842108360a6c173c6790b490a6e0f98033003e232c11184210836107446789630cf62afc17384dd05362992173cab50ae62a0450082e711ed2616019801f142a26144658224945b19e42d64a1590d626ec0fc8b8c90d724d40fc841b0066007c38886770e0e1b0c1dd83bd145a2c5c1128a1510d620dc4d8486b877627cc1dd83bd0066007c33b8b17044a0dac20d83250ce62cac5c6899d250625940fb90a7212a0b8c2e887e30be21fe4435941f2392515a5c6c41b106d2cae20d9140962f108420d85a4942b19dc0fc87070d7a24d438883bd137e00cc20d801f142928b633b81f90e0e00cc38883bd0d7a031420d801f0e8e26fc50ad141250650c4b55493586fe) (q (ReplayFast.packedGroup 6 0x2b1c55283310d4a2224448888b0ff2207449f82db101e2afc10c80ab144a07440ec895f11ee0fc45268a93087a0dbc5008a270d5e1c8c1b0436faaa62ed40f980d72a0226341238456815703143ab86970842107c36491ff144e19843428a0115022ed419480d711ee246c4c682bf057a26ec05589dc84331d5c1b58219144a0fac402421986da0dbc10c8a0085b70224045829b018a1d5c5638aa506621a94445893f11121fe434b8421083e107455a842515020b6c500868923fe197c51286af0e461c941b0836b06e223e449880fd05f60c34b124361879a27c409e81d103b2257cb4d88f685b703143ab83f92aa62ed40fd80d7131a076448d88f6845f022c044822f148e2f0c0c1837c845f28dc0448a430da2198c3a4838914761094a178a2f1112222c49f884d045e28241b082db071508be42d8a3b084a28bc3a4866311721084208841f083a1b248ff83eb0d1227941958437134202ac4e283db2aa607ec2c6897305921b8431b89630fb21acc51f8b91045e18441094389946e1d2433186d10d2e108420f869f111624fc42683890d9247fc1f58a270d0a2794517832b0a2e2ccc48a83ad07b70dac1b143adaaa618dc0f9827d0bce26841d382948713291c331864d0e7628241c4838b04320dba1c5c6b72332274c51785110a3607e407e89148713282435b89e50f622e344f28a090842106c3d88c792aa628bc0f992b485b700c41b582db11f203f4b0e8a4d09cd0d864f28a090f621adcaa9858d273902ae364893707ce2b040554131847e04c2199ca4d09b6230a178c38906fd0a6e48c8a63178619fc14d842514e21d3c53e41838cfe298a08cc08b03050226045808905e204640c1c75b179a193208cc08905e228ac52b8a610e9e03143ab8361071600cc00f80270062075c0e88183129203d408c89c112ea0af4199438b9456295c0e889490713293427043878a7652921b0ca57070e28aa199cac113910bc65158a5714d21d1c06282f114c21d9c1998361070f076446d436194ae29a4019801f004e00c41b08a4f178a075c0c1436186621d1c019801f004e00c4a4381d71112060c45381d11292240450697132a7a272429d92fc8667295c53482f114c20cc43a3808b08ce107c20e833306c2293ca43888923d20e1ca0c89e906da283448085611292220ca578a50870f0dac2338033003e009c01881830a660e0c1c3837113d2268c50686830c06126a1b0c36b0066007c0138031178a23e40c1838313d10cce2108033003e107c013803109d21a046c3865f0d8628341b6837113d22a140c142f18e8e0314019801f004e00c43af8a6505e20dac1c4838b070a0dcc4d1818313d22834a7d88db039e0d844a442f18e8e03143af8a6505e222a442686b12332293c0ec84df11b50bc6aa681c50a7615044a48b1714a1022604482f107ca1d648db808b14c61a0433b84e885e3022452b8a690ec603143a183ed14c1022653283230eba2994191873b08ce007c0138a690d620bc44ba83ad0aba29440448a5d0eca2984331869f1112229c5648c7b1392252497e80b70ef502261d68a6506461d945348a5714a2150453286b106461cec5308333056602244e4888907b659821d6ca6514d21ac4191873b14ae0eb452e876514c20ccc1598089139222241ed88a70e36071429d8b1712910eb653283230eca299453486b106461cec52b8033003e009c0188a610cc61a7c444888b114e213456481c513922524ac98b170d52101429d836b2a7a0eb4506839d03050bc65328a690d620c8c39d8a5704820cfc045876505e229843318c7d161222244538ac9038a27243728948961351ac58489e911b6046c0354c7d94c2198c191873b14a2150492f86b106461cec5648c7b269627244a486091d4531ee1ee854d2a9508663008218986b29f45faca61084a2ac2475c8db084a23aa5f3c67f0d0627da4cec4212e4d0e061c0899c97b728ec3a38ab897572f14a3586a10cce27b2542c0fd1755281650280fd15092f66519854114952f3633b8a62978b03d43408baa97871a045314bab8836107c29784bc975319fcb924b9387c604645e241f78066007c11181ab2df607dc1d881ca9723144c3f94485abaa3b4a10cc21909092e362f3939c965719a45954b77874e286a5b8c9970eee26da242c42108361212513c421083e0b54b6347b1944e1ec2595c32b292651aa58bc41f083a048426b415b88ce00c47fb815a96130cd43504acf8cde198c4fe4ac98c1e509a555ca4d12b520be12d882e86af1adc1e6837306ad2936326841f083a0484acf84d6945b2ad451d8ab118ba27da326c64d0646291a0b3c32302ce2b3a2a1c5431529289e1c2837313c124ce27f8932942b11aca05492b851224aa0b5c3e502d509960b08264932b00fca51498b883e2dc2194c329132926161c48c82930713f4ad441c58e7e07121f6c67707d925ae1f2960086471b44191495782c24f6a4a6c03b2b0d1c36124870c926b15a4b62485d8b9a2172499c6572d6924ae020964490d70104b144845882650023fdc03b2ab9175623c85d48b57057c90e4379882a2aaa191c7fb064603141bc85ab0cfa231c18583e52e2221144c489b705722762422c74913151fee19180c506f2036c2d5459183ee260c4b581fd12c90a4e1498a7086f30c8c0b3837905ce0d0c06f867b118e) (ReplayFast.packedGroup 6 0x15840eb8371283224045d58a590711060e0558699186a07d4044415981561a6461a808908ce00cc00f8031039608640c1873b0e8a28ec20583af073e0ed41d9815906e204244d88225034a1c141564183843230d404481cb14ea199c30480ab0d32107c20e80c50ec60df41988182843330d40e58a750cce02ac0b3873b24be02ac0b380890d321fa4358873b0396182438c94270e2e0f744ea853b06fe4bf427441cb8c1202ac34c8c35011210940e581670fd21cec358942f1112216c4538719284e0c044e58213056629e20e5c08901561a6461a81cb06fa1d8c06281f58e860a4a0e5c6650c12107c20e83310e8a060e1e986a11112229c1c3871c822723ac46f40d988ce0b6a055c08b01561d7419180d903062b1c0e581131401072e3ae83e5236e0c8c045818311ee108420f86692842222c49f81cb23fe1a14540893706d60ca20e5c0db0eba0c8c4dd838f0cfa23744c640d981561d7419183e5236e036c06c89bb11ee2b1c55a83350dce1994445893f022628041ac836b0815044e19b88c681b302ac3ae83e5236e036c045808914c62f0c3308683186a58ac1c480d9084a23ac5f389b128420cd406e837511e103664f68a75134e07f41ba8774815708bc1fc80ab0112022c117829b04322b3c06c83610396248c4f981f502250b6e3428b3c83eb05dc5da4113866251ac1c8888b127e213408941cb845e086406c81cb03ae24320e5c089011608bc14d80ab043203641b083310d4a222c49f8467018a1d5c5678a0705ca07cc06b81f50a36145c48e8b3d0d0a072c0ec9501117d07d60f986a51116213456780c50eae022c34b84210836107c37186370d5e1acc2f3865f05ee122c207868a8227281c37186370d660bda06cc0ab04322b3c044808b045e0a6c34b82f101b22a844fe81f514421b241f581d10226256a0fac3cd0d6e07d455882db06061b844e9858d0a22281c3f187f92da227c2181c8a10fce281c0ec81f303f623cca80898885b703d416d41f58116108420d841f0d0a197cac281f3140e1de445181d913a623cc28880f5097903660558219159e0224045822f05360cc435082f1015608645678089011608bc14d86970842106c20f888b127e213406c86850cbe1abcac286e303e6144450384bd13e603d40ec88d081b3222c426889110b208bc178848b01560864567808901160a6c062875706de0e2c06c89f706ae1b8431d86b70b2627841818591132e0aec4e18a491d4607d21abc51111121fe4369858d0bd62dc418189e1079a27c40ec813d13de2342181c6c9074e505c0fac1d11281036628985111116213449f88890ff20cc450382e503e6035c06c932911ae204440481f50bce09f4ac889b106ae2ddc14a41f5917603143ab84690842104420e86e10d661adc3d38a1b26a6181c2c88963155a10ec7a940d9911624fc19882e501ae281c025884d018a1d5c2108411083a38048c5858d03ea1b8431e86b30d6e0eb49a988b712de258c50e8303087a10ec21f8a131056136c3b980d911a90c0e44491e910b6535c18181d90992235426d8a12875b07d42c6804b08d2108420e86070b22258c4d9915f1166104421e843b087e26a43fa876d09b60364464438b909a24fc0ae8a9913e6462c50389ad0b1a1b8435b86b5142e18e41d38f3a86df213449f8acf01160a6c06287570dc618dc4e986af0d660bdc5168a070bd627845b883a7282e25040e889f285ef4f2c434911885e302ac10c8acf0112022c117829b018a1d5c210841f05e210941b7868b05262fd466091ff0a2e1a9417b838886df08bc10c808901160a6c062875706de2284446838b28d60eb21c5c83313f90dbe044808b045e0a6c055821905e20e2c23380c50eae14c4567841b0066007c20e863713a6179c1b783db13c2446c207914f074e1144274821d01223b1a1edcc5d075b2a8427081d115550e2e28b849315422ed44f9436f83e6106c20742f1959e0224045829b018a1d5c34b841b14fa27b419886a1111624fc4268a0705ca07cc06b82f1081e29f430089a71d0a13a4a80897885e32b3c210841f0d1629d432f858d0d5e1b8210cc0ab0112022c117829b04320bc41b7829307b629f419886630d42222444587f9109a0e2c1c486c907590f6e0448bf50cce0cc4350888911161fe4426838b23320e2435783ad8746505c0e8837e87171adc1ab86e10bce09bc29b83b705210e26508842514350dbe06286970842107c34480fd0cbe07e435787250e4214441b7833116510dbe3448033003e2a840ec88f3143e51d41db90a3136e487c15d89d885e308bc1b08089011608bc14d80c50eae086405582f1123e022c34b8421083e197c357836e85e3119c29a808907120dc40e482f086e324742128926843302ac044808b045e0a6c06287570d2e119c20f8027101e289c35787230d92086429a83610662198c1b78ba306e21a94445884d23321b8c28d891d071303e40fc43718cc60cc4018846702b21abc54e8a1712462a241e6843d0d4222243fc89fb0a390dbe1b788e703a6248a1b7c66306621a94445884d0dc6146c0ec88be86c32a840eb892c843308bc34380ab04320d84079937f2a760edc4c482bf136d0d8655082db83b223ca10cc697144e1abc044808b05360cc433186a11116213437085e70b5902ae044808b045e0a6c06287570d2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44405581190226059c52581d91551059e210841d12c6044c0888167147e076454e4167818a044432680ab08ce046426c855d08d2022c34a867b24061b3c3188089083a059c0c98ea30396458430789cd0a8227420e5c113022210f454481d91465059e20e917b22ae183c228843d1d9a273405d932e82270314088864d015604642338421083a18c404485c10226137c47388fb11de13642ae816711c506d60e588fa8227108420e80c50222193431885c1011202ac08c814d08ce1a64089829309ba15740c1842514da059c53c4183883a2a345568167887a15048ab415b86621a84452954c82b3019c54b414d818a04443268421083602ac35386330b4904b60968a8112621464552412d976e273c48e411182222b8c0554111818a059c3b280aa82170c3491540d98066009c05c823f26e62c5a062c0ab07da056c3af80c5021606d434a8421003e107c013808b25060b9c379808901b2137c26c86410126035c0a684670aba1a3c0ac8a17146e2a24473897f059e0f6403e832f022204b43d482b7045608b44e882b3153905663a3897311b22f6403e8ecc81b30364044410b8ebe042a0a6caa91496076447d410b82b2031438781b50da24a0c173808903ea2f6c213810b0066007c111829103ee16440c18f8f21264afc88f410b82b21c442338033121e042c0a6968e83ef00cc00f8223052216440c18f1283eb056404482e70e220a4c26f852f03e9056631981590066007c30185ff2506232ca18822e836b0b5c36181b483eb248c47381d3146d06d634a86772405060e3978a09070227820adc6770eaa172206cc29301b20df20a6c0ab02b60b9c0a6415b877a14bc3b0414d815619dc0458a6302ce0314044869905261d1c1be83b5081503663a386988157108420d814d1752022c0ac814d0156119c210841b0066007c20f8027006210740ad86310c661d9c2d2840f23ba17042d686452b1613a42708341023636241f195c523fa0c84084839b047e02dc20f8031083a2e4c06c89592949056e0ac86330836053410a8421083a258c0ac873b01560224233801f083e00c42d6840f0b4a47740f986470ece13a427083410122046c4b891db027636248fe823301ae0424204836b0306596c59589971386096c4f04159829a02ac0b3867f1339053605584670836107c018841d02b2056c05d814d036a03140b38681097a04d422784e70816034c1cf83b52e5636220dac14d02b602ec0ac80ab083a022c318863305e205ac19381b50c6618c4045873b0176108420f82110dda15943b381f92df607d414781f683eb00cc00f81f5044507de0fc841b05b60e6415681f712c9084620e84210b820ac422a8291132626fc4d889b713662e94430942e836b007c20f8027083a279c0de819309b6135c049830d063a094c0da81f583e61cec210841f06d61bb416d876704220ec44868777125906d64f381b482d718cc04580bb08ce108400f841f004e15742b084db0242024c0b589e703760f8c3b386ed036b11541488195120905ae045841b036a093c1cc414d82b602ec0ac80ab08d2119c210841d011607d4318863305e20c04193855d0ac2048425689b50dd61d9c6f8816b0d9e05340dd4327a2ae45ec8bc8fb51ec60a0c191c2a50607011499043018c6618c405d841d060245848af8f511f620a0cb8191a529050c0605d863305e218c4045846908ce1084208802d08e60c047b58f6d095e3b844da85cd11623bcc04b8067054a1bac3ca92dd29f237c41bc8f090a7a062c203430185e2022c1808fb9095e019c3f590288603122c2348467084200cc00f82830d82532c25689b50dd61d9c6f8816b0d9e2f2c1ce840485e3119c20e8ac51caa38ac6c98d791c920a6e0338283262907d6055808b018a07d42278219861e0c6c20641f58156031422781670842107c0fa415b8156056c062844f02ce0a6c044841d05e208620adc08b053602240ac80ab08d2119c210841f083a12bc25682f1136a1bac3b38df102d61b3c1ce840502b60c342738d89029a063a178ce2b08a2353a14dc08902b202ac210841f083a0bc4228808b1d8e353c14d86310c663b5476985cd06061d9c37683012ca10c0e3198ed3091618c476a85cd05ee06ac7638033003e0fd41808eb705b60eac1118e771d5a09043464301950639da14dcd4f0116108420f80c502ce113c340865f05361bc420542f1883a3b04044815901561074715808b05e218cc0628167089e2ecc20542f1883a453c045803f0916457c14d863122c2173417b81ab05e25944a6d8f5085e3107471584210066007c20f86ed0ece0fd416d83ab04463d4487482410c590b6e019801f029607e4112429b883600cc20f80c502ce113c340871129aa12f41d7814b07ae08be2c881aa8433108420f808b03eb1bcc20541cb919a183c47741c5864e1f2a0c9c1931552150c4b041938326254c2a0894e8327151c2a68a8883072af456589d9136e20bc510415b868247f407a83df02d6056c256819282b302240558c350d3205640c181cb084a059c3f4873b0842107414985c1285e29e4444885b114e2e940e283a506fe02dc15841cb986a02240c187e90cc602ac0b3873b083e107453a82930a2e138434f8883112614ec2b74183986a02240c180c50ec60df4198829301561a64233841f083a13a427088830a76) (ReplayFast.packedGroup 6 0x13422f453782f63f6489c451d87f237b228dc29d21b1146611a825285d30a2c174451389e605bca2c43fd8ad60ff2264d683100653aa263c9512bd912ee97d94ce896710042b681de8937010c99e439b8736537a238c28b08e1126620082c526d2077a238c2ef24c111a6145840a88cf195c32384bc819f033c066850e88bf027c066803488ab027c9cc8208889f1a0411f870a887f534473b443b82de3a62208d2f71481085e0ae8135042e10448869343209d104609a96172616126210bc4b3150e1044511821706ad10de0da84278f121f3c59c44218dae48d220fc4a31e7110760bd81732039106e814818122dd104625981350209102613f826d21ad101e13f826d21a5101641a910287df09b487143ed8dd614c21f5c4bb26ed0f6ea6e82d1851659e2131c2d104c50f6600d948e8723177c1c843d78bba57921e9d397085d0f361348f30876350e479543a39ebe0e8c7a443ad87e257f21d2c0cd020d0e8e2188e7a865f22c41978794873b219caf1439b8f320a74b8543998bc23502198c3f904d60cc21c9c4eb04110e462838208871f0ae4650438b851653821c4c5070bc608221c3c4311e890de61bc92e08703490c74c437f8bba0a4a0ddc31f063606ecb02437d8dfe582a1bcc269053a0e4c3ca437188024b7a1b7c6dd1f850b3e066939f0471098e167826286c322c415293e486b30a7c9dd435780364f9a19bc4ef098d0cd61fc92568667064c86d433182c64802197c7cf28723cb2194c09927e9055611f850e803f007c0aa4327803e2f72180c01f1abd0bf600f860485e3007c5d74123803e048a11ac01f04690b9e00f91c485b7007cb7442b3803e375a149c01f2619096e00f8628847f007c35f423d803e504a11cc01f26d508be00f93d08457007c8de4211803e28a2104c01f08e107e600f8208806b007c01a41f78a125a345c741f59be237d437589b50a65072e14f8005277507263668366838f117cad241b590e641420c9c29f048e09a43e6418385a20b4c3b4416b8d120ce417e416797d22fbc2128bea82b72b6c0e881cd03922b72098c09f0a1a485a096c6852465044eb4594f3241a2abcab384db2a2103a627987b281cb03a400180e48217019c23b92bd00064cf206fc339042e47e2062c01f047208f401a4089803e49449df873680670584975943480631564928402d813a0ac2013c76b21bd007e016808901be119c20d84110066007c20e86330c6244a475d8f452282450c23a80391be6025414185cd151e1e3c3c3878b0f4e1b4443687df0f424e1c2c280310482534411182dd004e144c89885310a6a29bc245815d2d7e4012013c0330112106c06f802d0c6645047a282830c62450c75d8df30f1e21b49c38585003e1f7c018824129a2088c01c841d2252173454786d10842170452b8a9d004e01f421e88e71512046cb9084db11fe04b489840318112106c4b382c2805b031401640278836022489c841d2252119c20f802700622a7421e8a8909ae2c5c5d1895311ce068437781c720c6042cb468922805b022c04480df08d2119c20d802d083a18cc31880bb1c3244a489c914122863ea47a2809700ce06a4b3b82a50506514c3ca83790fd60fe4276900507de443a06cc66302b5031620e8089083644a470c808b01be119c210801f004e0314049824112c6280c26880d90ac2044c3b1876507c60cfc202824f0dca0dac0d59507228611d40da813102ce2d6c86f4167883a022420d912908ea0fd406f873b0822059c4ec82c713ba22d44ef87d90d62182c5c88b2e82cf022420d896682632aa454e860f13a1044e233808901be031400f80270126280c06c85610836108420e89631c32022c20f8113155228dc54e83f9221e1bb43b386ab0dca2744a8381188227119c04480df018a007c0138093140603642b0841b1c32022c09888d903ee044c26c8a4d0a5e05aa089c08901be106c70c808b09d2044c517875f039644c2098c08901be106c70c8421083e07641fc910f0dda1d9c47b84d90226238446f40d98112037c3ae875b0eae156c27489450666239c0e888d8818b022406f841b1c32022c06c8729101e031414b813081b3022420d8135200a04e404880df1c32022c23385610aba136c089913101b20536318914281b3066c20e8089083644a470c808b084218242e0814d278e3ea405b80d8829b022420d87950f1250ec7a241138112037c08995468263022420d80df0e261c9c8a187c3083a022420d912901be019ca7c85cd0c66450208cc60f2285044e37586f5240504460bd857a818b00cc0138091026102ae37194692aa9022606281110c9a108400f8027083a02ac089812502ce064c26c80890c62024c2e08119151225fc47a8a9c823307e40fa80c508d2119c08880ab0232022c34a81930cf6480c3678167022604943268421003e009c20e84d9011218c404985c1029a08440c183a3121d084620e8991152a23d4561414d832602ac0fc81f50916059c0888119029a00cc00f80fd0446060c4c88ab92d4228120c1c03302ce007c0a682230842107406281110c9a02ac0c986310b82119c08c84d90aba02240c1821112e65a844f2421183b2044a0fac113022207d20fcc1d5022507de0ea81f583b224520e5c517148d064e0888113029a064a0b3c113022205340b3819381120df40ec829282cf)) (q (ReplayFast.packedGroup 6 0x58ea3e8e671cda39c40b18e6a8313140c0c480cd1cfe379c9cf823903860d7c18f84a890f3027c43c416388ee058a486c03d00763b9a43cc3890953140c04f84a927b9209e8e595208faf01bcab445b99fe65bac77c43619fd65bac77841a78b9a0a9423e83f905020d84ad595230fb21f5c0d481a710ce1e4c41385f12cb24e1c8e0886b1132161c032954b20a616e23b9c4ed0e2d186e0b98041054a11f4141876d192221e43c580090c361e8407082cd0ee52416b108eda920306ac97990e891f74bcc875487990e621e443b87890fc250fc9f880a491f35c0c8b5428982f20a2436b8a5e854f11f415390c104ee261a47bd0f3080644c247ad59b293523ce881840322810faeb3c83eb1b7123c6946925891df4d3c8c748eb80023f9a473c00121c1238e7088e0f014521ae2e686168d6b11f435a46578ad65762098c65702610c1601f886a805300a418241318c9e04c235fc4930d7d23867068e0b0ee63ffa46fc23f0e0d089611092e9044923766a18d4501463af246dd2f31d59236618e85c328c523460d488d091ab182401682a5138d23460cf8f06919b2d6c79547b7ae064e345b042758f6e3c22057c5cd08fa0a9c13a83512ce602ba28cc5191e552326200870e914b0fe4885438f871e229232cc8770cb123162c295e8918706f45f043b18f9e0ec2244d5e7099612240c745198e2a3cca099c1330a3122fe25695da91774ecc81148b9a766430a2b7c0430add1ad63c986b482e30a740b891b0916f4a2427448b58ba24aaa459c6d12b7522964528c56892b125410448a98a120822452d36f18d9204640888a3854a0a7488242fb85160bea450c6d10d8522563c48df28dd70fe43754893973a067c3fa488f82c23a620bfc3fb02fd2236ace81da91170414775461b8d1e1a4430d488996b239aa167c50303120b3a441d6fd25411fee1a882752d091b36a65916e88bf014c22f4325864a1fea32cc5d70d99058e0b1819f27fa19643ca486b807a00ec7ed4869863a56da432c649141d0f4e2ef92db07a51b36153927c8d971e243d795bd280903a60cf80e88b831b2c366437786ee17f4068436386c61b2c2e0486192aa107a42ec4ed26a1071e13a81c690b355b48fa945c8d9b1b341044845ab1a0a9443787e12b5520ce28490a080c7018c7d743b19ece0ec478c482fa7921e1c53f47738ee61db2411c27f04da433a3d9c7b31f4520467cb829f1f75203e9d98f2a900b1634ac88d8290070a0c36047b38f6644aa031d151297e1e1c3c9878f10ee1f7c710806322a1028e141877301451fd68d290c88fd30a741528f308fcf479c88f82831e6d1b9638a86e48ee71e3c3b987868fab161444e47d184fe491c05247cda39e546a0bfc27f008205fca9447cb84da0a743e1c45908c6223a292c1810daa4a3c435878d08c614923d9c00121b1018e71180628f63532c81c406380c6454a31dc44929ee18ea3a2c4150e891ea623592c324291dee0218a668ef34374000c2a508fa175c1368427111e1e540004777adb60292243c287090e0dea376c3f90dd91dce3ef88770f26018a3b6c28327e516feb0780a4849f093c2df47638b1a57349e542f78b9a0bda0b8c17110ca002cae34001800247023aec4e90eba139a38bc4130e2e5c0a3b0c79501611d7624181228e8b1c5c45846b58e8a1ad23acc47b0af51d5e3c3878d166e47242f48ab68eab0ed40a9457b807215ea055c66f01551d1644c854b21911cbe5cc9609146916ae09485aa836b11e49e081b48e4f5834130472583523822391c4ed02f615a431c4251846a0942390c03929711c760948c8a890f003c8cd43dd88f612da0b5d47502d6024a182c02f090d018e14185cd054a11f45be848f2382226445890c92a3e185c11694d900c60f7418247198482428a38bc79b08dd1c3e14f826d084e4792386d63514b62e7237ad6fd2b651bbeb7f87330d8e08221e6c3cd1e3d1bb6094938087fb0ff40bc93848dcb0a7c2eb86e528711bae13f924729051b963ea86188b8317048f0809f04111b3e39c87330612191c3f2442185021082195c32b1129121e00d84868b931a5c2e443ed8a020fb2096c69b025903663a280d88d93025442243d78b320f5a361c4af2c591afe0248b0a8d271a4c41146b5812e352a33ac0530ce91ace04592928ccb199438643d184fe27fa192c32507a102ce13780b28d5f1a4442e446f812e11ba354cb3b29e51a961fd8c710e8631d21c7d5af071e308a350c6490fc9121e24381228d3f345c68a873d1a25048e09184d68d331a647d3819f20c11a660d481a11f051a365fd8bf90e7a2fda2dfc06f0c0a16fc3e841f7836607da343c50512510ba619f82e88cfb16fc03bcd3100ed19a6925873f0e92313a333c8cb119e087a326cf0f02e63f52320c3e92b2901de03b93c5064118f600d95988c77047c01a40d181a22dfc5c28373170118de65988c5196918b6925971b18810fc61f880888c535cdc308c94b2e722f220d8c1b12bf9182e6408ddf1a5a1d0467e46058d36351a2e4c681241d0dd62e48c63130a330c1ba8cda8b930fd465f8c628b831b341b1432d8252016c19645ad9846310c3a08c448b4b52ac05243fd835205e41fe4593a8de26ba0b7c16f09e62a7a2c8c19f267515ee02d81108adf01047ee4565a43612ca2a3c7bb0f721ebc3c9945e8a87) (q (ReplayFast.packedGroup 6 0x245c0c392792cf6510c16b834d033639ac267893e82b31fec0e3410388264a6200ac3990c5e0052056c6d519fd00560b380151cf239d473989491cd5005600a88d1015a3d747858f6509da059423d8547096618c47b940ad9ec6005446880ad12923bf441e86311e6502b623d801511a2104c78284f901923ca200ac06502b23d747b28569002a447c0be894b015a3d4a00ac47b09da15a46bf8d7b1afa3604066813d026a013420980d7012e4c2c0c385ed1e3a040498c810300960b7424584a5055a3cbc32f829d03ca16ec9f5929f002a3d4a0accf6300ca05647ad89490e4905660668135009a02a498581870bda0b2c98c8103091612940ac81891e321d8c7954189835225246b48f110cbe4f2c2dd880927d23c9a0accf170ec63ca2064c5d104de0a74953929f0f2a225a00ac79500ce05648da87c1002a1314260851f040a03245ca4167815201940c48631017a02a40de84af009a04d4a5388cb2912041c20583572af6234419a816690f72d9c9a3480f833e12ca032c62f00c91dae228915e8aa311447a844a98ada12a228dc4511e990196032839980f6068a0b4c4131d9a154476340658732450403283991e8a05a428d9125255a18c4896451b82d218c448e92ad131905a631881691ffe44b41418a410f1e1f7c28d8dc082d31dac27e846102d200cc0b987770336545c108809f12511dae033876b02d21fac86e475788161c445d044058fd644e21ccc065073210148078985106a3fba2a8c18109264ca42768756880b01941cc84050aa2457a3e1d2ad22c516968a6852522a915463188a410f1e1f7c141916321d20a746e04405873210140b98a410f0e1e4c9e3819b00ce1fac022933d0f1a47242a88631130e124c9d68835220d154648d84fd2a2e084404f8835208d0e660328f6b0c620e647a840f79e5603dc7b443999e5a0a7413791a108023dba1cac2cf03160e62127c28107f21b741ca406580ca068e05480bc80cb203c127806522825a2c25f81a327660a8e89c963b2261068ea7993ed015218c414193b30c3a52fcabc87870f1a242434c91a30f7a068c2d29002834744e4988956b20d10196b4584bf049e203c03293b3034609168bc963b22dd068e9d994f30c621874abc81a3204658dc7e841a382e650cc3c388252d1612fc0d1827b048a13aca4d828f2d7a24e2122d66b2102423c23d8550834722e4b1b903a80cb093c407968b097e53cc9d9806503464084b1d901883471874abc90212c6e3f3a032d3b3299625140d594110f1e1f14ab887870f2621ec14388e5087245a422b8e3b08f61fac9f588190346002c03282a32336091415b4551835215ac2a84525835255aa127c80f049e3aec769898907ba18c47638e8b0506124c2928ed687bb4ec401094ff09fa0842127c80f049e11848a0968b276612fca7983dd1fce4374991963b207e1f0c86d43dda7660f723e1c61d059d093e4078045276621fc1278fef20460a74a67825da34a4faa127d3b3049e097487a89a121f90976022829d299e1e1c3c993eb22f1093eb4584d327660114037860529e6013c318808b0c461874310824f2af205cca19878f0f1a1f7c3b887bd04ba230c87e425d815206f414e826d0f860b141fa83f3069a31a412e908100161faa43fd68b276612fc4d1887f11a63fa4b1d8fea91a712dc23d902090ff35c43c687bd276653cc318861d10fe55e47f588d31185268e9d989a313424ab4318917c93474ecc4a290f3096e11ec8b44945a76653cc318861d2af221fc0b98d710f1a1ef487d88c3ac6e06a4ab5904c90ff35c43c787df050612dc14e847b058a10048be480f9cee21fc40793b31e863c944a48f46901f203c9d98ef513423d92407d3b31186203c4d08ee8918725247b1487f918621fc7a248c3a76653cc0548f5d1eca18c44a281a90c3a188c7b9829d2af215ac461487fa76621fc7948945a9e618c430e95791dfa3ba47958f33033e13e40af847b0a8e55aa43fcf5b29e618c430e9579128a3da4468887e928b09bc14e85d10826251478449a195664a824cec76b21c50726af881c90411265e8bb96f7211d264e325964a932309bca86416982d23ffa4c6c76b21c90f761ee913893133ab41ee8ecc930f20d487949858ed63fb2167c09f0a0608220c4c189059d24c60cf86cb126125fe83d933d22a5250e4a9894292b7056c568895b165925e600c809282ab0554104457b88f63b0c2bd915292eb456c938915292e741c4497904a92df122c55749639ebe258c3bb915292cf2fb415e8bd292cb2e6c5ba82bd1699258e8ba82831ebd258649790fe92bf42348a3963722fd256e09281d91245256684891832c6e452a4aac19f0352420a4a9c17302be3c324a8c2cf08163164819494fa99644e24a5c1a915661ee4a7347259e561c947914949853a06a423d84ed01624a9c3ca494588f613e4aff93de9283067c41e493f93b64f8473849318f7612ca496cefd01ee3c3a494d05d0ed640fa41ec16526da20f425944d5850602a482f94510f1e1e1c3b8826521b613549db4879a0ee58dc8b441898a065b340c48ac510f1249e3ec82c292472ba45f681d31669247e80692ad2029116e200845a8b4b3bb448485a51f912476892876b21b5246e7b1876b21f52466137839a922b03dc793490fa55a441a254c4010daa56221afc61d29e5) (ReplayFast.packedGroup 6 0xe4ea19878b0f4201042499329118a039a1c2cd6f11610e0e1c1838516a50dbeac68a7706dd0e263d1826728ed0dce13f942886db0b14aa6927685af029414d878e85471fc414dc29f10da1f7c3b893870586214c2c28d6684e705b40a3814306e6066c94b87d08383021c3e793af01c5000e14f9263000609ca0ddd58d26ce57820c4caf92ad9004e136803908f213b498794cf00264bc207bd24b18a2310c3cf8747185500de00a8037011603dc05480bd155e12c4251826503760b2c9ad819106da48342c2862f23b218c40e088f103120a6c837901101d2454214dc56f0506029c3c7886d0bde118c48f966b07ba41aa0c4c1890536042c843429ba0f2126c85d4189850600cc83b92ad211503de05480bd006e03dc288801526b62abc251808b096209940c880a906da06ec245920d0b0a4ecc317863103824a3414d8f0303123d4a14dc47700ce0a6c78596cf1de90a6e0b8829b033e5b3c41e8ef885373ccc77d827d05ad07063958389038226e44bb88bd124103de05480f7017909962848ac5045503de00a80370c5e18c49d984311e9a3d747b0847700ce100448c8f28806f00549ad803701520b2cb7d4037802a03dc318935b006e0a6c1c982650ada1434a1d84d50f1a122c3de8aaf08420a8a286c9311f991356020945b09e61f2c8224393853600dc07b80a9072602f225cc129080248a21c9c09f002a18c49ad8aaf0c5e122c25184b10972408c8c08e4d1c9615b490a839328b512e6a278015155e122c318878d23924eb48be429b806e02a400a82cb22d100de07b80150c6211ec14d875924e2122c5578f39006e0444a0280670f0e1e3455987bd0a4a3b1214dc0a9002a03dc165863126b612e426a901f05363f2a26ac0410fd62904004878d296a1ef4292907c897303dc00a80a9217202f425c809f002a18c49ad8aaf0c5e128c258901b22ee390471f92150082149410487bb0a1a1e244788b45014d12e60d4847b002a18c41419207014a1ddc3c3878d0f261ef49a280590b4a12e42928eca897334c404f8aaf109e128c25885bb2b36485a210d6bd2a09099684280e9204d03de00a80a901ee09941b6d35b0596069216bd2b727590a8e7448ed11d2e15b4200819f0f5a4b02132c01526b618c407b82a311a2068c1328f071de23da42b292c084cb00543188aaf09160992151c0f7002a18c405482a31eb20b2e21880bc854702a405e84311e0a3d8414dc525113e1ee207bc0f7002a42e4099d35b2df503de0d181330c6218bc14d80f71ec90a6e00a8631155e122c09982658ad213b40d493930a42019c41d884315661efc2598f568267005485c81331eb20054318935b035211ec7778f611ce615ac09488ee826700542188f59002a2abc25884a3086218c400a862f1ada35ac099813111e21aa2099c1a91ec23d34ab5934d278d01967648ecf0972512a00ac1a302660054013c62f2281005609980272d1612fc03293b3002a02a41328699037a0a6c14185bf0f1e1e1c40091a3054653ccb3a8135009a12bcb0f8631294e188c310840b11964a0c1a396ef020e29bc33e815d017e13ac1f98143069a413c21090688537009c032801502665a2c25f826500ca009c2dd8d312d16133414d84bf2766005426a963b255a18c489f4265a7664d0c1514133802a011401380650266099416b82cb280a1e343de862f2d1612fc9d9963b02f618c4840880f23010b5eb4584cd2cea090469885bb053618bc1e8911e85974ecc43c429bac3e1bcc3614133804e019400a826505350336066809f009a04ca14dd68b097e4ecc14d862f2c7645e214dd3430c5e45ba132c02700ca005414d82d7276621e46b887870f1e1dc414193b3156641fc13293b905950b5e1418d710f1e1dc4037854303c64ee43c3829b21e60b2e21c8ab32ce10a6eb4584cd2cea090469885bb009a18c4165828329061e3c3ef83350591009e14d9129002a0a6c317802722810a6e00a80650536068c318862f01520b5c1b6916722a2512c200817b0ada1e3c3c688010f7a077c292819b033e45648378509235249e41a687e729d6447a1b6c0a90c5e18c41b682d785ae131214dc29b0345147e2288ed2899f4ab4763429b802a019414d8015099e20d43179102899f019400a862f0c6202a416b8987106a243a16bc4af2686551c4c1899905f219dc4f18aba853718c4262862f0c62019c23b804505ae52fc14d87870f264ab49a2917c898b04d402684af1332549c4658029020d0f76956907286db1f0c8a7432ba2ae58dc83642d7a2de04448bc429b853645a2099c187261604ca165c18d0d86275c37941c782ba122c44e417d9012058e9e48f2c803b12bc4c140159e8a18bc05492391ed600540be8065003a103ca3981630c623d6c496819f107a3dba0c4c9411ead058e08680d7015213f42578a6f130618c40e4838904221c244a8946d052a319c33b868318de31846438c93191e0db4195401d802a05f4032801d1cee4ecc3188163082611dc7ad892d033e13cc41e80c91e65058e7a689151ead007627e84af07ba29bc4c186310522058c0298135294e4a0c465801d286105f67b580a900ca05f4a39840f031251b414a863108160cd46374189830e0a3c1568b65190e07544898afc82fb00540548065017a022c2848ac5019a579c09a944d0455059e0298509019a)))) (q (q (ReplayFast.packedGroup 6 0x19493d8015018a046c09280a929e6194ca7b804f00de18149d986330272024406c85c3062e070c070859f0bee03944ac81170c75039604f88f481c305cc02080d70442099c14580a706c60cd43c5878d0f421ef49bd81db1662587411c895481b319242bb80e4818b02a493d801505624ecc062809f24322554408893a818b53cc037804f01262a9c319857d0c9218ecabc94b72d0d019603186092766036406280630c12035c07094f72766036402794f32d16046c03281390c9215dc4e080e584420bec11140e180c64ecc304817300c60104054811301b203a4230883104ba029a06cca410f0e1e4cb8196eb00c629043c387930f1e21dc3ef94f30b6211f40b982a51126470400480d90c664114880840102fe447430b82c70516172c1209579072643c206cca4100c611f43c7887729e616c4152886b21f90316062806300f2192400c850d02e6010407080a70f0e1e4c06c40e1809e1184319968681b30364559877881b35c0c89740c5809e018cb4584d300f2192432d80192d0e18cc0b4407980c653dc0b9804100ca29043c3878b0f261e8440681a300de53cc55385c300f203640b5804f0126049412280e5018a043447c8601043a0b74070800923810436086937b143103162c2842526f6235406240e581ca2272122c49311ae039654d80e482d7018c0b58065034653cca15807901b2170c18b830b14821e2c3d087870f2612fc00c850d048a18cc20683a109260a948e090c9193e00240e682a6874329043c3879311ee5c0c85b4245848a018a06cc063034653cc553806500c601bc06c804f0126049430d40d9a9962df203cc1a300ca01e406c439987da22fc32f40d980c653cc2d88a410f1e21dc23e82a511265bac30b85cb2af2411203cca410f0e1e4cb8140658a1a019406c91410b9a018c03c844b0b6229043c7887708fa0a9430b407980c60164037807882d74e6c22440d980c618cc06c80590896170c18b873911b202a40e18449099a12fc3298009003214346988173227206a4b1d82ff02d644dc14982a50dfe21d41c6906882d706a42f240d98a1a101203cc7eb1d71019602d8a410fd611da00cc39900c611f406b80192d161124223801700b201e42b785c32d9252dcabc87eb1d2d006628680631a6205cc06b80a9097e133426d84d900ca18cc04580bd00de53cc00c813d033e06f417f80d90b8615941858317032210344ad40d981ae19242be8577097a526c27585292b1e099c440401980c602a405e94f30a1a035c1d580190c9215f425e957920fd006605480d700c605cc28680bd02d653cc037808b0c6634c4553942b0b861594049830b062e0e8495c8019009e022420682a50b22036464e8b0103b2326a2c8ccad160a076465140d9ad42305460b8c1101b230622bdcbdf179e5a845f143ab80c602a405e94f300de022c319850d1a6205cc02080d7035258ec1d58aa70126013c2b286ad0fea029a2b2c4ad0ac90eaea7980a90c9219542be84bd0e6655e40de82ff293614a4295862921150bfe01682a5127505aea79806f011634c434484bd262655e40de85650aee0bfc0b5809305a24ba217fc6890032013ca4d82ff0a5659e41d5895a8acb2a9c4bc829280cb018c26984db099a01940b4c063011634c406b80a9017a18d4a7981692af25464b64857d274e0c5c11b836303860d5cb0e416994825af43fa406580c6136c266850d0082035caf584bd0c921a242b288dd00ca05a452045658a1a018ca798aa726b206ac479856511ed143603180a907a511de3c387931479104631988b687a7044c05e42a78082060497c4111904a1e4c23e859081d34374153913a80c71694054803700c603a43d9406380c603a6208811080c70444074804107a6018ca0284770f0e1e4c94e97031d7d018e311803701d204441e98173008202a48a680632e0649ec3ca90b10f12299a23bcaaf091603a408883d324e2000487343d3808202a42848ac5017a022c9b880010b750446074809f006e188c2d2804101521a6ca02878f10da04448958e2f1c5a11dc28688a9017a172c1e9920d22ca161414185ee88ef456c4ba896f0af50446020869b280a1e1c3c991a7006e03a42d280a910620104a0287870f264f1c0cd847700ce04440b980a912c2027c45485092c0a02f40458561241a2abc362857925b11a6e01b862302e6454c49790f681d300dc31180410d3625fc34d803702e603a44b9469b80821a6ca0280e90f0e1e4c00088b120811a6e31185a502e6010434d8dbf20d636f482f80a3116241e43ca927b0f12299c81b469b8c46010499e914e8c4700dc3114411854a1042311c623054a02a41658411054a16940b9804101ae23848a08633137a44b4b8680a68c4716940b980a90c460b2c8954623925e02a416590e28bdb0df498945a58b4a108c00a88a28b4b169452087870f26469c211801522c1169652087870f2643240cd88932e0622c4b7582a50b4916ee6f58de9014643aa2d2c47d14821e3c43b90e72082142404f88a90ac2172ca6045918ad213b40d4957510b915be0b980410b211596a1d87870f261e3c3ef82a521920a0c30d81cd0589143625196b089ab4aa49d888570479107e02b841f11e1126e27e84ab24da10bc79c9547003219fc44382088843008c34d8029136a0b3c2be844a87bb13f4aa388b30411) (ReplayFast.packedGroup 6 0x4ecc319968b204a40c425f96372c760ff47e9901d1b323ff2036c0330032403c0008033000a4ecc31994f30b62024a019c077026a00ac0028001084600540368033011a03344f394330f0e1e4c45191a712024582019c077006501b60008423002a0014015807700da04d402691f123e60d5c012805900f2108c00a80a9050a520c3c38793238220448d3916080f301e405184a5096a0364080815d28661e1c3c993450116018c2118015035643ec979917a81b30b5417580630c661f943ae40a3820e0bac17980d880f30234324811d0b0a01e417580a30916036631996e481472274360817b0d5901e608081c7020d01b612c85c700da47c203bc06f005653cc2bf85432cea08dc0008423002a03840028633276604d4129931f154e5b241a386490caa01dc04696c11182082203bc28d0c0e2664385402b800a00042118015015200ac03793b300f259d455182b1049a1f5c31994f301c2170c0de86530b522ee403b865508160d9c39983f2812700641b087b70b7100ae01580798002108c00a801920565bac7f6402b805600ce0008033054a1bacb7582a521a2224c1c28303207a05ec9a184068067108c00a8409006620d403c91168067520c3c3879308460054876892500664f1c87f9715209501e614e86ea80570014027828b0002108c00a82ef29e20f5c09a80792bce18cc0458093091612d4031802b09ca052c0ae87d4812704d4af9930b08e219d4274859f119e0d5a03cc005000204d4af9930b051601e424586750052138a03cc1352be60bbc985807902961614360889d04da05ec44d4079826a00bc98e815d065601142118015070a01e2031c391012500160518063000a04d400096eb050651e4449904926160ab2051c063000a000415294830f1e1e1c3ef8793238201648f882410585018e0318001008a108c00a916100f312ec88240638002108c00a800527661f5c211801522f658dc84440058002108c00a80192056000400294f30b6201e423e804500320a9403288bb00c6406a03cc47d00020014a7985b100320a9403288bb2c6e5c0c7e887992af221dca8140659ae2511c43540058002011400c8065000a5bac022801900ce32447f74065884600540324005a02236846d180a280030004218803702264d6c00c900f26b60064b7d892f1fd9000603c801911d600048f88059004a01e4002807b23821e543cc878910ce1f7c43b80d901d218cc085826704f609b413f90cf29ca4252085d1c10f321f7c15282c501d710048a240d9854a11f424782832822432c435822d2a3e092ca95836c800301e400280d901d200049a184af011a2664120847d01524a0caa38699223a0a9413f93ee800303640748633048204d403c847d006e00140548779276603ac00083d10f66433c08580cd207d03ae89290db226e019c136845a81d3239c03c40d98482123c03cc0370032036403c8037000a006489e9009276644ac07491352686438c046960f125d03a60bd810b125e419c2ed80e5813e22a203cc037000a01e489e91472766267489540d9a6b640aa002c0d900320014072827b04da03a42188fe681d300640748aaf091649c480d927b1fbd03a600c8fe681cb068c06c8005006e0064072901924e254842458787155e044480440e5800a00642189004800b06a401b847b26b600148a380e9222609fc0bc80e5226a4d0c833863309f2151cb1a914a81d34d6c01b808d226a0fbc072c17b035202943bb8787156644aa002d35b03520a94b8187950f121ebc3e780e50bae09c4136825f2dea001400780e9014e586c0bc8217213e023485340e5ae0603943ca40e9a6b64502072c78926b6546c07287892a364d6c411935b026a06a484a96172616436c365903e81cb0294a90816102f2085c84a40d988f6068c03d8283096e06a4a1f886d0fbe21dc06c80e5054a123c5be90cb0d6a21aca8f866b0f0e08b42b99411049650242ca40e5a6b600dc87140e1acea559ca7940d9806e006406c88eb201103660d485e7006e068c089920d155e10c42c2848b16fa49c420e8962818b49b40d540939b0e197a048c4ed2ae5023e9ad8eba811b1c143614079806e4d6c032c019205500869d8802109a9018ea0281110f0d00660548019017900b692d9404803300dc03193b3005a06ac03c808d230a01e4032802d003229043c7886d02e6532c14385f5281e2214368848b08c60e34b35908880f3018c032801914821e1c3c9807929e50236031801914821e343de87870f2601940b994f30c66023403cc0790afa55e4b81889320fd02368bd85252311006603181132286018c048811300ca00b4a79806f01ae02a400c80790c6619242be85770b7a55e434c81bd05fe18ec047808d09d2241c3f28309056a20c42bd409180c6044c03294f30082450403c857d11c60a0cabc932320c50196032917100ca018c9d98113005a0e82032c06327665a2c25f963b22f600b40d580632766044c032968b097e58ec21c84032ce10196031968b097e14da016c0370122024c0b9806500c6027c01693b3022648644aa895f12761db414e87872096227c87f409382e6018ca7994f70122013c03780a9006a03142be96c9154e024c09283d32da60104075838926f50316031804f00de035c31d809100ca22a4abc8113230a450c8bd92b322e10246031968b01ae)) (q (ReplayFast.packedGroup 6 0x3dfa11cc0011ef508860008f82843b00047c0421780023e220e3c0011f09070e0008d92835300047c941a780023e520d1c0011eed067e0008f8c832f00047ba417f80023e1a0b8c0011ef105ae0008f7c82d300047db416780023e7a09dc0011f3904e60008faa824300047cb411f80023e9a088c0011f6104360008fba8203000474040e780023ea206cc0011f8103360008d90819300046c640c38dba58ba059c4790dc902c632583d905ea0352057c71508f215ac42340a98046005c080409f836625f2049c7b50dee1dc43c688fd287901b601d80d880cf00047de40158506005202ac0011dc100de0008fb8805700047da40219d8e02ec008cfb3000301540d1803700023db400880a90056000404f8f3a802311f400884fd004200dc2f38635276601ec054802b00020dac00e86fd2a3254fcaa3815d091601b403388b11de63c2479687950092030c4c8808701ce00842e6847d272205c42da81c48023004404940a98022008401b80010862126c7b38e7524da2dec78c409f834e008202dc0cd041100a62c695f92795004604f80a9016200a402d8021002200049ad8f410ae23c049d1879710962eb47a596911e6a02bc79240b1806e00049ad8f48815300dc0008f6d0042104c014805b0b9a4f7c00880011eb6027c00085711e1100a604f935b013e008401b800100aa15c40148e6f1cf604347334029813e01542b8847b004200dc0088001035200a41d18f0d082613e40648f308053015404f81352a4e06a429d8021054a43243cc8877261216c4a7980292682008415280012e061e643ef95ab1e75027e01b80011eda008405980550162140c04f82a5015200dc15881a927d61e6443b889902221c5c05e8001070d044629d8021006e179c2a4853d19562f84090849509ad02c615280a9006e0ac429d81bd03522f84054853b037a06a449e847b004202c43cc879b10ee11bc29e8898816711ec01080a9017a53cc2d880b30b9a06a4152938e816702a402a80bd2d161334a79808b1a62008401b8001035202ccabc857d274e062c79e83f9258e3cc2059c1110002008401b8f0d12a602cc79841178e9a345a088c0011de5043627c871680ef11ac2ee85df0bf258e2010c00100423daa02ac01100023d6a027c31f061e04ec6c3404b8aa23d12010c01100023d6c03b804b006e0084086404b80ee012c027800100aa4474b8187950f9e50e4791405580ee00dc02781f3000209e41fc8055093e0ec43ec405587f2013c13c804b006e07cc0d4800101520ac414687e917aa48f4629404b806e013c0088001015201547af82cb011a36647a48ef71e1a012c0888f55257607947984111806e00040088f5f1b323c340468ef70186250c0108f670fd221d202ac10d0c660a9423e804f000202a405e91d929e616c44668b5b2e060154799410d809e00041978f50809f013c0d540e39266262a03cd6911415013e027807880ab1e5c425879910ee11f438a856b03525a8c93e404f802200047ad80770002013c04586331ede019c1528037000201546bc84011e5a46842eb826b29f23cec38a82d11ec624cc2f6404f80ee0a94071804f006e00040548633021a36147ab802129e601bcb4594f71ed20ac408d811f035206f449d863a821b00dc000810d00423d42086c0e300ee00dc000810d1e9e5c0c3cc86591e4d0436319804f29e601bcb458d3129ee046c08f81110c760434ab38116823f022c04f8503059e1acc01a85df084214c208dc06f095e04d48f896870c922a9a088d4f7023e063c31d8b31032e14d2086c08d0e0a366414588e90c7503a632d86490b3229aa071c0011cee000401b8f6d000201540748d751af218cc071828b05a2563c085c5dd0bbe58e2074c6f90e0a038e23e805b00023cb47b78f3b07f609ac1cd40e18e2a15ac68040d98252038a066ca150aba025e28386c5041100ce38a85671889004601980011ed6068c008920d0b0a00dc0008f6d08fa05c479640118056025c0d1807b006600dc0008f6b1eda35dc6b98d791ec61734152884508fa4ecc0088f3b1ea23c2403388b10e8a53e43ca879909de13c4433880b10ee4e2430b81ab0b66059c77988d70b16190c79687fd283e46fa04bc033006e000404b8f7112923cc204bc03300021dcc7b5409189a226944fa407980023daa019c037000200cc7b180011e5a02a405e93b300f200042eb80911ea20de40d5409180f2175c152863308fa0244008807900020a9405482b1017a4ecc3198f09013e025c2b684011941025e069840b072222a42848a150bee132c174899f118e3622048c0011edd00ce2b480790122025c276853b08fa0004b8181a90f2a1e5c3d787cf1096154c06c803328720332019d35b035200046b28ee71ac600cc19693711cd1036679294391e29024604b800108fa49ecb8181a90f2e212c04886331e95025e20984ed0a7611f400080972e0606a43ca87970fe6212c2eb8553019b18cc28c409380023d8a008c093001a004495e40a388a210aa049c19f06521d8203cc0011ed901de00080371ed901b60008f5080673bec9608ee6805700047a2401985065a3c537815d0da20056052919d21950016a038a5b0965000605480bd000201142118015003200ac019800509763fc402284bb00320c8c13d8fd6800b01b401980050002108c00a80192026) (q (ReplayFast.packedGroup 6 0x172c88c8e9c86b7291473b830100420e04a4081151d760d6c7668ed703561c34ad18e98870302740109335039202cc1488e77060206dc4478e99014a1e3c3c387711002468c7568eb706630d44198899b2d0a1b4493a9360860302cc11e8e8d0ae202cc11e8e8d1d5e04547678e77036e3a6c180911f26b63aec2639482860302cc74d823d1d1a04547678d551aa239dc04e8021031a52041808edb111e1c34b1a8ebb0f7635843c4877b1d490d6e4028e7685e71734758423d849639dc020802102e608f4167838d0da2172c73b81b714be0bca11ece77036e465c74c41ad9d6a04540598ec7090a0fa2032c7151a0100861c0824b1cee08f41be835b004252fc3c38065035a12bc74785cd07de0f4a1c0c24b1cee08f41be835b297e1e1c8d18381035a3b541f7ce7706b608f41be8021297e1e3c43690cb0da21f7c62d8eb72bc23ab21adce77047a3aec059837d00ca122c1ad851f08510d6e0598021095e3a3473b88130f2206dc9f98e7680cb3b04032824b822a3b32032c065035a3b5211ec4ab0041019623c8e77004202cc255837d017a5bcc2d88b571d5e008405e96f30b6239dc2558ebb08260df423c80950a22122c2e68283100635c40329465151e162c3c787870f1a0a5c22b88770f4e17543de8a351036184c0cd884d0e2a14f428e86e28043092c75d823d00424d6c7324021847a06b473d848b004202cc73c81151cea15a4276805502ee1484420883b10ee20941a98e71082a22221a9c4792de61cbc2d8829710d50bde1ad8152847b00842458115047a0a0c3918ecc847b122c0db823c849706b476a80b31da60084245811506a60bdc1258ecc85ef0bdc01081151cea39944418e6a85ef0d4c245802105ee045473a841325aa222441d42f786a6122c17b8021022a0114141824b29b6029c750911d0f1e014c177829b1d550a8e13782a286a739dc0bd8020849713b423c85cd012a104c02281032bee11943c88809014e17ac21641ad8c6204041258e77036e022c2458115095612b42508ebb06fa104ca328d4f242a0f6416784eb24d2223c74c94d3035a596c4178ecd08e63b02125ce77036e122c11e84cf022a45f43918eca847b04540598ecf0e463b220dbc0b304da0a0c75741ad822a02cc767870d1db506763239698822b39dc17982830229050e0db89f4822b0674047819d022a04041798d710f1e20040a184fd19ba00745378e991d6e1b441988eac833b067475d810101160bcc6b8878f10da045404e8d4f1d1606b476384fd047a007c2e585e12c7207a636885f0835b0bcc6b8878d23921e2c3d0878723464ab435f8ed7035a3a620cec11505e6126c0a1c6311d8e4ab476b41159daa0fbc1798101022a21bc3c894510eda3a64a718e8a822b35346a482f30b9a14ec2f885ef0cd610144478e99014a1e3c3c3878d10ee1dc48d18ead0e1e0dfc979942310a60d541a9840107fe002c00781e903ce092c0a187c710b621f415b94d909f6130c0ce94a10229101617985cd0be204041f7836b027a538c745876d02e61e3c3b88ead07fb1c3c1bf92f32846214c1ff83f72a9e079c3e4824a87df3adc1fc8179014a1e3c3ef8ed52ba23ab20a1c70f07ee0ffc14f85d704da414430a845908ba1e3c3c3877123465514429953d001e22ac0a1819d0f390da639e8b1a837306e4394856085e702cc769426b8b820da2085c56b0e2a345a074c6d904fe0fba059c0b31d59038e0d98497126e20ca059ce77021602cc010970f0c663b5a059c63307fa18bc31980b3080a03a473e862f1cf634e417980e31cea1bbc2b587151a0211a464640e9880a18cc69b8d3905e618bc059826704d639b40748e651cfa39ec69c82f301c6366473a80af1d311016317870f1da902ce0598e691d52232475340b39cee02cc085802102f6236a085c62f1da902ce3178ed50c66022c085840508d6177c2ee85f91dae02cc69f9638816702cc9798ecd02ba23fa202c2cf111e236a085c4051cda1c1469c808b0202101c235810a880f39f41438e75016639aa202ce7702f218bc46d8ed48807102c0ca8b9a87fb100476b43ef8ada0fae0bd88270a450fa69a38ecc87cf08fc3e943d9813a08221e9d4611d310eae07186f92c710dfe136829f06fd0e8e97981a686ff109c493437d808a00e475d40e386fa022c27e820901c60dfa1d0c2831b3a2a3a1cdc4130f1620343c38039012a11d428a92a2845b00fc2288d3b088a46cc214842b045a4ef21c9c6770e0d0e26a17858d11222074229417582ea05e477c42d585aa1d343a38c50870f11342cb919111b2170c3298a35062e11540df4385813a1acc2984379aa42472c9a34367826e573a1b1c02f03d647dc1904361a4b6512a197c12924510cb6228928a865721849cb432387ce0da41f480b8860718b459385ac85ff0cd42b68c2285f72c3467481cf17d10bce04e805485ab30b439f8c2a85a310042b694d11845011e023824702524f5c03642b58d02237a158c65b29750a9632595c2853b061c08242938816113c1ba428da40a34f20e5c685094d03a607483eb16e6167c14941c1853e17343e781cb03810a1e04e823c850b026427987a51f4109e6137829a84e31b44aa441e3850602943c78771276e078c43691b129da161438c40018002591a12ec00118c9094e0008d94849b00047c542458002) (ReplayFast.packedGroup 6 0x6acae58120802302f4000817b05060114a02878f10020044010804d02420a6c318810c8023008416e82ef0186059a000c011000200ac024c633006d00ae0158049017a008402684c5023653ca024c021095e02f4aa3804d026a26643af88cb131e25ea015c62f006d000600880010092043402a80210ae212bc0458631017a013409a89990056232c2058105020e057405f8357014a4a0c46783470f0e29bcaa38649234613ac0de84c529e619f4a16862107e60d340a381c680930a0c02a400180220154010935b0b9a000436186d100560df41418a8e805700843618703095e260ca40804d026a5a1c26240018b9a182400880550bce00842b884af26b6022c00080510da229bcaa3853908da13ac27f815d0056013409a89991b0e549c31a80a50d4e1e3c934886d0bde161412e81ed024601bc148822e8057173404a837d00921e1c015811f040a0882015c5cd08261e9c23c802a80a30154010857126b6575c4378791290616fa024cacd000501064ad815b124607540eb8ae48043008400880bd008218bc319810d01660152020c1710142012401b805100aa2abc906858509160334318943b0f161e843c391a30f1e21b402082830192221423185cb0c72039457c82168093014405080e72766015401b8631021a025402480cd00f6173414180d9251e297c3c381570221036602494db0b9a124c141928f14be144c3c781210ee20ff2050c0d902e2028403380e70ada0334249852710861e44a1d805481b303640898245255a0152089c0d9155e4834342848b0116014406684a300aa18d4020943b04ca1e348e4878b0f421e1c8d193ad0312093206cc051047203642b68253155e4834342848b0116128c02a86350456516c279817e819b060402a405180aa0334028819f01cd0326141938680a300ac010801100a2032405e811300aa068c05e8aaf091653a2066c02100210146010801100a2032606680c882d300e414640cd8c62122c02a80cd29d20912066c4ed0ace4ab4a2d82390e4649ec13d819680a3032402a848b00420144008841509da15a4066945b02d5033669e883b0ad213b404a95f728b608e2028c0510866122c01085a100220334a748196819b122c021828c80a3014405e40c9955e02f2050c0670daa00da010c2cb02e202f401080e7038a05a402a802b006e05cc050828328661e3c4368787012a104c288810d022203240668015238e4e1c2ea863509ea162c2c3873b25be0fe440887d081430124318805502e602843c391a3006e022c0e1802b00ce490c0e382cf072a172c495816682d3012402a817301421e1c8d1816906be55e40c59243038d062e0e2802a82d30714015804900aa05cc050878f0f0e468c086878d0f7a21dcb4584cd29e616c4698841308f2490c21b821d0b6211e421b809501160b3c2e5857d0f4e184c9d3854b0a7a062c28e81a88043022c07381c500aa05cc31780bd2866079c3c38d31234601dcabc8251004205a2128c08b1a6201dcabc94f30b6200ac02a8479248610dc10e41e7838a00ac02a81730c660714317810d00aa50cc3c687bd0f1e20a4033856b08021c540f08753024a1a7427384e90906135c18c80d30e7234020e2c1c50936039a0e2c055008a48e40f3862f0c6213f40458ac502e20484033803702e62904136927f0ba25524200878f0f1624ac36887df0f42059c2988dc105920e542458299038a54d40e341e7a47204340b8824b00ce18cc520878b0f421e3c3b887df10da05cc02284fd024200dc1ac826d2bc20dfcaf191b107fa05040f381c5084a54d2125c4010e1e0482102d3ff259d06de1ce87d8835b281c17186730be5067e015961902e105660cf813902f60e8a0a0c5cd0741045640a91c7066e527a080c4ef082e00e404a807f0ed2076424094b081bb216c45380dc81f7049ca8940dd8b9a0db416282c308ea58ca063cdf30f1e1f141418a55260a21f440c84528167019cb878120811f18348e94021a486085a001c1010006081473b817b036e02943c691c9011d000e73b820501ba000c0bd81b70042568c12580b3051e061c2b48b62811f023c0d640039d5a39dc102843b036e045405980c701f63b3c74d911f06a2000c2648ed90c623b6a07dc0dd26b6031c73b8205087606dc1be80a70f1e1e1c3b891a31d6e056474c40c784963a641b58205022a366c73b843b01ba06dc04e80b30ad20684179828f2dea1c8c1f5878f0f0e1e341bd86d10cda1dc48d187bd017e003c16980c7028258d40ef834d06aa0fd41e083c505d603ec1288301276e097c6a986e10bb2470a180c3f5052e0e3a179ce991cee081406e802100a60bbc2b496f5047b1e1c3c691a30f7a255a102c08f1d8d03760478ec71d16037410282f3011e39dc743823d1d7606dc010842f0b0a2212102c0dd1cee06dc08a82051d160604947878f0f1a21b48e491fb116a3aaa102c2050c623a42102c2050c623aca102c0dd1cee06dc947878f047a3aec010842f0b0a564206ec23d1d76023c73b81b7004204540598ecf1d923abc7468181251e01043c7878d0f8a1ef48e48f39085e34f402b85851d4a4bcc0f282051db203743188904847b3a2c73b808f036e04549f9878d23923b1c9838ecc811f08f4745808f06020d6c010838129023acc73b81151d5606dc38694831d261e3c16795a310da))))) (q (q (q (ReplayFast.packedGroup 6 0x6e400040e381c60002139c2870001099601083e684bf0e1c00041cb8042072a12ec0210721096e1c28000813f027c00040978042025a129c2730001094601083dc849b008446f41c9804207220aac02102a9092eb5b8000848b2234000423f80421bba11dc72f000108e6010875c846b1904000422fab2a0002115c3ad0001088624c800081130084044421d892e000200fc01f0001085e01083268423008417e4209886a0002102c02105e107ee010898a83f3008411a41f785ce00020f6d5fd0001079eb59800083bb5bcc00041d780420b6a0ead6ad0001071ea718000838b4dcc00041c3973200020ded379000106ce01095088363008415941af9b6e00020d4cdcf0001069e51a8000834755f4000419f8042096a0cbd4d30001064e010823e8317008411741898042485a0c0c021042102e605c800080e701cc000407180e200020bfc0210411056e155800082b30aa40004157804207e2034c069000100d6010803482a306cc00040b5816a000205bc0b7000101d603a8000807b00f43ec87db0f823b8a0a7c78f2b021e2a0a3cff32062064c7f2405180a2051c591874d1625051e39f8747162104ee58e8369163104ce01082b481cb3144625860f182d013601083c90099034618587aa813b45dc0b48f7280df301c60787491819018e0108001241a022c9ad9259086610bc00b84b1094612ac031863100de237c04e826510a206440d2828f0042095400182ad04d601540ac81572a1651d4149409d8042000492c920d00c64d6c2178433002e12c425184ab0c6201bc156828f04aa237c24591ab0116000c027921507b202740c881a50a1e2d8c0ac8b69167e1b1c26f8b4b02b502760008021242a09540d8959b29a6160c8ea80b9028e053c0ab87ed15160a4ca858b3e80df18bc031c021000210cc00b842f26b6022c90681330c66013c96d83d900c6533437740638002022c2178133241a4d6c02792db07b218cc25184b10866005c8d58063013a4ec4283865f07c2047405c806f0b8d027609980630c660274301808b085e48349ad804f25b603942588b270956122c00181712df618a204ec021026618cc045842f241a4d6c02792db00c6039420592590956128c24584330036000c3038155013a267c1a0817104aa034421f8f630ad65bec5a640d184aa000c068815102b204e613d81aa81a315ac06840e5881654941da860680c70004045842f026648349ad804f25b60f6492c8633095612c42458433002e46ac0018063032203940a7959b017204748ea945502e2095400194d10ffd034612a800302d25be43568c0680c70004010808b085e04cc906935b009e4b6c1ec86330956128c2588433002e46ac92c813b2df604e45b584d909be241ca2a87e5061a0c2c18485c7023a4b64acd80630b8208fc0df80d107865ca20a8c1732d3904ee045842f026648349ad804f25b618cc255800302a20694072917d027605fa0a8c0010266496490680030c665344045842f26b6013c96d83d904aa12ac2458433002e04e40c080b702a2241ca3a84e70aae05c20c0cb4d03a22c920a8c02100022d0c05c8b4105762cfc301838322460f0c2e08151064505fe7f98ef92062004c80f413b82e604ea0b8cf6f22fa05a48b9416d800202dc2af416b8c1605ac3a487430e9e34220b5c16b0e8e1d34699416b9a0a1cfc6834133800204cc906935b009e10bc25584a30866006c92c808b08460ab414782550c6a1cec0b58b3f1806301c6048199032205fc0c08b99031205b4606817103560e248af418980025acc92c920d04aa301c21781890eca137c60081d915d506260008b9924b2483412a817122ad06060008c091806136c26c8aeb181a1b9c448881d08a610e426b81f703b230020bfd3a9020905c621c8c0309ce3014ae4843d0b8e302a0b6c76509b2241c3ad875f07922f5a0b5d259241a059ea68800282b745f412390bf0e463c820accb3f16be01f456a4133885e12ac0994157878a558c1e34147804217040a894410cbd051600080b704760bda09dc1771ec104e692c920d00060954a688b4681bb325c64c87491919031e1419387002a0a7ca1180dd2bc219ac6e083ca8177000414194330f1a1ef43c787df10da1e1c209809508f24e1c00a85d50f4e161c2c5888d09ea0fe41b8400d800211e4276817b012a0a0c2e680152a421b6c36980bb0f0e1e4400195f7238e040c0088419001a105c063882080b7008427e805a812705b41a88093028904d623c87150ad657ba091c161040904868a984512269047e8bc856922dd046e000801f25b1044e0008075276219f4088c30d26c904362768720820f4e140ee410580020c3418c81af0869039e175829c81b3057498e96fa819b3dcc8b396af205d03265aa8bc703f62e1a05ec17b1e8902ce7158db12d5e3862052cf632272455cb57902081433dbc8b9957f228902761cf875480df0c2c4cf40678d9a240a02ac28f055a2cfa028cb1d16361d04587404d84d60f02024c00100420a1c2ee839109fa2b1404583aa806f000405d8002805702ec0004021813a0002008c2832c85000602a8001006e0044317810c8023004412580668003000400892ad00cd00460248055017a0084026800126b600440bd8283014a1e3c436863102b204e4ac6813b05de0a6c0d3401180020114a02878f0022) (ReplayFast.packedGroup 6 0x9fc024810b0c66140c14f8135095e14e4301974106d6102c1fc8b5c826b3f147f581351fe5056613f92368217022c03b817e80b700dc317808b00b634c47b686331ede10040e184bf0092056403b8f631de60b3c23c856b04e9016e0878f510c6618bc22880611ede3db420081591de64cc43be88151a7612fc02d823f02163d8a0acc62f1eda18cc7b78049011a08fc7b1840b01c1043e0158f44821308cc03d400380e6000ca12922f067201ea079c6250112008405c83190612005c01284d70472138c25687e4819b140c23580370c6203341a484dd0fca070c324867901e6042431282d30171042626e81c306921f943248695011600ac084815902b64d5c11a80a5021e1144025870d20d9043e08782d717e215045f942d78a9a27ac6864235acaa0b2a084c08b041218ac18b85c481e702dc43480210b8a18aa066c6310a0613fc01b808b019a0c6418d83170612056c03d896d00a612bca528075034e065c11a80a704565cf4934829105ea087c31e810904ca05ac07940cd8c62140c27f803701125a6c8db82d5294a122c257852902d6595406642d583ba069c0cb942c85a701cc038896d00f652541779210819b00fc066842910261e446f98f6e859740b47b7930122c50ad6843870d1ed50ace12081252bb90abe228804b229e43a48b0801322ad0ab618f830f12da361a155c29f05861f643ed87cf0f02499c1ac42a9860e0c4420642a385460a0cb0842a3ab4e3daa149c30f068a47dca2693e2850f0a4c143429b868a01ea0e8c28505f62b9c0e88b14850b049417d81d9039a2fca13ec51728c909de11b834700f509be587807d184503ce148912306ea232c07980fd09d1097e63a8c710e8631b212dc3652326545a04dc5d1013611d4151425786160c241574255853e09bc162407b80f6095a034c07b04a9000e0348002845b4bfc116411382f6044a0f1c15d03c507de13682d683af260420141cb8e760c0a0e0c02b228503de39d80f6816734c405941b185b20d8a0c4c73b05fd059e0459638812709dc049414f82f60de20a2cd31031104f60af920a807717ec01d4105862a0412096cd311c69048ead184db2615046e2be93a68227501c3c691c90f0e025443d8ede816302c4a2640fba34619c423994610df611042ba86bb0d250356338806108e6110c22087a70ae613dc349404983ae0122062c5cd0245029e0c68d412d22065c31a405f830e0512021c0430e9a1d3c5e44043977e1d2c5de400b9ea200dc123804304f6035c053948319161e3c3c5858f0fbe1f143c0955b01f6081c005805f05920f440ff83f707fe0b943f18e29056d029e0628571048e010c13d802b20ba0584053878f0f0e1e2c3ef91a30f02081c004961b224e0b2400e88a4818b00ac894824704f6453ca03804302f61e343de9621279a053c2c680c522ce18c447d9164818b18ccb2a4063878a0f0c177828e80af06640ca80530749013e0e28562807b0b542d6403b8af20d72015c063011600f402b802b1a6207748ec832b0bbe097a015c04f1ea200ac001804f00764d6c779812900ae18cc7b7808b02262434a68806100fe1e0c3de8f5b2df6588202bc02b0006013c01d935b007a015c779812929a2018c2c281ab1ea23db47b5806104fa081c9ca877e80af00ec03191e3007a022c01581dd038615dc2e1812d2b92104431a403d8c624d6c01580030076534402780630b0a18bc7b581ab1de63dbc13e803c80774d6c93680630b42015c02785851ed63d6cb7d803b1ea23ce424591d91ec63cb496a8a77236100ee03185a1009e3dac9368f5b0056000c779812900765bec02b8585082a3ce42458f2d0952026c13785d11ede18c47b6847503820a7c969828510e618642768f090e2608747b1404fa6b6031493696fb00c603142d0859b00ae07cc015800301163ce42518167025204f4027841f04ca046c1498507012e18d45bc81431372087405a80d509b2136c0c881b115ae2b7c5708d9715b1059e03180c50b42406481492ad055104f602b8f390916022c03185a10b36168c01580030b0a04a409e916f1c7a45a41418011083e465c8b890770bc6566c0bf413d8056000c031858502d245e4254801102e218c48bd40c5818a00ac0b3411380c616742cb802b009e49a40e5825a818b4d6c08980c500c600ac0018113027a161413d871d2052004414c829a827b16142d085970b3a06ac38e8dad1b6249a40e5817f042e07dcb408fed2056057497941318336069a089d35b00c6044c2d0802b000616140d5871d12ba3fb2089c02b000600e4155935b22de40a4a0281290f16044c3c0915f00c201fa089d1d905564d6c20d802b000600e403185851916044c7f190bb21863784a0284ed0ad21e2c3c692d1065e1e043d087bd01f601fc8d6800900be0c92089c06303ba15dc0458d3103861334132802b00ae168c20f8f390526136426d90c7034e044c5698af715de2bcc57a8aed033206441ea87490cc60dac09e94668227559c4b8813102250aae9ad802b000637cc3c587a10f020a0c14c80630b0a00e4154817302521c7403f800900da122c79c805703550aa6015800300c61614008829ba05a18c481542999be6473c712403d825200f4712402180420fc2149c0210b8109ae010826a80030d4c000428d9c8600020a1c14300010a1e19180008373)) (q (ReplayFast.packedGroup 6 0x1a4024840f18120b243ec9141112a5cb2014c02b1e8a006e02e801b0ae200a4b489054805301740ae801b095e14e436880790ae200dc01f8f6f02c25524826401b809201740458037055a006c0ba9123005219341ca8634805301740b0815f1de5006e01b82ad00f201740ae801b005205cc0b08fce8053021c779401b8092022c0fa8503059e546429985350b9616042bc82a305224ed424586d1003600a411281aa80f3012402e808d00f202fca8c8ffb016102feb0a8ef502be3c2a03cc0490ae201e2046c0491ee605cc0b0902f0ae2423a02ec049011a07742d891d900ba02fc3188f6b009246148bc8479086e440a05fc04900ba461a046c05d011a02c4059c037009202ccb579028816301247b5408d80ba01240468f6b006e0124b48911f01ae1dac28894332ac24ccc3c787870f1619c440088150f02555c31880b300c226540589185024e14ec9ae949e816701248af40b1902a15c406b803700921444030908701f645e2046c049230d01760468f6f006e01742b894330f161e043c388150f1e200414180b1011a12bc06b851121163974b2a91630f0a519499980610b4e26540d5858501f60904092949122fa565c16e9547066a0e5c89140b1811a00dc02e8571095e01240458d310386476405384d3066a448c1408f6f28660f443e8878f0f1a090414b87df0f7a069c1228111024a01f427493330fca19e405894ca811b02cc02e8413017e0254a198787011a173400c84eb09fa471c91387a6811b01742b880bf28661e1c8d1878f10021dc414184af00920fb4b48808b011a13f4562954726ea122412d81b32242422414883312209023601b805d0ae202cc05f94330f1620343c380952d22035c01f8413023641b483f8dc308a24a8c99985870119046e01b94330f1620343c38815007e144409a8e03222a046c88e4135806e50cc3c5880d0f0e20543c78801007e1444aab863122c245ec08dc06108a24a8c07d9332817f02fc062c6311ed902feb488f3b0ae202fc78440b380ba5a442b8863101663c2479d8f6d017f4c9479640b3806e077431885a923b201d402e96910ae200fc0599121211245ec1e894b529a202fc0298034816750cc3c391a3012a00dc0ee86310b52476403a96910ae2104c2e68011002a0064a6584eb00a61e9c01a8479017e41fc129911c80bb022c02e8503059e0314a8c88bf016604d403a8d3103ba142c0a2857d0c4e5b2408d8399136a069c185852f28aa1b147fb8766816700dc062805d0a06546416785cb007e018422880b31de63cec99882810efe219c40592a3091607a429840b3806e114403088bf011600fc2118413012a50cc05996af0d924cccab081410f0e161c815808d0f52408209ad519222a3d441fc863122c21c3c87440c580ba0b3c01b82350092077430e863480bb01747798f6f010f00dc094803f08263c240628f51132a1dfc04387af20b6490c24581351ec503168ec86311ec62e2c7b6405d80ba3f3c816803728661e2c4068787102a00fc2888dab018a403c030845125464ccc07d848b026a4082062d1d90c624084062902a80bb00dca19878b0f4204a4b57955f00ba41b48ec907f211614443188dc7211202ee2e680ba80bb00dcb5794330f161e84141803f232e416c245805d22c6455c09ad5472cca4dd202ec037007e50cc3c587a120b604f414191972abe04a43c687bd0f021e3c3ef886d23b245f4122863107ee0ffc1fc8e4722f617340089389035a10943f1805d010102363388815006e144423980d5011a50da085c02b228103de8319243227102be220808d8b9e1a4a03bc037009251cca68840f00d230c202dc1612cc658d2024c03700b634c434a865100920ab425794a480b7023402d8149021603dc295852d02ba18bc0248633047e00dc28184ff0a02022c03b94330f1e1e343ef87bd015e04d41ed94dd031e102c19a81c905920b141e78241052e0d9c09c819b03b6049403e812729224ccc33288cb19d504e61f98208826b03dc319808d0c5e016c024810b0a0600dc296815d28661e3c3ef808b0a0213fc05781352a4a01a411f94d1059200f419a917d0d86051c8cb908a826b01a4ac7858503565344a8a8c8b03b2301a057c2672b1e537409c408d821603dc0ae80370c6600ac28184ff0a02022c03b804900b602bc04688232b821e343de9145227258d483140af80b60574024862f0116063c1ed94d1015e09ec3bd878f0f0e1f7c8d182c9080245f4805924320d102be7ed9035215a42a405790ae81ef03dc015810b0a06016c09a960f011a242209ac13501ee18cc015805b02b2402c04684af08160cd448885390c062d720acc0f7009200ac89c80f7080204d431780490c6608fc015856b17362f0420587150e0a1b0c8044135806e016c07b862f0092042c319823f0056140c0b99145227210042d5856b288a419a07bc05b0216140c07b81730c5e012431994330f0e468c11f8173026a45f48bd84010e1e43ea09ad2432112422c38a856b178103de01b805b026a18bc024810b0c6608fc28184ff0a02022c03b81590e0a1b0c6a083db0a72051c324806929a203dc01e81cb0e922c9cb8c4159a23a102c89183350e1a038482c41358c660dac205805b0216140c024862f04fe520c3c787870fbe20940ac813523120dac1fd905522f615ac5cd413580b6) (q (ReplayFast.packedGroup 6 0xf8c05b873b009e2c7c3a18b2300620842027c73f0e922c1c59080db05722bfa024c03d00ee000c39d83e30062267c1a080d3081600ac02481510b5e1cdca7a846709d101260df855b09cd00f6027808d007a1cec31786250c42187c15181dd02fe232c02480b500a202c40529495051e086a058c3490802308c5e881cf15e1014600180b5004600dc39d88cb05465344a4a8585014a0c241a4820f01b210040e880370056012c13784e30626029a024c22b006202e201ec08d006e1cec01e801900fa01441a484dd09be02940e18049000600ac01b804b080202c42b6965d014d02c60018cf92452376a046cae3009e0d0c39d862f054600dc4a3899f03da00ac59388cb0cf2525414794d1180e02346074093a2a21144899404f81260c5c39d804f07c20f941f181a7017200dc015873b164e232c2e3879f0cf25254a6880b1011a30e462380e5186610948a140b1987e311461b8c3d185e304c2128118811b000c39d8b270cf21e7c39f82df1876207c624404f812600dc39d8309014a232c3f2867b009e1b3c0d1949529a202346198c1f0e9a30ba046c003005602342008c2b1842207c612408d8802308a027c003006e1cec05881dd06120c5c045802b0d2a00f400c807d00a2137402782af01d6029c0468d0081630c2418b86a10b85024e200873b128e021c01b803d003201f40288349014a137c024809319fe340c21280a7800600ac2b69130814b19e43f2409380061cec0438947006e00f400c807d00a2137c02484dd038600ac0498d010a2e0484b2e80031e821c3c86d409380061cec0438947006e00f400c807d00a2137c024866d09ba0d2404586950e7e1ac467b847f012614ec10e804f02da09ac0eb831d071e328466c836b12da0f3c06b80a519f2109424e882d0ff2229c8f6829f0e3d029630086348127000c39f8051006e13740e1801900560abc046c003006e00ac0468715024248a47a4408d80063d0c914912e80330234676801919dd02360468d150e8e347a046c741022d021e04480970e6901e6989815480ef19a4316405d8006191432787068093012402e8d230e82348202ec7470e9a3492024ccf519e61cfc67840298ada12e200fc77519a1006639f8ce8800701240018019003b1cec31a401ba9a2086a001c01b000600ac03b805d003a007c00d802b00ee00a402ec04905460064200805c805300ac024801b00060a8c045802880ef00ac024801b00060a8c045828f003a007c014c0291b0e57cc03b40298006007400f808b006e01240148d3103860b5426980a7072a04444b6401f811609cc27e8ac5003e52a426585e10de6059a014c02b0092006c00182a3011600dc01482ad00ef0e547a29063200a465c89c402980321cec25786c316e604dc17c94a4803b006439d80370c3e18840c0827303ba13fc92880f300420c6418481ed12da008c00b84af031a568200dc003011600dc00d8571055a0e5200dc0490546006c03b94830f1a1ef43c7886d000600ac00e80d7005201e400c80372c6a5abc8364029806e0ab40458273003e178401480b2803b0124151801b00ee520c3c7886d000600ac043807909fa2b14045804904e6007400f85e1005240a2043c0490546520c3c687bd006e00fc00c82b52c6a3f3c82382710d8501e601b804922f2029487d88a12bc501de01b800300920a8c045802b00323dac6bc8f51009610041ca806100ee3c2403c8ef3003a0634af980cd2d1d01e601b808b266216ac7b1877f04e6007c43385e1005326d4128401b806e000c02482a30116006469881c323b2077416a819709a6133405383950c42066cb9e81111a821bcc4b6815d00a2006c0948ef28037006401b94830f1a1ef4094956b2041000e024829100321cec20582a30056006c636803718d6000c8a0876b23b215ac8bc400380920a8c14880190e76102c015801b18d600a402e910f00321cec2058c6d00921b5c6398193040a1c24937867700061a9427081810456083a014c0490522006439d840b0546006c6368037007e11442b580291ae20a643c7878d00fa1f7c3de803b02f20a2412285d121d100ee88e91d9222900a67b191d91ea1006e2008019805600dc00d801900f200a401d90051e8a44e40948173012a37cc141878f0f0e1e348cb87df0f7a418ca8c82cf221e172c1fc86ed03b614fc2a287a7082a0914894403b8056006c8a2402980f20064015801b228a15c401596911e8a44e4831910f09f2068404990de803300a4015801b0092021c01d8019229100ee015827309fa29bc01d968f095e260c5628143009206e40d882910006062a00cc4fd010e29bcaf38ac5011600ac00d91451e8a06cc00c9142810f13f456282730a76022c01580370036144403c91451e8a22fc6f987a90f1e450c43687df10ee1dc486f900502e6031a03cc02b003601248a040298056006c0249141005200ac01b8049003601e4887808d003a0c1441b94d11be61e3c3c5886d0f021e840438037025205cc03f800904a2122c036408d809200dc00d802b106e01e488794d1010e02340588f4b1e2a1ec47a19519129a3c02058c049003600ac03c910f106e021c0469145006e37cc3c391a30056546407b408d8056006c0248f47229244eca8c919720c9021e015801b228a5a448024079809200ac1b583f90d460a5402ec03729a2) (ReplayFast.packedGroup 6 0x2db200ec01d002e17fc00b801900360124013830b004a0cf41a191d90b8e095c301800329a20e3c200856d182230b46128c1b184e300430781fd2179009600b80190092009c01280750bf205fc0e1855704ae02e2012c0030032006c02480270616171ca6880170e021bc404585f9043a07ec32f81ab13ce00c4012825701721ffc0cd83b5075e02345a880c90c1e2d02024c0030e7608641688e3c804f009c00e403d8e7600f2021c003002e1cec4324027802e1cec17c8043002e1bc438080250116006c00c873b004e197c0f781c529a202e445687fe804f009c00b4043803a005c2fc80170e021bc4045873b03f6197c17c91d9006100f64cf88ad017100c600180170de2006c00c873b29a226ac2c185c701a21ffa00dc003002e1cec4b486bd1d3e068c18b8075004a006c32487070b8e17fc08e401b8d2e005c39d89691d3e0c4435e801b051e1c042fe81fb0cbd006e39d80171d3e25a434b83110d7a25ac00c801b0e02197c013c5f903f5006e151801a80470d84b13401f8006520c19990a6803301a401b4017802e006419f873b081a008401b4019803e008c01b803100560064025803c803f100400f856d01590066011803700621004015804f0031008e0138037002e1cec02a802302d5009e0138031003e005c120862f006e501c3c587810f1e1f7c002819b0092100402180590ed62a42021c0430171009e01b801704820124013805100ab005c00f8037280e1e3c3ef8241009210042b68055006e09dc39d957b0482233c6809515058e33ec67c866110a9015600b873b0045014601b80170e7605ac0118037002e090402480278056009a00fc01f006300dc00b873b00ea00c40b5804d04564764044404d847e068c043403184ee077200fc401003e006601e80370116005c39d801919d233b434b874919d60d1c0848635004208240188180807b00dc00b873b0c5e0064011c021010d007e0288003005600dc00b82410046012401e8401003e1cec31781210042021c0b580e12af6232c8b4804d0dbd01460158037002e09040118049007a007c145806880930a0c14c40238006008a021c29705460b0201ec0030125008e28d8f40803f000c00f873b032a260419a80170e762e6c5d08749173e55ec467867b172e029a00fc00301c6007c00b873b006e0224010c317061201ea00fc0170e7605ac34a8347119e192c33d803704ee0424034807b03ba0414039823109ae117c4e084e2802f00dc00f803d002e00840118c4d0e9e310a011c74b0e9a3102010c03d185230ac3a48c22802f007c01e816b0d2e1cec0108097002e05fc02881810122285418481a30996008c02184e912da01242fb819c80931a2c17a94d080871a14344949529a1008e04593130c69005e001803d003e05ac39d8021012e426c28485590aaa02e427384e1002e009403880730046021c184896d01f203d402193a107862602021c03d12ca010c5d08749173d008e001802b01161a5c398862f06424d5ca68833b2bd6088a010c00300561cec044823f0b5e008418c830904561cb43178181045e008c00b802529a208e4169896d054a143ca5280f502a5007e02a8049006e007c39d80d301a200f4035803d0e765c8c06d8097213602e491682a329a201ba02ac01f009200dc39d840b0552086412e862f014a00f42b080770a0a534414594dd0dbd007e0248037007a1cec00f95f500d5007e3178003003e3d6c001801f00920a8c01b916f000645a400190f3000600ac6f9878f0fbe370414b878b101a1dc443687870ba2098c8d88055005244c202ac003034e453a014c413102a00e404a84512d5e0354951401f803e3d8c9569178803f02c415184ed0ace00a402a8f6b009200f402d83e5003e01da02dc6d507ea1cec06980d1043246dcb09805b0fb222bc71287510e26007a02dc6d5236a219c92095e302ba05dc0548ee880ab0124276873b08160a8c05c81ed052e22b48db8f6b0daa37043ec91b510ce49045d8936d2bc605dc2458efd01ce3ba2014c037280e1e343de878f0fbe159c0b4848b02f600a401c805b255a00ac39d840b054602cc06380cd2b46061ca688054819b36d46d99007017e4042063d06f1b9a372c83280bfa80e1e2c40681690072123497f8113014502ce03a822081631cecafa8049006e00f4035c077003e02c403e806b01662c8c3a48b2081671cfc3a18b1e80d700dc12382490e76102c1b580d3068201ac8db88ad12da0f7c06b80bf0e7e1d0c5fe8cb719a6339415c82e10d7202cc64a40bf806e091c39d840b06d602fc66b87751a6502fe01b824704921cec205836b0e9232e466a8ce717fe0ae433782e30d6e0374059c7e32a4a1fe409f8610803f00dc12382490e76102c1b580d30d1a1a7c03e813b068201ac8db88ad07be18dc15c80bf0166007c69740bf9a5a1dd466740b38e76102c1b5873d0d6233346448ce30cde0b8ca9287e3177a1fe409f40a587ca021a024c049006d02360018f6d000a45c2027cf4708a23d4a002c17b0009012639d899f068200f4024804f00fa02941f1873b011a02c6058873f0e923472058cd1b0e86347a052c73b133e0d04027807d1a2a1cec4cf8341009e01f4689873b133e0d04027807d0e7a345c39d83e3011b00c4028c73b0421013e05b804f16362c0c58c82b90e7a2bec06d8b1c809f)))) (q (q (ReplayFast.packedGroup 6 0x14166875f0eb6310c62295550d1e1f8c45382b705425072017c037005e13a401e82ef00d20e3c1db8964807b54c4518803d071e259410680ed006a02d44b38be0807b54c403d8c8501be082c039818b24aa2d8a017c0ff01e203f44b281f900f500660ec81250c6600041fa86ab00320d2c17582ed052a0e3a00cc6ab06720026000803700d207340e981d9024a035c1fc84e9003200246588bbd17ee0aec07780b502ae322200cc1cd03a607645f28b83193a02d407782bb02ae317a004c005176900060018001003200ac7a28e132262385c3199141001244a48ec8631227200348a14009800600ac0008019006e3d148028633228244c4a1d878b0f021e3c43b8787025200e470b8e1303e2018403f8247057a053404a80150022471c23a86db0da613bc77f886a8003006431980032df600dc00094330f1620343c08787102a025401f8019001240646d78dab20520ffc1fb802f003e403c4ca80610046049c12187f710c620e422880a32546201c08a85870b6e1112019c6d32d1100be0018dab1b5e40648ec86312042003481540098006000401b96fb28661e2c3d0955f2d5e04a400c800922de453c0018e3b23b245a431880bb22e10026b57812928661e348e4878b0f421e043c78771007e0a9c2499329260e003c0048b490b0a01fc16e96a12cce099c15e802f23b259a48af402fa1f64edc8bc400180065bec01b80191de63d6c94084931ea247643198f631ed615a496a8841107621dc41280010189007eb0c8daf1b5602fc8074019803200760028f6e8033001400c83f707f20ffc022801d22fa007c0bd944b0f161e043d08037005e00c6002902c805f124c094802f00da0afc9eb402f800a512c3c587a10f0205ec022955f0926239409496af008e01b45a48009018219cc03f82e304861f8c15b91d91c65007e0018005203e47648aa96af006d007600c801b000a5864816401b800a000c8b94019805603aa00bd145000b1cec00c83350006007400b873b00321c4401b840b032627e400d802f003e1e3c4008031223a061413f94eb069a0014074819b09d605fc6e88376806300bc00f878d2392007400b86d12c6100be001801b22d2000c00c873b002e1c4400e80370da2446c1b9878f1052195c3179170804f000c8b8401f803a501c01b401b803a00dc00d87cd2a29006e0d5800300321cec00b87110c5e000c00c801b0332027c0ca401b8006006439d80170e22064c4fc92cb003e1c2c33b840b0c06006c5b6401d803a1cec00c840b006e0094a688069031100960018f5a803b000c7ad800300321cec00b819313f24b2c00f83350ada007407181d6803f000c0ae89811516014c918401d800600dc2b680190e76005c0c992cb13f20cd4368801d223a13b492e81250252015c445401d8006005c39d80190e2218bc001856d002e006439d8193259627e44858335081600ac368823f003a3d247b38b9709da015c092925c803b000c39d80190816005c0c9856d259627e44858335005600747a18b9700ae049479581e10fba574200ec56d0e76006419a840b00c900660018027003e00640f9836b002e1cec00e83b9077a00941c9802f08022e043ba8b9e805f000c00b873b003e00943838681003200bc0188f5d02ca05dc78595a31de900c6001801f0032007401780170e760094383867f0d020ef413386d1006228e4ad182410fde06dc7124031806205dc0178ef28063000c7ad802f8006005c39d801f004a1c1c3408019006e1b4401c817b02c205cc01795491fd2568c821402f8006106cad1967c804b064c00b401d8006007c00b873b003a1a0c126401d803200bca1280170e760074012803112d10096001801f0546009c00b873b03260e4c200825e803b000c00f8037003200bc10f80270e76005c00e819302660e4c10e8025029649840f5829a803b000c00f8037011600640179425004e010c39d801713261af42e481a30e6a087c019807b068a498400e83bf008205448ca401d800600740c88509033d00ce10f9425046208cc0a5824b003a0a1c1df403184565052017c01f002e010c015835c804f000c00f80430e76005c02e899300320ebc1d9808b004e0994a12821f025e02e2013c0030116005c1d983af003e010c39d805d132600644cf833f04ca087a00fc017003e0ebc00c828b004e0ba4a12803c804f17fc00b401f802e17fc0018019051618bc00d80170e021cec333801f043e0e2c1dd96fb16d9007e00c828b0c5e006c00b87010e76199c00f803701161bc4013825907ae00c45dc802f00a607e4149807a806300dc0458025055a566a013c00300320a2c00b87010e76199c3178037005653dc0ee8bb9154e08dc158807b068a13a200fc0170bf205fa00dc0370116005c39d869712d23a7c0268021245e1a1c10b4019803218bc00d401d80060ea40d481908037000c01b94d100d21cec01580171fc20a3c1518c07181215b40334019806e5344015802708020b243ec878900660064a03801e8033006400d94d1003a009c20082c90fb21e240198031076100ce0158f6d0006520ca039134804f534400c801b003a009c024803304d23cac018c56b006100ce0018f1700663c62024c27b04da29cc84c80318e2a3112013c01d002e1b441e6827b004e15ac8624027800609ec862810d217900960018191034a) (ReplayFast.packedGroup 6 0x42cc3ab824f24d606640ca834d03aa45f2006c0050c623dba005c00300163db47ad8f3b03763cb2005c003006e57043c7886d0016446c8908e071c06575c2e6800d0075002e0008003006e57043c787df10da002c8b895d121e5002eac68b4f22090026a41878b101a1e0401c8451132a169c95182b3262d001e0a785e91dbd0006001800500020fd401b8007066a002c009805305de006403a8d3103864764266812322fa002401c802f22ee02744cb908f0ad2122c11e402f8006022c017870100f100be17782872dc10066003801d000a0004003833500260bbc01b802b00720064a02878b0f0220340168015228900b60029162802b00e401180a3132a0acc9514013800a001c01591450356001400480370016001c00792ff22c5003e00e800523b245f401b802b0036003c8a480130c5e452a009c00500264392007c005006e47648be801b0ad200e4a0287870356001420991d922fa070c25f8037048e003c00a862f230d00560029188801f2094276809514f611e4047854e8017000c0028007001647648be8001006e00240078335002a534401585e722e6103c03486e90ad230f2005c003000a000401b80070012003c19a801529a237cc3c787c5050600ac8969155216a002c2c6940f024a0734100848709160b7414e9072802b001401b8df30f1a1ef43c391a322c6001400182ef00a600dc0e191d9024645f4845917302e215a42458956801f00140078007000200dc0048df30f1a47243c587810f0e468c3c78771007200ac19a83f500c2114400a90af00a60bbc017807f057a00b4872402f80060014000833505de014c0159137024a07640e6930b10b241a200ac003000a0024003802b000200dc0078451226e05ec70e8415007237cc3c3809500c2060c3c691c90f161e043c787c505060fe41ff80d7048e081c0ec8033002a079487240158072040410181ff0ce616242c9400f800600140038001006e00246f9878d23921e2c3c08787050600e404a802b066a0fdc1ff83f5001e105403091b30306020498282bd0486049409381d903a6073400a90af217e3794a3293170b16161c0198226802b000c0028415007237cc3c3809500c2060c3c691c90f1620348d1878f0ee2014c177930b005a413487c90e51bfe517405180330b16161ca97400f800a001c0008037001237cc3c787710fbe0a0c01c833507ea005400782970586534402982ef220e00b614185d12a92078c3934019800600140039172802b001400180090002001c19a803703a605ec0b093cd22aa42fc83e81230385003e0028007000200dc0048df30f161e0414183f707f20ffc19a80d70056003c15e808503b207346178c77174e08541db83bd074e34446628d1519be26bc35b87e301561fe40b7954e801f000c00280371be61e3c3ef828300560b0c62a8b6f29a20ef40298ca5194e078c87c827d21c900260028f6f000f18cc0038f6b000600ac3198007228245bc000944b0f0e468c3c787710c620fe488f91850546440c37a8853002a45e400781cd038e531c8434007800e0a5c00080370c6218cc1fc83f500120a0c6f9878f10da1f7c16194d1003200b47038e03224200342e6803b219500b601b82831be61e3c3ef82c329a2014c120877110da0bbc01691050ba20984af181e3069a1b44031402d9be61e3c436802b0b9a004486582790b0a00f4a7b82228033000c029911b22e20bbc13c90f28013000c7ad8007000200dc318863307f200ac1fa80b71eda3cec2e6800900960a1401780148013000c0158f4508263db414b81dd23b216c4313942b1ec64a1c0bf86551e12033c02f4007800218c4319800907f2001c00ac003005600dc00c91d9002a3d6c898803522dd005601580370032476400a914122be3dac01f802d132900568ec8037005600547a28f6d1e763d4420985cd038e265423a8f0906521dfa00ac037005600e4a02817b0f161e0400a9143132a458200ac0370056173400a803b008200f201dc02b00760e6c887404185060aaca68805305de07da01ed0e90736437a00cc003223a3d8c8bd917922d205ec008894f00a60bbc0fb90fa800f000431886330012000c01b802b000e396c72b91431eda45c405f817b0ad245840988106800f000c01b802b000e00640178f5b226200d68a78d7124b62652017c5cd08f215a427680211e8a3d440258413132a294c9e7402189da173423c8095007250143c38791238e040c894401980064504729916f1c9e457c05f8f6a800f000c23c8037005607740e194f7034e16c425f819b000e45bc7b5817b1269001e0d3819b08f2173400c8935000e02f200cc0031eb610dc8794007800600fc20981a7033601d42b48935244608ec4f380071092117ca6892ec8013001400c81cd03a607640008037024e04ac092863301ae022c01583f507f20fdc0178d87007a01ec0108069001209dc0398229046208240f980530ebe1d6c01a80cb0a76010415d8043008a011c3f182e1199e334462f860f2a9608544558cc910be084a023c005114e0adc166863f0e363342022c0051a5634a466595552dc6552a021c68f0d2234aa020cc9d195e0b341708691235d00f61fa80010c6604940ec81d3039a00641fc8037005e00f4609807d194900f600283f707f207640008037024e04ac06b82bd183a00f45da8c40807b)) (q (ReplayFast.packedGroup 5 0x1e2c40687810f1e200414180050026003400a82dd05de030c89040138016004a007c00b0002003c009d16100da43a2007c005065a003481540018016012c00293a51de6027c318800b0826000c0028f511eda3c242e68475013213cc41587e100023cb2003c0031be61e1c1418095000e0012006c0031be61e3c43680050b9a0e6c865400b8016000c3dd87891be60034001800b0f761e246f980128017002c00185e70545002e005800f002700148ec8f6309da07742d880031eda06d4796400f801600140018df302f61e3c8ec886d0fbe00e401d806f00fa0a5c0d3819b00be15a4024917b28ca145c865400b800a000c0068df302f61e3c8ec87df00760a5c0d3819b00be15a43188070800b000c0028047004a37cc141802f00361e3c3c3878d0f2207748ec886d10ee1ef42d8804f0016162c2c3863100aa014404a8413004e575c2e684790baa20ac30984f50a9614f428e80688017000c012801b002218c40134005808e001400185e708a21e1401281ab05065abc022800905de01940054005808e1144001847300c200940288df305065abca3287870f161dbc3388815101a161c05780288007004c3198017003a004c0a4800f0872114497f801b00ba000c0d5802302f6001405f8585048201c41c5809f08160724035806300b5003e00d802d23b201c4a25878d0f7a05ecb0c81690ad2122c02f819b0342069c00c80310082003c0e184d300ea597c22f806729ed00860158020800b0014165400180020952025c02b0095000e002800300560282038c00522f901be000824480db0004387406b800a5a9a034c00525bd019e04581bc80cb000c0d740638006065202fc00103bd01760028e6080b700045c44059800231ca02bc02b081d01560018e3a80a3000c71b404f800645a2026c0030e2101260159138808f000c0159130808b000c80c404380020782020c0052115005e0158016807b00ac86f403b80020b1201cc001059100d600290b480670014877402f8006453a00cc0050259004e00180011ed6004c085845100c24c1401c81ab22de394c72796af02f6008ca2580bf2052558412182490f0e1e2c8bc88150f0220341518995045a005409384bf100e0b7417781e71072447c84387f7069e23b2009d15f000a004c31891868027000c0008f6b0216104c04a8019230a004c23c916f1ca6393ca2584ed02f605a43c787870f4e4ccc248848d0fbe54542e94019a3b245e2009c0030002070c25f91d91ed6042c23c916f023e512c914878f0f0e01f43ef8825051a1972005c005006e002c00680130c62448a009c00100060014ae0878d23921e3c400863122e6) (q (ReplayFast.packedGroup 4 0x4bfc0d540058016001c0068009000200b40008005065a00c2006c001002d0026004800d0006001c14185e700020014859804d05220162006c00108160026177800b0006001c1418001005a002400b4007803a00060038001021d001e0008631038201b401e40018002001c005800d1ea2000c006803f082600142288f6309da11cc007817d0855003e239845100c2104c0018011102e11042608443007e1dfc04180050ad213b46b986090b16003c43886d3107d004600284ed2c06000a007c00509161614001847309da104c1208163000600149408ef3237606ac3be883b132a49ac092918d1e75003601f8003000a02546f982830f1e1e1c3c588010f02203400692ff065a008c05192a30356090c246800f204200540bd82dd05de030c88e400f882600fc030818308a22054001800508e63b7c3578442801b002c0018df30f1a47243de80050bce455c0bd801f0ad249ac021805f222a04940d0906d2616061c02b94cb1775001e000800b000a000c007800722ae00848b04007800637cc3c5880d007e0034051800722f5003e00084130006001400784511eda49cc0d58f63250213b42b48ef306de014c79d82ef01363cb2007c00b1ea10006000800f0c62002c001800529a2532c011801122c1003e3188001000a05ec00780031be6) (ReplayFast.packedGroup 1 0x6e000400b800b0006001c6f9878f000a000400480352b9600ca004c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34978 : (runProg 6 (evenMask 217) (s34978,get4 s34978 0) p34978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h52 h70 h72 h80 h85 h104 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2053 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,Z7251,(R u1 Z3 1)⟩,⟨Z905,Z4464,Z905,Z905⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5316,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u120 Z2792 120),Z6516,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z163 u8 8),Z3839,Z7389,(R Z163 u8 8)⟩,⟨(R u24 Z1110 24),Z4616,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u57 Z2074 57),Z5479,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2978 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z506,Z4130,(R Z7626 u85 85),Z506⟩,⟨(R u27 Z1371 27),Z4966,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2310 101),(R Z5737 u112 112),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3202,(R Z6922 u70 70),Z3202,Z3202⟩⟩,⟨⟨Z689,Z4290,Z7847,Z689⟩,⟨Z1511,Z5116,Z1511,Z1511⟩,⟨(R u121 Z2532 121),(R Z6092 u70 70),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3353,(R Z7055 u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,(R (R Z7283 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z932,Z4504,Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5364,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2837 120),Z6577,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3876,(R (R Z7518 u52 52) u116 116),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1155 24),(R Z4664 u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 Z2144 108),(R Z5535 u112 112),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z3074 u52 52),Z6801,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4162 u112 112),(R (R Z7728 u52 52) u116 116),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z5055,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2351 u38 38),(R Z5800 u112 112),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3239,(R Z6958 u70 70),Z3239,Z3239⟩⟩,⟨⟨(R u16 Z728 16),Z4328,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1531,Z5146,Z1531,Z1531⟩,⟨Z2586,Z6197,Z2586,Z2586⟩,⟨Z3415,Z7127,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3747,(R Z7323 u85 85),(R u1 Z40 1)⟩,⟨Z989,Z4542,Z989,Z989⟩,⟨Z1787,(R Z5400 u112 112),Z1787,Z1787⟩,⟨(R u57 Z2926 57),Z6664,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z408 1),Z4054,(R (R Z7557 u52 52) u116 116),(R u1 Z408 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4706,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2181,Z5602,Z2181,Z2181⟩,⟨(R u121 Z3137 121),(R (R Z6852 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z639,Z4204,(R (R Z7763 u52 52) u116 116),Z639⟩,⟨(R u91 Z1426 91),Z5074,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,Z5985,Z2388,Z2388⟩,⟨Z3268,(R Z6995 u70 70),Z3268,Z3268⟩⟩,⟨⟨(R Z774 u80 80),Z4370,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1548,(R Z5177 u112 112),Z1548,Z1548⟩,⟨(R Z2641 u116 116),Z6276,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3489,Z7171,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3789,Z7357,(R u1 Z92 1)⟩,⟨Z1066,(R Z4580 u100 100),Z1066,Z1066⟩,⟨(R u37 Z1883 37),Z5437,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2946,(R (R Z6699 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z480,Z4090,(R Z7594 u85 85),Z480⟩,⟨Z1328,Z4919,Z1328,Z1328⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),(R Z5671 u100 100),(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨Z3180,(R (R (R Z6897 u52 52) u70 70) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z673 16),Z4252,(R (R Z7792 u52 52) u116 116),(R u16 Z673 16)⟩,⟨(R Z1494 u85 85),Z5093,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z6038 u70 70),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3303,(R Z7026 u70 70),Z3303,Z3303⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4424,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1584 91),(R Z5228 u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2738 101),Z6391,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3551,(R (R Z7211 u52 52) u116 116),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7255,(R u1 Z9 1)⟩,⟨Z910,Z4472,Z910,Z910⟩,⟨(R Z1655 u80 80),Z5321,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2806,Z6525,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z172 72),Z3858,(R (R Z7393 u52 52) u116 116),(R u72 Z172 72)⟩,⟨Z1115,(R Z4624 u112 112),Z1115,Z1115⟩,⟨Z2112,(R Z5491 u112 112),Z2112,Z2112⟩,⟨(R u121 Z2982 121),Z6759,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z510,Z4136,(R Z7630 u85 85),Z510⟩,⟨(R u91 Z1379 91),(R Z4995 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),Z5752,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3206,(R (R (R Z6928 u52 52) u70 70) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z704,Z4304,(R (R Z7851 u52 52) u116 116),Z704⟩,⟨Z1515,Z5127,Z1515,Z1515⟩,⟨Z2548,Z6130,Z2548,Z2548⟩,⟨Z3373,Z7066,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,(R (R Z7287 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z936,(R Z4514 u100 100),Z936,Z936⟩,⟨(R Z1734 u38 38),Z5370,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2847,(R (R Z6587 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z300,Z3882,Z7526,Z300⟩,⟨Z1193,(R Z4672 u112 112),Z1193,Z1193⟩,⟨Z2150,(R Z5550 u100 100),Z2150,Z2150⟩,⟨(R u108 Z3094 108),Z6805,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z576 16),Z4172,(R (R Z7737 u52 52) u116 116),(R u16 Z576 16)⟩,⟨(R u27 Z1397 27),Z5059,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2361,(R Z5845 u112 112),Z2361,Z2361⟩,⟨Z3247,(R (R Z6965 u70 70) u85 85),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z733 16),Z4340,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1536,(R Z5155 u100 100),Z1536,Z1536⟩,⟨(R Z2590 u116 116),Z6216,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3432,(R (R Z7133 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3753,(R Z7329 u85 85),(R u1 Z44 1)⟩,⟨(R u24 Z1006 24),Z4550,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5407,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z2932 121),(R (R Z6676 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z429,Z4064,(R (R Z7562 u52 52) u116 116),Z429⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4726,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R Z2194 u44 44),(R Z5632 u112 112),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3144 121),Z6871,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z644,(R Z4216 u100 100),Z7767,Z644⟩,⟨(R u91 Z1430 91),Z5079,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2394,(R (R Z6013 u52 52) u116 116),Z2394,Z2394⟩,⟨Z3276,(R Z6999 u70 70),Z3276,Z3276⟩⟩,⟨⟨(R u16 Z780 16),(R Z4384 u100 100),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1552,Z5190,Z1552,Z1552⟩,⟨Z2646,(R (R Z6280 u52 52) u116 116),Z2646,Z2646⟩,⟨Z3509,Z7178,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,Z7361,(R u65 Z115 65)⟩,⟨(R u24 Z1096 24),(R Z4588 u100 100),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u101 Z1899 101),Z5452,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2950 57),(R Z6717 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z485,Z4098,(R (R (R Z7601 u52 52) u85 85) u116 116),Z485⟩,⟨Z1344,(R Z4930 u112 112),Z1344,Z1344⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R Z5710 u100 100) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,⟨Z3184,(R (R Z6904 u70 70) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z677,Z4262,(R (R Z7833 u52 52) u116 116),Z677⟩,⟨(R Z1499 u85 85),Z5100,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u16 Z2439 16),(R (R Z6052 u70 70) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3317,(R Z7030 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z849 1),(R Z4432 u100 100),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1591 91),(R Z5258 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2758,(R Z6413 u85 85),Z2758,Z2758⟩,⟨Z3568,(R Z7221 u85 85),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,Z7262,(R u1 Z16 1)⟩,⟨Z920,Z4480,Z920,Z920⟩,⟨Z1659,Z5329,Z1659,Z1659⟩,⟨Z2825,Z6551,Z2825,Z2825⟩⟩,⟨⟨(R u72 Z184 72),Z3862,Z7397,(R u72 Z184 72)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4642,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨Z2134,Z5497,Z2134,Z2134⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6763,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4144,Z7694,(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),Z5010,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,(R (R Z5768 u100 100) u112 112),Z2329,Z2329⟩,⟨Z3210,(R (R Z6946 u70 70) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4312,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1519,Z5135,Z1519,Z1519⟩,⟨(R Z2562 u52 52),(R (R Z6155 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3380,Z7092,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z7292,(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z4522,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5376 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6598,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R Z324 u8 8),Z3891,Z7533,(R Z324 u8 8)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4684,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2157 108),(R Z5569 u112 112),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z3106 57),(R Z6816 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4184,(R (R Z7755 u52 52) u116 116),(R u108 Z600 108)⟩,⟨(R u27 Z1401 27),Z5064,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z5852 u112 112),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3257,(R (R Z6969 u70 70) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z764,Z4348,Z764,Z764⟩,⟨Z1540,Z5162,Z1540,Z1540⟩,⟨Z2594,(R (R Z6220 u52 52) u116 116),Z2594,Z2594⟩,⟨Z3445,(R (R Z7141 u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,Z7347,(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),(R Z4560 u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1822,Z5417,Z1822,Z1822⟩,⟨(R u121 Z2937 121),(R (R Z6690 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4072,(R Z7579 u85 85),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4904,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2203 108),(R Z5637 u112 112),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3158,Z6877,Z3158,Z3158⟩⟩,⟨⟨Z660,(R Z4226 u112 112),Z7784,Z660⟩,⟨Z1455,Z5083,Z1455,Z1455⟩,⟨Z2404,Z6018,Z2404,Z2404⟩,⟨(R Z3288 u56 56),(R (R (R Z7005 u52 52) u70 70) u116 116),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4396 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1559 27),Z5197,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2710 37),(R Z6349 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3521,Z7185,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,Z7368,(R u65 Z125 65)⟩,⟨Z1101,(R Z4596 u112 112),Z1101,Z1101⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5461,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z2954 57),(R Z6722 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z495,Z4110,(R Z7618 u85 85),Z495⟩,⟨Z1351,Z4941,Z1351,Z1351⟩,⟨(R u37 Z2284 37),(R Z5718 u112 112),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3193,(R Z6912 u70 70),Z3193,Z3193⟩⟩,⟨⟨Z681,Z4270,(R (R Z7838 u52 52) u116 116),Z681⟩,⟨Z1503,Z5106,Z1503,Z1503⟩,⟨Z2488,(R Z6084 u70 70),Z2488,Z2488⟩,⟨Z3326,(R Z7034 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R Z878 u85 85),(R Z4442 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1598 91),(R Z5269 u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6429 u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3574,(R Z7225 u85 85),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R (R Z7279 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z927,Z4490,Z927,Z927⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5339,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2830 u56 56),(R (R Z6556 u52 52) u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3868,(R Z7496 u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1149 24),(R Z4652 u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2139 u44 44),Z5508,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6775 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4152 u100 100),Z7718,(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),(R Z5039 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,(R Z5778 u100 100),Z2342,Z2342⟩,⟨Z3233,(R Z6954 u70 70),Z3233,Z3233⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4322,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1527,Z5139,Z1527,Z1527⟩,⟨Z2574,Z6169,Z2574,Z2574⟩,⟨Z3388,(R Z7104 u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R (R Z7316 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),Z4530,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z5388,Z1765,Z1765⟩,⟨(R u57 Z2917 57),(R (R Z6658 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z352 u103 103),Z3930,(R (R Z7553 u52 52) u116 116),(R Z352 u103 103)⟩,⟨(R u24 Z1202 24),Z4692,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2161,Z5585,Z2161,Z2161⟩,⟨(R u57 Z3118 57),Z6843,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4194,(R (R Z7759 u52 52) u116 116),(R u108 Z611 108)⟩,⟨(R u91 Z1422 91),Z5070,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z5956 u70 70),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3262,(R Z6986 u70 70),Z3262,Z3262⟩⟩,⟨⟨Z770,Z4362,Z770,Z770⟩,⟨Z1544,Z5171,Z1544,Z1544⟩,⟨(R Z2618 u52 52),(R Z6241 u85 85),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3469,(R (R Z7167 u52 52) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z7351,Z88⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4566 u100 100),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 Z1879 37),Z5425,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2941 121),(R (R Z6694 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z462,Z4080,(R Z7588 u85 85),Z462⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4909,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),(R Z5656 u112 112),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3174,Z6881,Z3174,Z3174⟩⟩,⟨⟨Z669,Z4242,Z7788,Z669⟩,⟨Z1470,Z5089,Z1470,Z1470⟩,⟨Z2424,Z6026,Z2424,Z2424⟩,⟨Z3294,(R Z7022 u70 70),Z3294,Z3294⟩⟩,⟨⟨(R u16 Z796 16),Z4412,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1566 27),(R Z5215 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2719 37),(R (R Z6385 u52 52) u116 116),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3546,Z7204,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,Z7385,(R u65 Z130 65)⟩,⟨(R u24 Z1106 24),Z4604,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1972 37),(R Z5471 u100 100),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2974 121),(R Z6728 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z501,Z4118,(R Z7622 u85 85),Z501⟩,⟨Z1355,Z4952,Z1355,Z1355⟩,⟨(R u37 Z2291 37),(R Z5732 u112 112),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3198,(R Z6916 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z685 16),Z4280,(R (R Z7843 u52 52) u116 116),(R u16 Z685 16)⟩,⟨Z1507,Z5112,Z1507,Z1507⟩,⟨(R u121 Z2519 121),(R (R (R Z6088 u52 52) u70 70) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3339,(R (R Z7049 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z896,Z4450,Z896,Z896⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5296 u112 112),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u120 Z2781 120),(R Z6442 u85 85),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3589,(R (R Z7244 u52 52) u116 116),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3604,Z7252,(R u1 Z5 1)⟩,⟨Z906,Z4466,Z906,Z906⟩,⟨Z1636,(R Z5317 u100 100),Z1636,Z1636⟩,⟨(R u120 Z2794 120),(R (R Z6517 u52 52) u116 116),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z164 u8 8),Z3840,Z7390,(R Z164 u8 8)⟩,⟨(R u24 Z1111 24),Z4618,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u121 Z2093 121),(R Z5481 u112 112),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),Z6748,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z507,Z4131,(R (R (R Z7627 u52 52) u85 85) u116 116),Z507⟩,⟨(R u27 Z1374 27),(R Z4972 u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2311 101),Z5741,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3203,(R Z6923 u70 70),Z3203,Z3203⟩⟩,⟨⟨Z690,Z4292,Z7848,Z690⟩,⟨Z1512,(R Z5120 u112 112),Z1512,Z1512⟩,⟨Z2537,(R Z6098 u70 70),Z2537,Z2537⟩,⟨Z3355,Z7058,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,Z7284,(R u65 Z25 65)⟩,⟨Z933,Z4506,Z933,Z933⟩,⟨Z1712,(R Z5366 u112 112),Z1712,Z1712⟩,⟨(R u120 Z2839 120),Z6579,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3879,Z7519,(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1156 24),(R Z4666 u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u108 Z2145 108),Z5536,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z6802 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4164 u112 112),(R (R Z7729 u52 52) u116 116),(R u91 Z558 91)⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨(R Z2353 u38 38),(R Z5801 u112 112),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3240,(R (R Z6960 u70 70) u85 85),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z729 16),(R Z4332 u100 100),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1532,Z5147,Z1532,Z1532⟩,⟨Z2587,Z6199,Z2587,Z2587⟩,⟨Z3417,Z7128,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,(R Z7326 u85 85),(R u1 Z41 1)⟩,⟨(R u24 Z995 24),Z4544,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1788,(R Z5401 u112 112),Z1788,Z1788⟩,⟨(R u57 Z2929 57),Z6665,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4056,Z7558,(R u1 Z411 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4708,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2185,Z5606,Z2185,Z2185⟩,⟨(R u121 Z3138 121),Z6854,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z640,Z4210,(R (R Z7764 u52 52) u116 116),Z640⟩,⟨(R u91 Z1427 91),Z5075,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,Z5989,Z2389,Z2389⟩,⟨Z3270,(R Z6996 u70 70),Z3270,Z3270⟩⟩,⟨⟨(R Z775 u80 80),Z4372,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1549,Z5180,Z1549,Z1549⟩,⟨(R Z2642 u116 116),(R (R Z6277 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3491,Z7174,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3792,(R (R Z7358 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z1067,(R Z4582 u100 100),Z1067,Z1067⟩,⟨(R u37 Z1885 37),Z5441,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2947 57),(R (R Z6700 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z481,Z4092,(R Z7595 u85 85),Z481⟩,⟨Z1329,Z4925,Z1329,Z1329⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),(R Z5690 u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨Z3181,(R Z6900 u70 70),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z674 16),Z4254,(R (R Z7793 u52 52) u116 116),(R u16 Z674 16)⟩,⟨(R Z1495 u85 85),(R Z5095 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z6046 u70 70),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R u120 Z3305 120),(R (R (R Z7027 u52 52) u70 70) u116 116),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z830,Z4426,Z830,Z830⟩,⟨(R u91 Z1585 91),Z5229,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2740 101),Z6393,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3563,Z7212,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,Z7256,(R u1 Z10 1)⟩,⟨Z911,(R Z4474 u100 100),Z911,Z911⟩,⟨(R (R Z1656 u80 80) u88 88),Z5322,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2817,Z6533,Z2817,Z2817⟩⟩,⟨⟨Z175,Z3859,(R (R Z7394 u52 52) u116 116),Z175⟩,⟨Z1139,Z4626,Z1139,Z1139⟩,⟨Z2117,(R Z5492 u112 112),Z2117,Z2117⟩,⟨Z2998,(R (R Z6760 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z511,Z4138,Z7688,Z511⟩,⟨(R u91 Z1380 91),Z4999,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),(R Z5760 u100 100),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3207,(R Z6929 u70 70),Z3207,Z3207⟩⟩,⟨⟨Z707,Z4306,Z707,Z707⟩,⟨Z1516,Z5129,Z1516,Z1516⟩,⟨Z2558,Z6146,Z2558,Z2558⟩,⟨Z3375,Z7067,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R (R Z7288 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u27 Z941 27),(R Z4516 u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1735 u38 38),Z5371,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2858 u103 103),(R (R Z6588 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z321 u8 8),Z3883,(R (R Z7527 u52 52) u116 116),(R Z321 u8 8)⟩,⟨Z1194,Z4674,Z1194,Z1194⟩,⟨(R u108 Z2154 108),(R Z5559 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u108 Z3097 108),(R Z6813 u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z582 16),Z4178,Z7739,(R u16 Z582 16)⟩,⟨(R u27 Z1398 27),Z5061,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2362,(R Z5846 u112 112),Z2362,Z2362⟩,⟨Z3251,(R (R Z6966 u70 70) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z734 16),(R Z4342 u112 112),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1537,(R Z5156 u100 100),Z1537,Z1537⟩,⟨(R Z2591 u116 116),(R (R Z6217 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3433,Z7135,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,(R Z7330 u85 85),(R u1 Z45 1)⟩,⟨(R Z1013 u52 52),Z4552,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5410,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2933 121),Z6678,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4066,(R (R Z7563 u52 52) u116 116),(R u65 Z434 65)⟩,⟨Z1254,Z4728,Z1254,Z1254⟩,⟨(R u108 Z2197 108),(R Z5633 u112 112),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3149 121),Z6873,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z645,Z4218,Z7768,Z645⟩,⟨Z1446,Z5080,Z1446,Z1446⟩,⟨Z2398,(R (R Z6014 u52 52) u116 116),Z2398,Z2398⟩,⟨Z3277,(R Z7000 u70 70),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z781 16),Z4388,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨Z2700,Z6281,Z2700,Z2700⟩,⟨Z3512,Z7182,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,Z7364,(R u65 Z116 65)⟩,⟨(R u24 Z1097 24),Z4590,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u101 Z1901 101),(R Z5454 u100 100),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2951 57),(R (R Z6718 u70 70) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z488,Z4100,(R Z7602 u85 85),Z488⟩,⟨Z1345,Z4937,Z1345,Z1345⟩,⟨Z2276,(R Z5714 u100 100),Z2276,Z2276⟩,⟨Z3187,(R Z6906 u70 70),Z3187,Z3187⟩⟩,⟨⟨Z678,Z4264,Z7834,Z678⟩,⟨Z1500,Z5101,Z1500,Z1500⟩,⟨(R u16 Z2445 16),(R Z6078 u70 70),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3319,(R (R (R Z7031 u52 52) u70 70) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z859 65),Z4434,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),Z5259,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2771,(R Z6415 u85 85),Z2771,Z2771⟩,⟨Z3569,(R Z7222 u85 85),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,Z7263,(R u1 Z17 1)⟩,⟨Z921,Z4484,Z921,Z921⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5333 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2827 u56 56),(R (R Z6553 u52 52) u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z191 u100 100),Z3863,(R Z7490 u85 85),(R Z191 u100 100)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4644,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2135,Z5498,Z2135,Z2135⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6766 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4146,Z7695,(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),Z5011,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2332,(R (R Z5771 u100 100) u112 112),Z2332,Z2332⟩,⟨Z3211,(R Z6948 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R Z720 u80 80),Z4316,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1521,Z5136,Z1521,Z1521⟩,⟨(R Z2563 u52 52),(R (R Z6156 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3382,(R Z7096 u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,Z7309,(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4524,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5380 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6599,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z326,Z3914,(R (R Z7535 u52 52) u116 116),Z326⟩,⟨(R (R Z1198 u85 85) u88 88),Z4686,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2158 108),(R Z5570 u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3110 57),(R Z6817 u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z605,Z4186,Z7756,Z605⟩,⟨(R u27 Z1403 27),Z5065,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2377 u102 102) u112 112),Z5872,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3258,(R (R Z6970 u70 70) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z765,Z4352,Z765,Z765⟩,⟨Z1541,Z5163,Z1541,Z1541⟩,⟨Z2606,Z6221,Z2606,Z2606⟩,⟨Z3446,(R (R Z7159 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7348,(R u65 Z69 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R Z4561 u100 100) u112 112),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5420,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2938 121),(R (R Z6691 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4074,(R Z7582 u85 85),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4905,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2205 108),Z5650,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3166,(R (R Z6878 u52 52) u116 116),Z3166,Z3166⟩⟩,⟨⟨Z665,(R Z4228 u112 112),Z7785,Z665⟩,⟨Z1461,Z5086,Z1461,Z1461⟩,⟨Z2406,Z6019,Z2406,Z2406⟩,⟨(R Z3289 u56 56),(R Z7006 u70 70),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u16 Z789 16),Z4398,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1560 27),(R Z5201 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2712 37),Z6364,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3524,Z7186,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,Z7369,(R u65 Z126 65)⟩,⟨Z1103,Z4598,Z1103,Z1103⟩,⟨(R u37 Z1969 37),Z5462,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2955 57),(R Z6725 u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z497,Z4112,(R (R (R Z7619 u52 52) u85 85) u116 116),Z497⟩,⟨Z1352,(R Z4945 u112 112),Z1352,Z1352⟩,⟨(R u37 Z2285 37),Z5723,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3194,(R (R (R Z6913 u52 52) u70 70) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u16 Z682 16),Z4272,(R (R Z7839 u52 52) u116 116),(R u16 Z682 16)⟩,⟨Z1504,Z5107,Z1504,Z1504⟩,⟨(R u57 Z2490 57),(R (R (R Z6085 u52 52) u70 70) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3327,(R Z7035 u70 70),Z3327,Z3327⟩⟩,⟨⟨Z883,(R Z4444 u112 112),Z883,Z883⟩,⟨Z1603,(R (R Z5270 u100 100) u112 112),Z1603,Z1603⟩,⟨(R Z2778 u38 38),(R Z6432 u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3575,(R Z7226 u85 85),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,Z7280,(R u65 Z21 65)⟩,⟨Z929,Z4492,Z929,Z929⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5341,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2831 u56 56),Z6566,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3873,(R (R (R Z7497 u52 52) u85 85) u116 116),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u24 Z1150 24),(R Z4654 u112 112),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R Z2140 u44 44),Z5510,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6776,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4154,(R (R Z7719 u52 52) u116 116),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),(R Z5040 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,(R Z5786 u100 100),Z2345,Z2345⟩,⟨Z3234,(R (R (R Z6955 u52 52) u70 70) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z724,Z4323,Z724,Z724⟩,⟨Z1528,(R Z5141 u112 112),Z1528,Z1528⟩,⟨Z2577,Z6177,Z2577,Z2577⟩,⟨Z3390,(R Z7106 u85 85),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,Z7317,(R u1 Z37 1)⟩,⟨(R u91 Z980 91),Z4532,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1771,Z5389,Z1771,Z1771⟩,⟨(R u57 Z2923 57),(R (R Z6659 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3950,Z7554,(R u104 (R u72 Z386 72) 104)⟩,⟨(R u24 Z1203 24),Z4698,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2162,Z5587,Z2162,Z2162⟩,⟨(R u57 Z3123 57),(R (R Z6844 u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4198,Z7760,(R Z612 u80 80)⟩,⟨(R u91 Z1423 91),Z5071,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,Z5965,Z2382,Z2382⟩,⟨Z3264,(R (R (R Z6988 u52 52) u70 70) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z771 u80 80),Z4364,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1545,(R Z5172 u112 112),Z1545,Z1545⟩,⟨Z2632,(R Z6242 u85 85),Z2632,Z2632⟩,⟨Z3470,(R (R Z7168 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3784,Z7352,(R u1 Z89 1)⟩,⟨Z1044,(R Z4570 u100 100),Z1044,Z1044⟩,⟨(R u37 Z1880 37),Z5431,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2942 121),(R (R Z6695 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z471,(R Z4084 u100 100),(R Z7591 u85 85),Z471⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4910,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),Z5661,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3175,Z6882,Z3175,Z3175⟩⟩,⟨⟨Z670,Z4244,Z7789,Z670⟩,⟨Z1476,Z5090,Z1476,Z1476⟩,⟨Z2427,Z6027,Z2427,Z2427⟩,⟨(R u120 Z3295 120),(R (R (R Z7023 u52 52) u70 70) u116 116),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4414,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1571 27),Z5216,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2729 101),(R (R Z6386 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3547,Z7205,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7386,Z141⟩,⟨(R u24 Z1107 24),Z4610,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1973 37),(R Z5472 u100 100),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2975 121),(R Z6729 u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z502,Z4120,(R (R (R Z7623 u52 52) u85 85) u116 116),Z502⟩,⟨Z1356,(R Z4959 u112 112),Z1356,Z1356⟩,⟨(R u37 Z2294 37),(R Z5733 u112 112),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3199,(R Z6918 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z686 16),Z4282,(R (R Z7844 u52 52) u116 116),(R u16 Z686 16)⟩,⟨Z1508,Z5113,Z1508,Z1508⟩,⟨(R u121 Z2523 121),(R Z6089 u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3341,Z7050,Z3341,Z3341⟩⟩,⟨⟨Z898,Z4458,Z898,Z898⟩,⟨(R u24 Z1621 24),(R Z5297 u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2784,(R Z6445 u85 85),Z2784,Z2784⟩,⟨Z3591,Z7245,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R (R Z7253 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z908,Z4468,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u88 88),Z5319,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2797,(R (R Z6518 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨(R Z166 u8 8),Z3841,Z7391,(R Z166 u8 8)⟩,⟨Z1112,Z4620,Z1112,Z1112⟩,⟨(R u121 Z2100 121),Z5487,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2980 121),Z6750,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z508,Z4132,(R (R (R Z7628 u52 52) u85 85) u116 116),Z508⟩,⟨(R u27 Z1377 27),Z4973,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),Z5750,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3204,(R Z6926 u70 70),Z3204,Z3204⟩⟩,⟨⟨Z691,Z4294,(R (R Z7849 u52 52) u116 116),Z691⟩,⟨Z1513,Z5125,Z1513,Z1513⟩,⟨Z2541,(R Z6100 u70 70),Z2541,Z2541⟩,⟨Z3359,(R (R Z7064 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7285,(R u65 Z26 65)⟩,⟨Z934,Z4508,Z934,Z934⟩,⟨Z1726,Z5367,Z1726,Z1726⟩,⟨(R u120 Z2841 120),(R (R Z6585 u52 52) u116 116),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3880,Z7522,(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1158 24),(R Z4668 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2147 108),(R (R Z5544 u100 100) u112 112),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z6803,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z565,Z4166,Z7735,Z565⟩,⟨(R u27 Z1395 27),Z5057,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),Z5816,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3241,(R (R Z6961 u70 70) u85 85),Z3241,Z3241⟩⟩,⟨⟨(R u16 Z731 16),Z4334,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1533,(R Z5148 u100 100),Z1533,Z1533⟩,⟨(R Z2588 u116 116),Z6209,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3420,Z7131,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R Z7327 u85 85),(R u1 Z42 1)⟩,⟨(R u24 Z1000 24),Z4546,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1789,(R Z5402 u112 112),Z1789,Z1789⟩,⟨(R u121 Z2930 121),(R (R Z6674 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4058,Z7559,(R u1 Z417 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4722,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2188,(R (R Z5610 u100 100) u112 112),Z2188,Z2188⟩,⟨(R u121 Z3142 121),Z6855,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z642,Z4212,(R (R Z7765 u52 52) u116 116),Z642⟩,⟨(R u91 Z1428 91),Z5076,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2391,Z5991,Z2391,Z2391⟩,⟨Z3271,(R (R (R Z6997 u52 52) u70 70) u116 116),Z3271,Z3271⟩⟩,⟨⟨Z776,Z4380,Z776,Z776⟩,⟨Z1550,Z5181,Z1550,Z1550⟩,⟨(R Z2644 u116 116),(R (R Z6278 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3495,(R Z7175 u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,Z7359,(R u1 Z100 1)⟩,⟨Z1068,(R Z4584 u100 100),Z1068,Z1068⟩,⟨(R (R u37 Z1888 37) u38 38),Z5443,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2948 57),(R Z6714 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z482,(R Z4094 u112 112),(R Z7596 u85 85),Z482⟩,⟨Z1330,Z4926,Z1330,Z1330⟩,⟨(R (R u108 Z2272 108) u112 112),Z5705,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3182,(R Z6901 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z675 16),Z4256,Z7794,(R u16 Z675 16)⟩,⟨Z1496,Z5096,Z1496,Z1496⟩,⟨(R Z2434 u103 103),(R Z6048 u70 70),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u120 Z3308 120),(R Z7028 u70 70),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u1 Z836 1),Z4428,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1586 91),(R Z5240 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2748 u85 85),Z6399,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3564,Z7214,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z7259,(R u1 Z11 1)⟩,⟨Z914,(R Z4476 u100 100),Z914,Z914⟩,⟨(R (R Z1657 u80 80) u88 88),Z5324,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2821,Z6535,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z178 72),Z3860,Z7395,(R u72 Z178 72)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4628,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2122,(R Z5493 u112 112),Z2122,Z2122⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6761,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z512,Z4140,Z7691,Z512⟩,⟨(R u91 Z1381 91),(R Z5002 u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R (R Z5761 u100 100) u112 112),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3208,(R Z6930 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z716,Z4308,Z716,Z716⟩,⟨Z1517,(R Z5131 u112 112),Z1517,Z1517⟩,⟨Z2560,(R (R Z6153 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3376,Z7085,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R (R Z7289 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4518,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1737 u38 38),Z5372,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2887 120),Z6594,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3886,Z7529,(R Z322 u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4676,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2155 108),(R Z5566 u112 112),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3100 u116 116),(R (R (R Z6814 u52 52) u85 85) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z589 u44 44),Z4180,Z7740,(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),Z5062,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2365,(R Z5850 u112 112),Z2365,Z2365⟩,⟨Z3252,(R (R (R (R Z6967 u52 52) u70 70) u85 85) u116 116),Z3252,Z3252⟩⟩,⟨⟨Z739,(R Z4344 u112 112),Z739,Z739⟩,⟨Z1538,(R Z5158 u112 112),Z1538,Z1538⟩,⟨Z2592,(R (R Z6218 u52 52) u116 116),Z2592,Z2592⟩,⟨Z3441,Z7136,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7331 u85 85),(R u65 Z63 65)⟩,⟨Z1018,(R Z4554 u100 100),Z1018,Z1018⟩,⟨(R Z1815 u100 100),Z5415,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2934 121),Z6680,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4068,Z7564,(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4730,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2198 108),(R Z5635 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3150 121),(R (R Z6874 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z647,Z4220,Z7782,Z647⟩,⟨Z1447,(R Z5081 u112 112),Z1447,Z1447⟩,⟨Z2401,(R (R Z6015 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3280,(R Z7003 u70 70),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z783 16),Z4392,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1554 27),Z5192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2703 37),Z6283,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3517,Z7183,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R (R Z7366 u52 52) u116 116),(R u65 Z117 65)⟩,⟨(R u24 Z1098 24),Z4592,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u101 Z1902 101),(R Z5457 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2952 57),(R Z6720 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z491,Z4102,(R Z7603 u85 85),Z491⟩,⟨Z1347,Z4938,Z1347,Z1347⟩,⟨(R u37 Z2278 37),(R Z5715 u100 100),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3188,(R Z6907 u70 70),Z3188,Z3188⟩⟩,⟨⟨Z679,Z4266,Z7836,Z679⟩,⟨Z1501,Z5103,Z1501,Z1501⟩,⟨(R u16 Z2451 16),(R Z6080 u70 70),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3321,(R (R (R Z7032 u52 52) u70 70) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z866 65),Z4436,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),(R Z5261 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6425 u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3570,(R (R (R Z7223 u52 52) u85 85) u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7264,(R u1 Z18 1)⟩,⟨Z922,(R Z4486 u112 112),Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5337,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2828 u56 56),(R (R Z6554 u52 52) u116 116),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3864,(R Z7491 u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4648,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2136,Z5506,Z2136,Z2136⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6773,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z534,Z4148,(R (R Z7701 u52 52) u116 116),Z534⟩,⟨(R u91 Z1385 91),(R (R Z5014 u100 100) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2335,(R (R Z5772 u100 100) u112 112),Z2335,Z2335⟩,⟨Z3219,(R Z6949 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4318,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1524,Z5137,Z1524,Z1524⟩,⟨(R Z2565 u52 52),Z6160,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3384,(R Z7097 u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,Z7310,(R u65 Z34 65)⟩,⟨(R u91 Z970 91),(R Z4526 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1762 u100 100),(R Z5381 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z6600,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3918,Z7538,(R u72 Z331 72)⟩,⟨(R Z1199 u88 88),Z4688,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2159 108),(R Z5571 u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3111 57),Z6833,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4188,Z7757,(R u108 Z606 108)⟩,⟨(R u27 Z1404 27),(R Z5066 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z5890,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3259,(R Z6982 u70 70),Z3259,Z3259⟩⟩,⟨⟨Z766,Z4358,Z766,Z766⟩,⟨Z1542,Z5164,Z1542,Z1542⟩,⟨Z2613,Z6223,Z2613,Z2613⟩,⟨Z3447,(R (R Z7163 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R (R Z7349 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z4562 u100 100) u112 112),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5421 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2939 121),(R (R Z6692 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z455,Z4076,(R (R (R Z7584 u52 52) u85 85) u116 116),Z455⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4906,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2207,Z5651,Z2207,Z2207⟩,⟨Z3172,(R (R Z6879 u52 52) u116 116),Z3172,Z3172⟩⟩,⟨⟨Z666,Z4230,Z7786,Z666⟩,⟨Z1467,Z5087,Z1467,Z1467⟩,⟨Z2420,Z6020,Z2420,Z2420⟩,⟨Z3291,(R Z7007 u70 70),Z3291,Z3291⟩⟩,⟨⟨(R u16 Z790 16),Z4400,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1564 27),Z5208,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2714 37),Z6377,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3525,Z7187,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7383,(R u65 Z127 65)⟩,⟨Z1104,Z4600,Z1104,Z1104⟩,⟨(R u37 Z1970 37),Z5463,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2956 57),(R Z6726 u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z498,Z4114,(R Z7620 u85 85),Z498⟩,⟨Z1353,Z4949,Z1353,Z1353⟩,⟨(R u37 Z2287 37),Z5724,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3196,(R Z6914 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z683 16),(R Z4276 u100 100),Z7840,(R u16 Z683 16)⟩,⟨Z1505,(R Z5108 u112 112),Z1505,Z1505⟩,⟨(R u57 Z2493 57),(R (R (R Z6086 u52 52) u70 70) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3331,Z7039,Z3331,Z3331⟩⟩,⟨⟨Z892,Z4446,Z892,Z892⟩,⟨Z1606,(R Z5276 u100 100),Z1606,Z1606⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z6433 u52 52) u85 85) u116 116),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3577,Z7238,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7281,(R u65 Z22 65)⟩,⟨Z930,Z4496,Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5345 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2833 120),Z6567,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3874,(R Z7498 u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1151 24),(R Z4656 u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2141 u44 44),(R Z5514 u112 112),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3052,(R Z6793 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z550 91),Z4156,(R (R Z7723 u52 52) u116 116),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),(R Z5041 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,(R Z5787 u100 100),Z2348,Z2348⟩,⟨Z3236,(R Z6956 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z725 16),Z4324,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1529,Z5142,Z1529,Z1529⟩,⟨Z2584,(R Z6181 u85 85),Z2584,Z2584⟩,⟨Z3410,Z7118,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3743,(R Z7321 u85 85),(R u1 Z38 1)⟩,⟨(R u91 Z982 91),Z4534,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1773,(R Z5397 u112 112),Z1773,Z1773⟩,⟨(R u57 Z2924 57),(R (R Z6660 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z4050,Z7555,(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨(R u24 Z1206 24),Z4700,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2168,(R Z5591 u112 112),Z2168,Z2168⟩,⟨(R u121 Z3132 121),Z6845,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z618,Z4199,Z7761,Z618⟩,⟨(R u91 Z1424 91),Z5072,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2385,Z5973,Z2385,Z2385⟩,⟨Z3265,(R Z6990 u70 70),Z3265,Z3265⟩⟩,⟨⟨(R Z772 u80 80),Z4366,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1546,(R Z5175 u112 112),Z1546,Z1546⟩,⟨Z2636,Z6269,Z2636,Z2636⟩,⟨Z3472,(R (R Z7169 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3786,Z7353,(R u1 Z90 1)⟩,⟨Z1063,(R Z4572 u100 100),Z1063,Z1063⟩,⟨(R u37 Z1881 37),Z5432,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2943 121),(R (R Z6697 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z475,Z4086,(R Z7592 u85 85),Z475⟩,⟨Z1307,(R Z4914 u112 112),Z1307,Z1307⟩,⟨(R u108 Z2259 108),Z5662,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3178,Z6883,Z3178,Z3178⟩⟩,⟨⟨Z671,Z4246,Z7790,Z671⟩,⟨Z1477,Z5091,Z1477,Z1477⟩,⟨(R (R Z2429 u103 103) u112 112),Z6028,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨(R u120 Z3299 120),(R Z7024 u70 70),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4416,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1572 27),Z5221,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2732 101),(R (R Z6387 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3548,Z7206,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z161,Z3833,Z7387,Z161⟩,⟨(R u24 Z1108 24),Z4612,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1974 37),(R Z5474 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2976 121),(R Z6730 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z504,Z4126,(R Z7624 u85 85),Z504⟩,⟨Z1357,Z4960,Z1357,Z1357⟩,⟨(R u101 Z2304 101),(R Z5735 u112 112),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3200,(R (R Z6919 u70 70) u85 85),Z3200,Z3200⟩⟩,⟨⟨(R u16 Z687 16),(R Z4286 u112 112),(R (R Z7845 u52 52) u116 116),(R u16 Z687 16)⟩,⟨Z1509,Z5114,Z1509,Z1509⟩,⟨(R u121 Z2525 121),(R Z6090 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3351,Z7051,Z3351,Z3351⟩⟩,⟨⟨Z901,Z4460,Z901,Z901⟩,⟨(R u16 Z1622 16),Z5310,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2788,(R Z6446 u85 85),Z2788,Z2788⟩,⟨Z3596,Z7246,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7254,(R u1 Z8 1)⟩,⟨Z909,Z4470,Z909,Z909⟩,⟨(R Z1654 u88 88),(R Z5320 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2804 u102 102),(R (R Z6519 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z167 u8 8),Z3854,(R (R Z7392 u52 52) u116 116),(R Z167 u8 8)⟩,⟨Z1114,(R Z4622 u112 112),Z1114,Z1114⟩,⟨(R u121 Z2106 121),(R Z5488 u112 112),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2981 121),Z6758,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z509,Z4134,(R (R (R Z7629 u52 52) u85 85) u116 116),Z509⟩,⟨(R u91 Z1378 91),Z4976,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),Z5751,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3205,(R Z6927 u70 70),Z3205,Z3205⟩⟩,⟨⟨Z703,Z4302,(R (R Z7850 u52 52) u116 116),Z703⟩,⟨Z1514,Z5126,Z1514,Z1514⟩,⟨Z2547,Z6102,Z2547,Z2547⟩,⟨Z3372,Z7065,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,Z7286,(R u65 Z27 65)⟩,⟨Z935,Z4512,Z935,Z935⟩,⟨Z1728,Z5368,Z1728,Z1728⟩,⟨Z2845,(R (R Z6586 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R Z272 u38 38),Z3881,Z7525,(R Z272 u38 38)⟩,⟨Z1164,(R Z4670 u112 112),Z1164,Z1164⟩,⟨Z2148,(R Z5549 u100 100),Z2148,Z2148⟩,⟨(R u108 Z3090 108),Z6804,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z570 16),Z4168,Z7736,(R u16 Z570 16)⟩,⟨(R u27 Z1396 27),Z5058,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),Z5829,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3245,(R (R Z6962 u70 70) u85 85),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z732 16),Z4336,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1534,(R (R Z5150 u100 100) u112 112),Z1534,Z1534⟩,⟨(R Z2589 u116 116),Z6212,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3427,Z7132,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R (R (R Z7328 u52 52) u85 85) u116 116),(R u1 Z43 1)⟩,⟨(R u24 Z1001 24),Z4548,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5406,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u121 Z2931 121),(R (R Z6675 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4062,(R (R Z7561 u52 52) u116 116),(R u1 Z424 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4724,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R Z2193 u44 44),(R Z5616 u100 100),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3143 121),(R (R Z6870 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z643,(R Z4214 u100 100),Z7766,Z643⟩,⟨(R u91 Z1429 91),Z5077,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,Z6009,Z2392,Z2392⟩,⟨Z3274,(R Z6998 u70 70),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z778 16),(R Z4382 u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1551,Z5182,Z1551,Z1551⟩,⟨(R Z2645 u116 116),(R (R Z6279 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3508,Z7177,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,Z7360,(R u1 Z101 1)⟩,⟨Z1095,(R Z4586 u100 100),Z1095,Z1095⟩,⟨(R u101 Z1898 101),Z5448,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2949 57),(R Z6715 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z484,(R Z4096 u112 112),(R Z7600 u85 85),Z484⟩,⟨Z1331,(R Z4927 u100 100),Z1331,Z1331⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z5706,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,⟨Z3183,(R Z6903 u70 70),Z3183,Z3183⟩⟩,⟨⟨Z676,Z4260,Z7795,Z676⟩,⟨(R Z1498 u85 85),Z5099,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2438,(R (R Z6050 u70 70) u85 85),Z2438,Z2438⟩,⟨(R Z3313 u112 112),(R Z7029 u70 70),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u1 Z842 1),(R Z4430 u100 100),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1590 91),(R Z5251 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,(R Z6405 u85 85),Z2753,Z2753⟩,⟨Z3566,(R Z7217 u85 85),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R (R Z7261 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z918,Z4478,Z918,Z918⟩,⟨(R (R Z1658 u80 80) u88 88),Z5325,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2824,Z6549,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z179 72),Z3861,Z7396,(R u72 Z179 72)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4638,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z2124,Z5496,Z2124,Z2124⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6762,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4142,(R (R Z7693 u52 52) u116 116),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),(R Z5005 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2325,(R Z5767 u100 100),Z2325,Z2325⟩,⟨Z3209,(R Z6931 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4310,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1518,Z5132,Z1518,Z1518⟩,⟨Z2561,(R (R Z6154 u52 52) u116 116),Z2561,Z2561⟩,⟨Z3378,(R (R Z7091 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7291,(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4520,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5375 u100 100) u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6596,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3888,Z7530,(R Z323 u8 8)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4682,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2156 108),(R Z5567 u112 112),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3105,(R Z6815 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u108 Z595 108),Z4182,Z7754,(R u108 Z595 108)⟩,⟨(R u27 Z1400 27),(R Z5063 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,(R Z5851 u112 112),Z2374,Z2374⟩,⟨Z3253,(R (R Z6968 u70 70) u85 85),Z3253,Z3253⟩⟩,⟨⟨Z761,Z4346,Z761,Z761⟩,⟨Z1539,Z5159,Z1539,Z1539⟩,⟨(R Z2593 u116 116),(R (R Z6219 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3443,Z7139,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,Z7343,(R u65 Z64 65)⟩,⟨Z1029,(R Z4556 u100 100),Z1029,Z1029⟩,⟨(R Z1817 u103 103),Z5416,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2935 121),(R (R Z6689 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4070,(R Z7578 u85 85),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4732,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),(R Z5636 u112 112),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3155,Z6875,Z3155,Z3155⟩⟩,⟨⟨Z648,Z4224,(R (R Z7783 u52 52) u116 116),Z648⟩,⟨Z1450,Z5082,Z1450,Z1450⟩,⟨Z2403,(R (R Z6016 u52 52) u116 116),Z2403,Z2403⟩,⟨Z3283,(R Z7004 u70 70),Z3283,Z3283⟩⟩,⟨⟨(R u16 Z784 16),(R Z4394 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1558 27),Z5194,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2708 37),Z6285,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3519,(R (R Z7184 u52 52) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,Z7367,(R u65 Z118 65)⟩,⟨(R u24 Z1099 24),(R Z4594 u112 112),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u101 Z1903 101),Z5458,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2953 57),(R Z6721 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z492,Z4104,(R Z7604 u85 85),Z492⟩,⟨Z1350,Z4940,Z1350,Z1350⟩,⟨(R u37 Z2281 37),(R Z5716 u100 100),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3192,(R Z6911 u70 70),Z3192,Z3192⟩⟩,⟨⟨Z680,Z4268,(R (R Z7837 u52 52) u116 116),Z680⟩,⟨Z1502,(R Z5105 u100 100),Z1502,Z1502⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6082 u70 70),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3322,(R (R (R Z7033 u52 52) u70 70) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z872 65),Z4438,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1597 91),Z5262,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6426 u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3572,(R Z7224 u85 85),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7278,(R u65 Z19 65)⟩,⟨Z924,(R Z4488 u112 112),Z924,Z924⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5338,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2829 u56 56),(R (R Z6555 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3866,(R Z7495 u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,(R Z4650 u112 112),Z1148,Z1148⟩,⟨(R Z2138 u44 44),Z5507,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6774,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4150 u100 100),Z7703,(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),(R Z5020 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,(R (R Z5773 u100 100) u112 112),Z2341,Z2341⟩,⟨Z3232,(R Z6953 u70 70),Z3232,Z3232⟩⟩,⟨⟨(R Z722 u70 70),Z4320,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1526,(R Z5138 u100 100),Z1526,Z1526⟩,⟨Z2573,Z6166,Z2573,Z2573⟩,⟨Z3386,(R (R (R Z7103 u52 52) u85 85) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7314,Z35⟩,⟨(R u91 Z971 91),(R Z4528 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1763 u102 102),(R Z5383 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2915 57),(R (R Z6657 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u72 Z334 72),Z3926,Z7552,(R u72 Z334 72)⟩,⟨(R Z1200 u85 85),Z4690,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2160,Z5584,Z2160,Z2160⟩,⟨(R u57 Z3112 57),(R (R Z6835 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4190,Z7758,(R u108 Z607 108)⟩,⟨(R u91 Z1421 91),Z5067,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2380 u102 102),(R Z5954 u70 70),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3260,(R Z6983 u70 70),Z3260,Z3260⟩⟩,⟨⟨Z768,Z4360,Z768,Z768⟩,⟨Z1543,(R Z5165 u112 112),Z1543,Z1543⟩,⟨(R Z2616 u52 52),Z6237,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3449,Z7165,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,Z7350,(R u65 Z71 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z4564 u100 100) u112 112),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5424 u112 112),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2940 121),(R (R Z6693 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z459,Z4078,(R Z7586 u85 85),Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4908,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,Z5652,Z2222,Z2222⟩,⟨Z3173,(R (R Z6880 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z668,Z4232,(R (R Z7787 u52 52) u116 116),Z668⟩,⟨Z1469,Z5088,Z1469,Z1469⟩,⟨Z2421,Z6025,Z2421,Z2421⟩,⟨(R u120 Z3292 120),(R Z7008 u70 70),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u16 Z793 16),Z4410,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1565 27),Z5214,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2716 37),Z6381,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3545,(R Z7202 u85 85),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,(R (R Z7384 u52 52) u116 116),(R u65 Z129 65)⟩,⟨Z1105,Z4602,Z1105,Z1105⟩,⟨(R u37 Z1971 37),(R (R Z5466 u100 100) u112 112),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2973 121),(R (R (R Z6727 u52 52) u70 70) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z499,Z4116,(R Z7621 u85 85),Z499⟩,⟨Z1354,Z4950,Z1354,Z1354⟩,⟨(R u37 Z2290 37),(R Z5725 u112 112),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3197,(R Z6915 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z684 16),Z4278,Z7841,(R u16 Z684 16)⟩,⟨Z1506,Z5109,Z1506,Z1506⟩,⟨(R u121 Z2516 121),(R (R (R Z6087 u52 52) u70 70) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3333,Z7044,Z3333,Z3333⟩⟩,⟨⟨Z894,Z4448,Z894,Z894⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5295 u112 112),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u120 Z2780 120),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3579,Z7242,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,Z7282,(R u65 Z23 65)⟩,⟨Z931,Z4502,Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5363 u100 100),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2834 120),Z6568,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3875,Z7512,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1152 24),(R Z4662 u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2143 u44 44),Z5533,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6796,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z4160,(R (R Z7727 u52 52) u116 116),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z5054,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2350 u38 38),(R Z5788 u100 100),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3237,(R Z6957 u70 70),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z726 16),Z4326,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1530,Z5145,Z1530,Z1530⟩,⟨Z2585,(R Z6182 u85 85),Z2585,Z2585⟩,⟨Z3413,(R (R Z7124 u52 52) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R Z7322 u85 85),(R u1 Z39 1)⟩,⟨Z985,Z4536,Z985,Z985⟩,⟨Z1775,(R Z5398 u112 112),Z1775,Z1775⟩,⟨(R u57 Z2925 57),Z6662,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z406,Z4052,Z7556,Z406⟩,⟨(R u24 Z1212 24),Z4704,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2170,Z5596,Z2170,Z2170⟩,⟨(R u121 Z3136 121),Z6851,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z621,Z4202,Z7762,Z621⟩,⟨(R u91 Z1425 91),Z5073,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2386,(R Z5980 u85 85),Z2386,Z2386⟩,⟨Z3267,(R Z6992 u70 70),Z3267,Z3267⟩⟩,⟨⟨(R Z773 u80 80),Z4368,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1547,(R Z5176 u112 112),Z1547,Z1547⟩,⟨Z2639,Z6271,Z2639,Z2639⟩,⟨Z3475,Z7170,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3787,Z7356,(R u1 Z91 1)⟩,⟨Z1065,(R Z4578 u100 100),Z1065,Z1065⟩,⟨(R u37 Z1882 37),(R Z5436 u112 112),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2945 121),(R (R Z6698 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z478,Z4088,(R (R (R Z7593 u52 52) u85 85) u116 116),Z478⟩,⟨Z1319,Z4918,Z1319,Z1319⟩,⟨(R u108 Z2265 108),(R (R Z5665 u100 100) u112 112),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3179,(R (R Z6888 u70 70) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z672 16),Z4248,(R (R Z7791 u52 52) u116 116),(R u16 Z672 16)⟩,⟨Z1483,(R Z5092 u100 100),Z1483,Z1483⟩,⟨(R (R Z2430 u103 103) u112 112),(R Z6030 u70 70),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨(R u120 Z3301 120),(R Z7025 u70 70),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4420,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1580 91),Z5222,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2734 101),(R (R Z6388 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3550,Z7209,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3835,(R (R Z7388 u52 52) u116 116),(R Z162 u8 8)⟩,⟨(R u24 Z1109 24),Z4614,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u57 Z2067 57),Z5475,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2977 121),Z6731,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z505,Z4128,(R Z7625 u85 85),Z505⟩,⟨Z1358,Z4963,Z1358,Z1358⟩,⟨(R u101 Z2307 101),(R Z5736 u112 112),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3201,(R Z6921 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z688,(R Z4288 u112 112),Z7846,Z688⟩,⟨Z1510,Z5115,Z1510,Z1510⟩,⟨(R u121 Z2529 121),(R Z6091 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3352,Z7052,Z3352,Z3352⟩⟩,⟨⟨Z904,Z4462,Z904,Z904⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5311,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u120 Z2790 120),(R Z6447 u85 85),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3602,Z7248,Z3602,Z3602⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34978 ok34978)
