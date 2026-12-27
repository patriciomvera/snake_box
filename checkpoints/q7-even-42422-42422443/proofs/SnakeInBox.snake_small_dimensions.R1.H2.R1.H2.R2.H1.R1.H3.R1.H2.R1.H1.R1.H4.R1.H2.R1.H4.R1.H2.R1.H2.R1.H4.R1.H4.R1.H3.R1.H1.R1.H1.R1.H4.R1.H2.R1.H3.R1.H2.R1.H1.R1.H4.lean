import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s37022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 1080981571400237142) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 9298185926231953539112) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314407980) (lf 8781650052977196253192) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 92919001325703) (lf 3318163) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583670313) (lf 1144008873016803372) (lf 7583670313) (lf 7583670313)) (node (lf 12618104419007622332438) (lf 9150620998433449492552) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023603) (lf 8781343814799604269076) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 878294296514854936) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416524441) (lf 9371846792941266337816) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 999897533499818004) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 8781641055673546145818) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990895282651873428) (lf 864786790463569966) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 8412471989217083588638) (lf 12953575599) (lf 12953575599)) (node (lf 134705543946405) (lf 1112519965682810988) (lf 134705543946405) (lf 134705543946405)) (node (lf 70926084087873) (lf 8707863109667572662340) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 335881) (lf 1117019164512288870) (lf 335881) (lf 335881)) (node (lf 6375989263) (lf 8855301941074556616748) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 6936669404126758780942) (lf 1957999) (lf 1957999))) (node (node (lf 11611021445) (lf 3285391) (lf 11611021445) (lf 11611021445)) (node (lf 33538930286613) (lf 1080969473349779520) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711868569) (lf 9372081032898448162936) (lf 16711868569) (lf 16711868569)) (node (lf 7852564565) (lf 7305793440084505690132) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 900827138327379996) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026781) (lf 7379454319987958022172) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195679) (lf 999897534573559844) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224653501) (lf 8707745998485074772004) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2080612377) (lf 1008913530995081268) (lf 2080612377) (lf 2080612377)) (node (lf 106115624304824) (lf 8412724190796216795166) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108016365720846534) (lf 6936642379230459625480) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304224751809) (lf 8707863122861712195676) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 128655344124076) (lf 756691608480841758) (lf 128655344124076) (lf 128655344124076)) (node (lf 14430134419) (lf 9150611976940543574062) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485287) (lf 7305757407988951777294) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 86871083442310) (lf 3416479) (lf 86871083442310) (lf 86871083442310)) (node (lf 93696104730989123072213014) (lf 1144037460319125600) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 1112518859460280328) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 8781650059574266019860) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897477251082) (lf 1008913529518686238) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557187741) (lf 8412553052910864777244) (lf 106115557187741) (lf 106115557187741)) (node (lf 1585337444088922204) (lf 1153024867290767420) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138711704186634616894) (lf 9445795905419894161444) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2617548835) (lf 900827140743299136) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 8264925063722461151272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584129097) (lf 9445426594857286320136) (lf 7584129097) (lf 7584129097)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 15906218149) (lf 963862688898400296) (lf 15906218149) (lf 15906218149)) (node (lf 117112149942421) (lf 9298185939426093072448) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056881) (lf 9445624756539425865742) (lf 1056881) (lf 1056881))) (node (node (lf 7748434236364146507923) (lf 107213927612460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 8264852997332330070040) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 1112510063769780238) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833451) (lf 8707709964190497603610) (lf 8523833451) (lf 8523833451))) (node (node (lf 6241361947) (lf 1116999921246863400) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971869) (lf 8412724189696705167388) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 1071965574978715718) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841345) (lf 9445723861019995635772) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 95119098552483) (lf 1117002671837872200) (lf 95119098552483) (lf 95119098552483)) (node (lf 963880284776317062) (lf 8265042157312772997160) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941739) (lf 7305793433487435923464) (lf 1941739) (lf 1941739)) (lf 3195157)))) (node (node (node (node (lf 155655) (lf 3260709) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 1026943873429831776) (lf 11342766215) (lf 11342766215)) (node (lf 876623) (lf 9298194933431208296488) (lf 876623) (lf 876623)) (node (lf 139104396091627) (lf 9445804897225986129928) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 92919001391241) (lf 3309929) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369155862459154472) (lf 1116988374764159022) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14967038151) (lf 8855446079352376918102) (lf 14967038151) (lf 14967038151)) (node (lf 1859795) (lf 7305649324896429572116) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309074) (lf 954870333587488792) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11585104751533025091634) (lf 7379409283991684235292) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1135028616763703452) (lf 882803943590625306) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852565098911132447113276) (lf 9445732849527552720922) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6375596047) (lf 1008913530592428078) (lf 6375596047) (lf 6375596047)) (node (lf 12819325087) (lf 8264916051025648255006) (lf 12819325087) (lf 12819325087)) (node (lf 1099004218327990436) (lf 5682236760618164142088) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141304359002361) (lf 9445795923012080205892) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 101166412513416) (lf 1135039060579942512) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174882961) (lf 9298239971626505338924) (lf 16174882961) (lf 16174882961)) (node (lf 69826438324327) (lf 8707556835206096961550) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10470162564) (lf 3506547) (lf 10470162564) (lf 10470162564)) (node (lf 93091568007182266614972436) (lf 1008916277358231624) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852233) (lf 806234502379896840) (lf 16711852233) (lf 16711852233)) (node (lf 16712114405) (lf 8781532965983954173972) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910025) (lf 1080971123422527516) (lf 1677910025) (lf 1677910025)) (node (lf 68723570860085) (lf 8412471988117571960860) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 1153019921904435236) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664395965) (lf 8191246171619522560036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509813785) (lf 1116999922052169780) (lf 6509813785) (lf 6509813785)) (node (lf 140750441922744) (lf 8855464062964560855070) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076870067985174806694) (lf 8191020976244990836744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303956250849) (lf 9445795936206219739228) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 4094009381) (lf 864777999537930270) (lf 4094009381) (lf 4094009381)) (node (lf 51132995625029) (lf 8486367063997741006900) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144046262788374702) (lf 8781496933888400261134) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9731956873) (lf 3383707) (lf 9731956873) (lf 9731956873)) (node (lf 1515671) (lf 1117024658647875696) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 806225706689396750) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 9445804903823055896596) (lf 2023655) (lf 2023655))) (node (node (lf 120407194837147) (lf 1135014319085289502) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021045) (lf 9298023790048298139676) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843423) (lf 1112497972765573188) (lf 1843423) (lf 1843423)) (node (lf 141304358985951) (lf 8191237177614407335996) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1859747) (lf 1026927930309902400) (lf 1859747) (lf 1859747)) (node (lf 1026937276696404162) (lf 8412526037910170271784) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778593321) (lf 8117306057544056471560) (lf 6778593321) (lf 6778593321)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 1080956279210246184) (lf 7449468943) (lf 7449468943)) (node (lf 16443416773) (lf 9298276011418640646208) (lf 16443416773) (lf 16443416773)) (node (lf 17248952557) (lf 9445723835731228196878) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801155093) (lf 107215269789760) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543145) (lf 7379454317788934766616) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861204) (lf 1112518859862933518) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599003) (lf 8117450182627737239578) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241361941) (lf 878297596391964716) (lf 6241361941) (lf 6241361941)) (node (lf 9298010295745849426076) (lf 8855464061865049227292) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6778806341) (lf 1112511168515915868) (lf 6778806341) (lf 6778806341)) (node (lf 70927023743073) (lf 8781713131959281877052) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 125905692598437) (lf 1144024269602144328) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 9150485872852442087464) (lf 1646665) (lf 1646665)) (node (lf 1925347) (lf 8781532959386884407304) (lf 1925347) (lf 1925347)) (lf 3408153)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 1135030264486920288) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 9298275998224501112872) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 7231790287708884205582) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 434227) (lf 1026919680751468596) (lf 434227) (lf 434227)) (node (lf 15101255893) (lf 9298240000213807661152) (lf 15101255893) (lf 15101255893)) (node (lf 2007157) (lf 8781388850795878055956) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 1080971123154092056) (lf 2080579607) (lf 2080579607)) (node (lf 16845873339) (lf 8855148809891132719132) (lf 16845873339) (lf 16845873339)) (node (lf 53332690001951) (lf 1071955127940530202) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768189) (lf 7305757420083579682852) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365592731) (lf 1080971124630487086) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 7379562407478526738462) (lf 17114325151) (lf 17114325151)) (node (lf 7449927779) (lf 7305550239107557474312) (lf 7449927779) (lf 7449927779)) (node (lf 141304358969585) (lf 8781641079862801956934) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1409359877) (lf 1409359877)) (node (lf 15772016813) (lf 1144052856904466556) (lf 15772016813) (lf 15772016813)) (node (lf 16107765904) (lf 9298023799943902789678) (lf 16107765904) (lf 16107765904)) (node (lf 110621361578709332567638062) (lf 7231862345302922264590) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 1117002668415320136) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101141145) (lf 1112496869227397128) (lf 15101141145) (lf 15101141145)) (node (lf 16980549845) (lf 8707754996888236507156) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893321) (lf 878294296917508126) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 9297915703657241051164) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621479582) (lf 891816092325429308) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445872513900345000124) (lf 8191345250811324891172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6510092317) (lf 900827140340645946) (lf 6510092317) (lf 6510092317)) (node (lf 581699) (lf 6641602578033813061672) (lf 581699) (lf 581699)) (node (lf 6913040425) (lf 6051225685288554807304) (lf 6913040425) (lf 6913040425)) (node (lf 9482770506747171700960) (lf 9445804944504986124382) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 12684992677) (lf 1026907586123563038) (lf 12684992677) (lf 12684992677)) (node (lf 12544308438262509879316) (lf 9371846811632964010042) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084202605) (lf 8191237152325639897102) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 1144050654458658936) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 1112479277443743758) (lf 14832853147) (lf 14832853147)) (node (lf 17249018101) (lf 8117306067439661121562) (lf 17249018101) (lf 17249018101))) (node (node (lf 837756402579759250) (lf 878307491728326696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557138605) (lf 9371846795140289593372) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821469) (lf 1112511166905303108) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106302) (lf 8117459208518689669180) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894308389) (lf 1135014321366990912) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 8412553059507934543912) (lf 1630279) (lf 1630279)) (node (lf 8120770601) (lf 9445471630853560107016) (lf 8120770601) (lf 8120770601)) (lf 3326217))) (node (node (node (lf 9740061028098481635332) (lf 3244381) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040583343) (lf 864785696119324716) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206549) (lf 9371909869724328706120) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 8781713106670514438158) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840616371656237074) (lf 123158389719136) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639513) (lf 9150341748868272947224) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441811996) (lf 1153057303823384590) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816699) (lf 9445615755937240875034) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914386186389) (lf 900827139401121836) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523358271) (lf 9150620974244193681436) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 1112519964609069148) (lf 6778560549) (lf 6778560549)) (node (lf 70926889590881) (lf 8191246189211708604484) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6641602578041397330052) (lf 1035944475614822484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899512329) (lf 8412724196293774934056) (lf 4899512329) (lf 4899512329)) (node (lf 59930565189677) (lf 8707754990291166740488) (lf 59930565189677) (lf 59930565189677)) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 1117018065000661092) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 8486285994806401679404) (lf 6375989319) (lf 6375989319)) (node (lf 1080994218402152620) (lf 8707529813608332689422) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7379454317793767399556) (lf 3162479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1532083) (lf 1135009370343440442) (lf 1532083) (lf 1532083)) (node (lf 16711950551) (lf 9150666050922397696102) (lf 16711950551) (lf 16711950551)) (node (lf 8121131061) (lf 8191201126827155750932) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893319) (lf 878288799225069596) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 6420223628153316507676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 1112496871106445348) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719085) (lf 9445579732637779984420) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999886538786652302) (lf 878304193998700596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575997) (lf 8855301933377975222302) (lf 8657575997) (lf 8657575997)) (node (lf 6912794663) (lf 8781289765007005958152) (lf 6912794663) (lf 6912794663)) (node (lf 141304358904001) (lf 9445732873716808532038) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630683653) (lf 3326269) (lf 4630683653) (lf 4630683653)) (node (lf 12550791331) (lf 756690508969213980) (lf 12550791331) (lf 12550791331)) (node (lf 14430150867) (lf 9371846805035894243374) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 8707601871202370748430) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961593105864873598986) (lf 3187075) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9002857885867424759956) (lf 1144031962760986710) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008923978503880856) (lf 1112510063367127048) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443416757) (lf 8707854076080038838292) (lf 16443416757) (lf 16443416757))) (node (node (lf 828746454143238280) (lf 900827138461597726) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570810909) (lf 8264925057125391384604) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329693) (lf 1112518862949941308) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 8707863092075386617892) (lf 2089087) (lf 2089087))) (node (node (lf 1297089473536049180) (lf 1035935129162006586) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1859779) (lf 8412490009113151242280) (lf 1859779) (lf 1859779)) (node (lf 8121016393) (lf 8117261021547782684680) (lf 8121016393) (lf 8121016393)) (lf 9482770504547611443392))) (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 810740301567524904) (lf 15906349229) (lf 15906349229)) (node (lf 14295916741) (lf 9298059838636526469184) (lf 14295916741) (lf 14295916741)) (node (lf 8657969263) (lf 8117459183229922230286) (lf 8657969263) (lf 8657969263))) (node (node (lf 10403094675) (lf 107212988088350) (lf 10403094675) (lf 10403094675)) (node (lf 1368215) (lf 7084252369413516525592) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 1112496869630050318) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 9445471640749164757018) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952621714) (lf 1008913530189774888) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139101174472877) (lf 8265105201110486532124) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181475939) (lf 1112519962998456388) (lf 7181475939) (lf 7181475939)) (node (lf 2105473) (lf 9445624781828193304636) (lf 2105473) (lf 2105473))) (node (node (lf 88255274378863047984037892) (lf 1008916280780783688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 8412580081105698816040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 8191201120230085984264) (lf 7449976939) (lf 7449976939)) (lf 3260687))) (node (node (node (lf 9740205152083657170950) (lf 3162463) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4362461229) (lf 1026915282704957484) (lf 4362461229) (lf 4362461229)) (node (lf 52232641470535) (lf 9150611991234194735176) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 7231817312605183361044) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190675) (lf 136352529252472) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622837) (lf 8264925054926368129048) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766813) (lf 1112496870032703508) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889607261) (lf 8781541976481743814682) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 121508719730843) (lf 1116999921515298860) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228243487) (lf 6346436652957855711262) (lf 4228243487) (lf 4228243487)) (node (lf 125909316706469) (lf 1112519964743286878) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889394241) (lf 8191345268403510935620) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526040113556504708) (lf 1144030866671910996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646791) (lf 9371954888128416448552) (lf 1646791) (lf 1646791)) (node (lf 68727060930605) (lf 8707854069482969071624) (lf 68727060930605) (lf 68727060930605)) (lf 3211553))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 6912598055) (lf 1117010368419266646) (lf 6912598055) (lf 6912598055)) (node (lf 13490495625) (lf 9371972902526925963304) (lf 13490495625) (lf 13490495625)) (node (lf 13429788191944845590572) (lf 9445732839631948070920) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 110512261111943) (lf 3342687) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583834157) (lf 900815592649981998) (lf 7583834157) (lf 7583834157)) (node (lf 12618104422856248573974) (lf 9371981927318366765128) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056419) (lf 9445426601454356086804) (lf 2056419) (lf 2056419))) (node (node (lf 117110136348821) (lf 878300893584719896) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622825) (lf 6198817663272125448220) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520916) (lf 1062947928283119636) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419772) (lf 9445723842328297963546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1302559) (lf 900827139535339566) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8855193846986918133790) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260036) (lf 1153052358504087662) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 116061638510497148122693696) (lf 8781650085962545086532) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 828755251310133384) (lf 1135033563021803622) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731087) (lf 9298023798844391161900) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574823) (lf 7231817309306648477710) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11611119761) (lf 3309935) (lf 11611119761) (lf 11611119761)) (node (lf 33538661720085) (lf 1116998270368809024) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101239497) (lf 806222407751811080) (lf 15101239497) (lf 15101239497)) (node (lf 7852564533) (lf 8117450179329202356244) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429708439) (lf 954870333855924252) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311931) (lf 7822176177757792567324) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 1112511164757819428) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224522429) (lf 8781532974780047196196) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4362330141) (lf 1026927929504596020) (lf 4362330141) (lf 4362330141)) (node (lf 1153027620231151800) (lf 8486511167091189219358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720846502) (lf 7231790284410349322248) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304224686305) (lf 8781650099156684619868) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 128655344107682) (lf 774706006990356510) (lf 128655344107682) (lf 128655344107682)) (node (lf 14698569875) (lf 9150620984139798331438) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485231) (lf 8117414147233648443406) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95667176464518) (lf 3441021) (lf 95667176464518) (lf 95667176464518)) (node (lf 1515699) (lf 1080990364070707302) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 1071955126732570632) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 9445732846229017837588) (lf 974935) (lf 974935))) (node (node (lf 85232590957988797898440714) (lf 1026927928028200990) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139101174472891) (lf 7379562406379015110684) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321437) (lf 1153057306910392380) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711701987074490430) (lf 9445804912619148918820) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1351843) (lf 954870336271843392) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 8412499016312405999656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584129065) (lf 6936714436824497684488) (lf 7584129065) (lf 7584129065)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 15906349229) (lf 1008898685172187176) (lf 15906349229) (lf 15906349229)) (node (lf 14832804037) (lf 9150666030031676768320) (lf 14832804037) (lf 14832804037)) (node (lf 141303419363565) (lf 8191345238716696985614) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 107214061830190) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 8486213926217247342616) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 999897533097164814) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523833403) (lf 8781496940485470027802) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537051025429) (lf 1135014319756378152) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905906333) (lf 8855446047466539712540) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 1153030368271532102) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808625) (lf 8707863105269526151228) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 99517413499043) (lf 1135017070347386952) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035937878814244998) (lf 8412616109902717845544) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943843) (lf 8117450172732132589576) (lf 16040943843) (lf 16040943843)) (lf 3227925)))) (node (node (node (node (lf 286727) (lf 3309861) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 1035951072684589152) (lf 15503532199) (lf 15503532199)) (node (lf 647179) (lf 9150666016837537234984) (lf 647179) (lf 647179)) (node (lf 130307900350637) (lf 5682263785514463297550) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 110511187435657) (lf 3342697) (lf 110511187435657) (lf 110511187435657)) (node (lf 1369155863667130412) (lf 1144009972528431150) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14967038103) (lf 9371954913417183887446) (lf 14967038103) (lf 14967038103)) (node (lf 1859763) (lf 8117306064141126238228) (lf 1859763) (lf 1859763))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550665754) (lf 7895918118056491204636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 891811142845382682) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792886373586534460) (lf 8781713113267584204826) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52228882915343) (lf 1026927929101942830) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 8412490003615593103390) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 6051171642093026263048) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304359002353) (lf 9445804930211334963268) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 101166412497032) (lf 1144046259834699888) (lf 101166412497032) (lf 101166412497032)) (node (lf 16175079569) (lf 7084360467899201519662) (lf 16175079569) (lf 16175079569)) (node (lf 69826438291503) (lf 8781343811501069385742) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11543904388) (lf 3539315) (lf 11543904388) (lf 11543904388)) (node (lf 101716973625493) (lf 1026930675867746376) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295834777) (lf 1112479277041090568) (lf 14295834777) (lf 14295834777)) (node (lf 16712114389) (lf 9445615752638705991700) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677893641) (lf 1116999920441557020) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860077) (lf 8486258964412544385052) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 1153057305299779620) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104127525053) (lf 8707755005684329529380) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6510092319) (lf 1135014320561684532) (lf 6510092319) (lf 6510092319)) (node (lf 140750441906360) (lf 9298185920734395400222) (lf 140750441906360) (lf 140750441906360)) (node (lf 7584145509) (lf 8707529810309797806088) (lf 7584145509) (lf 7584145509)) (node (lf 141303956250817) (lf 9445804943405474496604) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 900806796556959774) (lf 7315234853) (lf 7315234853)) (node (lf 64327672045637) (lf 9371810779537410097204) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144045712696983726) (lf 9445579720543152078862) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1187983) (lf 3408255) (lf 1187983) (lf 1187983)) (node (lf 2023609) (lf 1135039057157390448) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 1112470481350590478) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 6936714446720102334490) (lf 2023639) (lf 2023639))) (node (node (lf 102814874558611) (lf 1144021518340046878) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399599773) (lf 8412616103305648078876) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821471) (lf 990899676335603763) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887647) (lf 8707746011679214305340) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 1035935129564659776) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 8855247895680004816936) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121098313) (lf 8191093033839028895752) (lf 8121098313) (lf 8121098313)) (lf 3227913))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 1116985076229275688) (lf 11745419407) (lf 11745419407)) (node (lf 14295802005) (lf 9372062987713613070400) (lf 14295802005) (lf 14295802005)) (node (lf 140753663541484) (lf 8707863079980758712334) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46732801187861) (lf 109964250185800) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543129) (lf 8264898033328603856920) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 1071955127135223822) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980598971) (lf 8191237158922709663770) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241624093) (lf 878300894926897196) (lf 6241624093) (lf 6241624093)) (node (lf 4362592315) (lf 9150611967044938924060) (lf 4362592315) (lf 4362592315)) (node (lf 7852630117) (lf 1062970470351863900) (lf 7852630117) (lf 7852630117)) (node (lf 70927023743041) (lf 9445795918614033694780) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125906229469349) (lf 963886881576763476) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 9298059825442386935848) (lf 4899528773) (lf 4899528773)) (node (lf 2056427) (lf 9445615746041636225032) (lf 2056427) (lf 2056427)) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 1144037463741677664) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 9372080988917983051816) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 7305577264003856629774) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7379454313395251101828) (lf 3260781) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 483379) (lf 1135006071808557108) (lf 483379) (lf 483379)) (node (lf 14430150857) (lf 9372026976508780085344) (lf 14430150857) (lf 14430150857)) (node (lf 8389599349) (lf 9445471637450629873684) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393243) (lf 9150296715071022415900) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 1112519960179884058) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180253) (lf 8117414159328276348964) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218043535) (lf 1116999921649516590) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 7822284265248361283614) (lf 1581121) (lf 1581121)) (node (lf 6913024071) (lf 8117206978352254140424) (lf 6913024071) (lf 6913024071)) (node (lf 141304358969569) (lf 9445723866517553774662) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2483101701) (lf 3178813) (lf 2483101701) (lf 2483101701)) (node (lf 12550774947) (lf 756688309945958424) (lf 12550774947) (lf 12550774947)) (node (lf 16107962512) (lf 8412616113201252728878) (lf 16107962512) (lf 16107962512)) (node (lf 110621361578709332299202606) (lf 7305649321597894688782) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9961448981879698046982) (lf 3424633) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 1135017066924834888) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950489) (lf 891811141637423112) (lf 16711950489) (lf 16711950489)) (node (lf 16980549813) (lf 8781541973183208931348) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268876937) (lf 783713201077731358) (lf 10268876937) (lf 10268876937)) (node (lf 35738221912093) (lf 9371702679952213475356) (lf 35738221912093) (lf 35738221912093)) (node (lf 1144037465621446814) (lf 999902483382517820) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513899808129212) (lf 8707854084876131860516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6510092313) (lf 954870335869190202) (lf 6510092313) (lf 6510092313)) (node (lf 1614019) (lf 7084324435803647606824) (lf 1614019) (lf 1614019)) (node (lf 8121098343) (lf 6936669400828223897608) (lf 8121098343) (lf 8121098343)) (node (lf 9482770506747171700928) (lf 9445804952201567518828) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 1006706695) (lf 1006706695)) (node (lf 1417381) (lf 1080950781652107294) (lf 1417381) (lf 1417381)) (node (lf 12544308434414017740820) (lf 8265042170506912530496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584211053) (lf 8707745986390446866446) (lf 7584211053) (lf 7584211053))) (node (node (lf 1812111379) (lf 3309953) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 1144052853481914492) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 846775145766289422) (lf 14967070931) (lf 14967070931)) (node (lf 16712114361) (lf 8191093043734633545754) (lf 16712114361) (lf 16712114361))) (node (node (lf 981871590655615122) (lf 900827139132686376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557138589) (lf 8412670146501176623132) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821469) (lf 1062957276212330564) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099733975230) (lf 8191246184813662093372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894341157) (lf 1144021520621748288) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 9297996775047603634216) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160192310947151912) (lf 7231970428395444469768) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3162383))) (node (node (node (lf 9740205143286557491204) (lf 3277149) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452239) (lf 900814493138354220) (lf 16040452239) (lf 16040452239)) (node (lf 134704470204565) (lf 9371954905720602493000) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023669) (lf 9445795893325266255886) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840616371454885892) (lf 125357412974692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 9371702677753190219800) (lf 12953526453) (lf 12953526453)) (node (lf 123709890978005) (lf 806234503185203220) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846119099) (lf 8117459189826991996954) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 1026927928967725100) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341807) (lf 9150666010240467468316) (lf 4228341807) (lf 4228341807)) (node (lf 59930162274341) (lf 1062971569863491678) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590849) (lf 8707755023276515573828) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8412526040113757855906) (lf 1080980471888609364) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512069) (lf 8486511172588747358248) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478765) (lf 8781541966586139164680) (lf 68726792478765) (lf 68726792478765)) (lf 3293467)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 1135032463510175844) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 9150368781461153497132) (lf 7449731143) (lf 7449731143)) (node (lf 1135039063399415980) (lf 8781316789903305113614) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 122891) (lf 3211631) (lf 122891) (lf 122891)) (node (lf 1466531) (lf 900825488254632000) (lf 1466531) (lf 1466531)) (node (lf 15101255833) (lf 9298276037806919712880) (lf 15101255833) (lf 15101255833)) (node (lf 8389566565) (lf 8707709960891962720276) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429659287) (lf 878300893853155356) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 6641584557038233780252) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 891811143516471332) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719069) (lf 7305793448880598712356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581552459926) (lf 878307492533633076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575997) (lf 8265042151815214858270) (lf 8657575997) (lf 8657575997)) (node (lf 131407143526599) (lf 9445372551661757775880) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358772929) (lf 8781713137456840015942) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 15772115119) (lf 1026906486611935260) (lf 15772115119) (lf 15772115119)) (node (lf 14698586323) (lf 8855446057362144362542) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735783) (lf 8781388847497343172622) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96216999387271) (lf 3219847) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 1035951069262037088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867253227672) (lf 999897532694511624) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9298276040562678857908) (lf 8781641052375011262484) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269787) (lf 954870333990141982) (lf 1269787) (lf 1269787)) (node (lf 95509714830349899516968988) (lf 7084360458003596869660) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510338141) (lf 1071960077420576828) (lf 6510338141) (lf 6510338141)) (node (lf 70927023726687) (lf 8781650068370359042084) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1297089473536049176) (lf 1080971125435793466) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1613893) (lf 8855211866882985787432) (lf 1613893) (lf 1613893)) (node (lf 8121016361) (lf 8191047997842755108872) (lf 8121016361) (lf 8121016361)) (lf 9482761497348356702400))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 1941677) (lf 837761899331797032) (lf 1941677) (lf 1941677)) (node (lf 14295916693) (lf 9371846814931498893376) (lf 14295916693) (lf 14295916693)) (node (lf 8657969261) (lf 8191246159524894654478) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161191059) (lf 92368640737291) (lf 14161191059) (lf 14161191059)) (node (lf 2023591) (lf 8264843990133075312664) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 891811142040076302) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 7231970438291049119770) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 1026927928699289640) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 8412679153700431380508) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 1153029268759904324) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 8191345264005464424508) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414891845003001860) (lf 1026930679290298440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768159698950) (lf 8855301938875533361192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 8707709954294892953608) (lf 16040960235) (lf 16040960235)) (lf 3293455))) (node (node (node (lf 9740205152083657170948) (lf 3211615) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7583686701) (lf 1080958478233501740) (lf 7583686701) (lf 7583686701)) (node (lf 52232641372183) (lf 9298185943824139583560) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 8117261028144852451348) (lf 2007219) (lf 2007219))) (node (node (lf 99516339658901) (lf 138551552508028) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526441) (lf 7084360455804573614104) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 891811142442729492) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492573) (lf 9445624763136495632410) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12684861589) (lf 1135014320024813612) (lf 12684861589) (lf 12684861589)) (node (lf 8523341871) (lf 7084306415907579953182) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079493) (lf 1153043562411065438) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926621089889) (lf 8707854102468317904964) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 8412526040113757855876) (lf 1008923977362178134) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512009) (lf 8486529186987256873000) (lf 13490512009) (lf 13490512009)) (node (lf 68726792429613) (lf 8781641045777941495816) (lf 68726792429613) (lf 68726792429613)) (lf 3244321))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 1135024766928781398) (lf 11342766243) (lf 11342766243)) (node (lf 1646729) (lf 8855473075661373751336) (lf 1646729) (lf 1646729)) (node (lf 13429788193594314358828) (lf 8781713103371979554824) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583834153) (lf 1008901983707070510) (lf 7583834153) (lf 7583834153)) (node (lf 14967038163) (lf 9150666034429723279432) (lf 14967038163) (lf 14967038163)) (node (lf 2056403) (lf 6936714443421567451156) (lf 2056403) (lf 2056403))) (node (node (lf 6641530511650192507012) (lf 878307490654584856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622809) (lf 6641539521041959993372) (lf 16711622809) (lf 16711622809)) (node (lf 1008927827197329564) (lf 1071955127537877012) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658288700) (lf 8707863086577828479002) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2080595983) (lf 954870335063883822) (lf 2080595983) (lf 2080595983)) (node (lf 17114341567) (lf 6420241643651337650206) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260004) (lf 1153057310265835630) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 116061638510494949099438144) (lf 9445732872617296904260) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 101166412513444) (lf 1144040762276560998) (lf 101166412513444) (lf 101166412513444)) (node (lf 16175079625) (lf 8486403088396713525292) (lf 16175079625) (lf 16175079625)) (node (lf 62129856897071) (lf 8117261024846317568014) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11611119749) (lf 3359091) (lf 11611119749) (lf 11611119749)) (node (lf 93091568025198314593337380) (lf 1135012668878323776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950549) (lf 1112467182413004808) (lf 16711950549) (lf 16711950549)) (node (lf 7852433461) (lf 8191237155624174780436) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 7895963154052764991516) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862815) (lf 1062947929356861476) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527069) (lf 9445615761434799013924) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509813789) (lf 1035935128759353396) (lf 6509813789) (lf 6509813789)) (node (lf 1153027620231151800) (lf 8855446048566051340318) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108012517094375590) (lf 7305577260705321746440) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304224686273) (lf 9445732885811436437596) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1220741) (lf 3260741) (lf 1220741) (lf 1220741)) (node (lf 128655344124066) (lf 783713206245113886) (lf 128655344124066) (lf 128655344124066)) (node (lf 8043744303020015894674) (lf 7822284277342989189172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144046262788374758) (lf 8191201123528620867598) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95668115996815) (lf 3539325) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564857) (lf 1135033559599251558) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 1112519958971924488) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 8781713109969049321492) (lf 2040055) (lf 2040055))) (node (node (lf 87421711769747) (lf 1080971123556745246) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399665325) (lf 7822284264148849655836) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101321437) (lf 891820483057057843) (lf 15101321437) (lf 15101321437)) (node (lf 115457101795695841518534718) (lf 7305793462074738245692) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15235063971) (lf 963877535526600768) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 6862999535715749363752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121000009) (lf 7231862342004387381256) (lf 8121000009) (lf 8121000009)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1026913083681701928) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 9298239982621621616704) (lf 16443482325) (lf 16443482325)) (node (lf 16175194349) (lf 8707854072781503954958) (lf 16175194349) (lf 16175194349))) (node (node (lf 29139004497941) (lf 107214464483380) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 8855148807692109463576) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 1112511163281424398) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114833147) (lf 9445579727140221845530) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129237069845) (lf 1144021519011135528) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401697964) (lf 9150593952646429409308) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 1153057307581481030) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808609) (lf 8781650081564498575420) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 99517413531813) (lf 1144024264971190283) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 8486403086197690269736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846282987) (lf 8191237149027105013768) (lf 16846282987) (lf 16846282987)) (lf 3277077)))) (node (node (node (node (lf 548871) (lf 3326245) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 1080987068958376032) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 9298239969427482083368) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 6051198666989325418510) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110512261177481) (lf 3178861) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369155863667130408) (lf 837768496401563700) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14430036119) (lf 8855464099248444571744) (lf 14430036119) (lf 14430036119)) (node (lf 1728691) (lf 8191093040436098662420) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957683957892) (lf 1026927927625547800) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819341499) (lf 8264852999531353325596) (lf 12819341499) (lf 12819341499)) (node (lf 1826911) (lf 999897533902471194) (lf 1826911) (lf 1826911)) (node (lf 141304224768237) (lf 9445804907121590779930) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 87421577519247) (lf 1035935128356700206) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 8264925058224903012382) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820014244) (lf 6936615357632695353352) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141304359002337) (lf 8191345269503022563398) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 873787397950718084) (lf 3391803) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745468579) (lf 1135043458626453624) (lf 11745468579) (lf 11745468579)) (node (lf 16107962568) (lf 7084387489496965791790) (lf 16107962568) (lf 16107962568)) (node (lf 110621361578709332567834702) (lf 9445426598155821203470) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11544002704) (lf 3252619) (lf 11544002704) (lf 11544002704)) (node (lf 103915996881045) (lf 1035937875122503752) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711852185) (lf 846775145363636232) (lf 16711852185) (lf 16711852185)) (node (lf 16712114357) (lf 8117459186528457113620) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330428896601853558792) (lf 1135014318951071772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738221977645) (lf 8855193845887406506012) (lf 35738221977645) (lf 35738221977645)) (node (lf 1144037465621479638) (lf 882808893070671932) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872513900345131228) (lf 8781541981979301953572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362313753) (lf 1144021519816441908) (lf 4362313753) (lf 4362313753)) (node (lf 1597507) (lf 8855473070163815612446) (lf 1597507) (lf 1597507)) (node (lf 8121016421) (lf 8781316786604770230280) (lf 8121016421) (lf 8121016421)) (node (lf 141303956119745) (lf 8781713150650979549278) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 7315365933) (lf 963857191340261406) (lf 7315365933) (lf 7315365933)) (node (lf 51132995510293) (lf 9371846808334429126708) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974385) (lf 7305793436785970806798) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 3441023) (lf 9731956873) (lf 9731956873)) (node (lf 1564851) (lf 1144046256412147824) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 806229005224329230) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 7231862351899992031258) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 878296496611885096) (lf 120409073885339) (lf 120409073885339)) (node (lf 139100906021037) (lf 8486403079600620503068) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821471) (lf 990899682174271556) (lf 17248821471) (lf 17248821471)) (node (lf 140203773386943) (lf 8781532987974186729532) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29140078370853) (lf 1080971125838446656) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 9297969753449839362088) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098281) (lf 8707601867903835865096) (lf 8121098281) (lf 8121098281)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 1134999474738790440) (lf 16040452263) (lf 16040452263)) (node (lf 16443416725) (lf 9372081002112122585152) (lf 16443416725) (lf 16443416725)) (node (lf 1007733) (lf 8781650056275731136526) (lf 1007733) (lf 1007733))) (node (node (lf 83417800140907063963435012) (lf 116561319952468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120705081) (lf 8486258962213521129496) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 1112519959374577678) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816747) (lf 8707745992987516633114) (lf 17114816747) (lf 17114816747))) (node (node (lf 51131384569877) (lf 878304193461829676) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592303) (lf 9298185919634883772444) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 1112518865097424988) (lf 7315693637) (lf 7315693637)) (node (lf 70927023611969) (lf 9445804925813288452156) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125905424130181) (lf 1008922877850550356) (lf 125905424130181) (lf 125905424130181)) (node (lf 40136939708425) (lf 9371846801737359360040) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8117459179931387346952) (lf 1941613) (lf 1941613)) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 15503515783) (lf 1035953271707844708) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 7379481350381815316524) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 8117234003248553295886) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379454317793297612932) (lf 3309933) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 417827) (lf 864793392700719162) (lf 417827) (lf 417827)) (node (lf 16711868629) (lf 9150621013826612281444) (lf 16711868629) (lf 16711868629)) (node (lf 8121131109) (lf 7231970434992514236436) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 5838725143) (lf 5838725143)) (node (lf 12819325083) (lf 9371657643955939688476) (lf 12819325083) (lf 12819325083)) (node (lf 69825364451359) (lf 846775147242684452) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180221) (lf 8191201135623248773156) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365592719) (lf 1135014320159031342) (lf 122608365592719) (lf 122608365592719)) (node (lf 532543) (lf 8265006123018195828766) (lf 532543) (lf 532543)) (node (lf 7449927751) (lf 8190993954647226564616) (lf 7449927751) (lf 7449927751)) (node (lf 141304358969537) (lf 8707863110767084290118) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630585349) (lf 3195197) (lf 4630585349) (lf 4630585349)) (node (lf 15772000419) (lf 774702708455473176) (lf 15772000419) (lf 15772000419)) (node (lf 131956429357200) (lf 8486403089496225153070) (lf 131956429357200) (lf 131956429357200)) (node (lf 132507192090855) (lf 8117306060842591354894) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9961593097067773902854) (lf 3449251) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 6936804533563976614036) (lf 1144024266179592264) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711753881) (lf 1112497968739041288) (lf 16711753881) (lf 16711753881)) (node (lf 16443547861) (lf 9445624759837960749076) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393365) (lf 878300893987373086) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311917) (lf 6641602571436743295004) (lf 68723839311917) (lf 68723839311917)) (node (lf 1144036915530088606) (lf 1112511166368432188) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9335178535360133824700) (lf 8781641061171104284708) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1297071879068287000) (lf 1008913531397734458) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1630403) (lf 7379472340983537303592) (lf 1630403) (lf 1630403)) (node (lf 7584145481) (lf 7231817306008113594376) (lf 7584145481) (lf 7584145481)) (lf 9482770506747171569856))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 1144001176435408926) (lf 15906218149) (lf 15906218149)) (node (lf 12544308438262509764628) (lf 8486403099391829803072) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8657969263) (lf 8781532962685419290638) (lf 8657969263) (lf 8657969263))) (node (node (lf 5570256915) (lf 107212585435160) (lf 5570256915) (lf 5570256915)) (node (lf 1564823) (lf 5829873772398985314328) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 1112492471583473678) (lf 16846151899) (lf 16846151899)) (node (lf 17249018041) (lf 8707601877799440515098) (lf 17249018041) (lf 17249018041))) (node (node (lf 981886983952629915) (lf 954870334661230632) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139101174472885) (lf 8855392004271011168284) (lf 139101174472885) (lf 139101174472885)) (node (lf 2105569) (lf 1071964470836232243) (lf 2105569) (lf 2105569)) (node (lf 9445881518900173848766) (lf 8707755018878469062716) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88253503491431971867082756) (lf 954873085252239432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 7379562412976084877352) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605658472488) (lf 7305757404690416893960) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3211535))) (node (node (node (lf 9740205152082650513412) (lf 3293533) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664227982) (lf 954857688666898476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 8486529204579442917448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056437) (lf 6051225691885624573972) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840616371656237060) (lf 126456924602470) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622761) (lf 6641602569237720039448) (lf 12416622761) (lf 12416622761)) (node (lf 123709890977949) (lf 1112492471986126868) (lf 123709890977949) (lf 123709890977949)) (node (lf 9372081034554964132026) (lf 8191246166121964421146) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12684861595) (lf 1035935128222482476) (lf 12684861595) (lf 12684861595)) (node (lf 4228341791) (lf 9298239962830412316700) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681093) (lf 1112518865231642718) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889525345) (lf 8781541999571487998020) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 8412490009117514285188) (lf 1117009268907638868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 8855446054063609479208) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930661) (lf 9445624753240890982408) (lf 68727060930661) (lf 68727060930661)) (lf 3326235)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 335909) (lf 1144039662764933220) (lf 335909) (lf 335909)) (node (lf 5302181903) (lf 8412526040109193527340) (lf 5302181903) (lf 5302181903)) (node (lf 1135037413930598572) (lf 9445399576558056931342) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 1008911879311720512) (lf 1466515) (lf 1466515)) (node (lf 16711868617) (lf 9372063014101892137072) (lf 16711868617) (lf 16711868617)) (node (lf 8389566549) (lf 8781496937186935144468) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546515) (lf 878304192388087836) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026805) (lf 6862945485923151052828) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 990890335318802468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719037) (lf 8117450188125295378468) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999903581552459918) (lf 900827139937992756) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532537) (lf 8855337962174994251806) (lf 532537) (lf 532537)) (node (lf 127008828350631) (lf 5682263782215928414216) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304224751857) (lf 9445795924111591833670) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 102266259734690) (lf 1080949682140479516) (lf 102266259734690) (lf 102266259734690)) (node (lf 14295916691) (lf 8486529190285791756334) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 9445471634152094990350) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938927759) (lf 3375485) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 1117015862554853472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867253129368) (lf 1112511162878771208) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 991351) (lf 9445723839029763080212) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 963877533244899358) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557187765) (lf 8264952078723155656732) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838175) (lf 1153024867290284083) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747998) (lf 9445732855025110859812) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1297089473536032792) (lf 1116999922454822970) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 55531042054213) (lf 9371720700947792756776) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912811049) (lf 8707556831907562078216) (lf 6912811049) (lf 6912811049)) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 864783497096069160) (lf 12684992677) (lf 12684992677)) (node (lf 121510330785989) (lf 8265105220901695832128) (lf 121510330785989) (lf 121510330785989)) (node (lf 925805) (lf 8707754993589701623822) (lf 925805) (lf 925805))) (node (node (lf 10403111059) (lf 107213659177000) (lf 10403111059) (lf 10403111059)) (node (lf 2023575) (lf 8855139800492854706200) (lf 2023575) (lf 2023575)) (node (lf 9224371956933029675162) (lf 1112497969141694478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 8117414153830718210074) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378261) (lf 1035935127954047016) (lf 1946378261) (lf 1946378261)) (node (lf 103915996946589) (lf 9150548916650155622428) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772459235) (lf 1153057307447263300) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841393) (lf 8707854098070271393852) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88255274414894044026257412) (lf 1035937878545055816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 9298023796645367906344) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726115) (lf 8781496930589865377800) (lf 15906726115) (lf 15906726115)) (lf 3326223))) (node (node (node (lf 84122371432583) (lf 3277151) (lf 84122371432583) (lf 84122371432583)) (node (lf 4362461225) (lf 1116987275252531244) (lf 4362461225) (lf 4362461225)) (node (lf 12618104422856248672326) (lf 9371972920119112007752) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056439) (lf 8191048004439824875540) (lf 2056439) (lf 2056439))) (node (node (lf 117108525703317) (lf 139651064135806) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 7822284261949826400280) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928797) (lf 990890334245060628) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492541) (lf 8191345245313766752282) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14832345237) (lf 1144021519279570988) (lf 14832345237) (lf 14832345237)) (node (lf 8523341855) (lf 7379454321087469649950) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079461) (lf 1153057309192093790) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089857) (lf 8781641078763290329156) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1368103) (lf 1026938375871692886) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 8855464068462118993960) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314408036) (lf 9445723832432693313544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277089))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 1144031966183538774) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 9150620980841263448104) (lf 745551) (lf 745551)) (node (lf 132507057873125) (lf 9445795890026731372552) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369129474180087848) (lf 1035923581471342638) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14430134471) (lf 9372081006510169096264) (lf 14430134471) (lf 14430134471)) (node (lf 2056371) (lf 7231862348601457147924) (lf 2056371) (lf 2056371))) (node (node (lf 7822122132367603810436) (lf 900827138058944536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 7084261378811794538524) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 1112519959777230868) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 8781650062872800903194) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6375596059) (lf 1008901980485607470) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 7084324430306089467934) (lf 12819325103) (lf 12819325103)) (node (lf 1062975421309026468) (lf 5460875831733246869512) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 116061638501487749844697152) (lf 8781713136357328388164) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 92919873962120) (lf 1117024662070427760) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101141137) (lf 9371846803936382615596) (lf 15101141137) (lf 15101141137)) (node (lf 69826572574767) (lf 8191048001141289992206) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 94568470151300) (lf 3391859) (lf 94568470151300) (lf 94568470151300)) (node (lf 93091568025198314593337364) (lf 1144019868133081152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101239449) (lf 806225706286743560) (lf 15101239449) (lf 15101239449)) (node (lf 16980582645) (lf 8707745989688981749780) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 1026927927893983260) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 8264898035527627112476) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245099679) (lf 1071955128611618852) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 8117459195324550135844) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362330137) (lf 1080971125033140276) (lf 4362330137) (lf 4362330137)) (node (lf 140750441922748) (lf 9371954882630858309662) (lf 140750441922748) (lf 140750441922748)) (node (lf 1108016365720617126) (lf 8117233999950018412552) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304224555201) (lf 8781713149551467921500) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1351813) (lf 3293509) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 810734804009386014) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 8412580087702768582708) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 8707709957593427836942) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95668115988614) (lf 3359103) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515687) (lf 1144040758854008934) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 1153019920025387016) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 9445795896623801139220) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 1116999920575774750) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665309) (lf 8265006121918684200988) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490653) (lf 891820490371940420) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985967) (lf 8117450201319434911804) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 7084360464600666636328) (lf 125908377215173) (lf 125908377215173)) (node (lf 8120999977) (lf 7305649318299359805448) (lf 8120999977) (lf 8120999977)) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3408215) (lf 13355901063) (lf 13355901063)) (node (lf 4228243471) (lf 1035920282936459304) (lf 4228243471) (lf 4228243471)) (node (lf 14832803989) (lf 9372026958916594040896) (lf 14832803989) (lf 14832803989)) (node (lf 17248952559) (lf 8781641049076476379150) (lf 17248952559) (lf 17248952559))) (node (node (lf 46731190542357) (lf 107214867136570) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 9371657641756916432920) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 1062947927880466446) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 7305793443383040573466) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878293) (lf 783720897659125804) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808194401697948) (lf 9371954881531346681884) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 999920075568562268) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 9445732868219250393148) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 95119098552453) (lf 1144024264971190339) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575395639430) (lf 8855337967672552390696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958123) (lf 8707745983091911983112) (lf 1958123) (lf 1958123)) (lf 3375385)))) (node (node (node (node (lf 155659) (lf 3178801) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 1117015865977405536) (lf 15503515811) (lf 15503515811)) (node (lf 12175328519692063621130) (lf 9372026945722454507560) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091621) (lf 6936642382528994508814) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110512261243017) (lf 3195245) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369155863667114024) (lf 864790094165835828) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 9076798001593970114710) (lf 8855473106447699329120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 8707601874500905631764) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957885309060) (lf 1035935126880305176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107355) (lf 8412426952121298173980) (lf 12685107355) (lf 12685107355)) (node (lf 69825498701911) (lf 1062947928685772826) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768221) (lf 7231970443788607258660) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218076303) (lf 1080959575597277230) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 8855220868584682405918) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 7231763262812585050120) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 8707854103567829532742) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 12550791341) (lf 1144050657881211000) (lf 12550791341) (lf 12550791341)) (node (lf 15034024080) (lf 8265006131814288850990) (lf 15034024080) (lf 15034024080)) (node (lf 110620845065368920025317422) (lf 6936714440123032567822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11544002692) (lf 3375481) (lf 11544002692) (lf 11544002692)) (node (lf 134702859460773) (lf 1080973871396290632) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711950537) (lf 882803942382665736) (lf 16711950537) (lf 16711950537)) (node (lf 16980549861) (lf 8191246162823429537812) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 1144021518205829148) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977629) (lf 9150341751067296202780) (lf 35738221977629) (lf 35738221977629)) (node (lf 1008928926708973726) (lf 1112496872717058108) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445872513900345131196) (lf 9445624768634053771300) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509797401) (lf 878307492936286266) (lf 6509797401) (lf 6509797401)) (node (lf 565315) (lf 9372026940224896368670) (lf 565315) (lf 565315)) (node (lf 6913040457) (lf 9445399573259522048008) (lf 6913040457) (lf 6913040457)) (node (lf 141303419248833) (lf 9445795937305731367006) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 1008893187614048286) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509879364) (lf 8486511179185817124916) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584211053) (lf 8117450176030667472910) (lf 7584211053) (lf 7584211053))) (node (node (lf 1187977) (lf 3506559) (lf 1187977) (lf 1187977)) (node (lf 1466535) (lf 1135043455203901560) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 806234502782550030) (lf 16846135515) (lf 16846135515)) (node (lf 13872528070710259515448) (lf 7305649328194964455450) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120409073901723) (lf 878300894658461736) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021021) (lf 9150485866255372320796) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843421) (lf 999906881429028932) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106334) (lf 9445615774628938547260) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528357437477) (lf 1116999922857476160) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276495052932) (lf 7084387486198430908456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7583899689) (lf 8781388844198808289288) (lf 7583899689) (lf 7583899689)) (lf 3293449))) (node (node (node (lf 40134926082057) (lf 3195229) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226767) (lf 1144006673993547816) (lf 12819226767) (lf 12819226767)) (node (lf 121510330671253) (lf 9371900862525073948744) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007699) (lf 9445732842930482954254) (lf 1007699) (lf 1007699))) (node (node (lf 83418980732527781374738436) (lf 117660831580246) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639529) (lf 8855193843688383250456) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 1153019920428040206) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816731) (lf 8781532969282489057306) (lf 17114816731) (lf 17114816731))) (node (node (lf 10537361557) (lf 878307491996762156) (lf 10537361557) (lf 10537361557)) (node (lf 4362592287) (lf 8855473069064303984668) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 1071977669606621276) (lf 7315693605) (lf 7315693605)) (node (lf 70926889590897) (lf 8117459212916736180292) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 125906229502117) (lf 1026937276360065108) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 8412670153098246389800) (lf 4899528713) (lf 4899528713)) (node (lf 68726792478821) (lf 8191246156226359771144) (lf 68726792478821) (lf 68726792478821)) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1080989267981631588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15705260226) (lf 8264925065921484406828) (lf 15705260226) (lf 15705260226)) (node (lf 1135039063399416036) (lf 8191020979543525720078) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7379454317793767399558) (lf 3342701) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482931) (lf 1026922979286351930) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 9150666049822886068324) (lf 14430150809) (lf 14430150809)) (node (lf 8121131093) (lf 8117414150532183326740) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671562903) (lf 1144021517937393688) (lf 10671562903) (lf 10671562903)) (node (lf 16845856923) (lf 6346436651858344083484) (lf 16845856923) (lf 16845856923)) (node (lf 69825364418591) (lf 882803944261713956) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 8781496945983028166692) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 855771350710796430) (lf 1144021519413788718) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 532541) (lf 8412580075608140677150) (lf 532541) (lf 532541)) (node (lf 7449927719) (lf 8707502788712033533960) (lf 7449927719) (lf 7449927719)) (node (lf 141304358904033) (lf 8781650087062056714310) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 15772115117) (lf 864774701003046936) (lf 15772115117) (lf 15772115117)) (node (lf 5839167571) (lf 9150485876150976970798) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 8191093037137563779086) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105863866925062) (lf 3506553) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 1008923973939626070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867253227720) (lf 990890333439754248) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443547829) (lf 8191345242015231868948) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393353) (lf 878307491057238046) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810925) (lf 7084333436405832597532) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 1062952878165819452) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 9445723847825856102436) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1297089471254331416) (lf 1026927929907249210) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1728707) (lf 8264916056523206393896) (lf 1728707) (lf 1728707)) (node (lf 7584145449) (lf 7305604282303086018568) (lf 7584145449) (lf 7584145449)) (lf 9482770506746634698944))) (node (node (node (lf 4764852231) (lf 3244363) (lf 4764852231) (lf 4764852231)) (node (lf 1548461) (lf 774711504548495400) (lf 1548461) (lf 1548461)) (node (lf 14832804051) (lf 8855337980866691924032) (lf 14832804051) (lf 14832804051)) (node (lf 925807) (lf 9445615749340171108366) (lf 925807) (lf 925807))) (node (node (lf 10134659219) (lf 107212853870620) (lf 10134659219) (lf 10134659219)) (node (lf 2023615) (lf 6641530511643681980440) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 882803942785318926) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284664) (lf 8781388854094412939290) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983818403986) (lf 963877533915988008) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557073053) (lf 9150539909450900865052) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 1071964475467087940) (lf 6913040483) (lf 6913040483)) (node (lf 9408965512754617893054) (lf 8781541995173441486908) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044227608610) (lf 963880284506996808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98530627489893313900199942) (lf 8265006128515753967656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 8117414143935113560072) (lf 1925227) (lf 1925227)) (lf 3244303))) (node (node (node (lf 79791760605869319544422404) (lf 3342685) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154485289) (lf 1008900884195442732) (lf 3154485289) (lf 3154485289)) (node (lf 1761367) (lf 8855464086054305038408) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 6936669407425293664276) (lf 2007267) (lf 2007267))) (node (node (lf 86321931657363) (lf 131954482741360) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622745) (lf 8855211858086892765208) (lf 12416622745) (lf 12416622745)) (node (lf 121510733455517) (lf 882803943187972116) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 8707755000186771390490) (lf 2072701) (lf 2072701))) (node (node (lf 14832345243) (lf 1080971124496269356) (lf 14832345243) (lf 14832345243)) (node (lf 8523341883) (lf 9298275991627431346204) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 1071978769118249054) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525313) (lf 9445624786226239815748) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8412526037914533249156) (lf 1135023667417153620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 110514274869385) (lf 9298167911833444024360) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722662957) (lf 8191345235418162102280) (lf 62129722662957) (lf 62129722662957)) (lf 3178785)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 1080990367493259366) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 8265006130714777223212) (lf 7449862223) (lf 7449862223)) (node (lf 1135039063399366828) (lf 6051225688587089690638) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10537279621) (lf 3260783) (lf 10537279621) (lf 10537279621)) (node (lf 1482805) (lf 1026926277821235264) (lf 1482805) (lf 1482805)) (node (lf 14430052505) (lf 9372081028500401651824) (lf 14430052505) (lf 14430052505)) (node (lf 8389566517) (lf 9445579723841686962196) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 7084306414808068325404) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862875) (lf 1112510065246175268) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653533) (lf 8191237164420267802660) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552427150) (lf 954870335466537012) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1056833) (lf 9371846796239801221150) (lf 1056833) (lf 1056833)) (node (lf 131407143297191) (lf 6051198663690790535176) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751841) (lf 9445804931310846591046) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 128654538801314) (lf 1116978479159509020) (lf 128654538801314) (lf 128654538801314)) (node (lf 14698602707) (lf 8855464071760653877294) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735727) (lf 7231970431693979353102) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911367) (lf 3391869) (lf 96217938911367) (lf 96217938911367)) (node (lf 466967) (lf 1135030261064368224) (lf 466967) (lf 466967)) (node (lf 1117015867118911640) (lf 1062947927477813256) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1040503) (lf 8707863083279293595668) (lf 1040503) (lf 1040503))) (node (node (lf 85232590831888008332066826) (lf 1008893184392585246) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557187757) (lf 8412526031313100505116) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838173) (lf 1153024870713393212) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634747966) (lf 8781713118765142343716) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1335331) (lf 1144021520219095098) (lf 1335331) (lf 1335331)) (node (lf 11953868501719538221060) (lf 7084333443002902364200) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121098341) (lf 8781343808202534502408) (lf 8121098341) (lf 8121098341)) (lf 3227907))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 900812294115098664) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785941) (lf 9298167925027583557696) (lf 121510330785941) (lf 121510330785941)) (node (lf 8657969261) (lf 8781541969884674048014) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161240211) (lf 94567664025611) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 7084261376612771282968) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 990890333842407438) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8191201130125690634266) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878299) (lf 1080971124227833896) (lf 4093878299) (lf 4093878299)) (node (lf 139100905971885) (lf 9371909845535072895004) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 1062958375723958342) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841377) (lf 8781641074365243818044) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274414894044227608580) (lf 1080973874818842696) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1035945575462789314) (lf 9371810772940340330536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16846266603) (lf 9445579717244617195528) (lf 16846266603) (lf 16846266603)) (lf 3178773))) (node (node (node (lf 92918464454791) (lf 3293535) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362444841) (lf 1135001673762045996) (lf 4362444841) (lf 4362444841)) (node (lf 12618104422856248672278) (lf 8855473093253559795784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023635) (lf 8707556838504631844884) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190661) (lf 878287699444989976) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711688377) (lf 8265006119719660945432) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 1112510064172433428) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889361469) (lf 8707854079378573721626) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14832607389) (lf 878300895061114926) (lf 14832607389) (lf 14832607389)) (node (lf 12953575611) (lf 8264898036627138740254) (lf 12953575611) (lf 12953575611)) (node (lf 130307497435301) (lf 1071986465699643500) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926620958785) (lf 9445723865418042146884) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 3154452519) (lf 1035945575126450262) (lf 3154452519) (lf 3154452519)) (node (lf 1646789) (lf 9150611973642008690728) (lf 1646789) (lf 1646789)) (node (lf 13429734148749317144620) (lf 8707863076682223829000) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293473))))))
set_option maxRecDepth 524288 in
private def p37022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc8a2c53f09d9450e14c8318a28309cc2f3823ea27f0b241d0513d8dfa1c04734513b885e10c42a6866aa27343540da51378fd603bc45c87dea26b0e5c14551338bd61a3a898c237082d44be129912d8386090a895c5e70481205e41d8816a19f150c8675129844201c2893c2211fc544962f390b6a2471bfc890d0c11691447e022816f01b20432880c2730bce440288ec8a10f99446e29e8a9c98af315c21584251535315e550842718ad1f8607787c900f722ec3f0407980f6000403c511985aa0e823e5c7cb115a204a88bc05321991f8e45687e2a22b1fac45c883e90d322d44345113877217a420b510f8bd6443a888c059019a0302887c5e90d1d4436095840b221706d4884c7eb11721fda868c27321a1200641d8800a20f105c882c5e50bc61a3a881c397037144061228023018d21861d9804308060f323f4c7e910c143fe0938106a1fb0c1c12150fb89ae055287cc1c9048943de1838240a1eb19dc3418734a1e71a9c39a50d7808e435a878c3b90d1d43be2f390e6a1db088414650eb880a10ba874c4cb2195439e129902ca1cb070c11e4bd3838607c241ac811117620d25e6cbd3063a2f32871c2fd0741438629c84eca1170bec1d142ab8556042a205c40b080e422a86fc01b02ad43761299018a193011c0e190c8a1b7032c80c50d980b203340614837914220da86bc253015d435645087fca1a722ec43750d18bce1922867c4670a0943361108074a197179c20b50c984a607c2863c16b09d94316110828ea187179c12250c19846028c55250bf8d961b1c29a50bd8d961b1c2964f3f8ada15c479f50bb859e1a2c2d150458d8e1b54822488991120f02068c0d1020d42e6083835302151fc645087f0a16f070c122471d80860252388c7110e3a1a3a85ac6d5097942ce12890b1838607d2857c601215b225443a50ab853a0a6c01650a984360752853c22117cd4296061863d155d428e13980c2902b220440a446f809a11bc1e5489591022252850c4150a5d427e31b8416a0831b1c1c590408ea71b1c3a9509d869a1bac397509b860608a284cc29701f60bdc15c50978cce10ca3e9c7d311721f1a42ec85d081d417e45687ca918f417c46350958faa223e45d888ea1270e143cc83a886170a4c09e830aa1230b2416281969193232446346d78d8a0c0c36b508f8992062c09f508d85aa0ea2845c0d3027d42263ea884191762102843c2d9032d421642788ad0fad420e0998090903b22d440e508181d20a9a415c8c91055082e10585a4a0ff045421b8480a0fb0d8c30c507b8d8a1b5a81dc6c5207541e6244852ea0ef1014114507588ae1a3a839c6af0c1e1cb2838c383075141be3628303207541b63428730a0d70e3c323506985f6419e1c283a290cb04042824821a0be21923e1c7c310410a9e14882a6a0cb1b1c372874ea0c723044305061852e0d5417986b30571410e3649042a0bf2324457505d8c261cca459c8b51165416e3578730857b0a5c15e50598d8e0e143a85057903622c282ac391032d0676233810c8333066416a819ca0a722ec3fc50518d661cc2827c54f0a0941362a78502a097156c2c150498d8a1aa482182c70dad229636286ad05f21b5a3f4c8c10fd11f163e288a50ce1411e81987e6a08b0b1c16287510d06168a821c55b0b49206e460881aa0831bc43a948238f8a208c160503f80de368c1f58da49fab10dc7ea8fbca07b084c31e85a6a0771a9c36b50398dca1a3a81bc6b7057540d614c86c70de21a3a15bc297056d0aee14b82ba86e70dcc36f830985260c22819c8c910c940c63728750a05f1784816c1c3047d40ae0778bcf908a1f9645087e48e6f13440a942b5852e0ad2399c7370cea1cca5e3cb1f178e0c9c5e74c9d8d5e1cd464dc6830b09163635887348b0f1b2410785630b450eae2c386770b190e9e1d582c5074d318e6318c9b0ec23272814c0d902a5409e02480a8a04b1ad42c150238f360e143a95021860208a280fc0450151407624483e09113211c2e987c18f82222280dc2612033011c05550179122210e4568842a02b0bec114901385a60e8a241c6c309054046022817d0151403e02483cc87c70ed41f1500d809202aa115c20b0b4d089e11382c70455402e109855b0b453ee606080c301260244091838d06023ee27f1c3ef1fc505161da806501960f84016842f0152030c060811d028a0e34804c5230335401e32e9002a00b0ebc2b680350781400e2b685fea00322844394fff875e15cc01d83c09ffb00cc10f80749ff7178420b4ff98bb6105a7fbc1c90d1d3fd612d86189fe700ec1d783c103ba3fc6423880b9102202a7f7c4d30d1d3fb633285db0c313fae02b8fe984d202da7f3c4d7082d3f9601d821b07da3f8e02a80749fc300747efc25b015502de04d80b69fbb00ec10e857103b13f6e04980911fb30c041124fd785fa0ea27eac67110ce229e46088a6909722e44254fd38ca617fa7e8c2c1103223244114fcf825606da7e6c02b003a0f327e5c057016d3f2633284309f770e443728fba9f8f22e43e94fc58f8e3f0e45c87ea9f831fb445d87d4900f22b44034fbf89c21a743824885910e22127dec43708fd3eee36385250f1a1d4a7dcc6c904160b7a7dbc38b0de20c622d4c2130b51311e17382ed188d3ed610585a283cf123c08d84be83c3104c0f081e70059) (ReplayFast.packedGroup 6 0x49562638185236a04fa929d1051fcd494609a812f05bd493e92281b7249b43543ec524b80d20b7a922c421248949260c2840b0169491e06980eea48b062405a5243890a1112238c72508e21422920c5db1fcd48fe10f8fe2a47b014c039523b825601ca91cc5e71fcd48de11f8243040e48d61c38274a46714e42745231847e0074057522f84c2011c057522d84b602ba915c1c90ac948a617d8224a44f10840c580b8a44b0164851522388ce0422910c5df243f1774347521d8d6e0af290dc1c90b1148660f881f50afa0ae290bc3d904ca163c32352158bbe17748ec5213a2f21a3c2ef8416a4231714597520f84e60912906c85310f5482e1d98416a3a3106c8e85209890e1112903d197240b1f4c03851f9884247e2901c57f22c9462e8c582b8a4030f64087d0851f950426087801b021147ee2be857723f547fe26c868ea3fb09cc80751698e4a1c4c8bc91690d1d47ee8bc85070a0a1c4c83a51f9831602d28f5c3b3079a45cc8f58416a3ef0c0c11251f5889a03ba8f9c3eb23dd46fe02191bea3e31c7c30b51ef8ae20f028f6c44d077d47ae26a857523b147a617a82b8a3cf0bd435c82b8a3cb1bdc30b51e387161bc43ab4fbd88363ef28f0c55b0b45477e1138a56a32f108c8cb440f8fe2103a8eec22107e201d48c883bea3b7132442e87f5027d476622c84690d1d050e2638142a3af130c27551d18ae20fac8e851d5909620fa8e9c57107e20f028e8c3c10b2a20fc42583d8a39f0e1c8a151cd829a136426d8ff70485472e2bd861d0d620f3a8e4c61d238f1ac439851c590961f1a8d6d1ad2371470e022810ca33700e48cd51c1807215b48c951bf87ee46f602f8090a3771d2c29651b981a6059409f41218de60c6208ec11d024200b28dbcfc7016946d63f887d9016946ce069813ea3631bec8d7c65f0c0917ce3ea8841200917c622680390be617c42778873232546b688a9192a357008404851a98ade174a8d3c46b22e546968b991a38d6a16128d0c40322e543f602f802c8f7f12241ef401781a6131c04d87bf04ca02dc3ea87ed002e41fc0df90fc8f7f08fc12081bf060e1efc3f78142a33f46441e05199808e46628cec86d09d5466e2ff90172325466612980a6a32f014c7f448d1898e0502230c4610d1d20c641888d0a32b15e42c0868ea32711341e25147914618ba886c04300be0fdc049508f9f86131c09f8013104d41fe26380d302853ef62ca83d89f730f6431788a310a1234e02980b4918309a47e548bf831620f445dc009016922e62ec82690c6122d603280c0915b132c83c4889875e2222455c0591f7122a60ae910c83cf1b2c0f3489982d6451a443c6c320fd20f604e908e877f0ebc1df43c3875e0f0a1e2c3af07890f061d783c088fb1b0c23e447f8d8611fa41dc6c31f791b3e35e86ce89031b0c24047418d7e1d023a1c6bf0e851cf635f873c8e8b1afc3a2473f8d7e1cfa1edc3b107b5050e04e8142828302740a043d987620f6209fc09d027d02e604d80b8854b0a4415242a985220aa2059c09b016502d604d80b487af0ec41eb4831907a20c23dec8b50f7920e641d8838901b20ec40647f590761fd23eec83b0fb9214e45d8852802f22ec00b480591762012435c88710d5218e44388629103230445f482d918220b243cc88111a51efe45687be909f22b442748279172209a42dc8b91131216645c88788ce322ac3384857915219c2207c859081d215642b840e90a72154207482990b6103a413c853081d0b0641482c08f7b209c16040178f7a005a3dfc7bf002d461e1d783f10ada00d48c34fcb883a026c7e550bb80860f32105c6c9041540c63639030a07b1b2481e50698f3241a2811c6c72045402e364900a84571b24115500587e240121f3c3b507cd0f7e1da83de8e9f1b1c3a747578d8e1d5a3a8c6c70ea111161db84448eab1b1c3aa40e1853a038215cc2970571169636485a48b531b242d445a18d9216827dac6c91f69168e36485a28b4f1b242d343e5876a0f921f0c3b507c115961dc856487930ecc1e443cf87660f3a1e6c3b30799123e365848e8d031a0485d446f876611ba817c79d20dd403e12a902e91430ecc807489f913e21f6450887c8467009c1198156a32321043e45179899e45e28c7c55f0059228e44088a2a31b1cec31843cb80860ecc23184030795462e02581f4a3131bac12151878782461680b85fea30700f40544099888e02623e8c83b0fa1026623b81270971025e04b801901314606357872ea2ff0ecc231804f0795229e2a98432904b1c0427641fb858219c4453882483e707ec00e81f2a2fb0bcc17e8104a2f710ec26e5179899a1a3a3f5c7eb117244763fb81b8a1e71edc87987b88fdb22ec3f647fda23a1ff28bbc2fb074143e62f490f8a2eb13b4829c1bd10df414c437517387660f2a8b8c22100f145be0f48226a2db0e7c550516b873e1bec5525169876e105a8b3c549085945961d9804f0799458e7a386fb1e9d3ede14c8fb6a2c3271c4e98765139d21ce43988a11089457e84f852ca2bb0084060515b8dde1d4a8acc7010c01455e13782dea27f0e0c89f819ea2330bf488c8138a2ab088452e431985320e2418c50cd87d243324b4c94d12de09f44b4515389ae065a8a8c6ff1549453e3808aa4a29b4374113514b8a9a425a8a4caa7153a1d945515147880e)) (q (ReplayFast.packedGroup 6 0x4f2608a883a88ab138434e84548e7b1b6c39e53c785ce1b3a9e2d36f033d492e033924aa60305dc98053c381120c049df93c185b208a29dfc089060204e259ac2a304922cd29dec4cb0a590f3e02483cea76f0fe49db53bb83ce12da9dcc05507da01ca1ebc41b07ad45c61f89170a76f122425b53b1873e06f25a1c3a71685311621b8450968b0e0c9d84afb968a2bec07380e518892bee57d8ad895fb0ed420b4ad782560a8c56b4afb95f603ac57e53b58aae07ea9d9c06507c111fe08a847ea7630bf41d253af87ea0f2282bd05705514eb601d91d2a75704ac0da53a988ee4e9e20e933ea74b09a41444b4595b22cec0748b44907b034c41e53a38316234a9d0c54f085d4e7e34b86cea73b13ec358872ca73714941c88754a7334e64718856d1c714e662b8856f1ca532060bf80ae97d3013c1e74be599022fa42d98be4a72f014c8db8074833b0a5c14e819ca72b144423f537782024dda9c9c63d07c54e4666780531951470e14b829d23854e3e10e8bfca71b160c12a8588917f3f0c7e38421117d4e2e1518e10a713198c987538787824e167f881dea7070a8c10e81dea7031b2c36284baa6ff0884018900526fb46447f1537b823e00b29bcc29b039245e29bbc6b905754dd6116802ca6e745e438d84650a154dc602980b2a6df0e341c490c2a6db11948bc4c778f8619c25a0c50f10752cfe5b68b3f06522d022e0c5c118ed4dae110821d1b992dbe2dd8b6e990317342db8c80a6d316d42e585cf180d4d9e20a93658d921b1c322536380a601d29b0c415015e4d7e00e8242a6bb0234114535b806a47729acc41105a201ac85553578ada15bc68b522781a6325a7e0c28b25d23f2a64bd22718f33f0441e45c198f2325c2e785c117fd325e63c8c0b0b92325a63cc5cb0ba217145fe4c77a6ae31e463b85c7190931e62e185cd18f14d5e5f38be90b7e2f8a9aac66708594d4e0c1852ea6a3019480e534f917604fa9a6c05f07c14d2e22385370a154d2602b83d8a68f032c054527582ba49d293ec26924f94d160488093040e04c29a1d00109e14d0639d851ca67f015c1eb533da0f612f28dcc4c723714cee12d93398bc2090a99bc87309dd4cd63fa8876a6670efc998c87309d54cbe02a83d6a4ef04ac0ae80d301de1f7c7e38fc324ed08de00c802109a205dc20b8157046e02ba996c0d9061e055a995c8a503e14ca631e82130b454c9e1038224841b00b4855820d05bd1ba637386e9082d4c961bd873ea647006401181f8a6431b943c6872ca63f0dfc8a1531d86a60e9298dc06501854c6636d873ea62f1a74175833121014c5602f83e109360242989c78b071e18fc818509fa13e1d42988c36121310c660a3831898eb31d45f48be50b5a2f8a63ad3110b8e16ec63a5311990216c463c530f8bb6186a986c6e50ea5438626190e0a617132c20b52bf87624afa984c5d30f822142983c5d70dee186a982c5050a16130437b9297904e223430050a1a14214b41c88750a0534a5c8145303882a1862980c4d10a094bfe20a8504a5fb01140be80aea5f700c491d447388ae1194910446188e6118297cc4d725ef05bc81451b7a36e1f1a90fd00109d1187e30f86190dce487a97ac26501894bce0c280b4a5e3203444b52bf9f7a176495f52ef8e9614ca976c4c710a5476e06991daa5d70a2405c92e99f8e203a973c421031202e2972c3b5220d4b8e41f8fc725814b8626b819ea5bf224444b905f100e205c0ec828f001606b403852dd8bb61922844c035083a0fb4469908907814aee35b92baa41f179c90752db826a041a96cc3c1108e212440587d125af076496ac00b00e93f961f680351fc94b4e32e9186a5a31bac8a14fdd80763f72967cff103b14b363e88074a5971f2442091d28327064c060519f804608fa7f2cfe50ae6467a964c00900e14b1e2ad868ea4ff135493f52c589aa134c9444829912a20a2961c03b0ae60f12960c057083a02d295fc84f10a9497e3e2925ea19f132c0be90cea57b0b640cf52bb83de0ada235c46b24dd4ae628d847707c14ade1629142a56b09a405c52afa55e0efa455c05f07c622ac1f052b380be0ed41fe901c9fd3108c7f452b1889a47b4957c87323ad4ab61348fcb25571f5c4278fbca5531bec29f84f09fbb47cc7f88fdca54f15841f352a5908a21243f287d125434a840775299807201541f69298a547141c28286b10dce1a3a950c00900e5190626584890a860f9c320852ca53f034c92d529d8de20e2c3a8529b80a600e494cd23b232247b294bc38902ad47b601c91eca52b3f4c949d0ad23ad2aa65548ab707a62aea3fec7fd036d4a462f591d8a51f01a42d183dea51b062429d924ea517136c26c92898aea15ec347528780aa00c41f7923b250b1f1c941c84b1f794a068eb92450fba21da93fc5eb082d49f60c28423017249ee317927991461f6a93bc053249149d6018805324761f243e387ed1f8e4922939c41d24e30614469526f87ea45ca936c5731fa549ae2a185029fa717647e94131826e04c416f51eb8bc247aa934c4c724b614ec7e1919ca4cf132c7fd5265883e209a931c2f7057149861de89c888bf117c910515784d6455a8ebc53b23ad2ede13e8bb6a4bf22f4381525d858a066a92dc187099204fa92cc5510a050aae09a82aaa4af488420b447f886e11fc228906310cd) (q (ReplayFast.packedGroup 6 0x14c3269245031214f43ed87d9102a4354147941f048e02ba87bc8a91dda148c72980530c9a086c01990f71f0e199c7c4839f284250bc862880f1026417c7f18f7322be3f1c9228f80a2bf0ed426b84890a92457aa17c247049202bc0ba8f4aa84300cc10d88a91dda148c7298053003e0114753812b00e21f1c7e3924524723e0287bc0330436148c72980530c9a465c13487db0fae1f6440a905f21aa0a34038839f036604ac0d38f89283e50ba5a1d19704d250da454c5231ca643dc7a58b431d4e058c0c28397025622a25a1d0f71e96148c7298b431ef650848cb8f870cce3e2439986ff07320e9c29f9151287310ac62f53a388424e8aa10cb431ef643dc7a585231ca61f6486a87db102a19340c2839727e614fc7c486671f0e09a48764b43808a43dc7a585231ca619340be9011015e091c0c2839702be10a4a1c87db0fb2205486a9421051e06d40378b42a873014c9399197248a3dcc7c38f8121d30ed48745437a5d20a22a1ac257015950b6023942ca6971a3c88283b9261543de9a58f8921ee3dec2918e53030a0e7ca1a8ea702560574454c8a9036a4934469543582fe5046022940384ae02ba9a5d0f71ef605fc2918e5328221c8c0c288d30fb61f6440a90d5285e0614018812b02ba49dc9a581b6a1ef148c7299403030a0584a1a8f890a7e0e7c9fb81b904ca09a43fc8f870fda095c2f390f7280950d60b085231ca60614029941111a649543ed80d3102a50be75380452843148c7298667015e3e1c1349420a823108c3338f86a807014c0ad817b1d4e0614a0180310256034c3f787f124aa417c3ec88a900e209f405945238a4650447764523a85e05dc291943381964372a08c0cb285e50447a5817f0a46508e023825d01555046a17815b284614dc1cb94331ef64044753812b037a1fe43f6929f282150ce26f90dd0a4550c6209864aa85f50bc2a79422a85f148c0239346a847032ca11542d84ba02baa15cfb7225d50a60b48fcea8474374a1192f5819610ba291c0cb1ef6508c7908033043610bc29b85231ee6015497a8019008a03047538183025605a43fe8070a5eb14dc9a380ab28521f3c3e6881521aa508497a941ea8530154019821b00e204ac2aa8ea702f60e9c8a845238a6e019498d88b507c60f8413281830c7a11dc2918f871f02107c261851b10fe220c40a88012842507c056542785b2088aa11d42300da089c1d58f2108520fa410d8a65284e01e43e487cf0fda2054a148a5d072e06ac0d88f4b147205fc0bd81751ef63a9c8dc8eeca85319341c9828f048e09240e980ad1e960d4c52c5427885200cc10d81af036604ac51c8a5d1d4e05ec1fc83a71ee6199c9428f86a84701b411394231e41509617b82b4a84710a410d842514c550863268247283a0a2410d8f20a83f056c0db910302563d2c0bd8ea6a83b1934123825d226a3d2a1fec0cd00ca4c6c1fe83e30c7a19aca0dc555085d18c631880b6a83312249de541780be024a8a8c4df1e963e24399839b22a15056209802ca6a30ed49a854138266025a8dbd1b700e550462a18f80a7f74fec2d146318fb6228c318540f8046161c1f1540d88360f62a05c58f0b2a3dcca04c3fb00be0f8aa03c55b0b41471644187dd016901de8e28076a80b131c0c28140a80705d40bd8eed1d4e06148dc54019ca64ffe02c80c2a7fb00f405553fb8ac208fa942c05507de4a147f153f982ee460a9fbc18503721fe43fb87ed1f8e02e40598407001204fa9fac2f505694fce0b59102a7e30ab40f853ef84a240b29e7c25f0bc24f3a9f6c57d0aee1a3a9f5c3590e654fa60c49396a7cf0c3c120533f883a4cfa9f2c2552259485e02b8fc71096485c05b53e384c602b29ebc549085d4c56202803d019e4c549eb53e1898e058409f51a1807a4682412c16b0a76130c41253d9807a4d4e12b80aaa5eb060c97a52b9898621647e3853b248a062402892b8a67f212c7e38057267e02d423b9352a7a7153c21653cf83860c3c12152b38a9e47761fc842e87b301541ec4d078a8a10ba455c8ab0a9e47741ff91dd00920ecc4558d051a0e10bc450917301961ad422e8e1b08423b04265920b0aba49fc34751dd9d5222ac2a793d91d660fe421791dd1b5a4acc0668ec10842386a8eed1dd1156153c1fc842f279e3b0421093d2a3bb22ac2a783f9085e00d422391dd00a64f4a9ecc8ab0a9e3aa49ec842f080a36b401a8055085e0fa411080750f9221048f990051d22406c76253d9883a4f4e0658e1a915722ac759841d1c36032c4558eb308323b042a48433085e10146d683ff1d5200d43268ebb08124f4c7629005230e212412387d1203248fc74853d39b5a19a480d82271d923a4410d853f14c522ae68293d31d82108470d93d907f6033401e88aaa7bf155421a53d9a7a63b042108e1b00ca4f6406583f907c2124421753dd8cee11d29eccdad27a63b042108e1b01964f629edcfd1262d4f669e98ec10842386c03283f907c6030c9ec8ea920160f229eccd0527a63b042108e1b116a0194061838d07f20f842468d0707c6084c16f842f0aaa3b241cf822107e22a6c17d8a5ea7af0fec9eac0cf085d4f4e1da848907f240741ef801900d24f3c2d193d18d1219dc2ad83cd08e94f3e1fc83b5203a019c244854925664edc25c830502714f362a6866908594f2e1da83f52039) (ReplayFast.packedGroup 6 0xfe4a4592faa26344c422382711e9e00d41df827127f944c6223812b04e23d3c01a884510921f943e891311ec205a41f892a0a26321243e882711e9e441c725805307e24bea883c17709a2032c9a380ad0036007c89881569a87057494f45ef89da209c2f785590dba497a69fc2610c3915d6095846b82ba491a22ec3f3086109c613883c787fe2282138c0492392159c1388e4b019640341238049268e056c9278221220e15d47b58d431a7e111c1e386b5085e14dc22e8f6129221f24408828904ca030c98d80511eb20fbc91f8a5f03d23c62138d24f0442441c02485751ed60ecc6a18d3f08d64034813824702b650847ac83f324de228421784470d6a159c29b845d1ec25244408827105120994a445491a1a6223c275840d0bfd5086235924f0442441c02483b300da10741f794211fc61f3c40a8271044e0ffc52f5421a04e056c029800500623a7c808816f1ec24954772446b80a6493c1109491101e204c7e3905f247e3c642358f5928423f2a235c049292601c4018846aa9270124a49523f809200cc91f80711eb2524e095846b88d63a7aa48c053249e088488380490aea3dac1d982711e3200cc125828904ca179ca4483e907e610a403a8f59291b485c3e354898766432c2f38049114245cc35a85850d06156c87c864b07161d4c26b8fb684e309c4a10828884e3091c05785e72196439c89782710de605348a1524f8442441c02485751ed601b47b6866b0bb2522478c948d101e523c14482472032032c7258053232e108c3ed87d71146213c317924f0b1e16548b98f5907be1244216548f84d250cc725548d8aea19ac7b68fc71096465c72580cb08620fcc927948b80aa3d62a44c1cb0496089c5348bbb01960e9c0518e4b17b62cb4211826903464baaa43c07100160762883c5750cba3daa22ec3b308ba13cc88352918766105c8899290a90b086c52b548389220f7aa40c595155947261ff9172a34f14943a945758aea3d6402a83b328fe032c72591a70f8e3f1c9399245232e3b947b392391ed9469e8e485751eb2015497d91a6a8ff096c80651a79d3e013602683ff234d47262ba83ef1eb115d62ba825b23920ecc2f086190c3615ec3748730a393096c1f985750766350c69f8665281e17841218417047e0e1c379914309b24a248e483c8a75f178411f52cb88424ae22bac463275e4b2c6a18d3f0af615d4910917924154b2e1d984cd1ff548ee02183f722e5053e0a780cb1c95053e0298035029e21243e883f12475053e029812b006a053c78c8047015e44a40ad80530f921f1c3f68fc724923b940bb83f123da3d820a7c053006a086c96580708243053c09052cfa59e0f02a3ec04908c645ca8e2c189084214ec26191c488df0ffc237547b87d24f5a9ffc3f908594ff61f88f4ea59b011405752b7a59a2122932c4c324c9493e1f483f31f7a3d62888c3ef1f7920c669f8d43007a033c8c185231c96056c217853722220244093924f00ae20c2888c0cf085e14dc2188d3f1a8600f48c185231c96056c9fe8023004a014402e9111012e049c927c189249d444632681890842091c10c92eb04ca09a47b685e721ba091486582250de6053495b452380b2444429193fe90634c547ac473f86ee1b8c18488310e7d51e606c81508c87190c20b54778dbe1c12351c6a3054d51be34d946ea8eb14449e4547381d6138c62254718d7204049314337866e074c152546f8bf61b7c1958702a8db0bc49cf546b88ce0ae2a34c69f054d519e35982b6a78f045c0cb46998d324f1aa32c38f0ea9518e3b094618db61d02a2fc35f0e6551760b093f6a8b71b6c1b888190f86232446287410a761c12a2cc6cf0e0a515e44088b08c63108c3185455871e4c32a29c7230a0d51463718740a89f0bd435b81eb05755006a00813ea89b0be415c540b85f21ab415b5217883a485aa00c40701694d36390861aa68b417c03851518e56186a875c8f10059419e17f879520cd3fae1fc84348a470e349a243fd8a46379c7f58e53019a0ff4a26866a9fd702c47f58f8103120ff47c4839f0a46379c01e80cf01524f64055944b22a229247bd81770331420e06793fc9fd7148c6f380cf289e4f5a1fec5231bce033c3338f870a46379c1fe826504d250021fec5231bce10141fe8f810a9a10ba44fc03f21050ff62918de707fa14dc87543fd8cce3e1c2918de72816227c72983fd27fe40f42aa8aba913f227c3338f870a46379ca05864d1fd6062405c87db0fb2228c43e862f081a146c23b9451269a3dcaa28c6671f0e148c6f3940b07a21554542903d1575513e29184051bcd4aae10982749fd7108c2918de707d20fec7b98feb00ae4aaaa23c6a90dad227e2918de708421064a2345198c66227c28c51c5a38a146a441c7dd1105513629192251bcd512e1ab83a6a89302e4974828aa88f394c1fe8f72a88b0e6437f8782a887095c6405441849244d2a1fc17f285950f60bb80aea83f1ca4347541d85be455c186823ca65b05c499650f780ca00b2454c16f203d148e4548eed0a46394c02990f71e42011ca0f8f87232e09a43ed87d7102a417ca0e80af02de3a9ca1dc031285f04ac894541fa1ee3c844548eed0a46394c32686671f120e7c110941f1f025084146880f1f8e3f2c8af8f72a8430994877541f8442199c7c4839f21ee3c8402385231ca6)))) (q (q (ReplayFast.packedGroup 6 0x180a932c5d924c906d60c381b4aa2314ec412816b20a5442e0c3910b1a8506d60af81b4a5ab176420d8826a54b00d47ff85730496086c42492cf0fa24b528fac035025647b4226816925492f3e8f68bcf23e9543e3d783a6a52f1c0494b550988b654228d7c6fd235d541632f853f2a094d2e387871b269554368f6844d02d24d0e9a18844aa17140c24a87b0aa13036c921550782f6500aa82c39f0df61e1aa7dd4fb0f9115960e285648c830ed432055038b1e0f8a3c1c39f0e761e0aa80c5d90c0153fe2b390b1808e094c85846418c824c2aa7ec43703f553ee42093aca9f3176432994eea28f106c8a354f784ca44d28a3c595228d53d61ae81f6a28f15b432985d907824614444884704ee451aa79c847112a18128edc09d23b553c61c18357074153be01d857304964612a76c297053607daa75c56d0c091ee63a587b8a3df00ec8f747b98a961ee2a74c297053619ec345858303ed539e0b88156a9cb09fc13c8bc0a9c7045c16f5135849a44d2a70c1c3222d537e0c394d4a9bb070c81681f103ea536e2f49130a9b3059c88154d78a561ed2a6ac15f2205534e326828ea9931d2c86851f582c200d409580d323e945661269158a2bb063c8ae8158a36705748d94535898e532224dc535093614c2a68c1bd10de13c2a67c875112a46c294bc5d90ca64a5a41cc839112d48c60bf82572461521e0958d430fe61fbc405905f290d5336a5f8604a99705f486b40f3802203caa64c16109d552d6a5a85510e1e1c6c83a9300a98f0e7c29e81b8a33b130c29d8169089a4672a62c543099605fc282511784ba445aa61c17709a2142289bc12b1a8605740699136a9832254301440f813a13242078d42a97f52f414750af904a1c0485750df84ae0c3c0ba936121be02baa5ec88f102152de0b494b6a9771cec63354b981b205bc08354b7889a475aa5ac177296715449b654a1813a5282a58c573049617faa57c5830d6e07c2a56c383074152ae0b5853b104a21bc8815179a6da14143949178a6db141c9b6850aa95314fc1cd81b8a94f149c1f3419380c2064a998c44d266247b2a52c4c7098636eaa51d1ed222a46e2a50c4c9104d050626481870281527e14b829906d1527614e829902ad526e0e1948ea93319a4a4bc5550859525639581790a9e141aa49c4db23fd523e12191cf047d522e2f0861ca913105430e5473803e00ac0f854638d6e0adaa2dc6750d061622a28c6cb02460b7aa10c7212619501630c85890d5e186a9fec5e104864d0490d518d883e4632967c03b259d4fc63af945aa70700dc9c1524982ba492292ac16124a9473620a91cca35b00e48d6508f813a423a9f4c6a528e54f9621093e8a3a300ec8e8526982c249a22f8c40d0be122e632988b8852b00cc14a43378d360cda9dbc16128094da62a493b6a4ef00c493b4be5a6d22f929acc2cf26b14c76179931ca3e700ec8f951938072464a9ecc37128c54d2620e9348a6ef0ddca285375819e4f62921c4d3248541fe0b2907ea30b46141e053418bc24f92988c04922e548ae2f4922aa5630bdc9bb52af8d664c42956c3eb07814a865688aa70ee62b4a8c5d18b03e54a7e2688afca4db0fac7de526b822e067a927c38104e9491e395861ca47f194c31752258bc2186a28dc4c30a35474e1da8ffaa2bf14e49a051318d6e160a80ec3b5203941ae83586449f6b156c7da511780964fc2878c6690c35433622692c2a15301240574f6d87ee42ea7b5c15b1a810a5614a829121513d9e125926c9ec3132c9354f5982d24ac27a7c2630155148e06685229e3303349124ee58a8a10ca74fc537085d377e02b92ac90631654444440b82ba102a05fc0bf1bbe101405f8ddf019e4f5c4188f669c97096c8414d41819e460a69ec8410ada0f0242bc0f900591b8602992448bdf130c27643d9882e09c61db90f0829f0fc489840bf817e053c74f804507b21f1c7e382711eb20ed41fc8145085a392c02992451ece465c244901d0f7e3db401180670c76457c299936f032d09c61ec87c710961f2442082711e9e00d41f683c10ace015480291d31f7a3dac78c8f6d0897176c13086650c310f660a78e9f008a02fc1ec8e4b04e23d3c224c03507e2445a1ecc0cb028a10bc8668f58817f14dc1388f4f1a7a35042a785491ec23d9c26180bf1c96014c2108189248a1f6443e851d07e2130c21083af0136014c92287d510a61b843eb884f20be21048e2803527d20efc1e08073089611242ac812910ae21ac24085b107b102fe7b384c304e23d3c0a78e9f008a00d469e8d4101964d1c0ad816f1dca02740c381451eb20fb420c92af089611242f790cd017e292a866c05504e23d3c01a90cc8bdf0ebc3e487c721a621042f783c0817f09c47a783ed00aa032c01a806d017e3f247b5913184424adc80240bf9eda032c4758045268e05bc05583a7153644c40318061017e066c54182c5291e09f41118a5ea263030c1c6819b01ae4dd20a2c0cb01560fe498d822d0289053e1388f4f07e2053c1388f4f006a153c2a48f611ece11340b492ae829f44c40a782711e9e10bc21983f91eb2015494392fb1eda1f243328841200a3daa0a7c2711e9e032c0a78e4b014649d494d8ee51ec213448275131825609c47a78035088e44c477280d324ee057472580ef01961f7c3f28fc30f9a350c7b393d707d2) (ReplayFast.packedGroup 6 0x3d947b183eb23aa46146ec8737848e420a06ec1771a6634d41fc84d10e6e03740ab4737876a134420b802101be0f8c2b0854f2545037606e83b509a2105caba873707c615842a7850508724a8a39bc02100ca1cdaabac0dd27660f840108737aaea1cda06ec06701ba0f840918736ac4b111c9ad51ab8086100c048512d803646aa128c2512259588e32e86611f11588632785950bb2106c317561f86ae0d0412154f5a9ea07d2b0ec63f071e1d42b0dc3870485585e64f8c631943327c6504c6998d2318c64f961698d31d8c3b5875d18d158661c6827499431ddc6504c9f8efa1d9c64f56178ec61d6c6324c9f8ee6327aa28c38d28a1545617d9514a86f50dc05b561582d24a32b09c3ff2b4558461da817709a2153c9f08417046e4a8c2b083e2ac1f01a4ad3417388ce153c26881730a090c4e26d8312ac1b096c987560b808642ec8b986b52bf90a2e134828aac13135c57e4c8184c63202b03c0452459581602f83e31f6a024ab01d3cb0f7e580600c806923c20f32affc5e12bfb17a42c255fb82fe50d2a85c17b203d4e262ec865322b14d2e3299448a377194c89a45478a8e132c8dd874b090a4d2ca8552c789a6135420a874b0cc64e2430c86450e324b1aafcc2630e424e22afbc03d1e9d57d639983a715494e4e9c98430abe70fe421855f18cca10caaf7c1752859158e10785630b4957b60c292c0abd71eac83d42a985ca03a415455e98852186aaf3c57f10c1046608b8119018157963ad8aa4abc72af456055e187d6377aaefc0c3071a03029d8c6e30611110629f93b0823f110408f80e0a8a71544a295571819655c2aeec06507c5576e3f6813eabb30b3c16182292baf0a6c14b804704c207c287bc29b053a0ed487b55d58bb64c2aae9c611267156ee16782c305360a5cadd55d18bc25582ae7c2a3176157360958a32ab970a6c14c90c31afd572645886ce9a37087468d55c7848e4ce2ae2c25926730a6c14c9338ab870e5c4744a75889a29d2ae0c6150b1556fe1978bc4ab7b094cadb55bb845207c2adcc17525c156de16782cd05360a6411e82430bce09d256ccad9035206845a34ad995fe069456c55b585320a5cad9ca8f152a0ca455255b19986086c69352e9a5d244d299dc29b05324ceaad7c40d09dd54be14c829d2a5d077601b81dca93b00f487e52e1859a0b4414c829d02a24b84a4e4c1d8bda1a2c33d829703960a8c12785730b16307287ec29b053a0ed487e54e782ee539a8e1c17d2385457626b915c9117016444555ad8d3e51daad5c263015d56a60699254a9cf1344a4e549f82fe1cac131949e8ffb1ff403c431381b20c4ca7355a78ac2168aad2c6b70d1d4f8624393e0a5074614a9d800125062232115c22b280e161c0fa55a3888e4c429f0c0df27c1545e17b9516a2230154888487b830e350c264887a9073059c151824f0dfa20e2921cf6124861c5aad0c0d929cd567e2638161228955a6019821f2509475602a926d23aa4012328c6fb0ca1503602a91d0a613165432783ef043e15bc984940c80ef0fbc02a821f00ee3ef241cd56910721812acec6b30579566e202852291170ecc02190aa901b174c406888aaa831014aa04ac38b4e2b0aaccc0430802148a44ec96b03a225ca076c03702ce0a8c07641dd8546077244dc89b113a210442783c100023ef2a02c3b90826501243dc7ed10f61472418c5711061565e206851cab2b129c04b5593a84a025a9c2d1ef0ae24e12389c40527410f6638987250c1a0f626c0cd7f1b020b7a836c67920d9564639d8ac0ab1f40dc1b2541f822e066a0bcc72302f11c5e38b941e990b132c85e4c7f97ca321463f85bb17cd563602992faab174b840ab558986ba042a9f0c457088922ee0c288bb27c1413e233904eab0f017c1fd83e0841b083410882dea3134624a4755538a8a554aac2c6ff21c1560ea0584beab031054284557f8a9241e2abec1c7048955ee37f84f0aaf310848db5577830a4f82abac389033d54ce14e9532a8271014a09541787f6505aab9c40527ad55c62a78432aadf0fe49e95529852e54a2ab6c54b237555ae4648740aad31bf41cd833aaacf045c09c4abd8e7245243b3876d157955961f883eb1be9558e2808734aac30a6414d8244a30b17642b6864f2309557e2b985feaa9f1becaa7555d914a07daaadc023003a0242aacd00109dd0f9602f83e4aaaf1a1439646518bb219442fe51b780a646daaaac027003a0432aa9c4cb267d55462b994f31ffd553e3289500aa9b492c80e554b8bb2193c8c35549a9260562aa3c50320eb119483a55458aa64d528a2c6fb228918b635f86c10c5905e626881790a0d550e6d6844d1bf5550601f8522a267091487c9132aa7f3edc88045ef8a7617baa9ec20721354ab62b692ac83f70dac0fd553b8bb2401aa9cc05500e50aae02582aaaa6f088494255358a7a0e7c0dd5533852e042a977c54b25dd54c610985a6aa5f13440ac552d8872123aa95c5eb047d54a617982dea59f15c496751ad898e46b2a93c50b088e4b0aa50c41f29414df601a900504424df299ad523266a46e2a92d0ad0c09546e7ff8573049e546aa91c4c7089a05942755521849a4a5e04e84c7252d547e36586c70a65547612687010c09546e38094f2aa331bdc223850aaa2f51c415c86b30a1554561c083a2aa271b1425e4603a02e)) (q (ReplayFast.packedGroup 6 0x2a9c69bd39b28ca031257fcaa915fe3c646ed4aff95522bfc69c83e907de0fc47aa8f4b276612449884aff84423b845548d371eaa3c541fc95dd01ba167c57f8f4b07e2032c1fc95dd00ca3fac32690a495ff01b402693551d3602fc1d3812b073e14f45eb902115fd3b8601a80311e96013474d4d398aaa02fc1d38f629a6f08847f18aa91a6e03740658d389c8f0ffc8bf4d39a12e02fc1d3839f223534de3e78815044201b455480cb229610cc05f83a70c9a0e7c8628a5d048e40641134aa99c8e2aa41f483ff080a0fe47a58ddb1eaa00d420e822127ca3f8c9cb80dd0f8e06142a492b8961315549aa4aa99c8e2c247aa8d391bb6033c55493a11eb92aa67238b091eaa34e46ed80cf2306056c69b80dd00ae3b8474d81890a76471423b92c1251a1f543ec812721a6435404b94b7298e3d2c05f88a10aaa4d547da8aa89dc3391c5848f551a72376c067918302b634dc06e88a91dc2066429d8189117e293c3fb8555283534e669b80dd1a723d2c01a83ed2beb08849f24d399a6e03740268e9b213a3d7402b812b2c2934de69c8d3727ae033c6ed95f51e9601349888e9b088e49dc77084d7252157d69eb80cf1bb6152420e803507da08847f193970f8e061495cd33f09ae3b82584ce47262a376c02995f51e962c2406e854927fe589432687bf0b1e12242a4936909721b3409383f1044245c42ea87c10f9d2c2698a8ddb1c8e57d47a58053257249143eb905f2c562c247ae91c508ee12e409391709613391c98a8ddb00a64ae492287d720be1f543f681890a1a57d47a580351a7234dcb088ee10332350c74d817d07e201cc58481af173558ae98a8ddb2bea3d2c223960580a64d6a95cc421262a376c02985370a9e15547ae80bf0e660e9c26191c503124ae492284770fee1f641f094292a6a531c43e802100323a6c093815b0a3a407c08387390856129463455f59a7234dc450931129220374afa8f692c0a34e469b855b23b2013474d909d1eba34e469b82692c1a3b8426d9290ac1b034c0b28c96abeb34dc69c88a12622116423492e5220a58142ad95f4ac0b34dc69c88a12622524406e909d1eba4c546ed805307be11dc8e255f588d234e469b91d90b0a1bcc897549188b211a49e587bf00d2156c8f091d909aa4b92a0dd4c7017d01de0198076a5f71d1c32252d59f8e57b2900c0570e964536324864504ca163c9004f65819640427b1c39f0cc2315a7adc54d01b93d261d892d49e2b0fe49a84edf8766432a74cc7ed237139160c28b0c9bb3096c30e4d35878221cc2764d3384b617840558417003a04841214829a3121872237c5d910523f4a225c6890b09037623780cb019e39146ec822101ba3d2401a83f126c61f243e388411f8e40149d683c1232e3d8c78a856708963d92557c2610c3103761ff9311088e22842b3846f019639140678dd900a6088406e8f5b1a6a34cc557804d08b24a4474c8031025649dc0b480711dbe1f2426d807b100a58ac94480ef1e2a3d8c0088f5384960762557c3ff08de033c6ec80cb1c8a03747ad8aaf0f8e3f1c8cb8f651ea6199c21580bf074e0e7c29f8c529ea72abc3e787c10f8e0ffc45093110d6a159c1d9846f019e376411080cb1c8a34d469985e7219610b421d92171ea6520c2c7859b0ba61a3c32e86e92c1a3d8a557c46f019639140678dd900a64becb16446fac7611bcafa80bf155e3d24024914d28363d4c2009311088e34d469995991c8a21842b3902702b61974b1d824701ba3d6c218842f0cce14dc7b294910faa2302a0dc40110c211743339604a29b57d405f914d07d2506a8a6cdd904422abc7a4865d2c7658fc1f99641229a0884532856f2c7959067a98dd9044257d405f963b22de29a43338f65280e1654533563f914245bc52f4aaf955e37641f8963e955f2abc1f593151ea52abe01e96410ada1974afa80bf2c76091c5578aab0cce58147b292831ea559061f4963f080a3762b1fd2a52c7b437478a55f581ba3d6c3ac95f52c7a3d8c39986fb0a7e2afab1ec25b2c7703747ad900d210602ac7a48dd9008a0fc48fa8e98abeb198406e8f5b2bea1bec7b1901b1e2a0874b1d900d21063d246ec822707e229a42128a5eac7703747ad95f50df611baafad5f520363c5410e86610eb20e9c1cf8aa514ba2a843099083044d57d63ac80dd073e57d2b1cc64520d6456ab1bc3ed291958d61299082ac670e7c05f5631880a3f22b17c3ed242d58b60268e98ac57013c69a8d3307d24594b14d1732c4f15e48ec54b588b245ca905c3ff262111be12d8f628813428c2f382730046009420b80c50242430a06ed20b02fa4bf41239011019e37640658e4501ba3b7c0c2846f1e9200d41f88221272e4d8c20487c925a621047b191ef245e3c52237c46f24154ad621192b4a7ab10049ea520ba416391474c909d1e92037476f94b50a9e10bc0678dd92aeb0fc493a5139a2721f62a5ac3e9080a49d46ec520b9d32032c84e8f490a9e4acc9d087131ea60fa46ec805525f64a1c3e48f65108257c48028f62a13b0ffca3e500b8c7a402a232c0cf27f1037606e8f4907b3153c26884630a060ffc1e486af22fe4f4c905860f2bf903762a7930108ca153c2688d351a66037420b8029003e0ee40bb94b5015e141c0ab83d9213903762338e990072115c23280dd1ea634d469991052442) (q (ReplayFast.packedGroup 6 0x2c5481082b3281612d43d594ff16b62ca45a585cf16d10ace07194710566159c1ee8c3f0962127c55b8b0b0d2a2d5c5898b7716ba1a8423f46958d2a171c5918b03166211fc59242b381fe038c17b947114aa2d84159922f16a62d3482583dd187d2d365a68b4e96a70bdca3884b1093e2c2c5a98b5ba57602ba5a9cb6b161e2d4c5b68ab716b61a4c23fc4e108fd2d86a3882f728c60f745a98b6d165230fcb1f84b116c12c5609981e287bb0f742e4921087bb2dac2e88b2883c7006c0aa8c9500fb0bdc09c82b90d6e1ab433b9425008e418405780a903c6022c03e9671076a3fca0aac0fb0301006e5b38383162a0f7420a815502b2426407d801b0d6e509442bd06121610f76b398b1510ae03ec1ee506183ca4efc0554ff38b4a31d2765c8c726ed30feac58b4a96c3138455bcb6516c2171c5934857ace62c545b3838328f20f7685b9424846b2d9c1c19673162a056c11a947902aa509420a90b6846b056c64a8ab7082608d40578019003a59c211ac3dd02b62adc20982f716ce4aec61f9425203e3b2c11a88569d970e9c3d687af096201f4b1285c0956f0bdc58a967307ba0e9c3d787a7156e090495d86170aa2418255bcb152ce6090458a966b2ce60f741d387af0f5a2d9c1c18551187e192455b4c3f85ee4aec1ee83a70f5e1eb40f284b10b812ade17b947102b6295437392bb048e0a7ca128245037e008c0638c3f1d9605ac55b4ecb8ae63fcc1f485c10266088a61fd0fb1dc63884765865304d215cc61f50fb82c243ec55b8e430ca615cc0c28ba8aceb4aec30d5061a0c205ac55450fb9e02057c7af50619552057c77f4ab79da2057c7894a55879e4aec85446e78dce05ac0af8ee88dcf3d1c0b08eda87bb056c3738a5501fe0e9cb3582f71a82407c05792bb07ba41843338ab6a0c31ec425a842c956f0e9c3d584290452169c63a43dd874e51c417b83b527fe0fe43d58667096e08a4a078c7507ba215a373ca5505ee519ca65815b05ee519c91786b3162a1cd4373912e94ab0e9c5b383832cd62c5483082f705721ab43d894250272010433b867928e22954045807d096e2adc0f386670b46502255cc1671d6d2ade0ad942521f6325405781e3005a10442984a55a84a0bdc09c804102b602a2526cab7157229542878a4c957314442898ab8ace70bdc1c083a0ace30bdc42b802d284a010409c56678706066a64ac2f701f232529e4c2f72ccd458e0b08e2098ff145c9e44ab795822adc28b8a4e98171eb42854be597ca458c5544be58dfe1bf47bd4b718766160a5b7cc0b18fe2f942dc85d118092cae5b88b6f165616cc5964b6f8b9a2dba5b8cb2f16e616dc5b84b4d969a16e42e88b2a969b2c842dd8b4cacdf0eccb36c60f0b0559ae36383852a5159a61da85a499330e0436482132a51302e63f8be5193216f4605415182a2065a5a7cb4f165e16f45b8566781f604e2904c649082a482488256658ace599cb32558b9642171c5a74c75980e31d264ac2b90cf20382603cc950b5e17242e28c06992b32542dc85bd17fd32565fd85d119290546ac58150accf171c2df895eaccb258451385c314312d9e17b83a096bf139c27289ec96b3018c0614b1585ee0dfc1d04b0b96162c545ac851716cd2c56289851116bd2c2e5868b0b0a1e2c52b31c6eb263d59866ed8de090af03fc42b420584120812b0cc207017a5862a13c301277e0224a1355a387d2568ab2fd33f0f8d59769489310acb705a494050e18df64382b2cc3df07c2156c10a868f23c2136c2f28afcacaf152499f539380ca4e4c98d565580a64712abcc1892af1594e3348aa88be3091c2f8815b015959462f082552682070c30c861b0afa15dc8c486eb04e21a3c26c8416a29b015c20e914c819300f406480aaac9f062495a513783ca44da102c20500595936376874eac9719a49ff56498cca10b2b23c20704e959160e18253114254ac8ca56438e3e142a9dec5430996122480e9079277a4156033905483bf178412041d7806601c2003c1df000e075ab20c6f3291d58fe10e82211b9158f62aa91dc993719d464d563b8d121a0c26e5559aab2224ab16c525033558ae1e98df2a2ff05ec8bf562585a60b1411155eb84b64bf2ad6c0cb1fbd5666029814f806a053a92bc3b3258a495aab9c8911fa553ee0b790d6a8d7033cab95451808a3f7aa0dc54923b9501626b83eb267d4f863248645042616920a2c04502894ec62008fc8a59b542c2044f4b90563d2a95fc4d720f14ae61ff93d6a547095c0c0528387e247d291ed0df017d460e2f0949a8263025c049805d026145fe13192cca29753ec9b1452f8a5e14cc26a961ca26f0bd4a33470b840e5142383c7070cda1c2a899c2f928d5446e14b82f505bd327e0f2940a98cf0c5c8994c638ece1dac60543e598d2318c64f8c6680bf017c1fb8043237e024c24b8fb507c94316095923ca14b010c1fb805f012940a6110821d1b8531a639c8c68a0330ca4ad64feb87d64a0a7b4c3b328093d8e0189136846f009411b48b9884622e27aec2ff2bd53d5606c902885531a941544f4b86ee4ec278cc4d927c13b864459598802f059400b4519883e14626edc41b257d2bfe20a92a295532aa457f8f6907fe10141fc8f4b1bb63d5474dc0352a6d34e6376841695532bfc7b48aa9019610bc9eb855501ba02fc1d3873b073e) (ReplayFast.packedGroup 6 0x2a0e65f8d7f1abe55a469248b7814a0b3c44582c30446032c855847f11b9222e065868b0cf6222c02c80c9007a42ac129858b11e622dc9ab8d24916f4d5c2b883fc83c30fe4aee4083859e0b3407f82750c9a1a1c33d82c305a22c2c5449409151622dc0418a831b0219a43a8907b03c2360a541c64d01fe2c2c5449409151622dc16782cd04ea033c59b808316162a24a0482cf059a03fc13a95d11abd020e32680ff01062c2c5449409151622dc16782cd04ea17b45558423007a033c59b8a8716a6346c2de94e908022a0a543c0cf150d2cde2ca8a86955717b416782cd04ea2cdc16682c3007a420c12e94e91a7610048b983a1072e2aaa59bc5ed0d1619ec2c28d27043a15bc5e148b7859e0b3413a829b053209a4ae882451ac2572c2eb88b72b7a355c69383eb29dd2a2e5858a8928120b3c16680ff04ea33ac66d95d119ce3fac45b8cd695130b3c16680ff04ea2cdc54495d119cd2a2659b82cf059a03fc13a864d05860b44544822100a62d84ae88d8095132cdc58582cf059a03fc13a86870cf60b0c6618cbf04d219a43a8907b198e07860f0842508522a14544876515152cde07f8083059e0b3413a95bd01fe193423f8b3716ba15bc693939116c12d7607f8b370bda19ec345858508fe0a6c14c8bc304d2091466185d725a6355c532842911412cde2f6867b0d1616146758ca3199e176498492d319b62d5c66b4b0b81fe1a02555c6870cf60a6414b8c2b185a0ca41938c312ac62cda041c2c3059e089414c9341010507860f08aab182a30dc30885ad18652aae2d785b91836184462041e1986a306462186110b8a30f2041c0ff05860b3c1148225059a09d4555808303c12aae16182cf044a2aac0f495b69557193407f821905860b3c1148681281221845558b0b16ba54ec7f5889719b6205c9d24aab90c20b3c16682c305a236046ab8d610ada0fac0678aaa96c309a4211943683c30a6c14c829d2b6e07841224b0b99ae2c2c6a34b5d99ce2c2c6af4b1d9a2a086c6564b1b85320a5c58d83212b7d2c6e14c829716360c7458e4b0b80ae1074134943694ab2f746008c090f5616b4608452b85320a5c5e68299052e0c8c1988bc481ff4cec585868b0cf60b3c161829b053203fc2958667045241ec1108a550b0a430c31e8a93085231d252ac297219103fe16182cf161608a4310868b0cf60b3414c82970cce41ec07f842b019610a41d495bd08fe161463a88a10c764d5c5ec8bc917a20c7452a4b5b8ade299207fc2c30cf641ec16782290d0e0b3414b8b5b28460e8c39780ff044229ac52c8a5d14da0cc43b980be96b71a2c33d82cf08fe16145358a65152617149ab85a507e6297a5abc3f311412d5623f8a9281ff331c07f8cac96a7238ca1b805121552c2e34582cf293a169433d86650cce420c06788b70b0658d412b82c3059e089433d907b0d0e0b341d1872f1526087458580ff1a2922de06788b727a92d3e47e8b4b8ece23e2585c21d1a512a662b3856f0ada32a4657804f29d92a4e5358a670b5a299252acbff17e2300c3b2873e916f1014841868b0cf621848d0858503d2565234ac5b9143114ae3328cbe88ff088410e8ca886f32a4c18e8a9881ff0e64ada40f98a560e4409187530d0a123a053c3790222208a042c57b24ad006e17b801b06aa021452a8b0b08fe029c09c80ff020203e415686950d960b5c36388b7096d2cc63238750814f006c1a8835308fe0bdc09c80ff014d1a5635b8351067a1a54a948381166111fe00d835106a611fa599c3b70766141c23a46078c0e57f2598d5ff04812cbe37a827096570b4c1d44b0b85ee006c1a8855516262c2c19e81de9617006c1a982f71616350409c4b0b81fe006c17b84a70aaa2c4c15680850d6e0cf42588b0a964b1d6c5374b238766186c2c54b15ab024542589c38107512c2e8b990f90b152ade1c287950751295604284b509661adc7ae842c947f015c9364a3d82c23912442c16102d239e2042c01b010a03fc44240879ef615bc78e4085810a006c1a8835305ee04e401e80a6810b0bdc09c8085277e021c00d8351067a42cc15d86ad147a326463a4a3d847a44ac2c38c749477515ca3b49278f5610b2043c01b010e221245bc3a908521ec2442c35106a602ba043c2f701fe021c09c46958d2a071c108823c90af568418991fe8d2b071ca0a82428b47104401640e189a213340704541ac4a0ea223fc03d015d0f760c5933486eb104c30e401b85ee006c16983a086170dd418542b38a260df4a304235924e00b20f1c921005905563d283a680fb2ccc2898b028037006c84c80fb27921adca12804110ad006e0aa9471074e01f400d87a1181501f63d2950f0a15006e0aa8235003632541d3807d25fa0acca3885510a1644dc0f142b382aa137c11a8b67070659aca3882f70a6e545c285850525fa133495d9137074e1d643d087a508fe0acc5948b2f0b7e2cb2159c2b307ba15045b985c316d51506177939e87bb22dc442854085672d5c2e68b5483c72d945b185cd164d05560aa86b3255e0bdca33922f0e661e943d090f5046a078c15983dc88ff143458593ff091d0f7600d8c95046a2d9c16b96732cd651c414b8b2b0b4a48242d142b385ee022411441e385ee519c9578047014e4aec51f8a3d0b7e28ea0aac3a703c603fc17b801b16ce055411a83832cd6))))) (q (q (q (ReplayFast.packedGroup 6 0xb941538819103e1f0c8198863118a07f4240849918e6138422a84510ada1c22240cb010d3a111c4f289e718e212e43618437022620ec2408c450a6e156420c84c3241a14720fed0330d5a313417282910cee43dc0d48c8318e6126463886c3110e029c1e881fd0b4947a6088811516021284638519187020bfc1d45179860a12cc81d8c730ef2321a89bc7a320b944ae280858c9533051c1c48a98a22b0d7c89b437386e631427aec6a91eb921ae265850687cf492c1f344838d562cfa160c6c3058221ac241509f9a72427a073c0eb01ce240a861c257218543de36090f6a1f70bfc84950f78406029a87ac06d044d43ce4598698a1871e641d342138d92084c16f50b7a12252b2859c6450426192284cc5630b4a0ee401650859106147283fc53f2af541861ff842ea09719a430c5047a32e09a4211927a8fa71f4c9b145858cca161280fc1e92059402e06787128e3b044c38e4ff38a62123a722c6cb2a2536069a893bc8cdf081c3374d7f843a2eea22fc45f2b01358626786e90a11357e7e385d9104e00347f44831843a20c26a3c5a7207a08540614457a6da45e422b87169a6b1784693c25922a1347636586c907bd346e8c891709a2b417c8b84d0f85920b140cf4d0d82ee032c0cc4d0581d60a9a681c301060612f258ac72b162933ceac48106999f05eca16447184a6070c23890b0994f104c1318c6d0c3525a610c827f050a25a44bc8977201616ec4ba4c99868e090a64ac70d0e3209c2636c7150e4e09c2621c8452002211c44a816d0e0213bc20685fc9883130c37d9232987f00d496c4c3dac4a45da137c25b0bc21874023922f201e4d040e190b104de0d3c54c81f902de0bd415cc6b3057130de10d803316e530d616982c5045130ce30d86190dee159c69a4c318706067a338c34b2915156634d86dd0ab219c2429d0d310a64c1c2764c2d8df654948704b6b8496086c5b54c2ba312186a60ec16f2c0d306e63c93a29833081c5e28228982b576c3ea401780ae005a120c23f0482072418891d8982341fc88a9192981717ac18882509813134c20b4c0387d2377a5ffc3ff2405215e18782430392215a238d1e903f1117e20a847108bd2fbe1ff8bd19142589c98848a78cce229a5e6c25b1fd92d0e32b822116852f1e21082690e7618ca0cdd5df03352f1616282748b3f01a42cf83e29787096c9d74b77ac6e4d8a064c25b01912dce02993630fa63fa25b6c4c323621bec29c921f11252dae3298b4296cf179c90b4b65a10a44425b1c29106de3f441524339867203ac5454b5d86fe1e9c1a183a496ab1e249864b538d265162410c69718fe20843674b3f85fe41ea467c6f3029a4c7a38ec50f27b2233c241466f871a538a152c69f06620a9217cc2f90d5a462ca05466d8086081438e44518cda19bc2284b3786c24142467c86b119d2c76356944c96371ab417c82ba824b04949bd4b0b822604b2555c113086e03a4240904702592a661a792d095171a74153881f0f86218c46284510cde1c12544c17f27c52a1e1fc83e295073f1c370485d8bb2108c42e4a7594ea06240c38cdf2a5e333253acce31ace0614a978d0c94b7159c0034a558e9643ca45bd2752b4649da445c5b311ed1a3616782c3045253a2345c0cf080a10c207fcc692c2e31b2052c67b0586526483d408381fe222c45b8083049a091c345867b059e0b0c34690830452029423f8d150b0a56dc06580ad201a542c0bf8d1726ae11d46798d1d089a2fba45bc083048e0b3c1618d25014a420c114488bab8e020a07fc083048e4ce4041824701fe09248418aa9197e56dc86f80cb1a1e4034a8580ad07fa340c0bf83f1179e35aa07fc24b01050296345867b05360a5c0f881f3009e160a041c2c3059e0294041888b019a08a421486690cf641ec07f86812ba631d2445c2c3014a19a433d907b01fe1a04167829926824ce4112861118ea10145aa452b90b65882052c0831116032c32682cf059a0b0c14d82d10532437411180a504ae437ca8580ab201a090c05680190bae05fc060819b116e14aca428cbe916f19ec346847519e6345c53a8d1c8a5714aca428cae8a5751eca7740a5859e020c44582c301964374111868b0cf60a6c14c80a50156403412180450b16175c29588b7163a34546968573177122de16782c3044614ac345867b0b16193445b8ca9230e345a45bc8b70436329c60e8cae916f0a5c5dc8bb10ae60a8c67b452b852e32fc6928aa91a06086cae740a5859e020c44582c301964374111868b0cf60a5c0529027203e162c2958cbf1a4a2aa468183fd04360a8c2b88bc88a5703fc041888b059e0b0c11180cb204e407c295864d0bb222dc65691871a5922de345867b0b160b3c161822308fe0b341618299052e2c6c5e383a30f4a1a049ab8a55167e0ce45e4452b8d1619ec2c582cf059a0b0c16882972b6236046938d3b1a0a355c15185731791029604182c30196437416680a521ee22dc0128a5b018a08c420b83a1150e0b3c041888b0586088c065852b15062c7452e4a838106032cada452b950e0b3c041888b0586088c541847f0a552a1e343867b09f21cd2541c0ff0106222c69d8cad150e2aa252dc0ff0106032c86e82cf014a43dc44582c3044653c4345867b0b0a11fc5418a5d08fe0a6414b8a6514b6296454c831d1a762a1e69893091a29) (ReplayFast.packedGroup 6 0x1dcc4e55019938227843b989e29f7334ac5158a270ece2732694cd291452289c3b989cc9f273e4c5078a110ede28327c9cf9314521dec5164f938eea1dc45134f2f93421db44d64d2b9a561dac3be8a2e9df73bec3b5877714613bee5158761145134ae4e98763139d34a669489d10ede273a694c77d0eee28b2653c77d141d326612680be990f234c4e64c6f93da275421388ec98b7548c235c46b035246e2628c5bb11f1126e208849a982316cc2db896096ef16ac4e548d391d210a44e045418416254213cc5c7139d005e4698413003e0ed4643801704f22ddc1d680cb074e098cad5835b2bd2186c33295651a5215041da8953044231421d6c01f0156512c0544279802e096c00b8c8711a6007c1da80ab04f255941d647d3869e090a1d6cf69085225c4113827f12a509e600f80af075a05d400b8c8122fe02ac0658c8711a60ed4aec9565182210a4332897118a209e413f87d298230ed46538d6518b6377c67847d3806a304470e8eb50fa63f2a5bbcb77017e005c64388d30826007c1da956513823264055896f18de10a44d78619139a3da4639828103d6254264cc017190e09841138fb912a131be14c83b5190e234cab289c1002e104c00f83b7015625bcaf484290dd618644e68f6927da0a0416582db045225425bbc017190e234c209801f076a3d3c13195ab16ee0d3caf4956513812dde00b825184c6106200bc4130056007c6378251002e50b412e8c9903e1005e6438c6f1a522ddc00b8d2a84a3321c6378d2916ee005c1288d2b817e0934129896e84a3321c6378d2916ee005c20983b9076600ac00f942d04ba508c667896f04a20d3c1a389d103f217e4a2389cd085210ac9e19025097d34a61d3942d04ba0d4ca3982fb186a0ea22a0c2fb0a812dde5bb8c6f91a6321c6374b77990e381c1da88d31a56005c69483a711d2270406584291ce6088401a83b51f3a104c5bb8b731f6534a646983b51df5005e64388d3076a005c6948397017e3bee12e8ccf287e436c80c4d29802e321c46983b5072e02fc12e95ef199e50fc86d8d291bea37046fe8d9b1b5e034c20e805724a934a61da937d1d6a39847c98efb089a49da608d1f51e0649d47344017802e0eb61cb80be802f321c4698413075a00ac00f83b504ae437ca2180ab015e090c065817b060e40646948c1107da37446e08dfd1b3636bc01d841d002d304675a8f2f1f26304477d50199c0e34ac7d48e7325363b1a694cc8711a6007c1da8d291bea37447ff825721be20fc0558dc11f8e032caf68d9a9a53007c80c95071a51406695288d29a573e741f68e069a53321c46983b91a5234ac6e88e9323ea3cdc0bf854f08ad31be1d983ab044e3ee4637895a9f7308846c2c21d1ba131be2b68c6e9abb49844e14cf3942e256c2e68a1891a7234c643d0831a82033ca2588e9072e320e9ba80be91a70ecc4698e570196009406080c31bd635746ad8c831d5604ac46a866f04422372641d50b074e570c05f48d3876a0ecc7bb8deb07de0ecc6f580b1076a3ddc02a84130822320c75588d31de257b40c287d70fb2417c42790d51ffa4e9c7928477199e02fc1d3839729aa24dc29b8199285614b2469c3b3076a3ddc20e8055082205bc97b818311a61f5c82f8ffd21ae3c92641c3b31bd60ed47bb841d082200c4862812b0f8e46dc0c496571f0931f62d889dc98e731cc4b78325133531ce18f831d12d51066209841898e324040d9895898b7104c62d4c6f8ae23d02608c5731821316e9b28d8498a337d46cd8ddf1c1131361108b72987310a447c4c27a0be449a5f6c6af0b052e7e10f83f122952d46164908c883300ac12140b58832015c0c480b5168b4934881457d8aee15f42bf938d24492c2e37f8c5718bd037e14e80df27d92c062269604951742cc821864493cf4cdc8c949e589aa4fb2443c6c5096d219e16985a520d5218e1dc918e8c17182cb0583aa89df042c679940a88074c4445084470ace549427741318086100c098483b806211341f89332903f184c3ce87328fd3106c7dc466f860219ba384c6e50d4e1e2439746a38a02471a2acc2fb21251206375873488ab1aa42c144538f1640c2228c383070203121c4c11106de208a1b9c43716161fa422943378d261dc436741fd83fa2cfc3d587ad08590a863d08b3e83fb1ab462686ab18de1a9c64386d10da60a8419b8c5b03fa0c6c1948c5106fe0e9219bc6ad189a0a8458082e50d5631bc07482910d5231f43538c87034e0cc498b8819103e1f0c81988630902126463984e10ef22a2a150c4b318e60e245cf82a10356316a150c6ab18de1ab46268389173e1a9c64386d1096631cc27084a118e21a448f4939501d62d44a3a8867105a206c28885330d5231f48c88c3905420cdca258c2685430a841b980dc87131b44369838920e2316a1c4c6ab18de0e2408b86a7190e1ab462686a918fa0b8419882a50d4607440718bed277e2ad21c4c117094231c421b86a7190e12cc63984e10da61aa463e86ad189a1a4433d86c51032207c3e1882b10c623149f4844f16a20e242288c39042619bc64185b117d90e2636886ad189a1a9c64383830712316c62891792031114636886a918fa1ab462686a7190e114462d833122f215b43834451968a0c6c1b9c34106e507f68c88c390d5a313414886a918fa321c34e8b0101d2)) (q (ReplayFast.packedGroup 6 0x247c00b802b003e009401487730efe1d9c3be892d124a24bc4948fbb0dca41cc48c8235034e23fc25885c51241031e1b4891f002e10441dc83b3076e0094014935126da24ac3bf87670efa249449789290d8e4c4c7dd86e50106031c0a989190e2e09c47db86b3123a246c18e8edb030a38fa9b6c369123e4d441aa801707720edc362854f124a1e043b68929125e4d5e04187170e114d4600b84110a0e24b42848773094a24aa98fca2714561d6c51453078eca289a97bccf70e2d4b662fa8972a5a7095c1d352d18a4a41021d6c01f00520414253810c86d30da41d6527b895e10c27aec3b9076a3d721b4c3a7082600acb0f8368a4db258c4f185c91435498650b85fb145133ceb328cf2855f0ee41d9802b003e0eac2c182af03e10da612b835508260ecc015962306d249848c78b13047d463e1dc83b5058e0bec2d2918ea4c3095c1aa866b0856495a1b4c8a505fe40ec1b4837f0751495e00b8413005608fc1218b130c7e0d0c17f889ca497104c015961e913b22749258a130eb62842925c7650ee228c244eca2d145e1d7c50745a987720ed431e85a8839f04f476d41cd913a07340e789a2a467274400b83b51a52273482487751396271c1e98499138947a68f48a310eda28428f4c7790ec2284a8bcc7790efe28b2277c4ef145a1dfc508514b88260ee41d9861b0c2e097c8db50778f021db44af931312c941460748e94987328bc3b08a2c86e72cc41b989629663257c17d89cc90cf511c8f446d38ee2271a277c7730ef2283a1b9c76f12c10d561dc83b506aa13bc1b986d30c2630e44338b310b8e1714809c9dd0416254a61cc3b9076a28844bc85a1041618f44b0827713252cc627786d30c1e184c041835508260ee4015801f076a219c2e38b310d8e1b948b48c6d20a207e461c8f5d8c76168261cc01f12ba089c04680aa9663020c00b8c390ece1d942a08b3107720ed436485a518da0b1c8094c3987720ed4512820b12c915061dc83b50a82272a433c60f0106005c1dc83b5142a1b242d085a50c7631b416382d3143a0e8c3b389c88da70dcc277835507720ed443386d3187135662e485d1143130e600b8a21144617443b889dd16631094505486786e613bc1aa801710ce28848188a2312ba1d6c17d90931449219e1dc83b510ce1682469c3b9076a2854105895a90cf0ee41da820b0c7625844b1875b12c90dce27783b9076a0dcc369c6650b410dce45286c509de020c1aa83b30056007c4d283730c26183c83786a718da07d44ba895d0542073492589ca86e722941aa89a5002e0ecc00f8029076a288c34f86d3144a1d7c50584b3094a12bc24c890f021627c44ee89ff05ca03a475083ef06e51b4e1aa84ef082619544e58f5d2186187232ac39f002d13be00b866109dd16fe51085bf1429187e20983b9076a219a277c35507720ed450f820b0b4a0b1c169914b2cca13bc1d489cc86ab0d5430f86d311a6005c330801706aa195430f86d31822163c50b8a27139a16e417d89df166230e416790769663005c20983b30c3628a40f4875b28b6089451582d3040e2cc232ac41326ca195261cc6151ed231b4b284c11982245e451346d3a29630e417f89cd0b6e254230fc355002e356436288a50cf6452c61c86d30c3e464491985b70eee256c30a8962a467464450b895f0c2a16f451489df0ef212bc50651918b5616c44af4d5986aa13bc469c5ad0b56289a277c01709de234a61cc3032295234e3308a2689df0e4c00b83b70d9a1df43bf87671a52285c5068a2b0c2a1b1c3728f6927da0b342a4875286ab005c015801f01063564277919111a60dd40fc906f0d660d548348c390b5a1d9c50e92038d8e1b941384c399ab213bc469837520de30e434a5069939e16b44e443559ab2234c2778375232200ac00f81f90b1e0d548349202854b0b841525069aa2a41a4a1848d3a322097c2778d59002e19948ff839911a60e9c9195015943616bc4f148d387d2101480a88d2a32313bc1138d5924ae1a5404688f30b5a23e234ad1910d2a276a8c8c5af2321495e27782271ab2005c1818225080a2cac1cf9233939216bc4e0522593aa16bc4f7521f934627bc48689fd05ca4892277cd590056007c90f861309de16c42dd85bd1432276c45284a903ee16c44f785bd13b6286c20883b3084a2824281821d09c23c72277c02b003e256c2d785ad12a6258425488a503ee253c4aa896308220ecc00f8029095e12d4281895909de240427080e91d45487e6ac8083076600ac00f837503ea487c919895b0b5a258436288a5207631b44a782ff03a62544925c32d1e1d48ce2d885bb143240ec17f827f1391487e4b985b1129935663088d5923d231443088d5923d2183c90f8016a44b03a41b9521f885210ac908896312c21dc44ac52118b7616f44f0520d89c224926acc6651ab148264f089e30eb627a26acc611240535261d983b51a9216546ac52038056007c84180ab1786032c60c508da11a258a628cc5111b947fe1d983b51e8a16547a651e987720ecc015801f265646de3548588a32316b44f04655876a0ee42d083b31a9235642ca8655143d463e5138a1f22f316ec4af461f87720ecc1db94730b12187a8a5c413207641ec35486168cf70b0c33d907aa20727842e68952a06340c451150c593c216ec4ee508d92a21dcc4b050319442) (q (ReplayFast.packedGroup 6 0x4132369c13d0a131a9c1a4c67b24050c9e2088507094a142215bc8a50279073e0e78a290f0228420e7c7770ef2283209ed321027a0d2419382b7039e0a5c3599202864f04f448c8016827b0d24014808702b61044193815706d20d5400b83b90766273c3698d2913a20ff47ae86fb0ee240c44e3813d126e0e4429287530cea160c83446d386d2273c1a48355002e24d490186af1392171c2d68540856f021c0ad801f00520adc5b8434986d2005c695892f0caa2734043815b003e2512193c08702b60da41aa80170766007c01486d31a5624bc1938c390dd60d249ce810d039e27d44d48a2701d60cbc82892f71d290c9e00b83690da624bc695808702b60d541d9801f0052273c4e689d30eb627443758349273a266c08689c3064e03ac3999073069a24a44e4906f12dd24be49791608da70da400b83b9076e40d4968935709de273c36989d0a6af021c0ad83550822007c358850526ae1cca968c08702b6007c8988fb725a24d5e1a680aea5a3021c0ad91311f6e104c378836906aa005c1d98d291eba587481893ef084a0eac34a413d935e056c20883b3027a3ba428481a1094e2412899c2571f6d44c6208802902ae4b440a94c3998721dcc3b38a30856f0d541a4808706d2005c15b91330e650ade14b86b3240600a40ad84130056007c1cf89d30eca271c27d810722620bdc0ad90d7056d2dc6086846716e1342636386e5010609c25b8c08702b6007c014810d0d620da41aa80170e5a0eb4372892f16e2271a193c01706aa0da4043893502b6007c19389d31a561d944e689c7128b10ac05449358766020c6a9865f13990c9e37286c702b610441dc83b3076e00a438b82710d62270c28280eb1f763a540a983271f6e26ba0e7c01707720ecc1db877f0ece1df40e786b108ea13ec4978a0d0d8e1b940419074839f073c394c3550e66021c1cdc15b003e500a0e7c08702b6005c20883b30a0a1ca40e7839b1d29073e0ad8411076600a49a88fbb02a63edc49a81cf133203ac4d941cf8642073a49ac93501d624ea394c41102b614141dc83b3076e00a439492f726a21b1c7dd90350e2e054c0418d09128a04f44dd535193f203ac4d652f787720ecc1db8cf925ed4c8600b8369073e273a8bcc7171d290d2635986eb06921cba899c413005644c61af8242a0a327d41aa8733010e056c1d9802b003e00a439690730d6628644d4810d01d641441a681f912f241be0e98e86a0a30ecc751815b082200a40ab8884a09b03ac7514f2f87720ecc898445587720ecc22a47d38fa61e043b58a129db710ac47c49198ee62462653cedb194e283276dc7810efe289a043c017073e021a497c92f14261d9c507492f8efe1db451747d394561db4506458b8cf61c5a27ec6a70d8a0ee41d983b70e2e09c438486eb1e5e0744787831d136a1db44df44b1885623aa1b0ca090efe286213cc3b9076e1b142c58a090f021db450b93571439031e1d983aa810f0d541d9836107560da41dc83b5139212c43e989d1010e2544105902f20d2272a043c36913921f4c4e88355076612c41fe808306c2021c06383b9076e09e41b1892f0e2e073468c427986d209e41d9836106d21f4c4e880c7010e13fc4e38edb1336074478783550d4e1cbc37589af09fa31ca76dc36906aa005c359940b0e5e273c3728b718eca274a3e9c355076612c41fe83690bf625bc063836909fb028c47444b1810e031c1b48355002e273425889d11a520da400b89cd0eea271c25793d28963104c1dc802b076e13fc4e387690ef6274c4e786a70e1240d42584361818e00ac00f87d309fa3b6c5b8836106c607e276dc0c700561f4c00f84fd29ea0da44e4808706aa10441d983fd125e07e41b18929139e1b5c355904c925f0d841ae89d10bf625ba27ec3690fa627241aa83b3125e27445b883fd0bf625bc27e89cf125207942e38950925327241dc802b003e0ed40fb820b125113f649787d3010e1044015801f09fa140c35591330dae07da27ec3b3002e0da449789d106aa2dc41fe86fd010e031c00f802909fa270c45284b313362414085905096e30da44e88087002e27343ba854f138d24be3e98087018e0da41aa801709fe271c49789cd0ed21dec4e98709139d24be1b489c90056007c49789cf20de5572497c369002e1d944e98f5d125316b44e547d3810e0d541dc83b317da0d541d98411077240948264087818e19542098369010e1f4c4e8408786d20d5400b83b312520eac4e480870df60ff44e685ab0b861502494c929002e1bdc1b48d29139e1dc44e3875b13a63d744e585b9084a2702494c3b306aa0ee422a801706aa0ecc5f288a50056007c12e81f88fa70d54399836300561f4a490d4af03e9246600b917914220da469486a5885623ea2c5c3b907661aa42c544b186c6090a11ac3b916e1031e1b48355002e247c0638235125612c43bc876d125a24bc35386e50e5912c6258891b046a24ac49284b30052007c2528107163a1b1414b86ad04e2302c58d44b1924a08d449580c706d2247c1aa83b3003e0edc014829f05c212c447f8105123224b439986a7063611d4396932112461bac49786a5210224747a5881892330a7c11a892b018e0da448f8355002e0ee41d983b70dee1ddc3b08be5125224bc1b383fd206a1bec3558ea301d2248a258c235096624aa11ac0c706d2) (ReplayFast.packedGroup 6 0x244c0729469103220ac411830b07a7044c4a3900914050e9608880f9002e0adc3ad89cf082600ac1798b13048a0dbe179837f067a0e92193c41308220b5c1bf8b2e856f044400b873905524c7c352889c85531d8c3ae8a2c82231ce400b82b702220aa42528327020e0dbc4d582e5810e0ed424c84af096628144f18915077a0b9450d94472092258c1b68a22820f129414b810686df005c3ae8111055212941938087076a269c24c84af096628044ef8911027a0b94a23904912be287c1b6c06f07a62aaa193c9f70eba27ca154c2a90eba1d7c50642a994521da450841118e72005c208801f00520aa408884b5095e12a448a849d142222944fb8503140a14b44d5810b0a1e03a429f8eb68223139c154811113c50aa62738083056e1ce400b875f0552282425281070966139c4d184af094a007c014810b094a27bc48680e905ca276c043849913fa0c9c46983d307e22aaa193c3b3003e00941da8219012a40fa154c6db002e1d7c35f80870d360c9c25a84af0952242c24e88a513da27ec15489a0864f005c3af82b7064e0db41b7848313d90dbe25283b9076a17244aa820b0b5e27c21b6c9d9094a2752193c6db002e1d7c35f8087077a0c9c4ec41078d8a104c208801f005212cc35682710dea0dfc19e931d020e2c72193c087077a1a6c25988a50932241c4ce89d7055310dc14885710ad231dc15442b78e7203e4043801713a213f43ae84a5139a270c0e7c4e7095e27241de89c081f3021c00b839301f21ce43b084fd18723bec25784a509ce278c4fb83bd143503e607c81cf145a005c1c982b720320c9c2e8908c864f28b400b901907720ed410582c18b7240c215bc1cf002e13bc1c984251a51073e07c83b5039e511c82484e712c6288c2db8a28839f03e450d8087039e284425789e3077a12944fb41cf81f204444f184b503662452088ca1b010e0fa41de89f70d561b5c93640f9802e1de419380f9022247a40e7961d0cea1b5c258411181f20c9c04384a502220adc25785a9040612641c7863f2c3a4e6c3aa86750db21bc428684b30dae0db41c4836f0b1625544f8890913d60b044d9458b877a256c50a890d13fa26dc160c2e90402044c1e9829305810db64a989d513b6241c4eb89b113ba0ba4100869d02261b0c21b829306d64ed215bc111002e1ddc043813d0b15044600b877707720edc1da94470d52412425984e71df627cc4af8911143e126481a869d05d21b041008a011376044c149836b0646208c40c9081114a269a07cc327002e021c08880f9094a0adc1b68efb095e139c101436d802e1ddc0438413076a4e6c257836d2092139c323436d86da277c4a989db0c7631f21b6c13d0c760db41de865592b60dd62de8a1486db48944f842b7810e511c2578203056e19d436b420393d228741de89f881f3005c3bc808707720ed48f4898901f20db44fd86c306ea511c45286d7041628244d086ab14160a4417089ed04060ef44ec84b51216044c9ed4375802e073c25891e882230c9c00b8779022247a40e7898912820dd4258c4b11412139e2738866896325647ae85b114150dd61b680170ef2021c1dc83b5288e229436b820b141226843558a0b05220b844f686c104060ef44ec84b50e52242a088c3270726021c1dc83b50caa12bc2588247066a219c1ba84a50da6229410584b311c217ec554836502220ef44fc8549208104464c1893913ba267448386c104060b840e9811116c523864f7898b128628544d1890d06da1b04101829105c21ca698b81111fa11b4e32a84b1048e0c9c4338375066a12bc1c980870966229425286d30bf62aa41b28729077a27e421593d720811ca64f489531eba31f2369c943034e243232ac327002e1ddc4c884a513e6195450b944704fa257a32ac0170eee021c1de858b895e277a258c327095e12c425280870856238447683bd11e6139e30884548737262c1de89848713250c1de893a86d30bac1dc83b5071243dc0ff88f5041623721b3c3b9076a404a193c0170ee60c9c00b4355848e090a193c4ef07263b6c69442b78722469a13cc3bd141104f650b83bd13e503ae1d983b70d7211d2073c0e7133e03944844087802e0ecc1aa8369010e056c09e8367056e139c13c832709fa03ac77d83fd073628c437d8ea3094a4d421cdc01704f203ac1d9808709ce0adc3b089ab065e162c48a80e507363a522c5c13d002e0d9c13c8369096613f2075c08702b604f413c84e7064e0adc1b3836906aa005c1d989d313a2266c3ae89cd07fa1bec75180e501d6241425689c289fb47a44e989d10ebe271a13cc2b706ce04f4362808702b60da41aa801708261044015801f0d4e1ca42c585050caa12b436982710dd61cbc817845503ee091448c827909fa41da48cc1af12091cbe3e989d30ed22732369c0830fa624d22c5c729027a1b141dc83b70b161ca427d813d09661a9c27382b7010e056c1b48355002e10441d980290e5e1bac0ab86d3073e2bea369ce9502be39e232ac72909ce0adc1b3813d0d8a021c0ad8369002e10441dc83b3076e14144e389a1095a1f4c197890b010603948bc44e7856e04f4043815b003e00a42734367827a229409e808702b6007c014836709cf0434256810486cf0da436986551336274409e808702b60d5400b83b907660edc1938be506ce40d435589c309ce)))) (q (q (ReplayFast.packedGroup 6 0x1f4c4e34c4594ea23a261cc08308651e0653a88e9011e1e043b688f71813342447e4b71805600a400f802521d6023c20883b9076e480c34788fd217a22b406e4b63938a143c4e948f391e6259259fc01f005245f253aca75003e02a2598c2cb05ae0e8257dcafb0ed21d8c5074afba60e283255bc6a7240529d653a808f06b60e9c3d388f095570d6c1d34a3181fa28c253ac08f06b6055429b843294631ac45014a078d62480a501c3b3076e140423a49f987720edc4cd8cf30d9225bc357903893271d8c3bd8a1292df0ee41da898b0b41255e35388f892631abcb3642c1810e139c25782c0915b27e44c946278c4e22b451546278c4e18ac50f41518706045c0a848f391e6144c49848fb85b60b3c64a48f38a1a143c4c6895691bb1434287898d13fd16c612b8dd2811f25bc1dc83b511f6041c33486670b4223d404788dd0b62314422a88f293f31434287898d11dd269e4fb85f513e5267e20996750c2d1ef63de8962933730444ae8a1f0b9a2882194c329182225724c9c51311b1262e209801f004a00a41da90b3213219124b7c8fb0eea041a467c5b312f1231e1dc83b7052e56923d9c6c50d8e1eca2dfc5bf144e16fc50f85ad142d16fe2df85ab0b662862178c3b92cd1023e47d81070eea23ec0838555011d0b9e16493c0811f10bc20282e7011e041c33481070eb20ee41da820b11ea23a446a82fb0f561e64114898b11f223f410382f10d9e1b6c46388e285cf023c2178107082200ac00f80250052101461a82e70f22127484d852d05b2081c061819f11aa43ac0d488d885cf041c334898b07720ed4105822703960b9c47a88e511f207ac2d688f285cf041c3ac82e1054a206c458896e811f10bc0838669060212d4047898b044e40840e582d90272038c17384ab020e1d64015801f004a00a487588ed119e23e4176939e919f22bc458903320c6233a173c1070eb223e417388e5003623a2173c2e720ae1a624c6c3b7076a048c24748c7918e24ea4c5c3b907661a44349869b0b0628624bdc2f10d9d25be36788f8929f1a7c34989a8929b081c0614945870e4d024a1c69511a627742e28a20927718ac9924937840e493a49ac9cf137a24be36f836b06460c22494c2072c4a09d248bc0f9076e0ed4091848f0a96535a07cc0f9020e2742053c107014e28c2475c5ab0ada15c448789f1134a03a474748e188260ee41d987550d5207a430d85828bef17dc4bd92d912ed17de93085f90bee286a467c4ab093e23b447784e128ea311446c80e32acd14462888a06915b1894512489d8c462632433c331064626623dec94f066225423bac55508651dc650b85b714291d561dc83b3236d0ca61948c110b9a287a397c41521410c9e1c283268e5314dc39746d3806a4ee2352c3b71811173e0c18a748b1709ac5ac43738ed60dca159c75f056515a617f8ab68ab3150c45644fd808a52e2150c6a7054112c61a088ce820f1bdc083448387f258421e9c031290d0e9620e9200870300ec9c243738c9a32821b6c15d22150b8e0b594a883fb09249c141cf87720ed4105410785c6005c08381fd1f2622740e7841300560e9c92b929d04850b8e0e78017020e07f444e90c31f2507f60fe842506da005c3b781cf014e041c1718385231e0ea21b6c1cf002e029c08382e3070a0ea416382fb06530ee41da8c110b4a28820fec107039e029c07c801703fa0b8c1c2832913c2289c1d482fb0b9e0dca194c1fd002e1dbc4ef80170ede073c053810705c60e1407c83a90ba22cc2171ca2f0ede28aa0fec107039e029c00b83b9076a07f42ac820b145e48242dc8a2483fb041c0fe8f5d05c625844a9830b8b722572171cf5d218a3d742e885bd144107f608380a7002e28bc90485d112c9074e50e85c912c904561608086820f04542578106839b07344ad894f03a62532083c115094a073c0538087076a0c2c08381fd040627e44d69447209212642598965144a281c48b82e306d90c2e0e78115167e19d42a49022858323cc47583bd11d909e613c89ec822b073c17f8017014e0b0455b81148583073c05380170822007c01482c106160a7c87d8a1303fa12d42548917093a140c4fc810b01d214b4270853d1d6d0c2e0e782ff0616029c45289ac8617424c0e742c1839e029c59f83e909ce0bfc04386ab2126080a0e7c0a701f2005c4e982c1039e271c3ba89cd09ce3d744e489cb0b5e03e400b81cf138e1dd464341cf858203e4185899b039e12bc4e041cf81f2073c24c89c5094a270c04383bd1392511c919895109660b8c482806f1555073e25289c3039e021a160c0f9139e005c05389d31a521dc44e3842505824062185c8a501f2005c69480a713a60c2c35b8f5d20d240c2185c6c7052e09c469489cf1eba40c483483b328b607ac2dd908c85833d7416042b78b922542154c3b3076e1aac23a411594561dd450941118c2203960f483aa814f03e400b873902222274154931f056e1d6c4e783a5014e007c1d3833f068202ba053c0170eb626a436d86bf082610440158029137a0ddc1d3841906ae24ac0ab80a712c20bec5898244814f2d44194869f05220b8c1c0899303fe029c1d48383128e0c2c417881d0f7a06846828115122627d424b8a02814f0a4416282fd12260394a348819014e0f4c411438185c60ca414883810b522c4c51082fd0402) (q (ReplayFast.packedGroup 6 0x6c04184ef06c203ec08080eb04f214c44fa82ed0d261b3c457882b125e040c37883888a63006c410869705da1b3c45788b1105622044978fbf02061b641c4c347063206ac1c4410393660ef44db40eb8d8e0ee41db86b9020640d434780eb0db2137c29882ed16a514c608180eb09be286434d87050a6222f2080c4ef0a12006c15f80fb8566006c04184ef06c2005c3c586c708223d7446386d901f6141c28482ed0d261b6c19b82b9116222047df870509ca248c08080ea8db71b6c48581ad12491b6e34982ed057222c4440870509ca06cc47f4509941e06c449540fb89de1adc15985090db603ec931944f06ba258413f89788db7283c2dbc1b3122514c641589348a131b1c46386d90036020c1b082ed0d261b3c45888810e0617b479742b38036020c2778361002e1e2c1598a2c89df006c4e78f5d0b72272a240c68f06fb1ad415f436780360afe2e882be86c313bc9018a070d5e0d841de89ed0efe27d219bc5b914150cce357920285df1b1c1dc83b70de240d446386b902290afe7ae89428573005c3c58337056716e47ae8a228523051c18c8197069602f411f41e381060aca00dc2b90106006c14881e703c60ace3c88ab701f1078e148801b0572079c4e089d913c21dfc17680170f16278c15982bf066e22bc415808f0056007c0128029036206ac0f1893901fa045c9df895304fe09f44b88983045e24bc4d842bf938227640d58939122e12da159c9d905de27020f3c9c113b227a43b68017056627843da81e7057e0bbe0d98906857f27644f4802b003e009401482bf13aa28c40d881e2857f0bb43b6802b003e0094014939f036222bc0f181ab12722a647a589b083cf27644f482b313c20bb43b6808308220edc1da82bf05de27549cf88af20660ccc957899d063a26c454c85311272079c63f89d686670c6c208802b003e009401481e30a0a0cbc1998321133a25c44d886b30c261202177c31b0056007c0128029146251c40f1832f13390afe1dc802b003e0edc0128029097e1ac4722868f0dd626c418e8321133a280c0f142b38eda005c3ce89e305660c6c19a8331064625c44ce89b1193e254c13e822f13050ace3b680170f3a278c15988cb11021b6c7df89d5036612b448342b3a7b20acc286850f127226344eb401b8522006c15f83850f1e3f5c216808324061ac435384be857f006c14889d913d20afc3d280170eca0a844f042bf803627a414889d913be1da400b87a12206277c3b480170f421f4a00dc9e3020e006c3cc82b9852210b200dc9e3020e0a4400d8953057e277490882b913b90afe15f89e3020e0b044f489d913ae143c4f186db020e1d644f087b105de16a419b8983115e0decab542bf93c627a436d81070eb2276415f89dd058227843d882ef0b520cdc4c188af06f623243a082b30a1a263449c42c18f5625ba15fc9e3020e484415cc7ab0b6e277a00dc9e313d21b6c08387590522276410c82fb0582277c04187ab06ce278434982b9003622bc464893b0566260c385893880371a644bd899d120e046c00d42b993c21a4c083875913ae143c15c88cd116621a419b869912f60afc34a899d120e2d04a27810113a90ae636d81070eb2023c49d82b90e7a260c49c86212c310b064f18107052219343d881cf11c20df44ee42918522277c16085090fa727841dc83b50b66082c4ee450985820c0c28489e30d7b1e7c81d450985220b040e789df13ba1bdc470837d8b56276a160c29113be254c16089e106fa278c083879312de16dc4ee437d8582278414889df082600ac3cf80170a1227a43b589c105fe2c4c5ae82448583254c14885cd13bd0ae61be851728c10a46215808e822b20844fa408f8d7a0ae414882c1022a23b435e8083011e1ac49018c4505722d3c00b42c1894a0b0208acc450d7a0ae400b811509ce1f4a08ac2910d7a109422382b9022920864f083bd14311f4e5a586bd011e1abc60447a3920e0ef4486435f86be41723c0c3b92cdd1af615c8017052229d404788e911ee1af43be8fbb11f2236425981a711a91c6e0f495c0875b41f41d646bd8572005c53a88e911ee1dac47e42b98d7a0ae4148808f0f46222a35ec291011e1e7c47c4371852e1acc34742b98522023c3c687a312de23d2148ca7511d200ac00f8025005243ac148808f0f021dfc4ab42918522023c35e850111da0ee41db80170e361c3c15c88e505c20dc418e88e705322a6481a868f11b223f436586c511de208447c4371811e0a44387871b0e460dc235ec291011e104446b85050d621f4c00b87230e1e0ae4472832f06e330e45b8432d865a25b215cc08f05221c3c38d872307720edc14b868f05960ae41b8846727010dc620892af10c90da62878a008523023c00f80ab01520d8c53a841100560edc0128029076a23a487584330c26207c47888f90eb21e2c35e837111ca22b414886990dd62a6411788af2256236429888e3206623b4a3a836911de235424f81e686e310cc047801f015202ac478878b11fa29d44748363103e23e43ac8613005600a401290eb0d664abc501873511aa23b436c837128d925f64e4876d143922b6015801f004a00a487588f911fa239c45688e51d961a6218fc9bf063e25f2501c10314050dc61b888af119222b43a0477b994e271c4e7877b139923c61b1905c8fa71e0447847298e52) (ReplayFast.packedGroup 6 0x1c24190808f0822153c394832d205e139c0e68151019604f428284ad092a104401481570a5a066408080dd0566246448f413d8a0204f20a8c0c70e12005c399854f065a10440158b1d05f2054482741cd818e1c2400b832d00361ca4273902f12b21724504411791ba282a063c08f082600ac0638427085602f4353879f0642005c25281172406073417f811b0c2a090a0e6c0c7011e109c35e80bc822f023c0638427017a1e7c19086a70d0e153c1288730818f045c10b81cd002e045c363808f018e10a43bd838503de0ccc636908b19e507be14c82c304a20e8a0e6c1170d8e1e2c3c488fb192a10b4202801f005200941da9099058608a44cd4117803e045c334870d085a23ec0e687a105da0b0c20284a9096a426ca9982ef29da11fc6388950839b045c33488fb085a023c4b781ef192a0b0c0e641ef92de10b404782cb039b4d744cd4117811e005c0e681ef0852045a0e6c0170056007c1da86c506420cb400d842d0106184c307902f05422294636932b039a0ae41f58f10865b023c21482a10e510c8614c86eb05d90bbe35783b9076600ac00f85830b121c8430a921885db1b143538270857f0d641d342b998e626bc196899885670acc48d832113310ace197831d12390a9e84c8328842f1a9c3c48348822b09e408a8d5c834310443a4852c82a3005c05e8363074e06840a8861509ce1ccc38484ff0e5106861b18017094a1a8c28086e5103e1ca20a8c363074e005c00d839f1ab904f605380170036080c13c876d1556357208dc01b1aba04f43b58202822b1db410140bd87720ecc08a81a11262068404181ef022a031c047841107720ecc015801f076e009401483b5054e10ac58494990f6a160c1d590250b423cbc3399473097e12dc17e811b1fe60e0ca7890e305be043419f8217017a0542157c1752b5505461db8029076a1ebc0a880eb09364eea153c1a103de19a41d98115034204441dc808f082600ac812842b097e02248108207047d09f6166832683a33cbc1d9802b003e07420d0c0c7003625bc0d08a270b6a28820f7c115018e0ee41d98017014e1abc0f78fb904fa0a9c17d83a9074e0b5c6368582854f031c00b81ef1f72045405386af07720ecc2c485830c2a51cc1b7934084fb0b0c16683a883df045406380a70d5e1e0208bcafb145e264c515411580360ee41da8d590d2a250c469820b0b8a2582080c101142614444a5410182022504287893c8203144c28b89fa81fb1e8c48440c781fa0454063801b0aaa040208ac117018e1b1c20983b3076e1b9414880fd0f1a045435884fb273a1cc41d68474822b03f43c6801703de045c063801b027a1df408a41ef83de09f2148c3b9076e0dc213ec117022a273c50383850f1e0b0c1d44117818e006c0d0811706660b3416180c7144e09f414883a9139d0a4635783b907660a1414189610e3625e213ec78d085907be063801b03430ee41da85d10b72172c0d0895e822f031c00d80fd022e155407c41d183e20eaa0d0c20b143d045e3cd8101820e0402081c79b020e0e14a258fd716a224b48988915034258b44a441019452172c51640fd818e10b2075c411022d031e00d8083018e1e6408380eb1eba0ccc51185b9145903ae0638799020e006c0758a2d0b8a286a075c0c72186104c0159313047d031e041801b018e1e5c07c8a0706660afc08a40c789de0acc0638331064603ac4d482ef137903ae00d82b309de031c1988323066a020c1b080170f160ee41da80eb10ce25ac117897f04fa1ef4105838881d7006c15f86c70766231c378945b03de25b2063c2b30036020c2778361002e1e2c32680eb129e031c28482ed020224944d080fd16be040cae484111036220415282a70e0615cc0718a09022f1ad4599410396be020c36383b9076e1b6424040fd85da1a6419c88b11036220407e410189de03ac06381010362246a080c01b010613bc1b082b301d6031c28482ed057222c440d8411002e1e2c4a782a5054e038c08084e509c2248c1be8b328203072c15c88b11102253c00b878b0106193436383b907660edc38287070db21b742f6868f01f6111c1d586ba81fb0a9438287070dba03ea063c2b301d6253c00d808309de0d8436380c70202283c4d480fd137a1bc41c5808f082600ac0d981ab1226251c08b829081fb023c0818a1901fa0744a3780a312f1074604788c3103a0a940d981cb03a2244ca13896081fb03f42db410381060ee41d983b70d6a1a3ca2d81cb054a1f0c46281b328ee244c26f80fd08e9040615980eb129e006c04184ef06c20bb436780c7056603ac4a7801b010613bc1b086c707720ecc1db88b1103622041b386b50d1e1b64a2d87050396137c1528475134203f40d9890281f74b0c80b94b0818f0acc075894f0036020c2778361002e1e2c1dc83b701f60ef406386bb04f22084623903509c20ae451d8102818f13bc15980eb01f6253c00d808306c2023c08088c3103a22cc15782e1054a4c5c15381cb01c61a6448980c7284e18444b48960855f26844d482ed0571040600d808309de0d8415980eb01f63d7419b80170f16253c38394770bda040415789a9071316e44d242af8822140c152881b1162006c04783b507d60fc47a88ded0d3212fc4de808906960aba19bc4e1066e283a080c1cb018d03ee00d89f51eba16e44f840eb8566))) (q (ReplayFast.packedGroup 6 0x29e31389910c4e22744cb4095802e525c0434089802e021c3a3898a8037029c48a4017811e025400b80f90112006c05e808d292d02f604a8089002e03e4a4b801b0112025400b80f908260fa40e781170f7612a424e81512a7a055c05e864709c203f205ec089017a02545148a1b0b56288a0abc089017a27bc4f985ab13e103f607e8095002e03e404481170f7612a42089259082602f430b83b51f4e3e449be8dfa81fb006c0448095002e03e408b87bb2a7a0fa40e784a9093a054425a80bd02ae07bc27081cd014e06cc07e41ef93e627c4312898482af022404a81571451073604a801701f2006c04481170f7612a420892590432104c05e8617076a3e3c6fc80352509055e5118625132905461dc8017012a022407c87b7076e1eec3689035017a1d645048a0d138e28445058c6f13f626d434d85f50d82155c21b82930dbe0c8c92f4117884e023a07ec089017a005c4e685f51391006e05e808901fa006c08b84af19e5045e04a801701f202243d980bd07720ed43dd87b70da204042d285a1059e1d1c138410182a2464450f85c312b903f60448095002e03e41f494968113025400b80f907720ed40ab87a901fa0404254801b26aa168404489590b7a282a044c0fd017a0ee41da8095002e03e40ab87a9020212a49aa85a10036195415b81b30111040604a801701f2055c3d48089017a040207ec089012a005c07c81570f5202f407e8101820e006c6ae81b304f103f61dc83b50416022404a801701f2055c3d481e3017a12a424a801b07d603ac07e8a231396282c38e89fe81fb006c1f58089012a005c07c81570f5202f480a85af1412272438e89fc81d728742d78a248113025400b80f902ae02f404783b9076a10a4333801b0b420224256890d0b5e243a044c1cd01d60ee41da8095002e03e433385a1011e10a400d81570f52078c05e8411040603f4044909b0942081c296839b07d637cc6f7862b022e04020e6c08f08520fc400d40eb87720ed404a801701f2199c2d0808f0852006c0ab80eb095a24042de890e81d70ee41da8095002e03e433385a1011e10a400d80bd0caa0ef42e48954817b025400b80f9011e03ac3aa80bd039a109c3dd41cd81d61d540abc0bd020f10a404740eb811e03ac2148107012a005c07c85550f75041e0758095002e03e43688235011e104c13095e881d7025400b80f907720ecc05e86d12932160a00bc08f039a041c00b87ab085202f200bc157085a07bc08d801702ae10b40758095039a041c0f787b1070a0ed40fb835722ee0e841639043065107de20983b90766186c81240eb802e055c21684ab012a073408381ef0f62104c1dc802b003e0edc01481f70d6a03ac81a8105167e07fc95d824283ff104c1dc8351055a2c8a0fbc157085a046c0f7c4a9002d07360ab8017012a073451681ef095210b20f7c095002e1aac13e82ff0f560ea20e6c08f0d9a02f42148095145207bc04a8a29039e07320abc017094a128c05e41039246039c47f80e91235029e48885f51219005e053808f002e419c05e8429002e029c1c2801f004a00a41da906707420b1c17d82a6802f029c1c28095003e005c3cd8103020e27dc0ab89ab263a02ba0abc79b020e02541728157011d07be2e68962802f492c00b40c783de27dc49684e31421005e06383b3002e50b41d54017814e005c3ca8799023507be5af920d1245074e32e86571f4d07362d98a22802f025400b81cd0ad23e4a0e6c08f085215a405e40c7814e0e1404a84130ad202f40e6825b018e186a0e6c08f0826023417d82272bd2097c1d040c78f323d740838963145a16ec51140a7812a023c05380c70f5a055e21380bc827b437c0cc40c7812a029c0638927017904b6362841308220a5c35682710dea0cf40968b1c818f025420880a7011e104c21487b10d8a031c25a84050da20b048a58235027a0a5c19e8b2e827b02548a586c508261044015801f027a426c11382cf03f209c419f86f4827b04f4015801f03ee05444759191143d05463b8895a827b007c01490b8818f023c21480c6825b0bfc00f80292a66042c35683270741031e04a80a70f620bfc05383a1059a1b441934095812a023c05e8429018e045408dc3b9076a16fc1058cf2822b0ee41d98bec812b0a8410b808f0826007c01283b502a2005c08a8729084e12cc25284990036046c82494470c8a0254096813d12a224144e689c5139601bc311962a827b1dac50f85bd12bd04b64b285bd144904560a88017027a0c84362808f07720edc0418429085640bc27387170036045425684950552038c0e986bf02ae26d44e389fb12162564149837700de0bac089812d0fce208c0ff8201131216a4505415792fa1db415b4115822a006a0a8c13d0d8a031c1dc83b70f3e1e7438882cf058610b420883b3003e127425a840512de262c114852d0d1a055c23f895f12ca23cc0f7413d86421a9c0638709027a1e7c3ce842d046a12a424e84b502a207344e98a2b137e0c7418f89ad222a0a144b241cd931625bc0e68251141216ac5054251882214b40f781010a1e045c2d589fc83df07bc31189cb0366243a0f7c65d1f59073635f8a0d1376285c4f989111402287c14986e30d42155c089850f1fa90546208852d1552037432e815082af28344e3828512b105465068369145504f60638733002e) (q (ReplayFast.packedGroup 6 0x5c04387a1018d006e0458017010e009400d87890f421e7406389cd139225bc5bb401b804a022c04a8017010e023c20983b30056007c1da80e701d203ac3d68795131612a424e812d0052028c30d8455003617dc0fc8f731f0e55a479040eb804a2744074808b0d8a025400b808708220ee41d983b7076a12a425786d1093a140c4e189c70f6e271421b84e1206a1b0c2278f6f1a9a352c4d7885f04e21b7c3e280890b2616844e540e98116025400b808708220ecc25787ab0f22271c4e884a9093a140c4e18b630a5a13847bc40e7811612d404a40258116025401282e905d60b8407380e9020e073c25a88e1122224342d5890e81d3022c04a84b51201039e045809501d212d4480911512050096012808b064202540478413005603ac04680e681d7022c00b80870f121e744b78393018e0402074c08b06421062063c08b0d4e0c843628017010e08d438681570c2a0a4415c4025812a023c2148025052e022c36286ad04e21b641c98095002e021c1dc83b7095e12743db81a1011240d404a808b095212bc24e80c70d860ee41da85a10822140c00b83b301d23df47ba8d551f0611e423d853b141626d42cc859303f503a604a808b095212bc24e80c70d860ee41da85a10822140c25a8017076603a42ca85910b2e35147b88f6f0a7626d448589ed06d6044ca7e40e98822140c04580170766288c50f8a0b13e226e432784e106463dec8a58f46818f0ee41da85a10822140c00b83b3140a27ac4fd89ff09c23dbc2ca8f7c804b022c04a8017011e104c1d9802b003e0ed407580c7004a186c22a80e90bee07e4046953d1ee6379c79086472ad23e1a075c08b012a023c25a84a9084e028c01440e9804a0402073d53d048903960f380298052007c08584110a06005c1d98114818f041c04a401b804a031c0728095011619d411a8017011e0ecc00f8029076a12a425a810b243e04040468de71bd237846d1801b134e165407489a481cb005c043841325f5031e04586c5012a005c043808f07661b4411a8271195e0234080402581161b1400b80870772007c0128029076a25bc84c85a1059e1d1c07e408b818e022c04a8017010e023c07384290f75031e04580e501d6055c06389cb02060a5c14c89a5063a26e2081c0eb018e039c50580e5002e021c38c84110766325490186cb217a28944ff850f1aa1039e08b8094818f039400b808711f60bc2045c0e5002e021c1da808b0f4a23ec06381cf208633ca063c017010e022c3d284130f1e19140758a1f01ca1c841d98b31192a195c6ab408b81ca025400b8087011e104c08d87990c36185c04581f71335022e08d841301ca005c043879902a2186c3cd86c7012a023c20883b90766007c0128029076a168484c874705b20b3c16382710206140c0f380c703de3a8c073808b0271054617984130c360d444cf411b812a005c043808f0852109c3d840e5812a023c21480e4822b039c0638ea281cb039408a81d119e5045607280eb012a005c043808f08220ee41d983b50416287c4ba84271416046c08a9025144649644f885f909c23dea072c095080a0edc1da80e512de005c04383b90b421d2c00f8029004a426416c848f058e0b3c30f83b3012a073c0478427023627e41d590250f7612ec09c8ccf21c503962df80e5133503ae0a88017076607ac1fe80eb039a30441d581e9119e25da0a8c095020e073404a808f02a230440fbc08d22dd07be04a801f0052041608684ab0209040e20986b10d6a185a073c0e7020507ae04a808f085217b40e681eb01d625dc60880e5876603920f5c1cd0bda03ac1d98c11075607a446741e78146023a075c0eb0399078e125824d1e1d07362c78095020e16fa0abc017010e1c841d98d2d1a5e3252075c247012a023c075842902a3005c043841307720ecc1db8c110c363da4357872103d605449b2898b192a1e3c81a82b91a59054600b808711f602540478d49192a0b0c9ae40eb848e025400b8087011e104c1d9811507560744083808d0aaa1eec17d8229040e407a04ac017010e023c20983b907660ed404a86690cce168407581510432250c1d580cf0196306487340eb87720ed404a8017010e199c2d0808f085619a43d581e308aa079c07585c906e903ae04780950856005c04387ab03c6079c334845507660ff407581ef039a16bc0ab895b0636093464f8972839b005c04380950f3a104c20887ab03c6020c36280eb03de1ab413886f503ee19a422a83b9076a199c2d083b307fa257450a85fb12ea0d1464f4157802e021c04a879d082610443d581e301061b1435682710dea199c0ab40eb812a005c04387ab0cd21154047842b03c6079c0e681f70d8a020c19880eb01f907de04a8017010e19a422a879d07720ed433385a1202a288a0f7c08f012a10ac00b80870f56078c0f3866908aa0ee41da86670b42268c2d789a4839b15042d789c881d7025400b80870f56078c333879d0826104437a80eb02af0c448ff40eb8d3e025400b80870f56078c1dc83b50cce1684047842b03ce19a422a80eb07660ff45058541142a4fc42b782a482a305440ab85d1242228820abc30b12c1054604a8017010e1d641da895313c248442e389dd13b616a47ae9407130627a4310866306f6045479789e3133a4c6487988cc81fb1b4413840f982fe514a05ec6cb110d) (ReplayFast.packedGroup 6 0x526a19ecaa1067a2b2a198c3310c861df43b58ad08c872b243b38acc8c4f2b2c56487731541189608f802c814f4a8405395e51545187e5368b2514d518561c8808886f32ac43ad8ab486632a845518763154d0c8ead9837906460cc454643e587220e3432443738416416a07fcc6901fe0f941b9876f18d516862b885a08c1f15c42d7460d87e247b22fcc1690b5d17de0958ea08beb04ac02996148b97172c5eb45d5808a05bc05745d187224c322e6c3f126c5172e5fb876117f117262b88c3e8b8705b4ac2419b833603022e0c25b258d00468f792cf107e002c0088fc71f8650022dfc161030a108429d85bb29bd16862d091928b771fe43fb87ed1f8e4d3a2dbc0a3160d16d638c801a8b670624a2445afa32621cc0d3459f889a279a1fbc3f7237e44342cf8fd8852709641494205840a08921c0c21d04920a8c1c043c3888e159c1e14157883a015c0ab407f808e406caeb95d900fe083a2d5c39f06d916a65c380a3149116867f881fc8b33096c916801d089d165e29f86f909d9164e2b391e48b230074916457f873e14fc0dc446d85d2144a0abc18502ad05c699688570626135c23681708afb0a7c19d451185ce30d428842b1a8b60ac22b5c53b01690ac6b1d84dd0cf21622043c225010d05c633c82b109ba03640b8810c8ad358ec0f7456581b200b2159c57103f9041e10e816d020e0e6441a82b28a13098428442df819e4ec2106c0cf2c61022e097820d01160b7a2abd28b03dd15061cf8a5c820f198408345318aaa425a08dc0cb0235146628c8d8a8117022c323451984923632289c035256e0f02288d11b03f1143e169904320d514262bf8fec88c348ac2304505a04a5552280c2010d1d13fe2dd878486d3198c1b444fba67e13be3e391268727177c1c944e78bba1592272c6cd0ba9138e2f0825927cd11ee23d8e7489c31abc00d44ab8aa2590a251c01d22e5128660a92c0893754fc8684499899a140a240c88f21a61c048ac816d2b5d00ae110802a88ff092c1268dc288f73a44747825f1d190cbe86f832e88f31f1c369445f8bc641d21dec22107791156132825321624324a6d902c889f17848a88114886f080452a4419842e179c0d044179b8a15bc6f34413857a11a435b83ce88233d3c0c043bd843a367a1dcc34f0ce10ede0e1811483a3015c0e843b5a1ae38e21d9c25b0bc23f8441443ad84b617847f08c2a874b092c1248aa8874713040f7439b82de48ba1c9c4d503dd0e2e38080be87132f947bf4385874e0b0454d438384ee30ba1bec4d72ad90dee70d816f1c550c7e18f8db486ef0c3c8ae437585ba0b5c0cb90be86e31344a4a436f8bc20964923436b89a2085a1b4c5db23e10d9e96a888c86c3368c6a18db486af1fb46a143498bce080a1a2c39706d90cfe1248bba867b1d8456643398c1a117a19bc2dd05ae065ca8f43338e5605fc43542b585e60ad2197c21501b90cb686f8e2e856f080415b4329a1be0372073c0370492039a0eec01103b90c9e6c490df1b190c8638090c6863f437c6e9430ba1be3a1217cc24f01cf059c07342f1a6ce42f2177c12b2af10bb6460826925d10bae86f8dd685d3159c17042e58fb243549f942e382d641fa170c5e11fe90b061cb96328573493417142b7a6ca3fbc0f742b384920a8c37f833a855305ac8b142a782d605846d942a589fa447c17b94668543027497642938622090a148c20b09b9005e00b8d6084fb005c84f411d802e047213cc0170cd9083600b820c824b005c0924205802e0812138c0171ff109be00b8d3284bf005c9204251802e484a11ac0170c8508ce00b9266842f005c8654215802e48e2107c0172155082e00b86e88407005c9854201802e49fa0ffc01724a507ee00b8fe683ef005c7fd41ef802e105a016c017005907ae9fa959283cf005caea41d198f247e20e7d4b326e61c3c83a8504811b023485841cd8bce0e920d3c44d09d5068e1c6908704e90686b20824282af46d44684153843a46a20a8c03b106102ee00b8047201e4d040e1826f01763fec01686f308864fb2096c2570811046e13981179fc22f0a08ac5e11855044e0198b9e82171214296410787320a3a081c58f0e76196423b85188203469485d40fd97222e5c1de8b9281eb2b640d581a703462b6a079c4db25c903c6ac3940910c246847da8497214903ae0be92fd09a2031a074c2572019039e15180f303b903962b383c6818f005c06c804502a63d540cf82330239029e3b08767159d02562ec8653208d023e07a800501e1022e00b820f042a00b2044c01722b634e43a940878b82410c5b7402b843a373a014c3ff1611009600b8545082e444c85e8afe803f0fcc1f0960107bd006e11f902d2435005e04780950852006c34880170bda08d400f865d142d007e00b856b0035005e0458017010e007c01287891315009600f801b0d22022c362801708260ecc01286171aa6022413840258116005c0438413076a2a2c3c98024803f022c3628017010e104c1d980291f0e355c64a801f0c2d00a6014808b002e021c3c483b9076a1684053801f012a1014a9e81008053007c00d808b012a005c20983b907660ed430b8f73095216842ca8a230d3a27c200fc01b0d22022c3aa8235003e15f2012c08b003e104c00d8691012a08d430d914b01ce005c04384a90daa267c072401f8116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19643c141518cae054234ac3b10d2a1304445446188c22fa2463c20b0e5923161258b6c850f0e5c1248286918704ac35cc03300a6086c90346b3830a36ea15ec2bd0d661ae4a6148bd8cae176412691868f971f2c14648b9806a0fc462648b38cae093489a94bd2a7522c62148a64915b0f8ca41801924dd05e62a98178913b09a446092792c41226e0e1892090bf087432b824b10be00045b0485f843a09a432b824b10bd21ae2a2886a83bb01ec40281dc8e0b194c382488b8ca617641348057118218c43eb8739109e4ea4296488990c21004a038aac910f1c7c8784883a21e2bf242fcb610512002c42f8810910315b444d481b9c2a350c71245eb8bd653821c1c383103507c61a3859703e1219e0be85988ee7061495a450789a2141a0b6c24f089a05b43b94865a1c202fa42fc8050db106a622681a890bb1beca8648578496093478b450782ee141a1e2c5fd2a320f1241acf7500ae3952418ce31271638fa20cc1c304a61062046c253201a0234450482b85260c4412081c7249e0d922d8c5b1177120a611383ab082e08745f841418e7e050228acfc70a29208610c90c88fc3095c5dc450580621f8403c42ad84ba445c0bd82ad038a14140f9481f844e429a40dc81b182d20767a2917f1d411c96a2d83b286df070c12a85e106de1874392918a90372edc60f47e784421f9a281d4890a051b6e36d92188fcf00c45b946d784421b5a3e9d43f0bce085c0e18253253e06823e2d0d71b9d1ebe3d78dd48f8705ec6d547bd829e15b411080512a0622223ddd01d0f6f096c3db4171a1be36e2013c5e104b24f3c0b880268f6f17840118069048648d49d747b38bc237623d7d0df1b6d1eb62b988388f531c3c6dd81851b290a9e1538dd702be36e23d2c24f2abd1c0e12795508673092c2b98702861f05f419c92fc82e305c4187935e8f2f15c476a46418a86132c83c864120aa1e5a3c9d2751ded15660898f2a87eb57ec20440bb8176406a1bac0491902178412d879303ee472c9bc81a0846f08dc1ba43e7840608042a185e320ea4c02079c04907ea0c944508d1d01e508de0bb84d11e3212242a19609046e42f49538afe86eb122426583750ab21e5c0f7909107220f9c0cb82d92b4d1e8e13296448f4322dc780479f806600c4743479d806600c4748479b853e43223cbc54328311e5644686048f270124916825b0bc207dc8e591cc81e746542c080f28f2305ac0b48da08e1f0624387478b9a3a15ee2bd879087170fd43c593ca864b0fd4a5a41db8df60e2a0a1c1db064a050a3c8d2210aad1e3e105912b193a0f3a2a5c4890a9612da3c6c3f52c051e2e3df806923c11e261fa9311292222823c2c14d042d14062c0857908b21402271ce2302ca3842246c065091a12240cd4027ab8a09642f084e3061e090c01381c7039209d492782d7058a0e34aa487272b1e18723c0cf67212a4ad20d4c0d30072131c0b085af232646b40d4902a8eff15b41d5877f161e028c528477f875615b45c5477d8bc2096c170861b0ace1bdc9a183c48ef7194c9c48269112e205c89a47738e021dc62b992c30ee2211c20694c08ee34cdc961476982d614ec3b442ed8ca60bb23b7c21d0ade53323b4c189168a593a3add00d048e100a3aac56f03f91d3e89e8e428d6f405ca8e4583849a0a8c10e856f0d6d09e633a86830b0609e23a4c6730cfe11d49c0415187d605423a3c56f23611d060c1933486271ccc189872c8e7b403c4a292aa8c4b0f84a0786248e6315b42cf47298cba456238ed10928511c6e01993968aa30fbc99741cf8aa2073a38bce3f02be388a387c1871b111c2e1f893968e13197458847078cba0a3a382c5d901f51c0ea7992c28df30b44167806b041d1bd62b3922a8c1f05a43074439897e10e425e46ad875e1ab48cb46f182ba325a375c3af0d5a593a374c321215a547221cc43902491a5635688c08a2b145434a46e38ada2992365c65d0d951b7e029821b074a2d8228ac8b90a2a4ad236ec56f1b151b6e16382748db308742b78f528daf089c53446d182560db2367d10f246d112e33c844a8d9b165460243f784960f4a02fd23b1eda403488683f700bd1b2e2b7938e8d8f0624a5543f783d20fda361c3972a21146e441851a8d83113462191ec8d7f15bc78f46bd830a535235dcc0b01b91adea8e92f1000d07760ee80ec8d5b1f7434646a3884649c2350d64d0e9e1bbc0f744739a4e05fc1318473162911c6aa4802708e11a768f1946503bd189e34e86268d3f2f6c6318c0e8a2f324c5d2851719111a7683283308c87178412a861a8bd7403c2cbc9452c8d1316262859682af05840ab45bf898e16fa1dbc255076d106610a8418804b132c01240bba67602ea238c68508e1110e14c844286b3105432141a1882a0682149c5eb052505561ac81548d371554b2544e78aee139a34bc3432cc51a5604d8d5e84835584120469380764e1a1dcc3b9228511c633e8c6684f3011c238405d80ba09e2348c659178d1a3604d885c8ce30b2c16d8228870753941c18bd6888b168c222437f86fe422a221c6f308861a3a336c2f303e50de61bc8ab2824b049424746638caa39440c28eea8cab06240c38e228c4f189c32a87770efa2b3a32acaa30ede2a92269c4d313c919268a48abd2bc61dfc5684335914a1b5c0f9432b86560cd454a46438de6) (ReplayFast.packedGroup 6 0x117a1eec385077a0f743608da5007219742b683491bda11348c9883f108a310c7e187e52002316c3d746c187ba0e1436083eb039a179c10a8daf040636744848da68d830f741c286c107d6073410a82170982253c6dc885d9b8214fc42e46c186920f761c283bd0d8236946f789191bda14ec36383dd0f5d24662b68421007206241b582171b6e13040ae88bf0b7620fc2d883c11bea0fa4aa246c1870a18843608da9123236a46d384c3083a14ec3638189258236843ea87d921be1fb443e8d9d276e1474483873e92330e142b6836b1b3a062c97183eb23e60f046cf802f04f11b061c2894b00ae107448c8df72b5219741f5856d1b761b0419749198072015c48c924492a3062492287d50fb2434c3f690d5296e350ca6c82eb85d636e24a5c38500ae0fac1b582170982252c6dd894f81a605740c284a0929700e49228d3d0fa925062a4933f07d2459a1c2c38512820ff43454949819e10c24a1c3e9242d25061de8385201610140678d41210651ac218842f1612512c478853712823ddc8b58f6e9283420c6a0944b019e250c4a090831a82512c06786c722d6320a4a1cd4102b63de405a93751e8d25068b58f84927b0e9c3998b48813347149468099250121bea028efe870b0ef480580cf1a82420c43783851d62101458483eb127a3b1a1c2c0cf1a82420c4a08405161210c447890831a82512c067916b1d6a0fac9ba838492833ab41f5840516123af449ed44b127921be1de90831a82033c8058943128e35040ad9083019e1014a358b09289611344a08f951f3a062443794b69283015c94089411f5d251e7c7840516120faca25893d1f51250e2028b0921063504a2580cf0ada43749ba83ab05822a7a4a0c3eb127b0e7c54d493b8daa12fa49ccb51186124be160912092331f5442092ac8ee306643bf4279a87e179c12990ef225e50f413c91ce8e830b0452445b78b6e2e1a0e8c0d302ba0742398cdc51bce0eac11384450d96199c6f545ef8756089c36545b18312531a1dec5ef262a0ef46f38da31b8a0fe41d58227161215bc10e865d1bd6092c41c85b0877b17bc98a83bd1b9a0fe41d5822716124dac48c85711c0e2ff4532842b17e214fc29e8df921d237fa1dec5ef262a1cc46cf83f9161215cc6d783ab044e0e7c1de824b17b24b4c5dc47318ada17bc98a874107560fe41138b0910e61b2c326824b125e11340b481a923361cc43b885d70df607ec6e0492f844e58fc6fe8bb91072095c6eb48739b9237440b4844d10e51d0605883f91612153c8748d1d09060eac2b681990e82089c2b683ab0fa636ec125818502ba1dfa3e9c189121d1d066e58dd1031214f45d0463d90061b622f7d3150fa617bc6d1863d0bce43bc89790d7042e3794132814d2c1a36d22f7c3f9161217bc6d58e070a7e24bc6ff84890a92459c3df86350c7607ec29987411b7917be1fc8b090c7a1cc46d48daf2596435c37d886d02b617ba398c169125e1cc231ec3f90c791cc670186fb042e1304398493590e2210c8e049318ada06a23e9d31507f21f4c31ed1670f7e18f487747d387f22c243e98dfd1bee14f41cf85e721de44bc10b90d704ca05340ad93f71b7121ce8c98873255124be965919c925b19942ed8926925719942ed864520d65082493ca8b0a1e0222413c41d0762026c41385d7242d249633c95569247111c5b64747a2f649ba222c24b0e8d110e99f84152c5d0d662f380490df2094c87781c3225e435c13686f3029a0d641a390c903f20b9c33885790b0246540358443087610fc2224913999e244a2fec6fb0cb617f22ccc4f50b32134626881ee924324145cd491f8d5e156c2c444f58bb607bc33284f509f257c4051930e920303d456a8901160d0a4614881ee90b30ac40f740b985a20b340cf952e810f010c04340a5884219947e3885901721474132873925b9021e33295e70802247416182cf014a43f4043491d8bb619949b2855710c10fee1fd91bc870710ac1c147a18f4237ea48dc16902ba3c02480c127036624022c6c18503123c1a152c58d0549246632e86611c0d10de333854d086d245e37b876e922b062496587f727e5244e12981c321ae085c0b781a0922305eca08490f843a2e02486c3ab161e1dfc20b490b8ade2e02484c185120f0584acf886f90de15fa482c907120a293a483c42708522e92482c42514a51dbe32e876e9207043496d946692032b845ca81ad1619073633381cc91ff510c6d948fda6ea060247dc39f0df6534242ecd9d10ba370247cd0ad255123de667841883e34d0480781c303e21b6a208c03d1a82033c20848f5a75e23ceb0d92aa91df060c0c281891b724be46fb48eda6ea2aa228dc4230312146cb27451590b61452475c17d1a81239612988e491d33dec8dd8f4691cf444477b48839a3a524c44148e589b2136c9f6930291c746548b248e19eb602fa042c6a501090a8615087d525e51b6e2f082552682403c0e19237070e1b6a46ec24d168523662f0825b1fc2523a46bd3890e02556246ac5e1040207ec46748d38bb248fa28ac4230a291b5e03686d68edf092c3b740c782de031a468c3eb228d0dd699d837487cf539c1f345838cba160a239d49f08e51e0e29e87828907539c24148ad87e622b2440c3eb1101233e12a9182919b1054b1c479f806a1e7a445cd1d2cb1041e12481068f07)) (q (ReplayFast.packedGroup 6 0x8843cf8fe285670acc16a80a10172176c0f7803100a619949b2812b074617d40b483c31ee21a6c7c283e788820f7611093450ff50f0e6a7812b098200c4029894f1dd6239478f821b00e20ca43e482e1054609244028a5a874700c47bc83e705de0fa4a4c42b385aa00c415942d58172028433282d522ce10142a493ff1bc2176c02b841d04be36d46d195a90406378a16ac0a10172199416a868b1b450b5605083a305aa10141fc8de085ab0e8c0d380a101723f24a4c80cf1bc237946f18deb259605a416a43a3834e028405c86650bb6107402b83a307d210148a68de51bc61ce4922818909860efe29d90848747069c05080b91f9252640678de51bc637ac922816905d749342d842d58fee16c20d3c1a70171028605c80a105aa0bac2a4866527fe176c9b283a319f6044c0f78e8909a62aba175c0b905aa02842a4866522ce0fa49ff825f0bb6080c17543a38cca152401a844309dd0bae095927523ea1b0477942d585aa028405c86650bb602c417583a3033239f40c283bf1d5e0fe434d8ec30cc20fc45ce43bf806a10741f69089272e159c10d8aaf1d190e8e2ed81ef1a0219949b285ed0c4204ec472811308f50bae42480a085ab0f0c16a80a1017204ac1d183bf05d61aacaba8efc878702e42ed81ef05aa0284036866526ca04ac1d183bf29320bac3558d671f4a239433083f1103d0efe01a83e907f247d41778f8c874719942ed847885ab028401a82b38172176c33284d12ade4f4c1f486650bb60bbcac69275291a3bd2050c0a1056602e412f86650bb615248b393ff07d210146d28d9d242e073410181850fee36bc6d381610afd0ace05c80a1034e0acc6d380b90bb607bc0508da90312130c29d8665014a1fdc16a8da50d3636bc46694c702b61e44917826306d33fb448f930e85ab062429d84c30bb6108433292c10fb221f428e873907d64532159c20d0171028605c86650bb6028412f854922ce4ffc1f48405056636dc0c294a3040637b2159c66522ce10141f4825f0bb623ec41f91ed03ce36e41d1894e814302e405081a70566592429b94991f92033c16a82eb889a592429b80390cca0da216ac5db03de13046fb8dfd03120e7c05287f7037253640ae82ea85670fa420283f91bde3d646f641a78cca176c2cc40e1a7c2169416980888143015c05c85db0cca4d9405080e12c920fa4202921703de200c41f84c123da32dc16a894f0fae36e442793490b1e2334afc8dd711ca0acc6e440e18172028402b86650bb614dc0d383e9080a485c41f91ed01c1069e29b80a100ae19942ed8fc9019e07bc26081a707d6485a1b4c1690ef90b569228df6834f20fc43680e1089a464c2c984e881c325446fb40a187a200e433285db0162153c9e995f107d2101490b914d107e13d405084ab07860da2050c5db03de133c3328753124e233416a82d31fda158c070806b0142168a05cc3bf01723a9c1fe81a700da02c41ee8f8122ce12f41f48f732b1a21be47d87c687bb00c41fe85f505de0f747bd40b9834e21bc1df80b900da02c425e8ea107de073475585e7042a080c73c89091d4524660188053285d23ee4a09167082a250a27dc3ef09f521be0d380b9077e01b405884bd069200c4029812b042a1f447738f6f044206148dc8fc500e11f4609583ef2b1a49d40e687cd1dd23bc486a816908811e4eb2f958c8283089c1d58b5a81730efc05c8ea50842069c036862101621b840c487d50fb2434c3f6887d0442085c26087931d4614eca55851d1d2a437c4428e79228a05023c9ccf719f21b4c0cc82791d0e089c1d5890a8d93417c89440b9834e0efc01880530172353c6a8812b044201c43e487c70f9a1fb47e390d524923bac3698f7902d211047c286670aaa2c249ff83e916ce3dc205cc1a7077e02e436480310f262c22364c5f507cd02e60d383bf0062153c05c86c92a8a1e4e1f482ee8d931b843ea87ed1a860ef477840b9806201b405880b909a2117c28385e30d921b143388bed180e0bba1f3cf79077a3dfa1dfc1a7077e1f441f383f1044200d402980750f8e3f1c2a4806d016212f47589273267e135c73f43e78fa20efc0d3803500da02c42a484bd07e20f9c1f8879325363e3a3c9cb012b1a49d443787c687cf152426590bd07ce1e4caa984ee8fa30efc0d387d11d7e212601a83f12be91f461df81a70d5635cc6ba83f124ea4a6c7828fa10da7153c22f46ab87e200d417746359f420ef47d4444387da110a25ec3f9203a019c3df859b1a3a12242a493ff0402020c31d86350a66582435290910d1e04e425c86ab097917c637d865b0bfa17c430246c187da1b4c22187c68be717cc37045e58a7e23ea23cd62f08f10f761f493d2877f56640d34279808e09e21dec12b03121b849269534816f0fb420e803500a64c0428384470dee0efc423883f109222547e387d1016e4d8c13b94ea870b0fc417741a7877a0e140d38da31bc20f746f283491bc6015c20e95a9042a36d21eec3bd070a069c6f08da31bce0f746f18057083a56a4363831e87bb0e140d3854f1b460ef46f08caf1962117c0e88db4834f0e141de83dd1be217942a48dab07d6073470383491bf247b44229001107e05a429f933f0982069a2f2c3dd070a37fc1de8df100ae36ac2f28df9089a596a2f2ccc1197e153c22f81d11b79117e26893010bca) (q (ReplayFast.packedGroup 6 0x36c0f79359078645fc0f386e707d206fc0298221039a02e40c28ecd1dce21bc7fe40b980a61304050917f04be176c3329365017200cc7fe93970f9210748698f451132096c9638f7681733b3405c8f1a839b3ba47b78f1d030a107438d41bf844e0284af8917f04be1b9c6f18de1039a10fa068c0a501423074045829f01410296068946b0142433c10a8011014a0ff47768de71ef6036c8b3818502c2131c1108f7307d202e620e84a1000a4e5a052c0b101a251ac05090cf042a011400880b90dce06fc48981e30756089c05282a504420b942b7843785e22992172cecd030a0b92178cbb901462ca2172cecd1e36241c1f781cd1e490a966e983891b8902967a380a51e3a0e5c48b41b5883a0fbc9cb40d1802202c415286630172028402282e507fa3e047768aa90d161084264815f0b7616fc1cb8de7036a3dec60d812708ce05f406842e581620a940cc86630172028417886e7086e179c10b891303c60b941d382c108862922172d63b0cce15549ff83ab044e4f8417286ef09ba116c380867929561cd435f8baa88b71b2c78e4443874e0b042db4437880a033c6a090831612512c3a042f181720a9405881990cc60284233901102fa4bf42a7850b019e091c48983ab044e0b941cb82f104422c0c5bd815f02aa1b2c76642f1921a057c6da42e5844e40a44858f0e854b02c405088a9019e03ac05c82a51f02379c7bd8aa9031214ec17286e0854b0284058804502de02bc06384db1152033c07580b912260a9411380a505e23c7c1948389872e1c043b742f1875614ec36382b31e1e199c36540a5844e0eac78e856f2c7e300436586670711004605080b1014a542400885db0cca152406d82f1085a0fa4202839303de01148bf9359078610dc029822108d910de2ed86650a9207bc1c981e7085a101406d8665086610b41f4843704be0a9c11382f10b8210fe07e83a70582028c5a38b1f0a7e361221bcded039a096c07e43c3a7da2aba008c0a5014202c4022801100a600d410a83c3044256640df83f126c6144c3e387971f8e49cc2ac41bf8a9206fa1e1c8f70141004605090cf28d623dc1d58227042a00446de8df91b9a05842b8821d165229940bd80a3074a2ee2008c0b1014208542a48045002206fe1fc848901b60f843df80230c76047429940118142433ca35821511ee02e405082a7002211fc02280b10cba0f0c0c28907054e1dfc85b811d086e06fc6fa8fdd1ba10f0e6d98db1034e546a008c8ef1b9236e4b1f8ded04960fac00841978442299208ed36f023a065a155c4050859036e2a493fe814b02840528665183a219c045c5db03de45fc022866526ca58ec1e18aaf04c201fc987829101b6116c836843f0556155434d93e10a1e2d5404584ba8787176c0f7917f008a19941588fed0c2e0a4406d845b20da240c051853084f7430449e40a5814a02841e1959904f50f0e05085f312260e8e01a806d07e24dac9f2427b8226244c79c40b992220282052c0b90bb607bc050829f01623074b1d86650d1645fc1538199014a36ec6fb83a301ba0e5c0c283a71c062e645838a490a7e028c9fb827b170d02962ed81ef2c761994050917f014a0e8e34d93e11f6e1bbc26e867901c3096c9fe82e0814b176c0f784c10cca233416080a507f2038214fc6650bb6134443340fd8cca3fb482d930e814b592429b8189014a447205cc0b901fa0284058829f03320e8c6fc8dbd1bfe52940c281610b7e108429d8aa90b7605eca638a3d0aaa381a1d1c0b1053e066407e80a112220a9c22183c31b7603740c283a28787062436383c31b6614c448380be8887028448888ef1bae0e8e12689130efd0a7e07e829f1bf237fc29d90df155205ac05a8df106770fe448a429f814202c407e816f008a22a405780c70982091c06c90df07460f0c06e816b0e020e5c49e86670aaa2c249ff83e9020a37bc14f882710660cea1e1c0a10d8e14ec4898dc30566199c2f742b38e660e9c16080bf0df6197c15943a3915205bc02280af048e03646fb89131b9215cc1b58b0907d2041410e829f0d250dae6eb83970e660e9c6fe853d0cbe1bf4159d43918c903f60508405019e3504841931512922c2421794132a16056c478944b048e193408880fd128e2aa416091210dfe3e741f58c5681fb0284a8582c10ada2a7a05cc54f0142119c0be850b25fa02e40aa90110852199c06780b106d606641d1818501fa37fc16a8e0681fb061405084670786380c1cf82b301f90f0e0c280a105aa15b4489822707561f4c6e843a3816206646dd8dc103120b5629e839f1729069e1f58db68173153c050846702fa142c37b904f09824bf41239011019e02c41b581992ade4f4c1f480b90142119c0be92ff0a16470c0c281a71be219742b68ba90567244c1d541a7a6ce119caf6914d0fae213c9d3934908ee163c323906b16aa12ec1369250817336f46db865d104e15b43ca40a181720acc2a4866522ce0fa49ff825f0142176c0d382031d4239e475181cd11f605840c28eab0fee15fa0d3c1a701720acc2a4866522ce0fa49ff825f05aa028493a87d11dcd0ace16a80a10172176c3329365056633dc75284210dc206243eb87d903de417c86a887d09820e8c751853b27e6147474a873904c657e43228fed261e3aac2ad86af298e524c44243a38cca55bc27a8ea1245e) (ReplayFast.packedGroup 6 0xe422fec53f073e30ba2f9cb65232d156633485588bd71964a5d45598bc209649a640df8cd21784807934104aa190c4a2904b0e421c348a1804701be1562087c10f22210a864409620801b0a8400684230bd60a8626385d908460a8434680090fea55da2f7d22f04b6178459a959d243a18722f5c01324a917068bf82610b6f48bc2d8c04703e1140602982690c610e4634183910a0116961fc87be8b47020c2558d5287230fe480e80691a3a12242a4957f0a5a0e443a8954d24a242d22c9cea907923aea2c8c3f908e115f676b857b8bd623522b1c6572891157e90d81148ab3403c0e18945005a084413a45359e8e013474b452f8986457a287d2ab150d14061fc901d00321efc2448d1d0d02133caa693d1208a4da2277d64f1e6113a65be8be103562f52267d28f07c112ee1fc940f1a3a007c0278bd1090e49bc33a868318164a4444181a089570ffc8b343c987fe0f22251c5b1249a4912250c6c90fad11c63df901d2c1e080a18bc6750d060c5c238448b90ca0372231c14f1f4d0f269e984cb08c6391c1e48f610d5e181c0f7447b990a35e223cd5991ddd0aee02d8ddc8483571412c85e108b2090415d91d9251248ac0e488f2857709642f084690e2a0a4c41581c7178a0aea120c2590bc24ebc12084a288d7302c471445b80b63812224d165009e302cb14443fa226115a1eecfad0cb23eba190d389215a0c821ecc59517e50efe12d81810b2206821b5c21b0066417c40392d686b34e243808397065e224c10c88370afa4322197c65327120e5ca5f42eb88d614d2136c42103120efc37041bb8dd202fa08fcedf009e179cade912f06b21bcc1f98d1d24de10ec471411d82d204ac2f24107809e4594280917280d73f340e491a280b7016c00880b1023e137c1ff804d005215248b38083020e12f402493111142080422c846903760cdc88291d927a2157c08e806b047e192c89990f883ff092c172411f80220ffc02d916701061524014804d0162041c25e909d2622080422c846903760cdc5f782272c7e06f408f83a70582060458f8bd507de0a9a0decead1de622dc6f6411f8022016c05883ff22ce4c442348459010615240dd833700b600442a483ff22ce020c058931108b211a40dd82011142012402684bd00524764882855f04ae047411f806b8a5e09b4245811f00d6218a0ddc4d7217a07fa083d46b00b504061268706810f159c052405b802200a402683ff00b6021c0ad909d00924c4445081012152111c2b38247020e05a40b0816b1cfa3a0c73b8b6d2b5639fa083c1bb020e056c85481bd116e0ef478141bd9cf6057c12b8e968377369c0ae8db8810f016c0088029009a0ffc04384df26222284080844708b2159c0dd82b906460bac0c081bd065e3afc45b8f04865f179409589091cf90c8e78488b71d850bae8548247204e01240588199073e0b941758e7d1d7e0614ad5844285d714fc02488b702563c14a6895ab0dfe0372172d4cf25510ae66d48e031b7609ee29f839f030a1fac8dc41bb80220ffc02684df020200a40dd41bd8bb619941318291261d06ee1ff827a810f016c0088029009a0ffc84e8101010e37dc083cefd116e3ada043c08705723af445b8f02810f37f40438db8820301246a082df019e0604a11960b0ad20402043c5b1117e1fda02dc011009a0f6402d8087020e05ac197410795720cba043c0b100b6056c9708011005201341ff808702d205ac6a09311114242a422384590ace091c08390df155233d42bd4107820e1b843ea90d3188248f2083cb6d1b5d021e058805b02b64b8400883d9005201341ff8d412622228422c8087020e06ec3c5892c837718d475c410799720baa043c01102b642a412383ff1142159c6a09027031200a402680870dc21f543ec888f21aa437c16081071d7a059c05f41078a7a06ec09591af1d2d021e2f690df06d5016e008802907fe021c02d82e500220ffc988846908b22284014804d06460f7402981071f5e35ec6be857a820f0ffc4508049009a14fc0de85db0cca2ffc15793650aae037468081071a4106f675f839f006206f21eeccbb197a15ec6ff4323802222842b39311088e0c8c6bd8ec31afa44140f784db11c63cf42c1832e86474aa443a88950cbe547419741bd82560f740de42e5802209ee98884470312475c940886d10ee014c02b92cb100215fc6fa405b80220f64014804d07fe21848d0827b00b625249ea80cf1a82420c15284a7012e512c47881e901ba513cb0581ef029a0c8a13dc043125a43f448e408780220f64014804d07fe021c13d8eb71f4a35a46b39311114211642348567220a15ec0f78fa109b6197c4718f3110720cba13dc011005201341ff93111142116486f82c105ca32e465b827b05d715ec6fc42e583121b8415c87d91d7a43549d5427b8bda1ccc1d38dfd1bae1bf4126827a85730bac3704087802200a41ff83cb010e016c7d28fa11292350484182a50582512c478824701ba1bf4890405b831200448d0802907fe02c49ea80cf054a129c1d382c12356556c524805b27890a960ba8d4081fb179c332933b04b64d9496380fc853f0ae496041e782d644820e6d05f089106fe33393de81a319941fe40b9a29e02fa052d145081a17f2050c3f11be1004600880a501a2176c332854907260284a84936522ce1014058804504be)))) (q (q (ReplayFast.packedGroup 6 0x1f6486a93f321be3a72080c0b300d2014c02d8101031217d4251829f02c23a7486f8e80820302cc034805b02023b042a4811d1d8a088411f84fb036a135c0c28e80847f00d43ce8bff1d51047602d81011d8215241cf853f0eb2137c2f686fb121208fc7404101816601a406ac169025600c42208c270ff502ce034805300b602cc06a811d04ce04047608169025600c41f3410180d202cc06a811d04ce0404029805b0bea59542518ec51d6611dc0ad816b07f23a741f080192b55099e02d8fb10bea3b2208ec10101aa02cc02d82671f623e7c08e853b0675099e488833502020354059805b074e099c1aa8fac84cf0114034805300b61b8425187d902d6058486a8ee301b2099a1aac39f008a016c06e816b0dfe15ac783816f01b248bc4818b48866b0134059806900a6016c223833526b63e0a19ac447009a01a4029805b0a76062437087d921aa4fcc488935b1e9904767d9917f017d040606a810107f20474205853b122a4b2c1aa886d088e310419a440b823a17b406a80b300b6137c7d8839f0df62424783891102de03740b5893c86ab01141fc806900a614ecb2a8915259611dc3fb83e10042099c19ac911017d099e0c484a32a6a056c87f411d82020fe42f680d5016601a402d84df023a111c9888309089a3b0476489091d02437c29d8915056602e208ec10107f20354059806900b604742fa92cb1d9221b4620411d9d8204747d840d5816601a4029805b0aaa03540808267066a053c1848049003e49bc23b84472caa3b0486f92771e0d0cd613393ff0106016c1fc940f1a3a01a402984df029e0c24024801f24de0c9423b84692caa037488792910b0618c2184c05b1d5217d47c1426780d2014c02d804d1222099c3638307829e3e0a133c14f1e990406059806900b63e5c2fa86c71d6624447ab40d5816601a402d80d51f2e3e6c29d81890bea1b8475987d922fe43549f98f5681ab1554034805b07f21a6c9ff8fad0a7617d448a8ec52ca6013466783a31f0d02ce034805300b6152405980d502020fe434d93ff0f1a1efc7c3864d0b1e088401a935b07e24d8c22387cf0a961f04272410181aa02cc034805300b63e6c33493cd044212ac1f4846d1ee90356059854900b603540fd827b091217847cd40d58166016c06a84891f3e3e6c77c856b098e05840c28f570afe45fc3fc85bb1d661fb420540d58166016c05880d51e1618d477c40d582020e7c29f85490a1a016c2638161030a15ac2bf945d0ff2099c86987ed098a4edc09f830901aa20bc4168869119611f43a28c8b18ba135482c410181661524034805300b63e7c7d983f90f1a1efc2678f8b0cee156c089935b1e86111c1308335096d02ce034805300b602cc080427b83f6135c39784d50a5908fe86f8121874e1ccc62f41018bda152433593ff0956053c7ba40b38bda01a4029805b09be04044478121047e3be40fd814f0cba175c7ba915900920ffc1e6931101661574af791a2847f1524034805b09be09ea090c1010fda1524034805300b6131c0b08185276e46cc183823f07f24ffc24487bf281e048432684cf0ac24dc43ed881504420d54144423f9d66053c0268f74820301a4029805b0faa04040b0818524e24dc4090814f1eea013445b88aa824301a402d83f92c7a12243df940f099e15840f7826500da088411f90f921ce028c12b8121044e2c0a080c8110a9201a402d84df020209ee9ff878d0106064423c410180d2016c77c90df04423d5c1cb8100816b0ffcb2e40b39dc634ec0c88f5680d3016c03480b304f602d498a946b1c963e6c7d68fb303120a7a05ac27b02d602cc034805b08b638242f0853f0ad636fc0fd8e01016a0cec6f9456b8a7e05ac26381850d7a1fe436085ba84f702cc034805b022a116c15d8e0922fe437c6d68dbf02d209ea059c0690166045422d85590575045672588ec816701a402d816b01664c54a358e4b1f3615ac7d640b382d60c6c034805b08b63314661825b0bc219a434d90f11be61c6438680990ad6380204cc5e103f61a947fb811480d3016c03490df01320aec05986c70d92380204cc05b019e420c98a946b080a35040ad80b90aaa160c7ab80dd00ae02622c1c05b0d8e0e2432240b98bda137c39983a7058245ac05c40b380d2437c02d8dad05761b1c700820100b61b1c70081fb0bae135c2a48cc3198a137c0c8865d0b0637cc8ac8dcf111a2fbc99f83eb1bd101a602d84df0b7e1bb46d68dbf02d2131c0c2894f236624246f987ef0fe238241fc963d10861f642aa940f0dde095c383809f0c4a014403480990166380413293fb0f7d1c1e86b90a91b9e43346f446ef80b6137c2df86ed1b5a060415d90d70b06373a376c8fd1a8116fe02d89110b7e36fc771946b0d8e3c1a2dfc911009a17b402d80b102c206142df8ddd1e9a420ca359635048e1dc22dfc18502c201342f6805b016216fc12686c91f0638040cc86e7ac6a1dfa364c701049a0e5c022804d0bda51ac6f4865d071215b43028dcf299a225c1298219102e53dca6e46c1a1a6226235fc9111551192e10d828689ab135437681ee8c8b094c79d464387f218eea07850f84b617845e187b72c36143a31ac3f90f75121e02491ea852317843db83e1090e0a42318d0a9048647340d0831122f50e460b481fe8323135c2a483f909124afc267852d0322) (q (ReplayFast.packedGroup 6 0x1606380691172014c211805b2b5249540028c4d07d2459c1fe804d0f1a3ac2063d46b00d2108c02d84df197e099c0638aa904da37c41fc901d032200640288dbd015e56a43e1426d80d2195c1348423118216543ed88a31222437c3178dab1b7a10344a740c784ce51ac6608cbf00d2016c26f831b072e031c1248dcd0402070c5f78de704da57846f8426d87f212240c885a5099e1584a4740c780d251ac32b8cbf04d2108c02d84df018d099e034946b0cae32fc134842300b6137c123825715520e5c063d4491f8206146f881911b79019e0db800d00d209a408080671bfe033c8419315080a4f7c1238f950c9a3f041cb811480cf06dc006806904d204048cb87db102a019c78288b90cae2d0c1108f81048e0a3402480af072e05d455440b5808a05bc06380ae80cf014c0db800d020201a421195a91d7e013445c8f80801b0404034877b001a019c029919716d61f5c82f80b501ba099c7698ccf287639f2133c0690ef604040338329016b01a404a858f0ef615542d2826709ae42f413688b921be3d1469880b484db17cc034426780d202c419b82670d2a0fa4136426780d202542c785a5001a342c133426d81620cdc03491970fae213c8b380832222099e03480950b1e16945b5800d1d9e22e477381fd84022fba033c069001a1dec2aa805b09be07f4a3582671b66227442f8db71b620fe4244901d0f7e503c023825d285a333c26780670ab607e49e893c90971099ea3580690ef6016c26f90df195a064411fc89d1ba907f6034800d0ef6040413380dc836f040403481b703fa1dec00680dd047e099e86f93751b7508fe08080690ef603740068b6b047e3c24af78f3c847f01a48cb87db10f21f5444780950ca216b4a8241fd836e01a4134810100b63ebc1ee853f073e517478281fd1bfe465c3ed87d9102a4354145828d048e086c79c8047015e056c0b7844102563afa0fec06904d204048419315048e3f047ca41b780d21524a3581b722ce4ffc1f481fd047e377c6f8423f87d201a4211805b00a6465c3eb87d920be213c86a958d047e239c0b0818524aa15fc00291271f3908fe1f4854904f611dc249849f07ae13f475841fd836e459c1f4854927fe12ac02d815728d601a43bd800d0d2a06d43d791970fae417c488958d2b323a820dbc05b0cd506d626f80bf0a7e0aca0abc5490cd610ca077c12b01dd04f68bf80dc8203040406781890a761434034842300b602c413492b50ed21f6486a887d0a5e04f405f8157023a244486f81b503fa3a0c00681b683fb17d4b068dc0836f095c48880cf1d8e36bc2e089291d26086c5bf8b7908560a0c5c141b5837251740b48e8282af01a43b484230312040495a87d910fa14bc09e80bf21aa1f7413480cf0a76130c28680b102ae10ac0db81b928ba05a40fe868d036a45fc86f8e8283fb24cc49c8980836f01a43b4842303124ad43ec887d0a5e02fc134850d016207f40db898f0ca60a0c0da826312cd07f6af7825d03322e141418b8e836f01a40c492b50fba130c346876908461f6443e852f017e1f5413481b522fe06dc6d7960d21be37020dbc0690ed202fc131917f0a76130c211809b0bea3a4c35c81ad10a506d60348769017e381c2fa89111d8d055e03487690846062408092b50fb221f4297813d017e1f7413480cf0a76130c28680b1171a261c0cc8d0f20e21a340ba95ef185e2ce40d68af92ace49ac8bf96251c0e3d0410d8bc0827b1554080806903124ad43ec90d50fba09a4067853b0986143402d80b1027a24442ac825721be06645c6893f17121a340ab81b928ba05a473f415784fe30645bf413d8aaa01a40c492b50fba1da4134853b09861434058813d171a261c89f868d185e2aa4b29825b18760a0c60b413d8aaa130c29d80690846062495a87d910fa147439c851b08ee1f743b4850d00b602c408e893f0d1a2aa4b29825b0a2e2e241418281172a24dc5bf411d871a4af413a4101831214ec28680690846016c0588269256a1da43ec90d510fa14bc080811d0aaa2a145278c190332437453190df2051047605f9423023a24a412b90df015a06640ad8a43148209fc0dc411d827a2912080c06903124ad43ec90d50ed214ec84184051a8200f4123815b036e049c048809700a208645b08653022902ce2b7883880d301a4110811d020202cc034805b07de055c01a9599022606d49f28fad1e760e6c2c64157823a0404026806900b63e0c29d81890dc24f943ec803321aa3c8c9f98ccf1e990476080804d016601a402d85490442055c08e8eef09ae53ec27d80331e45047603480b30442055c2a4810100b602c401a9599022613ec26b857d1e1504060348221016601a411f812b0062014c03887c71f8e4b040c1884b083a56a494c810100da016c1f7855108ee04742c68d131e1a344477785490a660ffc25582010f322fbc11384e8823b02cc03483ef0f8e3f1c7e582652582060c3e48805047e4a6408e805b04ce35e46bb8309062e01241ff83cd21be2fbc2b380dd03fa3cea133c54909ae1e4a11fc11d016601a402d8ec10a9208841f781571d0207ec26b85d709f64cfc3ce823f111a57bc76287291d39055e20e8053030a495400281b4823b0404059806900b6130c29d81890bea09b437087d921aa4fcc08e8e810e7e055a08ec0690bea016c29d81890dc2) (ReplayFast.packedGroup 6 0x37dcb2781d30fb637f440a85591bae087414341d18226016c0028dfb0a9212ac9ff8de32bc237b209ece4b0075044e02d813d0dc21f6c40a81130076019c00282690d7230dc0e9864b025609548bf81d084ab14d405f83ed0d363d4209ec1130076019c0028255043609a435c919702561f6c40a864b04f604f475b427ba79a459c326828d073e09ec160425580ce0fa461b41d18ab23af2089c0670066014c01d80051ade35c410d81131efa01341ff83c726223aec90a812b010a01c47d18a830f8d044e08980668077019c002805b00763e9c13481d11bf21ae48cb87db102a04ac32586bf1d710746002803b00b63e9c134806728d63e840e9964f1f521f6c13688150c9a510408a403b80ce072c058909d03a24c541fc956f04ce0ff46c08199007637fc0c48227075615c4487403b83a20fe41338d812ade193402d806700763eb435c86df0256244475f403b80ce074410d909d2ade0ff401d842103121c2a0e8c255053e016c157845b019e51ac9fc90111f5a3c2c0e88ec4855f0acc067909d055d0ace46087db102a09a42a7909d00ce0abc6a0840502fe10d4554864d28810abeaf08de6853f095402d8f9b1be209a40678d4128d64fe4808815b1f2a3bdc9138eb084ab427402d82551ee622e47cd428182fa413a12ac0670066153c14f825505010a7eab480668503019c10d8033213a016c7c38fad07da4f9212ac4cb09f5094616e82cb027239120e9d64f04d209520e6c269084606242b14101a43a56743d9406780ce02c402381cd04c2074c080943f25fa1b6a0fad075093241d49f6850283e319f434286750d0609420e2c4e7038a15dc115859d0a2207d2080cbff2036033c00282811bc607c413481d30cae57846f6869b053e37f40808df6853f15241c9922f04c20fe4244901d099e1cbc2bb8d3f166e4c8a140c1f104d22ffc00291970fb61f5c40a884f0cae088445c9111051a3dbc1cf869b1efd09ee8bf8ebc83e3406c06781d3000a37ec5ff8f7d006a48bc1308047016208841f893e51f4615ec05881f083a7142400841cd80b658d402380b1039a094c0e98e47287a08f60e1827b1136306461a823d2a56450a13dc6830bd2523a0e9c1cd1552016cb1a80051bf23e9c8cb8269072e1f6c40a81d321d9073602d9635000a50fc66795ef1bf23e9c75c8eff0d4622dc3eb81cd1ef5099e24183f91a39095632c87d910fa1f6c45184230e7614f40c49597231904061cf873b25ce14f43ed8815114621e414684ff0d2101a612a93390bc240b49a0838704ea0b6c2a78597058e0dbc8fd81c3089e05cc2d8406780ce001405880691a4a3ccc02d854928d6433c26583c91b9a3a3c79082371e560fb43c94069800a02c402d946b0466347c79a8dc911723c743c6826680cf019c0028f3300d2402c6e6406980ce3ce40028f33213a0e8c790406780ce4274033800500b6013479a8e8b28fe033c6e4963f09de04ac02980312409019e002801100ce3c740348e4b1b9101a600288b91e69019e00880691e763c8c03380cf1b9e1b8401a87d720be00ac2e6406780ce392c6e74067a5663cb480880671d2101a672580691b9622e478f406980d20404af588b91b3d0406af58e8680d3153c0348dc52c9e0ef43ea8f250fda1c7c6a185071d9901a62a7803900d20e146558dc72c9e120c3ea83571b6101a60c4806725821f543ed87ed10f2350c6d885070dee1c7c3c18dd080cf00e41f682ee80af15b4439400d974a2e9c3118ba2800b001403482690202016c058800d11821f6c3eb8815109e015c033866904da195c8888cbd0ab2037c06e94411b95019e02b8069001a23043eb884f0fb620543ea90d3000a09a408086572222377c51f83e900ce0124026931117fe111c13d82af01ba0b8ca208f3c84f7001408084df082236a40b482b880cf392c6f2405780d2003446087d7109e1f6c451805707a20014134842300b602c42a4946b00ce195c8888595147e0f6c31984770e7209ec29983370346424413390710bfa37aa133d46b00920ffc37c848680cf01a4006800518064f32006c00502020034033869b0cd2099c6f7826d819e10149ef4267800a040403488b91ee201345ff8eaf11863ca2033c00d00d2195c00282690202019c8cb88b904421f6c40a828d073e0b047c2917f00920abc1914067801a0014080805b0162190c013ce4b1bdd0036034800504d2016c26f80b128d60034033826704da37d46ea8cb5196614fc1cf945d004e36da136c00500b602c4321426780ce15240348657000a09a4211805b00a6465c45c82210fb62054146839f058245fc0db84890f1a09ec75595a91de106de6b28d631eee0ffc2434067801a51ac0028069279a1a6c1f483ff00ce22e43f3881c80cf001434d85591ba90036a35800500d2108c0068811101e1fb44208fc7232e22ec03393cd0d360fa41ff8db71bc230748f68da480cf0e5c18d946b000a0e9c12d88d500ce089c12480c7843a2eca006c39728d601a432b800504d2016c0589441051a08840068067863651ac00285e111aa07ec6e8856b1b61003634d8dc7196a037a002c06904d206dc0068067018e465c3ed8815000a2aa41cb865721d9001603480c7232e1f5c427911100d2031c8cb87d7109e016c26f88b91686168c123800504ce05d40c890a91ee5099e473878d1dd9))) (q (ReplayFast.packedGroup 6 0x401c7a3418580ce016c002818521be3c0448d80d318361bb46fd4185800a016c02e8f7d0312019c7af8167072e052c6fd93151f224b043ea88412c6a47cc79a414b831204ac89c86e080bb0624210801100b600140a58d6f1ae20ffc988845904aa437c7af8397049a017432e87a32891017602d80050296019c12a90df1ebe0e5c1e3856703123cd420982a3030a37ec067805d148e2a3c09b94ac84ab019c02d80050dda1e820a5c3ff2622095414380cf052e0174253842e810302047ed8205264e052cabe405d9a82056c067931507fe01240c4850d2356025caad912d00ba01448fb924508721f6429b855521aa0b040dc4297ac6a0a1e12a83ff2622111c0c4806708420a2c029803102561b8414387d50fae01ec82f80710432435c0ad879b011d0a2e00280111bae09340ee42878dc21f6c40a8011000a194c1348b6b226a3c4a12ac06702e2093e0298031025612843704171a6ea019c0028269022605c20eec397007507460088397053d073600895010a2a22320c2c011049e04ac37081dd0fa904c601c88d08227034c378407d95ce2b943118ae280cf044c03e80670dc20e5c1cf87d5108206141cb909d026250fc45c8e94826300445b588b902610616008805b1d3a3b2484e854f287e05fc3918ea92a4e3a42089c07d00ce016c0898dad1a8205fc1cb8e9c8227019c03e81d302260044b2787db114609a421088d30312194c28680b1213a06142029083019e1194123819925d616f4525418580ce0e5c03e80111b46368416e86ea82270b0416d8dae80fb004402d80051d7601f46d39315113a3ab203ec0050022016c75d8b6b1d1633f467f8067072e3a5caf78e7b09921bac75183ff0891019e002806700b63aec03e84210226369c84182470309044e002801100b63aec32982b3232e2dac3ed8e8b102a0a2c86b824d06a63a5a07cc0472879019e008805b00ce50fc72381d101f25664b1a8dac81f30a1c033d09d0022016c07c80671d22044c6cf86ad0992073473a824d0615044e02d8e912106091c0e6406781f21434008805b0bda02c4089824b0312019c6d68d4108ca056c3b841138022092c0e640f98842004402d81311d52092c13486530b6501f603e811301f204c4a1f8e4703a31084008805b1d52074474a4131a13a3a1a089c0f902260a5c0028cff1d460ffc9888459026209542358e968263044c00280f91d460f1ca2783ff262233fc14b850d016240dc95882c51a1e06245bd8adf172201bc6d380cf02610a1e023943f05c6073207cc2af0226004402d82b901f201f414382bd1d22367c73a84c90d590a1e15c80f9008e0a1c171c01100b6091c126943d1d3a39dc26486ea850f14340588189050d03e615c943f055e004402d807d1d22367c2ec86530d5a1404260873b01f23a4a15cc2af0022016c0028ebb1b4e2dac35682551d16132474b95ef1cf50abe0898005210635041ae82af04aa3a5a157c0cf0a1a02c423282ae8227044c008805b057250fc16d807d1d22367c84e85d90ca61404743873b0d5a3a4c16ec4c101f101f6008824b00f90b6e0bf8d408573001415993751b4d0ace008800500b63aec329826916d6465c74587db102a208414642af8332062452441138226001474b909d1d2a016c74e81cd048e420c45c8da0853f09340e641138226004412682550842143402d80b1031200ec7488287a1ae09ee0bb81990b510956210801100b6001475d81d1849a06160c4803a82270044127807d80b610840c4803b000a3aec28680b1213a3aa40338dad019e4fe40cc8a4880cf004402d8421031200ec0028ebb04361b847f287db1d662054a69956e80770044134934a804f10542ee85df0c12551a008c27b002209540e880cf022600ec03381cb01620a1c0138de9198601f4a4c8227005638240c28df304ce08dc2c681991c0214f45bf4185802209540e880cf022600ec1f58be10a7a08cc700407d802207440678cc5022600ec03381cb0852089c015847305760e5c124825b0bc22ecc30d871f074d009e14381d1022600ec03e83e907f2009c38f825b0bc257a2013c1d1019e044c01d8ddf1bea074c119802680fb00ec12a82690022074408980670162087403e815b023b10b40419499019e08cc12d85e103ee48b4b0381f109a2133400e82510a1e2f0ca47961b08ae09d433b82d9058e04e4247933c80fb074403381cb019e00ec1139499050e004408980b100fa05fc0bb80a3013e0e9c1608bb3177e09240d188ff030a2dea03ec1d100ce072c067803b04aa089ca4c8011022602c458c8b270466096c2f0869d023a1344581807d0d650a1e12a81d1019e044c01d80670396014c10d8287186e3fa413486b907d21f6ca4c842d102a089c326828d035a0b040d9817f164d0a1e13d8011022600ec14383e9293208cc12d92fd07e23aa47c583bd1f050a1e033821b0066014c7fe93e50f921fb40088113007608cc12d85e103ee4bf426884c11d8216348d98f0684f7427408940118226004401d42558a9e044a0e8c11300ce072c84e803b027b2a2412d85e11fc202b45e1824302ee1c948e740118022176c332936506e9044e01d8e4b007604f4334864d00b6044c03381cb000a37ec6fe963f04d2074c1cf85e11bee0a340fd880f1b723f1c3b9413d80b6044c01d8067000a04f46fd826903a2) (q (ReplayFast.packedGroup 6 0x3c9c3c68f1c80cf004404a858f04d2014c01d8005021e019c7bc85a51edd019e00880950b1e2374134810f00ce57bc5a1805d00a6001402681bd008e017412395bb00b612ea033c0530076001406e85a51ea10176029803b0022016c002946b262a3e8c44e8f8c80a7014c008805d016202542c785a5213a026c03382690166043c7a240b380a6150c265801100ba176432980b10a021ce4296848516d64274033817f287e345c01240b180a6150c26590bd28d6427404d80671ba632bc05a409b8136019c02e80530022016c058909d28d632bc11b80f88137017446e801080cf01740338053002251ac02e86530bb2108c2a180b30136092c5b594f91ece05c41f4888d02ee05fc7e38d8111823752059c0112b3250fc029801100b651ac02e80b1195a08dc11f409b80a6150c26590bd28d6026c65480b51b85017605b809b00a6132c0f785d728d602dc059801100b60aec0bf943f298a21ac6e784470dee092c02e40b78166014c26585430076016c84e847b1aae3d3405ac17f087d02ce02984cb0a86433c02d8005016202cc84e946b0b26355c6f48237006213ec7ba40b380225664008824d0cba004402d805328d602c466182371be6132c0f785d70a8600ec23d8201222641d47b093010dee36fc1b3860080a700ec008805b00a602cc700909d0a9e033c98a90831a8210142328f8320223e5c0bf84351e0e3b0406e864d2bda253c32287d5081a223c3d240b380a600ec00884230bb2194c84e854f016603740bf943f1a82372c6f2824b02e102ce84e8053007600440338de5262a0bb47b8406784d222cc00840538076004403380dd11ba004401d805300b6427418340678076004402d80b102fe50fc0338d791aee3cec84e854f0496086c7c184571fca1a2433b8f9704ce095c0e486cf0b1a06645bc4067a87e05fc01d80110bb2194c8cb809516d61f542c78d231a42223c420909d0a9e3c7c22b80350dea0f1202ec5730c064b0a01dc03b00ba014c008805b0bda001402680670166118c7be40b380ba014c008814f00ba465c3ed881500222dac1348067007601342f680051e3a333c47440678076017437087d5111e119c0be854f0a161bdc00892fd048e019c32986050ace02542c7828109821ab45b58045033a013486b922b04aa34640e740678076017437087d720be153c233817d009a0114029805b00ce02cc791821b1ffa00cc03883e9024e510cac192228167017404dd5990021019ea65803a80bb00ec026803b03120044002805d00ce026c6f19315113a3dba04dc03b00ce09a40088653084217b40be92fd1a82091c97581dd10be08646e982ad1b89019e02d80051efa23ac6f4405d807601740c480b10a1a0664008805b000a019c04d865d1bf615b484180cf2826294c0888a5081370174033801100760624058850d0332016c2f6817d1a8215b486b802b0756089c5c0406780220ebc01d842101361764329806702fa4bf42a78467048e4c12033c0110312001437581d10f0213246dc8ed11dba033ca11405d80761434008805b000a02c40b988a9016a033c2608dfb0dd6378a01dc01100ba00ec059846502f202dc033909d0226374c13380f985da3782033c0b700760174059817908ca019c02d909d1bd2052c7a640b780ba02cc133803b0aa6141c37b817908ca00440c5865303a602dc0e6824701f211fa0e9c05d0076154c0599301088e004438286530a0e1bdc0bc81cd048e0934a1e80471e21052e1cb81670295062e02e803b0aa602cc28386f72602111c23281770022016cacc865d06721f12059c05d0a1a00442f680b1213a02cc8418d4103320624123815b0dce02cc6a0815b00ce017484e80b10a1a06640c4818b262a20f43f887d90992016cb27894f1ee9062e98a801100b6062c777889d1dcd062e6a0815b210658d412380110bda1dfa059c0b300ba4274008805b0312044c6da8dbf0f0207446d8943f1b65044e12780668167019c0598269022502ce058850d0842019c02e80b30332062c84e801100b617b46f4815d02260ebc8ed82650bae439c91888570efd02ce03380d302ba306a01dc01104f6176405983af00ba019c2108189081e074c01d8781287e437c76c427b83120a2c059805d00ce1434008805b01620a5c1d382c110ae0a1c13d83bd0cbe35046e787ad05750a5e145805d02fe437c6a080b300ba019c28680b103320a7c2a78296853f004402d8f431c123c342b9821b07ed0a5e0c4805b077a14f46df815d16190a2e02e943f074e0b040c4805d287e0a1c2a7853d0a1a0b5454e8d0d21ad0a1e0c4805d00ce1434008805b016202fc126816704f6052c6a08e08816702cc02e909d050e0954a1f803b83121084008803b03a6326212ac1d31e4902ce02e909d00ba019c00885ed2c460a2c12a82db01650a2e14580108167004402d8f8b01663d32145c28b1a822dac0e98dea85170174008817f04960624210803b858200ea143c05b016209546a0931502b60a1c41a84a31f150a1e84e805c84ab0174033909d00b637a41de8f8a82e300442b983af013605c498241859fd6371a0b8c4470bfe405c961405d830a019c00886532c9e09a43ed87d7102a417c89a825500ba24640b8405d830a01740c48067084200147a386ab051509560c2964f0faa223c00885d900ba00148419375048e) (ReplayFast.packedGroup 6 0x2c8427b81890a761e340a041f98002020432994f9043a092c2b7809b040e07e412242078bda18846a080cf262a056c89d81d3047e4c442239295213a00420fcc653010222842b3821d0496026c98880010c42089c16e8bb517ce007c10e8a5f014610ac5908be101cb06bc24b8ae8813701b440f822714be0dac2158bb50146204c5f08b21011b06c41474081800202041f9840105ba062c125856f06d655ca040c00101020fe40c540818bda0eac1f0800129f208740e99315044e22c4365402d80aa144a000c6530bb217b4310859500023ef43f4885104ca1f0401680470102026c2b3808d07ae115412981c321ae58d41738c3521ca07e4122911b068e4a1c104823d0aca0a1a046c04707a218841e78253038656f486b90b1011a08ac872952b03f219c4230834723cd026e2ca85d90ca600043f48fbd10a21f04426888f0ba609dc7e940818b2a194c7f5856d04ee174a016c6530b2a00047de88510f82054c2ec87e90bda00b41f082af0ba609dc7f5402d8ca616540008fbd10a21f040a983d10c4200b407285d2805b088414f80cf111100062ca83d10ca617b4028800100aa2344016820f055e0a7c02490831a824dd406788610802024c048809b0c16326c18082d3040e55f40409142841f0004005821d0ade203436c402d808e083c3108253038608ac016843d21060ffc122443d84a6011c612824d0156033c12282b905664c4421e846a800701541f78ddb000654da227c6b1118d112e35788c680271a249ee400f8026003c9324449898614ec307443f8ada401432e86b6887352dc0a041d791f2553a0eac3f1179d023e1518167006e092410d812b01da023c0ea87e500161f3403840ed8256202440587e50f9e03b400481d6884714ec6a181870e39001600288308843001440d441d800a1d3a208c00509c5102e002871687ef001436e43e7800a14621dac00507690c9e0028326865b0014196437b800a0dea154c00505510f86002939887bb001467343db800a33a21ebc00519b10f360028cd48793001467143c5800a38b21dec0051b2d0e8e0028d9887370014732438d800a38921c3c0051cb90e160028e5286df001466b4367800a38721aec0051c310d5e0028cc886ab001470a4353800a385a19dc0051c150ce60028e0e866f00146654335800a397a194c0051c910c8e0028e20863b00147114319800a38aa18bc0051b110c2e0028ccc8613001470f4307800a389a177c0051c850bb60028e1285c7001466d42dd800a364216dc0051cb10af60028cdc857700146c942b9800a3632159c00519490abe0028e30855b0014717429f800a362a14bc0051c190a4e0028cd0851700147144289800a39a2143c0051c210a060028e1a84f700147364279800a399a137c0051c8109a60028e3e84ab001472b424f800a3952122c0051b1d08fe0028e5a846f00146ca422f800a3942116c0051cc508660028e6a83bb001473741d3800a39320e8c0051cc1073e0028e70839b00146c341bd800a38ea0dcc0051c7106760028e3c831700147194189800a38d20bcc0051ce505c60028d9a829700147274141800a38da093c00519a504960028ca282270014670410f800a33b207cc00519c903be0028cf08193001466f40bb800a33ba05bc00519d502d612992fd04f102ce39983a717b902c639d841f0a7a21ea035c39311b1019e011920e80bf00c4077405d891a4eca01dc0652bbe22d498d8fdf0bc2096c0fb8fe104d609bc0248243015a052414983b923c2529c1584011807601740089635210600142f6862100be099401e825721b2033c6a093151cb23fac2ca8e4f23421004430960b00d644ec64d844b193a501c1228e63024a2b1418c91e30e9e1554526405f819e0014058865300ce38d4727821d00be0a2472c852b101d019e01e805921b209ac03340b1800a00f432985d920063fac44b88170512086410e8e351e4e032ca0b405d8076004402e80b11ada3b8406690d91ef602cc79983ab043a15c453c8a6504d608bc112922905ea2a5c54f8a91063a0452059c05d016235b46b580412b3502c6064805c8137010c2008fda80cf10147ed405d800a392c732403b8076195c033403b800a364c6f18657002200ec6fc8feb019637b4032805d23b90256065843280cf00146c980cb0c42019c22e84331bda01742ca80631585019e01d86210cd615540028d930196188421783f31bda351c2ca90dd2c7e089c533405d800a364c06580110186099402e87ff102a0a2486e963e80bb00146c980cb018200ec6fc805d2332409c6e4963f028101760c1853702b606e41cf85551bf9016e116802c8077004401d40538196406a01dc0051b26014c01d8dc880a7001465c80bb1b2500ee065825b043a477a008c03b0e6e00446fc805b1b920924029405b800a364c12390da80a7375c2ac839f1bf900ee1239083002237e412380051b26436c065963f044e02b47f08a5d0bc207dc2588242802300146c982470496436c6e440058022019cacc80670022001402d80530cba017401d8dfb1bee32dc2ec95e11bda16940c8858f24fa36e2033c05d00a600ec008805b000a019c6fd8de31bee1e3444e8dec80cf0174029803b00b600140338fa31efa15243c6804d1f223aec01884fb09ae1e82033c0530076004402d800504d22dac08780671e62))))) (q (q (q (ReplayFast.packedGroup 6 0xae41cb80af0102077c0fb84b1018d020612d9083004e45fc2ea80690386071c15c83970c42493c0634069834207da013c0270022096c84180810572073400586210b4216dc14f402784b6420c04082b9072e049415986210a9e01a43348027074e031c02381c503e245a40fa40c7844e0a7c1f380c680d3195c3108069044e0a7c1f38d7e8103096c84181cd0c4216dc12d90830636002c113829f043a15c4040801102fe0dc42a78333062e08dc0cc815d0e1e2c0a040c25b2106002c019c1a9064d002e12d908300160acc0928245009a07345ff803306360c9c2f0855902e202c411b8085078d00ce84183e721060ae40e68227053e104c10e95ce8017002c026800b01c6003c1cb83d704b6011405585d522fe188432b82210066074cab483ef0b2a0abc1db873d01be10a41d38c548067038c007825b008a02ac2ea917f210618848e987b70342017c0e18429055e089c19f400b84b61884005822100661e7c94281d300e31edc1fc805f8bc2503c47a83e28067096c01995692416017c176825b0c4200ccab48447011e017c15e826f07fe090202fc62107e618ea019c0490bc2472c99d862105260a5c943818b23a60fcc5ab926f281e0dd49628630800b0abc10d828704d2001412480ed000d002e12d86210b6d0026019857107e2087c9d68c3f0a26211c41f800b0012202c7e18142801f09a448882868003000400f81f9001e017c0e6891107120ae202fc5ed0002072c04080e500e2017a072c56711420f82038c21b0066092c32992df1fa5017e000824b003e086c1978033001e07e40e582270102194c2ec85ed00be4c4445084470ace3f4c44688911126225c42d905f100e400440b8295000e0764147800b03820e741ca8071036604a427884eb28d2101c40c862d1045017e1f083ab086d003e0fc80010396089c1258653003e17642f68169001e0f841d5919b048a086c21b400f800200dc00f81690396020412581f92622228422385671fa6223444888931f86417c3f188072002039c00182eb064d000e01b821b02564b2402f40018006000400780e5024e053c1574127803e049c13490d702de4a0c19c40e58002007c0fc81fc801f000400f81f903fa000400180e5001d053e45e82ac824f049c00f400f8002000c00f82af024e09a2000c00321be000400741078a7e0e7c8ba4001999e007c0fc8001048a0c5c49881cc8003333ca168047003e137c0fc8621020e0a1c18e8423045e00040e984890b4a0fe426785870b3a004c2ad94f521364da2083cccf003e041c941833a820f007c4988ccf008e18848ea814f05da01441fc8624801f437c001801f0bda0abc184800f07c206a2007c911052d000e001831b020e0cb40fc801f0006041c0409311088e244418484c702c2027414f8621052e003c069805f02821f7c7a4878d0315041e00f81f92bde50b412e8ccf02b6041cb09800fa3ae21b44388fc3001e1f8c92d831700be0cea083c04903f256ec0838621046e000425d823e820f07e41ff854904a2041a000c3ef0001000e00f81f9000607f615c829f024f09340b583588007007c310820f055a049c12981fd01ba130c00184bb04dd07f609383cd03f9083e00f824d04420cba046d0dd053d007e04680c9003e06240088621041e052c1ff804d078e15e42c0931106aa111c22c80312a6e0b6c1c5822d1ec6220c1c6420f811a004400f8189041e57bc45e82ee841f0234107826d06a9083e04683bb003e0624667820e84db023400882078256346c802408d840e05f40bf8177011a4274310826d063a09a41438397250e1b440e98591045d09b684e808d040e05dc0bf80e581ca083e0fc85ed0c42011c104c2530479081e84e801f040e435c1574207803e42740468207048e552a103c0af008e0abc072c3f101c9023600f81f9053e435c0fc909d048a007c14f94cb039a00e4a1f82b9049a0ebc2ec862102ee0c5c8c2953b1fd60fa444682dd294211c411b408187d2020200fc01f039617b484e83ab0a9e07e4113856f0c9e1764103824502a252c4125821d05ba225c5f892b3102e02341784207839607e41139309043e072c2f6909d075615bc125954b177229940e982f104ce095c205401f83f2072c113856f0c9e17b431080112c7e4c2412582db2a960fe40a593111142026c026801f23460d5424a84970ab604ac57885b915d907e6b1a81f926ea081c107946b2106091c6a085d9041205bc1a983390ca642ba104c209075e083ca359083048e4c54136823f01ba0c1c20d929684db083c261853b064208248418247262a3fac1374209840e083c6a09315050e05ec0b78208840f083ca358d412106091c98a85d904ee107c261826d03a60ec4207853b0642081a136d083048e083c2ec85ed05a609b4326822b23350b4e107844d075e4c5484182471a82056ca3582770986107c2ec840f0a76075c2d783c50ae6094c46b832c84ef08bc7f5823e845758d41f0420f819e01b438980108413074c134831d0762106ca904207863a05d413441f9880222842b39311088e01b41e5946b009a00446a0815b2106091c7e9889111261f8c403900123ae05041a980e726ea0372072c0810ca617b4310800103f2062c98a8227053e088440f8a5f08562f8407283e107562f8a072d315044e17b498888a1003e468c2ae8afd01ca) (ReplayFast.packedGroup 6 0x5fc13c821b00e24a0c806824e80bf006c0e5805f01c6040203ec00b245e06f400d8e4b074601fc194826300f901fe917805f0036038c18d810080bf006c00580e300fe0ca40b3805f245e17bc0de405f801601fc1948e4b0746006c02f812b01c6028c110808b037a0a8c1248af5284e2ec2045c05f013e01fc00d80e30db501fe005805f1c960e8c03f81bd245e0884038407f84c6002c02f8e4b0746006c10d807100fb42a4127807d04f601fc13c872b0a9e0dc42858319088e3d8a03fc169089a52dc438905f0fc6000a03ec263001642a41278e4b0746006c03e928304f101f62a7833280e3002c72583a3003604ac0ad809f02ea05fc18c827901a6108c13d9283049e01c42828447239101c600580b7021e0fa4243405f8016392c1d1801b00be0ca41318a8927c6403413c8175049e075418c405f8016406c0de801b0546392c1d1821b0492045c725892904b62ec200dc07100be176c0f7801b04060e4c03e8354803701c400d83532bd608b2038c05f0036137c0388353183a022c038801b009a0d4a038c05f0cca12ac02f85db0726137c0f7946b00e2073403ed17f01f901c602f83930bb619948b383e901b6137c0f7822100e20b8407e800f0ace45fc01682ec80e30e4c2ed84df03de0c6c07e40698bb619949b2807f0785017e00d800b021e09ec14080b7072645fc60e83290632057c026824f00be09e4a3583a30012233c0de405f861e080a00dc00b0036017c127804d0501017e286805f183a0134af5808a80bf176c0f7866526ca006c286828706ae0b7c2848297043a089c1e3802925160d9c19d81990cc2061c5c1401b8036017c33285db00d216641aa406980d20834af582ba80d3096c2868c1d22fe199498792fd04160bbc1cb88cf00da0624040821b01e9017e286800b04f20a0497e901122fe03ac0be8261019e0ca40cc8319037a0e8c1cb815f030e086c5838c3d1605006e005805f050245fc194816b0036392c1d1405f8cca143429d806900be01f48bf807080fb1a2c0e640718bb619949b2850d008a30740cc820d024a1c3c15c839704b63f7cb28930f07ce2e1c5c487a7088501a60b5816100d20aa460e833880d3176c0f7866526ca098c8bf95f9261e3fb41ab833b119a1abc2ad949280bf00d429d85db0cca130c00d826307e230ca00dc4c3006a14ec286800b0036178412d805f2c0e3074034819900e20ca41bd81bd072e061c1248443170e2e243d390f080e3137c1dd821705623fb202fc4df050219949878fed1866082c82d83e91611006e26f801a804f22a4045401b8016178412d8fe11fbe090c056804505021e140c0400d986a45da005c25b0c42003460e85b7004e00342f081fb183a437c12d908300160eec3108221044e006c334869d05820e9c5d98bdf14ba049c39d80e709a208b200dc2270bc2188430c861b0d5e247c9fe801b062a478c13a82d9058e084409c805f02562a1c1769569052d017e5798aed0c462bba006c02704b6420c006807d0cd2017c03480c680bf01f401386210b82088412d9083044e01c40068a570856017a03ec071001a1784005825b05c2186c2b3809922fe156403e8659073e30841ad869726c207da04cc5e104b6186c17086af00160eec034855e80e300342f0933b004e096c841807100d2037c08982ef03120e5c10d80e10cd203d487887190e1a026207ac38d045a06640c38b79187a2e1a070c2ef072e0e9c1138bb281bf096c034800d0bc2009c8418887018f0e9c113822105822eca006c5e1004e096c8418621001a01c403480810466221c1d381270d3a0b0406382270442153c2e58bdf0ebe2f72063c5e12312007405784f903ed02061778249031101a60e1806880e3178412d8621010201c40bf872b1a6a57a4215811c80e318842e080270016096c0c4940d00e20b6a040c0270ab218842e085e104b62a240568fe103120a2491b824304360e7c1a08a5c801b1784013800b04b6188426f800d015602b47f08045246e4ebc121961b03020c441a083b90ab2159c110854100f9003626f85e10016009c01a825b0c4202048bf800d0a6e10ac21382e10c3607dc2b384c10bf20cec0b08c3307da152414882ec801b0204006805f885207dc31085c1004e088412d9083044e15648bf85e1001603842b387b300be090c9b0940f06b6037c063405f8016009c8bf855904b6420c31085c1044e088407085670f660c3418883b9068602bc06f801900be031a070c07d0a7e0fc45f0407d86ce06a41e2400d8ab245fc2f0825b2106188430d80e1275e090cb0d81a3069e4a741a192ab04ea0b64163813901ea240403e81af001903862f0825b0c361c9c38a85590c4217048bf933b004e420c00e81c7039202bc1a7835b03be09d449482d70d1e1a9406f8367078a108c0ee40818bc2002c01383bb04b6420c3108069038e070c0408239249e24a407381270cd243c438c80e0824f02fc124819c81cf137c2f0875901be10ac17083730c35037e1cf853f04422f5a040c25b00d2070c00583bb01be092407383a7033a14fc04040e78bc2039a06fc25b0bc2002c1dd80df017e039e82585b521e1037e005825b0eb214fc1d3808183be01a40e1908303ee1bcc8a1962507060202063c1d1281a0672040c5e107760b84270861a804f096c841802722fe175402280690386)) (q (ReplayFast.packedGroup 6 0x10cc2aa84330a6e379405d83e90c4237ac35086590e76022a06dc24501ba10cc1bb80da81bb02ec33483f91bd60914310842501c200446f08d470b2a14fc55d40bb886219a405d93d71bc902ee6f58245085e14dc21880e10022188428684c30e761a8405d931b2bba4ecc13281028177188412280bb1bc100566e98015085e437c06d40159bce374c0738de5063e038400884c307d2091404e8015030603740604015883e038400885d9048a0264a858dc51b4600dc0b291db211e005431e40e787d2379c32980e1002209141bb8db5098e0264a858dc51b46059406980e7030604fc3f98f150f8237842ca815281cf0914060801926a503863108245019603846f280e71ba6001c0bf886b0e46055a073c2450196039c86e8dc481cf09140708de5072e0c6c06590111b46072c15182270466379c1d581cb0ade08745ec82b51791038612280cb2022368c07080d30276039c0b190dd1b8a036c058925b012a37ac3f9866910161d546f340e7848a032cafd8dd281c309148838db481bf1dd432b916d1bd50376122805100ca598206dc5491bca36d406d80110a6e031c0c3841f048a032c32c873b016214bc6d1887f2a1621e4a228dd281b7091406585450aa640446f28deb0162368a063c5551bd502ee6a38595158d027e0c7915d03f608ec06240998196508a005c751032a002a045cac1156a1094566408596ea3194a258c288103020c03e84ab0a9202049ff8085024a0dbc171937d000a0f72042c0830129020603e854901060aaa03ec07d05360a649078083059e0b3416182d105320a741e480050d160f740cf8125045219741108b830b9e061c29d830b17ea05642aa83a922b602ec33d869e80fb020c03e809500fa0b34343875701060b3c16883c9016e09d40cf86810102195c29d85cf171e2eb43158bae81030b341678275016e020c3408657191e324c3158c3a80fb0b34343875701060b0c2aa807d079202dc05d839f075217aa03ec555059a1a1c3ab808300fa02046ad8d8301961a2caf98cc71d36358a040c55501060b3416183a9019601fe93d833080fb020c1ff8077819610c2034c0050002086201dc007005f0124ad6800480370e3c0444007800a001c2ef802f019607bc26d83b3000e006c002402f8bbe001413187150c3a006e029945a800f001400380cb1512441c46c400b871e0312003c5e103de001c33c868909b2006c00280530196098c9f18f4f00320074aef85890772090a003c1ef000e002c00dc00503de032c12d8fe1048623640a680ac8017130400280cb22fe57dc9f18f4f02b605d400c802f09ba030c06082650a42149c2948433001640f40028053019610bc21982270cd219341f48183003658fc01d806900e300446fd406980aa298c03a87cf102a0a341cf81b31f5601dc79b403b9ede3ab46f68ef3025645c47e291b2803700140658433085e014c113866907d2006c01d8ea11e3637840db812b043614fc3fe403b80763694a518db6807708848fa8a630a7e3ad200dc3b1003600ec110805523ea236c5338a6f14c2298c03a83d50a7e417c42a86291d9100ee01d853f1b5e528c6e0403ba6664cc4aa181511b3d006e00d8de91bd6371429f821d07b1006e110805514c601d429f87c91d563a64778400b800a014c065803a800f046c002c01b1c96002c2ed81ef098201c403e81fb09a2001c00282b901ba0bbc134853b02d220ea003c00b0bb607bc03e84d909b61344038866526ca001c034930f0c2e0ffc9448fc901464b82034c029238d001e024800b0bb607bc03e84d909b619949b28e4b079e49bc37c9288800b002c2ed81ef00fa136426d80690016176c03e84d100e21994725801b000a020415d818904360a8c07682e9000d00161cb801b02ce002c2ed807d03f6392c002829f02820abc21c812b0a76414a002c07100161994725801b01c601fc12282e9000901fe2d0801a80fb01c400585db03de006c071807d04060efa03ec07100161994725801b01c601f403f922f0ace4874042829f06120504156812b068902160cc80e3010a059c1518b0501162b5c3d4408ba2322cec16081ab0aaa2cf2042c19905720c8c06e821b025605740c383d306da0a0c588407f979a002a03ec0710016006c07184f5030101c6042807f00fa002c1318fed0ace199498787270bb6349cafc801b025601c40458099056e156c1f8864704ca47d40c48289043a01e41cf86610f95026618581a90191022e0428071077601f400582631fda19942ed8d2710b10216005866504c64c3c3938fed0bb607bc9b281fb2b72524c2ad892a80e3002c3328263261e1c547f685db1a4e07bc9b280710192052c042917b011501c6005866500e212ac005807100fe01f433295f91c960abc12a853f043e1524113866117e901c603f800b0cca098c98787150bb6349c0f7801b22f601c4045c00b04c63fb4afc804924de24b203fc00b04c63fb42b38665261e1c5437b85db1a4e57e40f784c126ca392c00d82bb024a05a42cf8245009202142ab8747125901f600582631fda159c332930f0dee176c69395f903de13049b28e4b003648bc02385092b7623940ad84d300fa09142cf82ba80fb04ac02f859f00e30c74211822e80bf08b414485ab0719002e005805f037a098400d80e30b6d017e03e800b1c960e8c00d805f04c6) (q (ReplayFast.packedGroup 6 0xfd46d6406ba13a001a019c3e9000e40440e581cd07ee017432e88a702e200cc04e8049288620e415c4033800e40440e683812bf60ae2003c007057601c4015c2732146179c096919e800f00ec01580bb00660054042806b000e0fe46f8857102a206a470292cd1b55021601d802b0066005405d88a9013e36ac2248dfe806700ac026900d204e02ec01d81cb1b56095c2048aa90826060470283970546027c6ff9061017234dc70383a70e76312a003c0bb000e01da015c08501d20214a858033049600ec0e580150ae602cc1f48fff29f2211c44a91b101a200ac2aa809480570eac113866700561f82068cdaf0352437c42e40b3802a15cc042950b006600ec0e58077085e193429b855501664e4c11383ab01a2113410e8da507d62f8a068c57304964b0c07d8847081a22542fc91b11b5d02ce2b980b31b5a550c1c88e08816715cc12585d91ece466c4498daf21be4004acf806a810b00cc125803b010a02cc00a857301a2031c1f480770c9a10246ee85d91ece466c4498da1200222a42aa8157054e122a068c42f07d2031ea7c84091bb902ce04280330496072c813815b0812162c32e90611bba02cc1f98425044e40a42d386cd1ba902ce98888a1088e159c0eb8fd325262382042c033049600ec1cb816b0e02102432e80b30e6619ac04240b3807602cc04580b98aaa4182059c701006602cc2aa8095085e19341f487028167072c01d83970e020eec2b98733074e0eac630403380ba00cc15c8701016600542b9816d039a22a4298806b02e2131c32f853f0dd102ce15c839700ba00ec0e590270f1e089c32e821d0166199c606403380760c6ca8581cd006603a404540338ae600ca058d537070d0286353872c80cb0014554816b0735014e2b785711f11009e0328f3d00a6380c10f80271d86077411380cb2b9a046409c830505fa0bdc1628a6b14ba29640448699072a29bc457803b11923ebc3a1865d0c4219ac36b4065a8660772029c405262a3e640ee80531f5e35f47708f85019a35ec2918fc9008202847d8405380a64c547cc405383ba35f486c8ee104ca3e1413982a11f61009e0138faf03ba032c808950b01723e92013c0651f3207746be8d7b009a3e14aa08e0300aa032c8088053004e3cf48e88fb08143054479e4065828a077202ec0bb00020e8a003c007002a0ef4217804d25724e842aa866b204e4c44450818108d202642c286070ad1001e00380bb00d601743348fc9085e01949eb83eb1be637d46f780b128a2369202ec3eb00ba028205dc0050779001e1dd800721ba0eec11383ab26d637342b88be280d702ec03580071b7901ae2f680bb002a01ac18b80cb085e019403b81a701a236e406386671b82217437d839f2a161ccc1d38c58818f069c6db83171b7e351ca40406580ca22d49d995df02464022035c3170196031c6dc83e9017600541fc806b0a6e15542a48dc11b7652947ac8d9d01b636f42b6865b2a161ba46d940db9b6e02ec00a8317004e036a035c3f91b6e02ec00a831700d636f4af880db80a636fc0a88db080d70fa405d801501b6425c6df94f900d5036e2f680c71b720fa405d80151b8221741cf853f0df6542c09040c787d2031c6de80d18176005418b856d019640446ce80390782211cafd90dd0812225423f8fd31b7d031e00380bb862e032c0178dbd0176370432f83ff009a4ae49d08d9d1b7636e40b484c30df61d6a05dc555062e032c830406ba1ba36c200ac01500d6022a04ec0150116027469a408b813a0914ab88015048a032ca858da3017636d40458de51a863f0c436815d013a02546f38de321c2031a05dd0df002b09140658015017637a204ec0151bd2027421486671bd6022c6f2853d21ba027421280151bd219944148dc4813b036c04e87f30116379412280cb2022441c1b0409d802a37a43338deb0116379406d853d013a0e9c6e9839901a2093437e864d112a21e430287870b8a153c62940db802a37a43338deb013a374c1cc80d10dfa1994326808b1bca09146f187330a72036c43a889510f2547439887870b8a171c139912518b20dfc5f540db8116379400a8de9104a034204ec09d1bc600546f486671bd60344332864d0116379412280cb0132542c6e284171b46092c0b48c2c813b09142a792f48117091406580151bd209140458deb0cce5322045ccaf1962091400a8de9013a374c06d8de30116379c04c809f1b6a567c856873081b7080c2a284cb1dca341c2f186370a5a18e406184930042490a04ec09d002a37a418d80bb8812091204ec0cb0489022e00a8de9048a199412f827100d6126c29490d080d7091400a8de90bb6199413991fd04b20da43234015848a005418d80cb0176027c045806b1bcd022e0708011002a091406580bb013e36d4263809d2712022c44640bb802a03840088de50176379c2ec8653049a42ba05dc2450196005418d80bb075a005412280531b8a09246f2831b01c200443108669044e37ac350821d0dfe14e439d8bbd182644dc5fc40bb848a014c6e28de5002a0c6c3108397017619a41138deb074e1a8410e873b17bd02ee00a824500a6371406588a91b460a8c18d80df044e195c10e845107420bcc5e54015848a032c00a408b9e923c546f040159ba603840088621002a02ec06d8de5011610943348deb0d4214e4ac8408b81b6) (ReplayFast.packedGroup 6 0x6e2047c02900ca00141f9931116ae1ad4463806d011e089c8d1859b115a0f7c24b82210a762fdc57586fb02560d9a047c06d023d022e01b82ed07fe00a40b4812b03a200149888387088e179201bc07d00ca482c01b808b06aa11642348113220a00a4223808f000e21842b3802905120ffc002868b019e420c9ea81ef07361934253809703d2468c0c4963b10720a94177408f82260ffc095805f03de136c5e88189011e437c177408b806e482c014844700ca00141e385670112001c045835d06ce231408f829681130f1c2b3802908d20014463804909860ffc34580cf1a82420c9ea864d1d3e512c25384a5012e44b40f4960b193608140f7917b058a0a9404480a7037605e2045c00501aa05e40958f630d8648f41e24037a416111c032801f0012420c129803680d7073c3748328806f019400f80091a82056c06783c70ace00140358281037a073c01b91d710ea21c440587e305f203a4194406b80ca007c00480cf078e00141ff800106ba06e429d80e9022a07ac151839707a2501c2ca8c4f189215541d3401f800a09e400f839a80cb4274035808b011a402c00380652ade02769be82ec80cb402c003854f00ca0d4c1ab83370c9a000414086670da60d9c0cc833b07e214f40c38920811b00141ae408b800a01ac03284df2016001c095808b04ce0234012801f00d20a2c6a18d150fdd022e003806501160236095808122e21f243f68841200a08641ed8d430da60a2a045c007004a00e426f801f016101ae0358085800a0e12035c001049e01ac038d00b000d01ae032822f050e0dbc2a783d708be0c746a18fc30fee1fbc82f815d0cc600c4095806b0a7a095433395452ade0fa4a9c81d280d73f3c1434065a8d6132c10b804680bb004413c40578a5a454c29940478012011c0038005003e0e6c2c890cf070e4a1c1ae400989be011c00280010012015c1da8047000a000432b80070442012485481cb2ad2089c1c3825716ae0fcc93780651552468c59683970ab619ac58f87ab1699015e004804700020014003838500ae011405782470002001411083f10b920ed202bc005008e00041c2800706ba18344229001000a00040ea828b089a0f7426f816923ae01a494c8191070d00260028047000201741ae8009009a0e12004c04702b60014000800700ae2aa402e835d02de0a2c1dd8045001208240dc405d808e0004002800700ae137c071818100ba4a0c1c2405d808e0004002800715520ffc9888459088e0f1c35a8031000a00041ee808f037215e4a9b8883070d015e000800502f605d41ae828b00ae111c226920b0709015e00080310aea3d8c3f280690f9a00c400281d5224e0e143c68386808f0094003804702b609e402b832902f605d414083190256034c0ea824f07fe4c442239269044209ec282878d07de0cd202bc005039e1c0432e824d087e093c02683ff2622100c1408447098600c4240827b0f921e348938334808f009413c8005039e001c110865d008e0ca4380824d087e093c1e383970ace5332023c02504f2001c1108005039e50b40de82270496244412b828102d22c5a012c0570502001c01281bd000a50fc023909d21ae094c0bb823c804b00140e7854f021e02dc10d824b00ba0ca40bf84570cee1a240bf810f016e0094887825721be072413d8199246e0c640c38b7880bb00140e7909d049e15cc125821b05460fc4349405780ae24441944057a5fa05f4003839700ae0cd4133854f219e119cab7831904f60664285815f030e05545834057800a073c84e824f02fa3f9486b81bc80670b24a968d02802b032c015400780ae00cc15d805d000a0ef40038029002a15b432e806b00e20ae4a8e8893042a4004412823680e30214035c057000a0ef402e80070cba00a400a856d0cce00cc15d831702c206a40e6806b02f6333c1d58b6880d7015c01982bb00ba001c5848005077a1974035823707d200a400a82b92a36106414f406b8a1a14ec03540078066015c15d8005077a05c4003823700e20c5c387890680e301c4042c31b00ae04ec193407180ae05c41cf8005077a00cc15d86fb05720e9c399824d03cd001e02b8171073e00141de803305761bec02e8125056608043b7829f17de00542b68007042a0c5a003c03300ae0aec00381710a7e00141de865f098e06a437481cd122206d2019c05700ba04941598005077a00cc2a786d30cba01c40b88349046e066429e870f00d62e6a038c057000a0ef484e80150ada0acc092805d0da619743338547046e06643878ba9016a0eaa035c23703321c3c48240578196001a019c3e900ba55140b88125056600141de947d0a9e1b4c00a83eb0ada0b74320823703321c3c29e82d517420e9ca1f83aa800f43740199011000e0a7c6cf909d256600546e380571b9a04c41fa8dce80af00cc84e813c806700ec00390dd1b9a3724019808b201a0ffc95c83c70172091c9888dcb0ace248c6e84033800e43746e6803300d6542c6cf80711b9e14c402b4071807215b446888732c7a371a035cdc91b9a370c23f84091b9e176432990af1b96506c0c24033811a001e003909d006602ec00383f5007600cc7028015000e02ec0e595712566089c1d58df11a8e165410e857117f500ce01993a1000d00ce00383e9006601ac00a8fff29f2211c40580712bf61d540634071a022)))) (q (q (ReplayFast.packedGroup 6 0x3dba012d2b91ef9007e000803b0a9202540408193069e0d041a580ab0032007406080c3005608ec135941d0cd607bc36a85290f69005616581390e91003e000809f01320602006d02725464032004c0010196027a002cf650001000e00a8001800200140048003009a003c01b891102f21974001800d09be01340ed8733074e02fc1608c6518c210fc1268007184604cc20280cf0222025a007c00d09be003c1cf801f000e4dd48418f6b0e660e9c55482472245007e3308003073e14fc1f8891109be1ccc1d38b0b1551003e0018045001a1bec2b6865b001e001c8028847108a22548008605048e02bc0ad80a4801f196c2b6800d0df6137c001804d026610149ba80cf012e51ac98a8d4121061a2c399815b048e044463d8c2d07d608fa000c00500120034001804d070a095401c839f000601343b78001055e333c1344009800601340078085001a007c01280cf001100960128405161100960038005001e08841f886670aaa000c02693ff070e00b448983e0803f003c2aa9097001a15540018009007e04cc20283fb113e10d40288669039e0e1c8e896350371005e9ba8006801f000c02680e3002e003c000c00100060134127800d0712244c1574017801a005c067800916120fa42aa866727fe001c9528003087e4df41378ccf0315005e00080030bda155400688a92a16425c18c8009098e10142b6865d1d3e01aa006c01f000605cc2a7804d000a40440be90cf019e066400b82190516061c002828b000e00a41108aa902be0e5c583800d1605005e0019011019e00040128173219e0664233854f02fa005c02680290062199c023840b045e19543844047800640440678001004a01342a78467219e05f400b8173033200a4018954507f20fa40038005254a011c1f08221005a062a023c0032022033c0008025009a001405a4031800605f42859011019e4bf400282bf230202d400383e1044e08845948bf103622f62014c0070006001466783ab07c2089c1108b81165206945f8401f803e001c02e84050006001434580cf1a82420c1cd8b092a16056c123944b11e21074497401f800601340a583f1000a007c1cd92a512260622001c0030062019402b814b0052011c0038355000a0e6c25e937f05b5015e0328031000a0e6c00180290402001c08980c907fe12ac3c483c717de193416d8567031258fc03e40318062001c202805f22ce000a018c031011a00c4001805f09560a1c0368047097a0272018c031000601b4023805f025605a49418549095610b412a8005070a088432e8057093e0df4ab692ef082a0f949e340578956011c2a48005070a10cc3a5842d15de2b741738c350146015c57b849d049a1ee43d8835b04d100c6001805f00d200c4095816925061524255842d07d20fe40e9805500e61f3486a844080d314fc3ac805f000601942a484ab050e00141ae856d0cb61bec646844b1921017e00180830052011c333866500be01a419b835d06ce1bec1cf876f04022fbc14b406982d200a4003812b0062000c02386650cce01a40bc84410ff6417c893807a80d300a40038003008e199c332812b02d2017c11082010106193403480ef17de12f41ff80e5033a074403ec24b07de026a03dc4bd070d01a62f28441088e1fe41e790d3111e021a02fc05f000600a402386650cce001c1ae8367050e10fc8028339108a437c800959f0675017e014800702d204ac00180470cca199c10b84c125060954083803980720e1201bc1790ada0952014d46b0007000c03480850bda000c01b8069050e01ec0b4822f0052033c003812b0846017c361831d0cce09a4af781750cba0eac1f08b6880f7000c034822f006e130c1438029000a0e1429882550a721bec03d84ed0b86104486f826880f7000c014803700d214c412a8005070a21d444a90dd088a0aba034c069006e00a4001807b06a608fc1f591ed108e225403e80cf2532001a03ec005043215b429885f103b901ee03d82ed07d600141ae807d019e4df4003407d800a0d7429883670df600141ae865b000a0d7486e82970496554203dc07b00fa0fa47ac407d800a0e1c2268b0903a224d4620407b8986001403d8405019e350474f815b045616ba03dc00707da3d62034c00507f200dc01493151612001c02f83f123ea0fc401a835d0cba1ef202fc037000608bc143838504aa130c29c839f02d204ac37d917480731bec12a4037800a00dc001806502960e6c0328355262a081c0034037800601940a5822d06aa00a416d8037000e00149bf839a806f0014032840507d60d5401c839b0ada0f0441f8fc308423504841868b054a2c24a25905d083a0b0462c402980ca007c01b8003000a00a4140800106b900a6014824f00020e12014c009080a130c98a80cf1a823a7c0ad93310b5e00a400083eb070d00a600481cf0ae658d40de4003800600a401bc06904f500a600183ff06a603e4032822d00fa00a40ee8169000a4c441e38219088e159c0ff82e50282093435d8bd0800701f4032803700060d5416d83f3003e00a4144853d00922d5c98a9311064a1ad4003812b0442017c079888b044e124424b8aea800700dc001800901e20cd40028001070d000e0328003000e02248d0400380fa022c01483f3000a4c44223808f02f20d740b4812b1ec6110414587f90ff603cc03d905f0006) (q (ReplayFast.packedGroup 6 0x2b4034804e8037006c0008247001a1d6400e802d014e023c031866c803b006c00082470eb200dc45281f280370004123800d01021d64011802d0042006c00c81ed00a6015c03880a700ce1b1435485490cd6007405185772926009200dc001048e00a40108759038600b4995801a805300843ac802d001a511c05340218eb2008403187590002091c5e982f3011d00863ac802d008207b401082ff001a02c2010c759011d00763ac907b0037029c006c0050002091c3ac8023012a02b401d820b003201145558733124a028400490df09ba014c3ac80a30c4d00060268759000200b4006801b0c26012200dc031001b1d64016801d007e0134031807f057e02c2000c005003a00fc02687590002018c9f5807f0eb200b40584001800a006c006801d009a1d6401880010e660d8c0358029020a00842a48649095212d40844029807e020400c804b00a643d41108029146629740d68a38806300343ac8055095e00b4033401b809a1d64452801b0062011c02ac759009f00b405340318eb2013400d88a5003a00fc12c806100fa0294110804f14ba29bc3b38a6a80370d441d3400d800a00740268759001a01fc00d93d7004200c403d84b3095a019c21a86a711e20d7c3098313021a00640424047800a517a018c01d007e00343ac807f006e0e7c023401b8eb2006a006c759001a006e9eb801a800301742a4800100d90036002801d009a02043ac8031057e1924198854911e20d7c309802100d6113c0868109003201ec09a800c8063007401f80810eb20de4053808300620154031925100de187a01fc09d007d01e604e809680df01bc05a407180e201e203fc2ff011d007602682570039012603f8432803b00140268759074e0074036905d0a92017403f401d800a1d6400e8009003500763ac83a7003a012402686110f6501e619e8a6d050a2a92038c33d0eee1d74553406d800a41742194001869a1b94000406b800a19cc33e872c80bb51542e8805c80cf019c5538aa50ebe2a72033c06715a61de456040678ec21db455f400180ce000201fc09b007e001a034c3a716a205d4b334037806e0204362830300da024c112404d80d22a040358a710ed61d843b6876714f629fc53b8a7d205e12cc212804c80d701a45408759011e018c17e82ff009a29f43b1876514f6109453b40698eb200b6016801a809b28d452b8a7300de025a016c04f009a1d34219827d0c7e14a402e4023805a008c034406780ce01a202ac2cb05ae0ea2002c051017201c401d80052bf602ec959800b2742022c03583e90f3e078c11083ab21ea193453280550f9e2054147839700eb15bc787405580ea01e402a85f6817700ec2a780b6817302e402892b2817302e401d807100a200d205cc03b077601c4045805104420eac87a86e2816f002c1fe8086816b018c1108a328167507c0128007012e010499340b18442187a047c0830751018e041808e806b00d4005808b00c600ac2b88f3f2a6e3caa009d3290cd6004c49d4063875643d40cb406180c60184029406d806e01b2049c05900be027c04e80410126015a057c05f013a10ba052c2f503ca0242051c1ef03ee18e4335409f80b2017c029405b80b200fc02d80528127024c337800680db01b4114409180da088a003c091000d024e0498006812f025c003409d880a001a04dc133000d026609b8006807b00f4003403f807e001a02fc05f000d0106020800680b30164003401d803a10ca010c0d90041013e02786a081230164048409380b2024a04ac0510155023e17d83a88043008406b8084809f1354000404d8a3e149411a805c809300ac335400d8086014a004c009001900be20f846e805304d40978042803b0074218400b80160ffc0248051005e45ca005c029000e0f1c02783ff22e6014480690272846418405c916f2896129c026400180160002046c1e10001019e033800080ef01dc000408ba8660002044c0990001021e04a8000810b066c000402b80560002041c451000101f6204800080f704640004073abbe0002035d571000101a6851800080cb4d1c000406380c60002030c26b0001017e066800080b30164000405d818a000202bc0c10001014e061800080a3032c000404d8582011e51b8a9b00de2972017c001085e0f1c35a84310c0e07bc279843b005e409c8d18c9b008e031402684dd04e644ea026c001204e00bc1e386b50c0e07bc0a69101017219aa023c521029258ea014c4010051010e8ab800080730004a988b590b4d00de0008063129900c61638b2a8037000430a801b018900b68a08000805300040218059019a468421784a701210096164925c803f3ecc7ce940d1e81007625780fe802b1bfc37d8aa880230004030818d0181003e00780531e81003e2b6856f1e49003600080cb00561bb400382210002003c01d80cb27ae00342a4809507563c546a3922b0dda089c1f481570326005404080070022298c5328025005215b44428a390302095c00f80ab14ae00742fd824314da1054229810b0e2100a61fe91f51d1e3ac40a88ec4804b00040ca8451148206ac52e401180023c5400886ed000d003e00080cb001e4662008c011004a3ab41038f8e804b00440008055006a032ca9b802b08c5004600080cb00520004065801100560092008c011005a4a1c751402d8002032c95c4029a572) (ReplayFast.packedGroup 4 0x160028011002a014400483970116018400d825721be025400c807300ae0094a0f8091044228cc0d9855514c5006e01d808b00a2002c009caa921ea0eac1108a650ada01d2008c05f002a0044334809d0861004600e801b00be016402b8073013e00540408555013a06fc05980110026026401086c50085008600e801500be027c04e805900e6015c00d85550166004404081bf00260264109932700160eac63a4013800a017c04e8435013e002c03c93270606004c25f808d0065007600a80050102002c2aa809d012619cc33f84750179006e00a854d015d00561608017000a000400a83af0582006c75e80510012095c044803b004e3a4c763802b0986092c2b98ec911be00ba00dc005001204ac160805104ae022405590df00c2006404282c900f6024451a827f2b9900561608015000a00040058eab1efe002400b8175004e108c778401585820144a1a400d800a017c01e80a90302017c02c8057013e00f405580a9046205240f7400180a20014000800d0036091c3ac8095015a00ec00c804500ae0024034801d02ea051c1d282c1154a00541958f12803b00143ac8001001a006c12380ad012a006402b8045001201a40298181004a007458d836504760c440f784dd0cf241ea00ec0050002091c04a80450012006402b800d0eb2))) (q (ReplayFast.packedGroup 2 0xe00180090bda0fe4005866b00ed002e028963c801300ec004400180160004007401180160eaa004c051001258f42aa8035016d0026005800100a200ac0458f890cd657cc00f4005800a43d48aa4005800a002448882c0801300140088669072e0144004800b2a16022c00940118aaa021a004c05f007d) (q (ReplayFast.packedGroup 1 0x1c07b805a80070274000c08b0012088400185ed002243d4000805114c9000e00485ed011643d400182210022014401580390aaa021c00287ab1525) (ReplayFast.packedGroup 0 0xc0288001002e00f40068065012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37022 : (runProg 6 (evenMask 217) (s37022,get4 s37022 0) p37022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h52 h70 h80 h85 h88 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s37022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z4636,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 Z1857 104),Z5406,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2777 u38 38),Z6876,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z175,Z3756,Z175,Z175⟩,⟨(R u24 Z1214 24),(R Z4812 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2194 u44 44),Z5780,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2938 121),Z7186,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,⟨(R u91 Z1428 91),Z5020,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,Z6214,Z2374,Z2374⟩,⟨Z3178,Z7386,Z3178,Z3178⟩⟩,⟨⟨(R Z720 u80 80),Z4379,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1584 91),Z5202,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2587,Z6704,Z2587,Z2587⟩,⟨Z3284,Z7760,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),Z4700,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u37 Z1973 37),Z5460,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2806,Z7057,Z2806,Z2806⟩⟩,⟨⟨(R u70 Z285 70),Z3823,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1319,(R Z4855 u8 8),Z1319,Z1319⟩,⟨(R u108 Z2259 108),Z5872,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2954 57),Z7248,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4152,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1503,Z5078,Z1503,Z1503⟩,⟨Z2412,Z6382,Z2412,Z2412⟩,⟨Z3199,Z7528,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z778 16),Z4444,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5292,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2641 u116 116),Z6753,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3303,Z7834,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4768 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2106 121),Z5574,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2843,Z7119,Z2843,Z2843⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3875,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u27 Z1377 27),(R Z4888 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6020,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7285,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z642,Z4228,Z642,Z642⟩,⟨Z1529,Z5132,Z1529,Z1529⟩,⟨(R (R Z2456 u40 40) u44 44),Z6531,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3234,Z7565,Z3234,Z3234⟩⟩,⟨⟨(R u1 Z833 1),Z4516,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1735 u38 38),Z5333,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2659 52),Z6778,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1140 70),(R Z4791 u8 8),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2152,Z5741,Z2152,Z2152⟩,⟨(R u52 (R u24 Z2877 24) 52),Z7144,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩⟩,⟨⟨Z455,(R Z3992 u8 8),Z455,Z455⟩,⟨(R u27 Z1395 27),Z4930,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,Z6148,Z2341,Z2341⟩,⟨(R u57 Z3116 57),Z7350,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4304,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1545,Z5172,Z1545,Z1545⟩,⟨(R u121 Z2525 121),Z6594,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3268,Z7722,Z3268,Z3268⟩⟩,⟨⟨Z910,Z4580,Z910,Z910⟩,⟨(R Z1813 u103 103),Z5375,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6839,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),Z4652,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),Z5410,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2781,Z6883,Z2781,Z2781⟩⟩,⟨⟨Z184,Z3799,Z184,Z184⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4823 u8 8),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u108 Z2201 108),Z5819,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2942 121),Z7206,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z508,Z4088,Z508,Z508⟩,⟨(R Z1469 u21 21),Z5063,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2380 u102 102),Z6254,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3183,Z7391,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z733 16),Z4396,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1591 91),Z5215,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u116 116),Z6732,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3291,Z7767,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4716,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u104 Z2056 104),Z5504,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨Z2817,Z7065,Z2817,Z2817⟩⟩,⟨⟨(R (R u70 (R Z295 u69 69) 70) u102 102),Z3840,(R (R u70 (R Z295 u69 69) 70) u102 102),(R (R u70 (R Z295 u69 69) 70) u102 102)⟩,⟨Z1331,(R Z4861 u8 8),Z1331,Z1331⟩,⟨(R u108 Z2263 108),Z5974,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2974 121),Z7255,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4176,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1507,Z5082,Z1507,Z1507⟩,⟨Z2424,Z6398,Z2424,Z2424⟩,⟨Z3203,Z7534,Z3203,Z3203⟩⟩,⟨⟨(R u16 Z784 16),Z4460,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5299,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2646,Z6759,Z2646,Z2646⟩,⟨Z3307,Z7841,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3641,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1106 24),(R Z4773 u8 8),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2122,Z5603,Z2122,Z2122⟩,⟨(R Z2856 u103 103),Z7126,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u70 Z380 70),Z3881,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u91 Z1381 91),(R Z4898 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z6102,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7292,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z648,Z4248,Z648,Z648⟩,⟨Z1533,Z5146,Z1533,Z1533⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6536,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3240,Z7692,Z3240,Z3240⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4532,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1759 u102 102),Z5346,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u52 Z2663 52),Z6800,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1158 24),(R Z4795 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2157 108),Z5750,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u104 Z2899 104),Z7162,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z475,(R Z4008 u8 8),Z475,Z475⟩,⟨(R u27 Z1399 27),Z4942,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2350 u38 38),Z6160,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3137 121),Z7356,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4316,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1551,Z5179,Z1551,Z1551⟩,⟨(R u52 Z2544 52),Z6656,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3272,Z7730,Z3272,Z3272⟩⟩,⟨⟨Z922,Z4588,Z922,Z922⟩,⟨Z1818,Z5379,Z1818,Z1818⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6846,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),Z4668,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),Z5415,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,Z7043,Z2792,Z2792⟩⟩,⟨⟨Z189,Z3813,Z189,Z189⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4832 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2250 108),Z5848,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2946,Z7213,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z518 27),Z4108,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1482 85),Z5069,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2389,Z6286,Z2389,Z2389⟩,⟨Z3188,Z7513,Z3188,Z3188⟩⟩,⟨⟨Z766,Z4408,Z766,Z766⟩,⟨(R u91 Z1598 91),Z5258,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2595 52),Z6739,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3295,Z7785,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1072 85),Z4732,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 (R (R Z2060 u102 102) u103 103) 104),Z5540,(R u104 (R (R Z2060 u102 102) u103 103) 104),(R u104 (R (R Z2060 u102 102) u103 103) 104)⟩,⟨Z2830,Z7085,Z2830,Z2830⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1352,(R Z4865 u8 8),Z1352,Z1352⟩,⟨(R u108 Z2267 108),Z5992,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2978 121),Z7262,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4192,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1513,Z5086,Z1513,Z1513⟩,⟨(R Z2432 u103 103),Z6498,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3207,Z7552,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z793 16),Z4476,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5314,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2651 52),Z6765,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3311,Z7848,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨(R u85 Z1126 85),(R Z4778 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2140 u44 44),Z5671,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2861,Z7132,Z2861,Z2861⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨(R u91 Z1385 91),(R Z4902 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),Z6116,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u108 Z3090 108),Z7314,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z665 u69 69),Z4272,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1537,Z5156,Z1537,Z1537⟩,⟨(R u108 Z2473 108),Z6552,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3259,Z7699,Z3259,Z3259⟩⟩,⟨⟨Z898,Z4548,Z898,Z898⟩,⟨Z1765,Z5357,Z1765,Z1765⟩,⟨(R u52 Z2667 52),Z6805,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3359⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3745,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1189 85),(R Z4802 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2162,Z5767,Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z7170,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z482,(R Z4024 u8 8),Z482,Z482⟩,⟨(R u27 Z1404 27),Z4949,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2355 u38 38),Z6168,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3144 121),Z7361,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z703,Z4332,Z703,Z703⟩,⟨(R u27 Z1560 27),Z5184,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2557 52),Z6668,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3276,Z7736,Z3276,Z3276⟩⟩,⟨⟨Z930,Z4604,Z930,Z930⟩,⟨(R u52 Z1834 52),Z5397,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2760,Z6853,Z2760,Z2760⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z4684,Z989,Z989⟩,⟨(R u37 Z1969 37),Z5426,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2802 u102 102),Z7050,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z193,Z3818,Z193,Z193⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4847 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2255 108),Z5863,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2950 57),Z7243,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4124,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1496,Z5074,Z1496,Z1496⟩,⟨Z2403,Z6364,Z2403,Z2403⟩,⟨Z3195,Z7521,Z3195,Z3195⟩⟩,⟨⟨(R Z772 u80 80),Z4424,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 Z1621 24),Z5264,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u52 Z2604 52),Z6746,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3299,Z7790,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3604,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1079 85),(R Z4752 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u121 Z2093 121),Z5550,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2836,Z7092,Z2836,Z2836⟩⟩,⟨⟨(R Z324 u8 8),Z3866,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1356,(R Z4882 u8 8),Z1356,Z1356⟩,⟨(R u108 Z2271 108),Z6008,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2982 121),Z7280,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4216,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1519,Z5108,Z1519,Z1519⟩,⟨Z2438,Z6524,Z2438,Z2438⟩,⟨Z3211,Z7558,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4496,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5321,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2655 52),Z6773,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1130 85),(R Z4786 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u108 Z2145 108),Z5715,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u24 Z2868 24),Z7139,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3984 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1390 91),Z4910,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z6132,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,Z7319,Z3105,Z3105⟩⟩,⟨⟨(R Z670 u69 69),Z4288,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1541,Z5165,Z1541,Z1541⟩,⟨(R u57 Z2493 57),Z6564,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3264,Z7704,Z3264,Z3264⟩⟩,⟨⟨Z906,Z4564,Z906,Z906⟩,⟨Z1788,Z5367,Z1788,Z1788⟩,⟨(R u37 Z2703 37),Z6834,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3386⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3750,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 Z1203 24),(R Z4807 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2181,Z5776,Z2181,Z2181⟩,⟨(R u121 Z2933 121),Z7178,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z488,(R Z4040 u8 8),Z488,Z488⟩,⟨(R u91 Z1424 91),Z4972,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2365,Z6196,Z2365,Z2365⟩,⟨Z3161,Z7368,Z3161,Z3161⟩⟩,⟨⟨Z707,Z4360,Z707,Z707⟩,⟨(R u27 Z1570 27),Z5193,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2577,Z6684,Z2577,Z2577⟩,⟨Z3280,Z7754,Z3280,Z3280⟩⟩,⟨⟨Z934,Z4620,Z934,Z934⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5402,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2768,Z6871,Z2768,Z2768⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z954 27),Z4640,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1859 108),Z5407,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2778 u38 38),Z6877,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z177,Z3757,Z177,Z177⟩,⟨(R u24 Z1216 24),(R Z4816 u8 8),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2195 u44 44),Z5782,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2939 121),Z7187,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z504,Z4072,Z504,Z504⟩,⟨(R u91 Z1429 91),Z5057,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2376 u102 102),Z6222,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3180,Z7387,Z3180,Z3180⟩⟩,⟨⟨Z724,Z4384,Z724,Z724⟩,⟨(R u91 Z1585 91),Z5204,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u116 116),Z6710,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3288,Z7761,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u88 88),Z4704,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1974 37),Z5462,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2811,Z7058,Z2811,Z2811⟩⟩,⟨⟨(R u70 Z287 70),Z3824,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1324,(R Z4856 u8 8),Z1324,Z1324⟩,⟨(R u108 Z2260 108),Z5958,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2955 57),Z7251,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4156,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1504,Z5079,Z1504,Z1504⟩,⟨Z2415,Z6384,Z2415,Z2415⟩,⟨Z3200,Z7529,Z3200,Z3200⟩⟩,⟨⟨(R u16 Z780 16),Z4448,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1654 u88 88),Z5293,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2642 u116 116),Z6754,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3304,Z7835,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4769 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2109 121),Z5578,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2847,Z7122,Z2847,Z2847⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3876,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u91 Z1378 91),(R Z4894 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z6022,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7286,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z643,Z4232,Z643,Z643⟩,⟨Z1530,Z5138,Z1530,Z1530⟩,⟨(R u108 Z2462 108),Z6532,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3236,Z7566,Z3236,Z3236⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4520,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1736,Z5334,Z1736,Z1736⟩,⟨(R u52 Z2660 52),Z6795,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1141 70),(R Z4792 u8 8),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u108 Z2154 108),Z5747,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2887,Z7158,Z2887,Z2887⟩⟩,⟨⟨Z459,(R Z3996 u8 8),Z459,Z459⟩,⟨(R u27 Z1396 27),Z4932,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2342,Z6150,Z2342,Z2342⟩,⟨(R u57 Z3118 57),Z7351,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z677,Z4308,Z677,Z677⟩,⟨Z1546,Z5174,Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6598,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3269,Z7724,Z3269,Z3269⟩⟩,⟨⟨Z914,Z4584,Z914,Z914⟩,⟨(R Z1814 u103 103),Z5376,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2738 101),Z6842,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),Z4656,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1881 37),Z5412,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2786,Z7037,Z2786,Z2786⟩⟩,⟨⟨Z185,Z3800,Z185,Z185⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z4825 u8 8),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u108 Z2203 108),Z5822,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2943 121),Z7209,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z509,Z4096,Z509,Z509⟩,⟨Z1470,Z5065,Z1470,Z1470⟩,⟨(R Z2381 u102 102),Z6258,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3184,Z7395,Z3184,Z3184⟩⟩,⟨⟨Z739,Z4400,Z739,Z739⟩,⟨(R u91 Z1592 91),Z5216,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2592,Z6734,Z2592,Z2592⟩,⟨Z3292,Z7768,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4720,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u104 Z2057 104),Z5510,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2824,Z7066,Z2824,Z2824⟩⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u102 102),Z3841,(R (R u70 (R Z296 u69 69) 70) u102 102),(R (R u70 (R Z296 u69 69) 70) u102 102)⟩,⟨Z1347,(R Z4862 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2264 108),Z5976,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2975 121),Z7256,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4180,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1509,Z5083,Z1509,Z1509⟩,⟨Z2427,Z6400,Z2427,Z2427⟩,⟨Z3204,Z7536,Z3204,Z3204⟩⟩,⟨⟨(R u16 Z787 16),Z4464,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5301,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u52 Z2648 52),Z6761,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3308,Z7842,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1108 24),(R Z4774 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2134,Z5607,Z2134,Z2134⟩,⟨(R Z2858 u103 103),Z7127,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u104 (R u70 Z383 70) 104),Z3882,(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨(R u91 Z1382 91),(R Z4899 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),Z6104,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7309,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z650,Z4252,Z650,Z650⟩,⟨Z1534,Z5151,Z1534,Z1534⟩,⟨(R u108 Z2467 108),Z6545,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3245,Z7694,Z3245,Z3245⟩⟩,⟨⟨Z883,Z4536,Z883,Z883⟩,⟨(R Z1760 u102 102),Z5348,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2664 52),Z6801,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3353⟩⟩,⟨⟨⟨Z139,Z3722,Z139,Z139⟩,⟨(R u85 Z1186 85),(R Z4796 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2158 108),Z5751,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7164,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z478,(R Z4012 u8 8),Z478,Z478⟩,⟨(R u27 Z1400 27),Z4945,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),Z6162,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3138 121),Z7357,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4320,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1554 27),Z5180,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2552 52),Z6662,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3273,Z7731,Z3273,Z3273⟩⟩,⟨⟨Z924,Z4592,Z924,Z924⟩,⟨(R u52 Z1821 52),Z5380,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6847,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),Z4672,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),Z5417,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,Z7044,Z2794,Z2794⟩⟩,⟨⟨Z190,Z3814,Z190,Z190⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4836 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2251 108),Z5849,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2947 57),Z7214,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4112,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1483,Z5070,Z1483,Z1483⟩,⟨Z2392,Z6288,Z2392,Z2392⟩,⟨Z3192,Z7516,Z3192,Z3192⟩⟩,⟨⟨Z768,Z4412,Z768,Z768⟩,⟨Z1606,Z5259,Z1606,Z1606⟩,⟨(R u52 Z2597 52),Z6742,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3296,Z7786,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3598,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1073 85),(R Z4735 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),Z5545,(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,⟨Z2831,Z7086,Z2831,Z2831⟩⟩,⟨⟨(R Z321 u8 8),Z3860,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1353,(R Z4866 u8 8),Z1353,Z1353⟩,⟨(R u108 Z2268 108),Z5994,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2979 121),Z7263,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4199,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1514,Z5087,Z1514,Z1514⟩,⟨(R Z2433 u103 103),Z6514,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3208,Z7554,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z796 16),Z4480,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5316,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2652 52),Z6768,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3312,Z7852,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R u70 Z1127 70) 85),(R Z4780 u8 8),(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨(R Z2141 u44 44),Z5710,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u24 Z2863 24),Z7134,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z411 1),Z3891,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),(R Z4903 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z6126,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u108 Z3094 108),Z7315,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z666 u69 69),Z4276,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1538,Z5159,Z1538,Z1538⟩,⟨(R u104 Z2475 104),Z6558,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3260,Z7700,Z3260,Z3260⟩⟩,⟨⟨Z901,Z4552,Z901,Z901⟩,⟨Z1773,Z5361,Z1773,Z1773⟩,⟨(R u52 Z2670 52),Z6829,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3382⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3746,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1190 85),(R Z4803 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2163,Z5773,Z2163,Z2163⟩,⟨(R u121 Z2930 121),Z7171,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z484,(R Z4028 u8 8),Z484,Z484⟩,⟨(R u91 Z1421 91),Z4951,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2356,Z6178,Z2356,Z2356⟩,⟨(R u121 Z3150 121),Z7364,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z704,Z4348,Z704,Z704⟩,⟨(R u27 Z1564 27),Z5187,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,Z6678,Z2560,Z2560⟩,⟨Z3277,Z7738,Z3277,Z3277⟩⟩,⟨⟨Z931,Z4608,Z931,Z931⟩,⟨(R u104 Z1845 104),Z5398,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2762,Z6854,Z2762,Z2762⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1001 24),Z4688,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1970 37),Z5428,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2803 u102 102),Z7051,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3820,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4849 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2256 108),Z5869,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2951 57),Z7245,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4140,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,Z5075,Z1500,Z1500⟩,⟨Z2404,Z6366,Z2404,Z2404⟩,⟨Z3196,Z7522,Z3196,Z3196⟩⟩,⟨⟨(R Z773 u80 80),Z4428,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1622 16),Z5270,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2632,Z6747,Z2632,Z2632⟩,⟨Z3300,Z7794,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1083 85),(R Z4762 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u121 Z2096 121),Z5568,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2837,Z7093,Z2837,Z2837⟩⟩,⟨⟨Z332,Z3868,Z332,Z332⟩,⟨Z1357,(R Z4884 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2272 108),Z6010,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2998,Z7281,Z2998,Z2998⟩⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨Z1526,Z5116,Z1526,Z1526⟩,⟨(R u16 Z2439 16),Z6526,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3219,Z7559,Z3219,Z3219⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4500,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1712,Z5323,Z1712,Z1712⟩,⟨(R u52 Z2656 52),Z6774,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R u70 Z1131 70) 85),(R Z4787 u8 8),(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u108 Z2147 108),Z5716,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u52 Z2870 52),Z7140,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3985 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1391 91),Z4914,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z6134,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),Z7343,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,Z4292,Z671,Z671⟩,⟨Z1542,Z5166,Z1542,Z1542⟩,⟨(R u121 Z2516 121),Z6566,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7718,Z3265,Z3265⟩⟩,⟨⟨Z907,Z4568,Z907,Z907⟩,⟨Z1791,Z5369,Z1791,Z1791⟩,⟨(R u101 Z2729 101),Z6836,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3388⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3752,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1205 24),(R Z4809 u8 8),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2188,Z5777,Z2188,Z2188⟩,⟨(R u121 Z2934 121),Z7182,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z497,(R Z4044 u8 8),Z497,Z497⟩,⟨(R u91 Z1425 91),Z4980,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,Z6198,Z2367,Z2367⟩,⟨Z3172,Z7369,Z3172,Z3172⟩⟩,⟨⟨(R u70 Z714 70),Z4364,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u27 Z1571 27),Z5197,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2584,Z6686,Z2584,Z2584⟩,⟨Z3281,Z7756,Z3281,Z3281⟩⟩,⟨⟨Z935,Z4624,Z935,Z935⟩,⟨(R u104 Z1851 104),Z5403,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2771,Z6872,Z2771,Z2771⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),Z4644,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5408,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2779 u38 38),Z6881,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z178,Z3762,Z178,Z178⟩,⟨(R u24 Z1219 24),(R Z4819 u8 8),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2197 108),Z5783,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2940 121),Z7204,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z506,Z4080,Z506,Z506⟩,⟨(R u91 Z1430 91),Z5060,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2377 u102 102),Z6226,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3181,Z7389,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z726 16),Z4388,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1586 91),Z5208,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2589 u116 116),Z6712,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3289,Z7762,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4708,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u104 Z2054 104),Z5468,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2813,Z7062,Z2813,Z2813⟩⟩,⟨⟨(R u70 Z290 70),Z3833,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1329,(R Z4857 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2261 108),Z5960,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2956 57),Z7252,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4164,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1505,Z5080,Z1505,Z1505⟩,⟨Z2418,Z6390,Z2418,Z2418⟩,⟨Z3201,Z7530,Z3201,Z3201⟩⟩,⟨⟨(R u16 Z781 16),Z4452,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1655 u80 80),Z5294,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2644 u116 116),Z6755,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3305,Z7836,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3637,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4770 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2112,Z5599,Z2112,Z2112⟩,⟨(R Z2853 u103 103),Z7123,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3879,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u91 Z1379 91),(R Z4896 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2284 37),Z6024,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7290,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z645,Z4240,Z645,Z645⟩,⟨Z1531,Z5139,Z1531,Z1531⟩,⟨(R u104 Z2463 104),Z6533,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3237,Z7688,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z866 65),Z4524,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1737 u38 38),Z5340,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2661 52),Z6796,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R Z4793 u8 8),Z1148,Z1148⟩,⟨(R u108 Z2155 108),Z5748,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u104 Z2888 104),Z7160,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z471,(R Z4000 u8 8),Z471,Z471⟩,⟨(R u27 Z1397 27),Z4933,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2345,Z6152,Z2345,Z2345⟩,⟨(R u121 Z3132 121),Z7352,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z678,Z4312,Z678,Z678⟩,⟨Z1548,Z5175,Z1548,Z1548⟩,⟨Z2537,Z6600,Z2537,Z2537⟩,⟨Z3270,Z7725,Z3270,Z3270⟩⟩,⟨⟨Z920,Z4585,Z920,Z920⟩,⟨Z1815,Z5377,Z1815,Z1815⟩,⟨(R u101 Z2740 101),Z6843,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z973 91),Z4660,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),Z5413,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,Z7039,Z2788,Z2788⟩⟩,⟨⟨Z186,Z3810,Z186,Z186⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4826 u8 8),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2205 108),Z5839,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2944 121),Z7210,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z510,Z4100,Z510,Z510⟩,⟨(R u85 Z1475 85),Z5066,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2382,Z6274,Z2382,Z2382⟩,⟨Z3186,Z7397,Z3186,Z3186⟩⟩,⟨⟨Z761,Z4404,Z761,Z761⟩,⟨(R u91 Z1596 91),Z5228,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u116 116),Z6737,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3293,Z7782,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3591,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1069 85),Z4724,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5521,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨Z2827,Z7067,Z2827,Z2827⟩⟩,⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z3854,(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨Z1350,(R Z4863 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2265 108),Z5986,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2976 121),Z7259,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4184,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1511,Z5084,Z1511,Z1511⟩,⟨(R Z2429 u103 103),Z6494,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3205,Z7537,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z789 16),Z4468,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1659,Z5303,Z1659,Z1659⟩,⟨(R u52 Z2649 52),Z6762,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3309,Z7846,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1110 24),(R Z4776 u8 8),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2135,Z5616,Z2135,Z2135⟩,⟨Z2859,Z7128,Z2859,Z2859⟩⟩,⟨⟨(R u104 Z386 104),Z3883,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1383 91),(R Z4900 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),Z6106,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,Z7310,Z3052,Z3052⟩⟩,⟨⟨Z654,Z4256,Z654,Z654⟩,⟨Z1535,Z5152,Z1535,Z1535⟩,⟨(R u104 Z2469 104),Z6546,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3257,Z7695,Z3257,Z3257⟩⟩,⟨⟨Z894,Z4540,Z894,Z894⟩,⟨(R Z1761 u102 102),Z5350,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2665 52),Z6803,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,⟨(R u85 Z1187 85),(R Z4797 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2159 108),Z5752,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2915 57),Z7165,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z480,(R Z4016 u8 8),Z480,Z480⟩,⟨(R u27 Z1401 27),Z4947,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),Z6164,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3142 121),Z7359,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z690,Z4324,Z690,Z690⟩,⟨(R u27 Z1558 27),Z5181,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2553 52),Z6664,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3274,Z7732,Z3274,Z3274⟩⟩,⟨⟨Z925,Z4596,Z925,Z925⟩,⟨Z1822,Z5381,Z1822,Z1822⟩,⟨Z2753,Z6850,Z2753,Z2753⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z982 91),Z4676,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),Z5421,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,Z7047,Z2797,Z2797⟩⟩,⟨⟨Z191,Z3816,Z191,Z191⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4838 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2252 108),Z5854,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2948 57),Z7238,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1487 85),Z5072,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2398,Z6358,Z2398,Z2398⟩,⟨Z3193,Z7517,Z3193,Z3193⟩⟩,⟨⟨Z770,Z4416,Z770,Z770⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5261,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u52 Z2600 52),Z6743,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3297,Z7788,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3599,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1075 85),(R Z4736 u8 8),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u104 (R Z2063 u102 102) 104),Z5546,(R u104 (R Z2063 u102 102) 104),(R u104 (R Z2063 u102 102) 104)⟩,⟨Z2833,Z7089,Z2833,Z2833⟩⟩,⟨⟨(R Z322 u8 8),Z3861,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1354,(R Z4867 u8 8),Z1354,Z1354⟩,⟨(R u108 Z2269 108),Z5996,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2980 121),Z7264,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4204,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1515,Z5089,Z1515,Z1515⟩,⟨(R Z2434 u103 103),Z6516,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3209,Z7555,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4488,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5317,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2653 52),Z6769,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1128 85),(R Z4783 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2143 u44 44),Z5712,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u52 Z2864 52),Z7135,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3976 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1388 91),Z4904,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),Z6128,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u108 Z3097 108),Z7317,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z668 u69 69),Z4280,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1539,Z5161,Z1539,Z1539⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6561,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3262,Z7702,Z3262,Z3262⟩⟩,⟨⟨Z904,Z4556,Z904,Z904⟩,⟨Z1782,Z5363,Z1782,Z1782⟩,⟨(R u52 Z2672 52),Z6830,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3384⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3747,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1199 u88 88),(R Z4804 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2168,Z5774,Z2168,Z2168⟩,⟨(R u121 Z2931 121),Z7174,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z485,(R Z4032 u8 8),Z485,Z485⟩,⟨(R u91 Z1422 91),Z4953,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2359,Z6192,Z2359,Z2359⟩,⟨Z3155,Z7365,Z3155,Z3155⟩⟩,⟨⟨(R u70 Z705 70),Z4352,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u27 Z1565 27),Z5188,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2573,Z6680,Z2573,Z2573⟩,⟨Z3278,Z7739,Z3278,Z3278⟩⟩,⟨⟨Z932,Z4612,Z932,Z932⟩,⟨(R u108 Z1846 108),Z5399,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2764,Z6855,Z2764,Z2764⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u24 Z1002 24) 52),Z4692,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u37 Z1971 37),Z5437,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2804 u102 102),Z7052,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3821,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4852 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2257 108),Z5870,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2952 57),Z7246,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4144,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1501,Z5076,Z1501,Z1501⟩,⟨Z2406,Z6378,Z2406,Z2406⟩,⟨Z3197,Z7525,Z3197,Z3197⟩⟩,⟨⟨(R Z774 u80 80),Z4432,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5273,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2636,Z6748,Z2636,Z2636⟩,⟨Z3301,Z7795,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4764 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2100 121),Z5572,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2839,Z7094,Z2839,Z2839⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨Z1358,(R Z4886 u8 8),Z1358,Z1358⟩,⟨(R u108 Z2274 108),Z6012,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7282,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z621,Z4224,Z621,Z621⟩,⟨Z1527,Z5120,Z1527,Z1527⟩,⟨(R u16 Z2445 16),Z6529,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3232,Z7560,Z3232,Z3232⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4504,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1726,Z5326,Z1726,Z1726⟩,⟨(R u52 Z2657 52),Z6776,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1138 70),(R Z4788 u8 8),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2148,Z5725,Z2148,Z2148⟩,⟨(R u52 (R u24 Z2872 24) 52),Z7142,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3988 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1392 91),Z4917,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,Z6136,Z2325,Z2325⟩,⟨(R u57 Z3110 57),Z7347,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4296,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1543,Z5169,Z1543,Z1543⟩,⟨(R u121 Z2519 121),Z6568,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3266,Z7720,Z3266,Z3266⟩⟩,⟨⟨Z908,Z4572,Z908,Z908⟩,⟨Z1811,Z5371,Z1811,Z1811⟩,⟨(R u101 Z2732 101),Z6837,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3390⟩⟩,⟨⟨⟨Z172,Z3754,Z172,Z172⟩,⟨(R u24 Z1206 24),(R Z4810 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2191 u44 44),Z5778,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2935 121),Z7183,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z498,(R Z4048 u8 8),Z498,Z498⟩,⟨(R u91 Z1426 91),Z5003,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2368,Z6210,Z2368,Z2368⟩,⟨Z3173,Z7383,Z3173,Z3173⟩⟩,⟨⟨(R u70 Z715 70),Z4368,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u27 Z1572 27),Z5198,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2585,Z6688,Z2585,Z2585⟩,⟨Z3282,Z7757,Z3282,Z3282⟩⟩,⟨⟨Z936,Z4628,Z936,Z936⟩,⟨(R u108 Z1853 108),Z5404,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2774 u38 38),Z6873,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z967 91),Z4648,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),Z5409,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2780,Z6882,Z2780,Z2780⟩⟩,⟨⟨Z182,Z3763,Z182,Z182⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4821 u8 8),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u108 Z2198 108),Z5788,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2941 121),Z7205,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z507,Z4084,Z507,Z507⟩,⟨Z1447,Z5062,Z1447,Z1447⟩,⟨(R Z2379 u102 102),Z6228,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3182,Z7390,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z728 16),Z4395,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1590 91),Z5211,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u116 116),Z6731,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3290,Z7766,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4712,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u104 Z2055 104),Z5472,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨Z2815,Z7063,Z2815,Z2815⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),Z3835,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨Z1330,(R Z4858 u8 8),Z1330,Z1330⟩,⟨(R u108 Z2262 108),Z5962,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2973 121),Z7254,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z565,Z4168,Z565,Z565⟩,⟨Z1506,Z5081,Z1506,Z1506⟩,⟨Z2421,Z6394,Z2421,Z2421⟩,⟨Z3202,Z7533,Z3202,Z3202⟩⟩,⟨⟨(R u16 Z783 16),Z4456,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5297,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2645 u116 116),Z6758,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3306,Z7840,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3639,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1095,(R Z4771 u8 8),Z1095,Z1095⟩,⟨Z2117,Z5602,Z2117,Z2117⟩,⟨(R Z2855 u103 103),Z7125,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3880,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1380 91),(R Z4897 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z6026,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7291,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,Z4244,Z647,Z647⟩,⟨Z1532,Z5141,Z1532,Z1532⟩,⟨Z2464,Z6534,Z2464,Z2464⟩,⟨Z3239,Z7691,Z3239,Z3239⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4528,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1752,Z5341,Z1752,Z1752⟩,⟨(R u52 Z2662 52),Z6797,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1156 24),(R Z4794 u8 8),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u108 Z2156 108),Z5749,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u104 Z2893 104),Z7161,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z472,(R Z4004 u8 8),Z472,Z472⟩,⟨(R u27 Z1398 27),Z4936,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2348,Z6158,Z2348,Z2348⟩,⟨(R u121 Z3136 121),Z7353,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4315,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1549,Z5177,Z1549,Z1549⟩,⟨Z2541,Z6654,Z2541,Z2541⟩,⟨Z3271,Z7726,Z3271,Z3271⟩⟩,⟨⟨Z921,Z4587,Z921,Z921⟩,⟨(R Z1817 u103 103),Z5378,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6845,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z977 91),Z4664,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5414,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2790,Z7042,Z2790,Z2790⟩⟩,⟨⟨Z187,Z3811,Z187,Z187⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4827 u8 8),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2222,Z5843,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z7212,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z511,Z4104,Z511,Z511⟩,⟨(R u85 Z1481 85),Z5067,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2388,Z6282,Z2388,Z2388⟩,⟨Z3187,Z7512,Z3187,Z3187⟩⟩,⟨⟨Z765,Z4407,Z765,Z765⟩,⟨(R u91 Z1597 91),Z5231,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z6738,Z2594,Z2594⟩,⟨Z3294,Z7784,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R u85 Z1070 85),Z4728,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),Z5535,(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,⟨Z2829,Z7084,Z2829,Z2829⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3858,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1351,(R Z4864 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2266 108),Z5990,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2977 121),Z7260,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4188,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1512,Z5085,Z1512,Z1512⟩,⟨(R Z2430 u103 103),Z6496,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3206,Z7538,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z790 16),Z4472,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5309,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2650 52),Z6763,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3310,Z7847,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,(R Z4777 u8 8),Z1113,Z1113⟩,⟨(R Z2138 u44 44),Z5633,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u52 Z2860 52),Z7131,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u104 (R u70 Z392 70) 104),Z3885,(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨(R u91 Z1384 91),(R Z4901 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),Z6114,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3075 u44 44),Z7311,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z660,Z4264,Z660,Z660⟩,⟨Z1536,Z5154,Z1536,Z1536⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6550,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3258,Z7696,Z3258,Z3258⟩⟩,⟨⟨Z896,Z4544,Z896,Z896⟩,⟨(R Z1763 u102 102),Z5352,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2666 52),Z6804,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3357⟩⟩,⟨⟨⟨Z161,Z3743,Z161,Z161⟩,⟨(R u85 Z1188 85),(R Z4798 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2161,Z5760,Z2161,Z2161⟩,⟨(R u57 Z2924 57),Z7166,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z481,(R Z4020 u8 8),Z481,Z481⟩,⟨(R u27 Z1403 27),Z4948,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),Z6166,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3143 121),Z7360,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u70 Z702 70),Z4328,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u27 Z1559 27),Z5183,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2554 52),Z6666,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3275,Z7735,Z3275,Z3275⟩⟩,⟨⟨Z927,Z4600,Z927,Z927⟩,⟨(R u52 Z1828 52),Z5384,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2758,Z6851,Z2758,Z2758⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z4680,Z985,Z985⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5424,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R Z2800 u102 102),Z7048,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z192,Z3817,Z192,Z192⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4843 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),Z5857,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2949 57),Z7242,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4120,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1493 85),Z5073,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2401,Z6362,Z2401,Z2401⟩,⟨Z3194,Z7520,Z3194,Z3194⟩⟩,⟨⟨(R Z771 u80 80),Z4420,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5262,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u52 Z2601 52),Z6745,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3298,Z7789,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1077 85),(R Z4740 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u57 Z2067 57),Z5548,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2834,Z7090,Z2834,Z2834⟩⟩,⟨⟨(R Z323 u8 8),Z3863,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1355,(R Z4876 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2270 108),Z6006,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2981 121),Z7278,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4212,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1518,Z5104,Z1518,Z1518⟩,⟨Z2435,Z6522,Z2435,Z2435⟩,⟨Z3210,Z7556,Z3210,Z3210⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4492,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5320,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2654 52),Z6770,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R u70 Z1129 70) 85),(R Z4784 u8 8),(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u108 Z2144 108),Z5713,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u52 (R u24 Z2866 24) 52),Z7136,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3980 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1389 91),Z4908,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z6130,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3100 u116 116),Z7318,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z669 u69 69),Z4284,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1540,Z5162,Z1540,Z1540⟩,⟨(R u57 Z2490 57),Z6562,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3263,Z7703,Z3263,Z3263⟩⟩,⟨⟨Z905,Z4560,Z905,Z905⟩,⟨Z1787,Z5366,Z1787,Z1787⟩,⟨Z2700,Z6833,Z2700,Z2700⟩,Z3385⟩⟩,⟨⟨⟨Z165,Z3749,Z165,Z165⟩,⟨(R u24 Z1202 24),(R Z4806 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2170,Z5775,Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z7177,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z486,(R Z4036 u8 8),Z486,Z486⟩,⟨(R u91 Z1423 91),Z4962,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2362,Z6194,Z2362,Z2362⟩,⟨Z3158,Z7367,Z3158,Z3158⟩⟩,⟨⟨(R u70 Z706 70),Z4356,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u27 Z1566 27),Z5190,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,Z6682,Z2574,Z2574⟩,⟨Z3279,Z7740,Z3279,Z3279⟩⟩,⟨⟨Z933,Z4616,Z933,Z933⟩,⟨Z1848,Z5401,Z1848,Z1848⟩,⟨Z2766,Z6869,Z2766,Z2766⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z1005 52),Z4696,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1972 37),Z5457,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2805 u102 102),Z7054,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u70 Z284 70),Z3822,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1307,(R Z4853 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2258 108),Z5871,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2953 57),Z7247,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4148,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1502,Z5077,Z1502,Z1502⟩,⟨Z2411,Z6380,Z2411,Z2411⟩,⟨Z3198,Z7526,Z3198,Z3198⟩⟩,⟨⟨(R Z775 u80 80),Z4436,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5276,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2639,Z6750,Z2639,Z2639⟩,⟨Z3302,Z7796,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4765 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z5573,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2841,Z7118,Z2841,Z2841⟩⟩,⟨⟨Z343,Z3874,Z343,Z343⟩,⟨(R u27 Z1365 27),(R Z4887 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2275 108),Z6018,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7284,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z640,Z4227,Z640,Z640⟩,⟨Z1528,Z5121,Z1528,Z1528⟩,⟨(R u16 Z2451 16),Z6530,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3233,Z7564,Z3233,Z3233⟩⟩,⟨⟨Z830,Z4512,Z830,Z830⟩,⟨(R Z1734 u38 38),Z5329,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2658 52),Z6777,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,(R Z4789 u8 8),Z1139,Z1139⟩,⟨Z2150,Z5736,Z2150,Z2150⟩,⟨(R u24 Z2874 24),Z7143,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3989 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),Z4926,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,Z6146,Z2329,Z2329⟩,⟨(R u57 Z3112 57),Z7348,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4300,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1544,Z5171,Z1544,Z1544⟩,⟨(R u121 Z2523 121),Z6590,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3267,Z7721,Z3267,Z3267⟩⟩,⟨⟨Z909,Z4576,Z909,Z909⟩,⟨(R Z1812 u103 103),Z5372,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2734 101),Z6838,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3412⟩⟩,⟨⟨⟨Z173,Z3755,Z173,Z173⟩,⟨(R u24 Z1212 24),(R Z4811 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2193 u44 44),Z5779,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2937 121),Z7185,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z499,Z4052,Z499,Z499⟩,⟨(R u91 Z1427 91),Z5005,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,Z6212,Z2371,Z2371⟩,⟨Z3174,Z7385,Z3174,Z3174⟩⟩,⟨⟨(R u70 Z717 70),Z4372,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u91 Z1580 91),Z5201,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2586,Z6702,Z2586,Z2586⟩,⟨Z3283,Z7758,Z3283,Z3283⟩⟩,⟨⟨(R u27 Z941 27),Z4632,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5405,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2776 u38 38),Z6875,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3473⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37022 ok37022)
