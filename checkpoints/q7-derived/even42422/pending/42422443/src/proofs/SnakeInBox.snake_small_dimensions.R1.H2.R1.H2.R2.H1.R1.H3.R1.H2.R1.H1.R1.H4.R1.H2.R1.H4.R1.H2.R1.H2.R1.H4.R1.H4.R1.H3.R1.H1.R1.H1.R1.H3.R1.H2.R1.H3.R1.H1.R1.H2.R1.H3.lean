import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s33942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 1035937878545055816) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 1144050653250650224) (lf 17114325151) (lf 17114325151)) (node (lf 128108608430249) (lf 107761669537806) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454313395251101828) (lf 3244363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61027123601455) (lf 864777999537930270) (lf 61027123601455) (lf 61027123601455)) (node (lf 15638012041) (lf 1044933529773604884) (lf 15638012041) (lf 15638012041)) (node (lf 62129722695729) (lf 9445795899922336022554) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716797751741530132) (lf 9150611964845915668504) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1794203) (lf 16577822828) (lf 1794203) (lf 1794203)) (node (lf 136905641238713) (lf 129757942218856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4093878285) (lf 878304193193394216) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 756691606333358110) (lf 35738222026805) (lf 35738222026805)) (node (lf 107598678076773038304280644) (lf 108860778528776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 9445881521099734106302))) (node (node (node (lf 4630585349) (lf 3408169) (lf 4630585349) (lf 4630585349)) (node (lf 15637749927) (lf 1026943873429831776) (lf 15637749927) (lf 15637749927)) (node (lf 1153027620231119024) (lf 1112492471180820488) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16846266603) (lf 7231817312605183361044) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567664820356) (lf 3375461) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819226767) (lf 1116987275252531244) (lf 12819226767) (lf 12819226767)) (node (lf 15101141137) (lf 1112496871911751728) (lf 15101141137) (lf 15101141137)) (node (lf 2007219) (lf 140749300564016) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 117660831580246) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 756690506821730332) (lf 1515699) (lf 1515699)) (node (lf 138553499271380) (lf 6493884492663606050824) (lf 138553499271380) (lf 138553499271380)) (lf 17114816747)) (node (node (lf 6375596059) (lf 1035935128222482476) (lf 6375596059) (lf 6375596059)) (node (lf 95507501207548606221221916) (lf 9150620980841263448104) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906676933) (lf 9445777875628221857800) (lf 15906676933) (lf 15906676933)) (lf 70926889590881))) (node (node (node (lf 4764803079) (lf 3506485) (lf 4764803079) (lf 4764803079)) (node (lf 15772115119) (lf 139651063988336) (lf 15772115119) (lf 15772115119)) (node (lf 125907571875973) (lf 1153057303420731400) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314358828) (lf 8560172037099036901396) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731956877) (lf 3309933) (lf 9731956877) (lf 9731956877)) (node (lf 11215908654132681343016) (lf 126453501788262) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1531287650685304900) (lf 1112516663926652988) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121131061) (lf 8560289152679581302844) (lf 8121131061) (lf 8121131061))) (node (node (lf 84122774184073) (lf 107212585173016) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 6862999529118679597084) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424395685918) (lf 6493920521460625080328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224768237)) (node (node (lf 8191210140077751713934) (lf 878304193998700596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472877) (lf 954868681635692608) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870068535266394278) (lf 8560136003903971360780) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304358772929))) (node (node (node (lf 9740061028098481635332) (lf 3522881) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417357) (lf 1134990678645768216) (lf 1417357) (lf 1417357)) (node (lf 963880284776317062) (lf 9530433550) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 110621361578709332567638062) (lf 8560136011600552755226) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544936) (lf 8264852997332330070040) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976631495) (lf 13289021510) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443416757) (lf 8781713136357328388164) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008776339) (lf 1135014318951071772) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 8412724189696705167388) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 7231916385199915925512) (lf 1843423) (lf 1843423)) (lf 9445872513900345131196)) (node (node (lf 1306097771362959395) (lf 1116999922454822970) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8523358271) (lf 1035937872975020104) (lf 8523358271) (lf 8523358271)) (node (lf 62129454227529) (lf 6936642382528994508814) (lf 62129454227529) (lf 62129454227529)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 1144024269602144328) (lf 15503515783) (lf 15503515783)) (node (lf 8657575997) (lf 135801497608240) (lf 8657575997) (lf 8657575997)) (node (lf 136904835670185) (lf 8191246159524894654478) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 106507) (lf 3391829) (lf 106507) (lf 106507)) (node (lf 91277957943850287122137102) (lf 86871083188254) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 876635) (lf 1112519959777230868) (lf 876635) (lf 876635)) (node (lf 111225898279995991999184944) (lf 107763951239216) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 99516071190661) (lf 3277185) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622741) (lf 1143997876692451352) (lf 12416622741) (lf 12416622741)) (node (lf 14698569883) (lf 17180917811) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 140753327095916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361557) (lf 1026927928699289640) (lf 10537361557) (lf 10537361557)) (node (lf 33539064504365) (lf 9150449838557864919070) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474425541) (lf 9445624753240890982408) (lf 128108474425541) (lf 128108474425541)) (lf 2105473))) (node (node (node (lf 9463472261) (lf 3359023) (lf 9463472261) (lf 9463472261)) (node (lf 11879653513) (lf 1144037463741677664) (lf 11879653513) (lf 11879653513)) (node (lf 1614019) (lf 9127223304) (lf 1614019) (lf 1614019)) (node (lf 1958123) (lf 8559982885914686996500) (lf 1958123) (lf 1958123))) (node (node (lf 9961448981879698046982) (lf 3359079) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715618958) (lf 1135006071808557108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1835152) (lf 16577331248) (lf 1835152) (lf 1835152)) (node (lf 2023603) (lf 7305793462074738245692) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 13087408240) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 6862963500321660567580) (lf 2023609) (lf 2023609)) (node (lf 138553499222172) (lf 8190984947447971807240) (lf 138553499222172) (lf 138553499222172)) (lf 16846119099)) (node (node (lf 52228882915351) (lf 1144021519279570988) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557187741) (lf 7084387488397454164012) (lf 106115557187741) (lf 106115557187741)) (node (lf 61029942616135) (lf 78074720927756) (lf 61029942616135) (lf 61029942616135)) (lf 70926889394241))) (node (node (node (lf 9597689991) (lf 3424567) (lf 9597689991) (lf 9597689991)) (node (lf 15704998060) (lf 702645114417414168) (lf 15704998060) (lf 15704998060)) (node (lf 8412670170696942895236) (lf 9396215820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 138554371817700) (lf 9445624759837960749076) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 97316510998665) (lf 3260783) (lf 97316510998665) (lf 97316510998665)) (node (lf 11216124835161333661736) (lf 139647641436272) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14295916693) (lf 13153894451) (lf 14295916693) (lf 14295916693)) (node (lf 7852564565) (lf 108864805060676) (lf 7852564565) (lf 7852564565))) (node (node (lf 101165338640532) (lf 878294296783290396) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362543145) (lf 837755300114546716) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 8559955857719852957704) (lf 123710025162911) (lf 123710025162911)) (lf 139105067180221)) (node (node (lf 4362330137) (lf 1008913530995081268) (lf 4362330137) (lf 4362330137)) (node (lf 139100905971869) (lf 9298167925027583557696) (lf 139100905971869) (lf 139100905971869)) (node (lf 1908841) (lf 9445615748240659480588) (lf 1908841) (lf 1908841)) (lf 141303956119745))) (node (node (node (lf 9740205152083657170948) (lf 3227973) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906218125) (lf 774704907478728732) (lf 15906218125) (lf 15906218125)) (node (lf 57729259987013) (lf 693635709898276884) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017663206) (lf 8560172040397571784730) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (node (lf 864788446778294416) (lf 756688307798474776) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1108007568553951430) (lf 1112516664597741638) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974935) (lf 127556637229126) (lf 974935) (lf 974935))) (node (node (lf 981886983952629915) (lf 878307491057238046) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 1026906484464451612) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 8707655911099364409352) (lf 1859683) (lf 1859683)) (lf 115457138711704186634747998)) (node (node (lf 12148121733) (lf 954870336271843392) (lf 12148121733) (lf 12148121733)) (node (lf 4228243487) (lf 1008923971792142422) (lf 4228243487) (lf 4228243487)) (node (lf 57731139051561) (lf 8781316789903305113614) (lf 57731139051561) (lf 57731139051561)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 1117009268907638868) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197744817) (lf 1112466082901360648) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117020816129196200) (lf 130851414065166) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1206980094170578948) (lf 3490135) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040468655) (lf 1026913083681701928) (lf 16040468655) (lf 16040468655)) (node (lf 1925339) (lf 882803943590625306) (lf 1925339) (lf 1925339)) (node (lf 958563) (lf 9445615768031868780592) (lf 958563) (lf 958563))) (node (node (lf 6641530511650192507012) (lf 107213659177000) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 711654510547943452) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101288605) (lf 1062977062656868403) (lf 15101288605) (lf 15101288605)) (node (lf 8523849851) (lf 9445795942803289505896) (lf 8523849851) (lf 8523849851))) (node (node (lf 10537312397) (lf 1135014319756378152) (lf 10537312397) (lf 10537312397)) (node (lf 68723570860077) (lf 900812291967615016) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789637) (lf 130851011411976) (lf 15369789637) (lf 15369789637)) (lf 70927023841345))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 15637749897) (lf 1135032463510175844) (lf 15637749897) (lf 15637749897)) (node (lf 1613893) (lf 999897532694511624) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 8560081965106489327636) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 87420906365063) (lf 3506535) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695688749) (lf 105562780860480) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 1112496872717058108) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 8781532987974186729532) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 7895990175650529263644) (lf 1564839) (lf 1564839)) (node (lf 53332690034719) (lf 5460875831733246869512) (lf 53332690034719) (lf 53332690034719)) (lf 68727732019261)) (node (node (lf 122606218076303) (lf 900827139535339566) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021045) (lf 900814490990870572) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214755541699262988326) (lf 7231817308207136849932) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 70926084087873))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 59927477755949) (lf 810731505474502680) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217821735768226848834) (lf 1153057303689166860) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 138554371768492) (lf 130851816718356) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 792713258540826760) (lf 3441009) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783081) (lf 5829873772398985314328) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416725) (lf 1044942877702815812) (lf 16443416725) (lf 16443416725)) (node (lf 16712114405) (lf 127556503011396) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 878307490923020316) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 7822284264148849655836) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 6936669400828223897608) (lf 140202699579551) (lf 140202699579551)) (lf 141304224719037)) (node (node (lf 6509797401) (lf 1116999922052169780) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808194401697948) (lf 1135012667536048192) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731273498665) (lf 127552744914956) (lf 57731273498665) (lf 57731273498665)) (lf 1157564759124213952))) (node (node (node (lf 92919001325701) (lf 3162439) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577741) (lf 900805697045331996) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 846775146168942612) (lf 13490512069) (lf 13490512069)) (node (lf 1144045712696983726) (lf 122056126218266) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 417827) (lf 774702706307989528) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 14899634270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 8781650087062056714310) (lf 2023639) (lf 2023639))) (node (node (lf 1946378261) (lf 1008913529518686238) (lf 1946378261) (lf 1946378261)) (node (lf 12819341499) (lf 1035913683719208988) (lf 12819341499) (lf 12819341499)) (node (lf 15504023779) (lf 103363220307976) (lf 15504023779) (lf 15504023779)) (lf 141304358985967)) (node (node (lf 125356406571176) (lf 1035935129564659776) (lf 125356406571176) (lf 125356406571176)) (node (lf 12953575599) (lf 9298276029010826690656) (lf 12953575599) (lf 12953575599)) (node (lf 66527500509225) (lf 8191048001141289992206) (lf 66527500509225) (lf 66527500509225)) (lf 3260685)))) (node (node (node (node (lf 106662426886276) (lf 3277089) (lf 106662426886276) (lf 106662426886276)) (node (lf 10920940896786378440712) (lf 1026938375871692886) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 869299194305118384) (lf 806229004821676040) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8255283307) (lf 9445777878926756741134) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321394720901) (lf 3318163) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458762415) (lf 810742500590780460) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 16577151002) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 122057602613296) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 107214867136570) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466983) (lf 7822176177757792567324) (lf 466983) (lf 466983)) (node (lf 16980386005) (lf 1153057309863182440) (lf 16980386005) (lf 16980386005)) (lf 17114833147)) (node (node (lf 1302559) (lf 878304193461829676) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 8486529186987256873000) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 8781650052977196253192) (lf 16443580645) (lf 16443580645)) (lf 70927023743073))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 1135033563021803622) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11953940559313576148996) (lf 1071955126732570632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314408036) (lf 8560136008302017871892) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95667176464518) (lf 3178861) (lf 95667176464518) (lf 95667176464518)) (node (lf 35737416605737) (lf 1035937875122503752) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 16577429564) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 127555966140476) (lf 2007157) (lf 2007157))) (node (node (lf 1677910025) (lf 900827138058944536) (lf 1677910025) (lf 1677910025)) (node (lf 2023591) (lf 783712104586002460) (lf 2023591) (lf 2023591)) (node (lf 69825364451415) (lf 8559928836122088685576) (lf 69825364451415) (lf 69825364451415)) (lf 14020102025499227619388)) (node (node (lf 999886538786652302) (lf 107214061568046) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557138605) (lf 7084387492795500675124) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108608413863) (lf 9445426597056309575692) (lf 128108608413863) (lf 128108608413863)) (lf 141304359002337))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 12685025453) (lf 1008889889079164952) (lf 12685025453) (lf 12685025453)) (node (lf 127008023060679) (lf 1112492471583473678) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574767) (lf 96767358402586) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 8264843990133075312664) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641470535) (lf 1112519962998456388) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549845) (lf 8707863109667572662340) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957989897477251082) (lf 1026927927893983260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 8265096193911231774748) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621446814) (lf 8559982879317617229832) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 16980549869)) (node (node (lf 1297089471254331416) (lf 900827140340645946) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1564735) (lf 9372081002112122585152) (lf 1564735) (lf 1564735)) (node (lf 66527500755017) (lf 9445777877827245113356) (lf 66527500755017) (lf 66527500755017)) (lf 3227907))) (node (node (node (lf 110512261177481) (lf 3293511) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884109) (lf 85771571560476) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147913) (lf 9932529684) (lf 128106595147913) (lf 128106595147913)) (node (lf 70926084202601) (lf 140747824168986) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466515) (lf 864774698855563288) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 15570231400) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710259515448) (lf 127558247841886) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537051025429) (lf 1144021518340046878) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325083) (lf 1144000075715706908) (lf 12819325083) (lf 12819325083)) (node (lf 1876069) (lf 107761266884616) (lf 1876069) (lf 1876069)) (lf 141304358756543)) (node (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 1117018059967430756) (lf 12819325087) (lf 12819325087)) (node (lf 128108608659657) (lf 7305757407988951777294) (lf 128108608659657) (lf 128108608659657)) (lf 3211535))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 109964249923656) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 1144052852273938544) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 8707745986390446866446) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793297612932) (lf 3260747) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060943) (lf 900806796556959774) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 1112516661242298388) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 70926084186161) (lf 7231970450385677025328) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86321931657349) (lf 3441023) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685090997) (lf 1035911484695953432) (lf 12685090997) (lf 12685090997)) (node (lf 14967070931) (lf 15972810803) (lf 14967070931) (lf 14967070931)) (node (lf 141303956185273) (lf 130857453863016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537050976269) (lf 878307491728326696) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 7379562407478526738462) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604257418583777378) (lf 8191246156226359771144) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9445881521099733975230))) (node (node (node (lf 1409392645) (lf 3424553) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 123158389456992) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620096901296) (lf 882803942382665736) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1941739) (lf 7305604288900155785236) (lf 1941739) (lf 1941739))) (node (node (lf 94568470151309) (lf 3391845) (lf 94568470151309) (lf 94568470151309)) (node (lf 16040583343) (lf 1135001673762045996) (lf 16040583343) (lf 16040583343)) (node (lf 1835208) (lf 891809487940640816) (lf 1835208) (lf 1835208)) (node (lf 2056439) (lf 8560289146082511536176) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 123158389719136) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 9150341751067296202780) (lf 1564857) (lf 1564857)) (node (lf 123159933780124) (lf 6936606350433440595976) (lf 123159933780124) (lf 123159933780124)) (lf 17114816731)) (node (node (lf 2080563215) (lf 107213927350316) (lf 2080563215) (lf 2080563215)) (node (lf 95509714830349899516968988) (lf 1116985074618597416) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443547845) (lf 8781713103371979554824) (lf 16443547845) (lf 16443547845)) (lf 70926889590849))) (node (node (node (lf 1543626759) (lf 3522869) (lf 1543626759) (lf 1543626759)) (node (lf 12483674284) (lf 1135043458626453624) (lf 12483674284) (lf 12483674284)) (node (lf 1026937276696404162) (lf 891811141905858572) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139104127639781) (lf 8707745989688981749780) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 97316511015049) (lf 3342701) (lf 97316511015049) (lf 97316511015049)) (node (lf 11216124826914795126824) (lf 1117019161089736806) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1531287650685304852) (lf 1112518862949941308) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389566565) (lf 8707863105269526151228) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715094446217) (lf 1116999920173121560) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639465) (lf 7084360458003596869660) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195735) (lf 6936642379230459625480) (lf 123710025195735) (lf 123710025195735)) (lf 17249050875)) (node (node (lf 2080612377) (lf 878307492533633076) (lf 2080612377) (lf 2080612377)) (node (lf 139101174472861) (lf 963875880890449984) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076843046387410583718) (lf 107761535320076) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304224751841))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1941677) (lf 1143997877900525592) (lf 1941677) (lf 1941677)) (node (lf 1035937878814244998) (lf 16577052686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110621361578709332299202606) (lf 8707709964190497603610) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 711652311524687896) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976631447) (lf 13288529990) (lf 122609976631447) (lf 122609976631447)) (node (lf 991351) (lf 9445795923012080205892) (lf 991351) (lf 991351))) (node (node (lf 120409073901723) (lf 1144021518205829148) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 1008892085954936860) (lf 12416524441) (lf 12416524441)) (node (lf 17248821471) (lf 96766150443016) (lf 17248821471) (lf 17248821471)) (lf 2089087)) (node (node (lf 12148121769) (lf 1135014320964337722) (lf 12148121769) (lf 12148121769)) (node (lf 4228341807) (lf 9150620998433449492552) (lf 4228341807) (lf 4228341807)) (node (lf 62129454227497) (lf 7305577264003856629774) (lf 62129454227497) (lf 62129454227497)) (lf 3178761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 1026937276360065108) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4362543153) (lf 135802302988339) (lf 4362543153) (lf 4362543153)) (node (lf 1117020816129425608) (lf 122055320911886) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 122891) (lf 3490133) (lf 122891) (lf 122891)) (node (lf 11879702695) (lf 1116979578671136798) (lf 11879702695) (lf 11879702695)) (node (lf 12175328519692063621130) (lf 792718200235491354) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13577380161132323209264) (lf 8560172052492199690288) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 117108257235077) (lf 3309953) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443187381) (lf 6420178592157042720796) (lf 16443187381) (lf 16443187381)) (node (lf 16846119067) (lf 17181335680) (lf 16846119067) (lf 16846119067)) (node (lf 1121531563521933496) (lf 140753461313646) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361549) (lf 1035935127954047016) (lf 10537361549) (lf 10537361549)) (node (lf 33539064504349) (lf 1144001175227334686) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241507) (lf 122054918258696) (lf 15638241507) (lf 15638241507)) (lf 70927023841401))) (node (node (node (lf 10000343173) (lf 3440943) (lf 10000343173) (lf 10000343173)) (node (lf 15637815465) (lf 1035953271707844708) (lf 15637815465) (lf 15637815465)) (node (lf 1630403) (lf 12013600776) (lf 1630403) (lf 1630403)) (node (lf 1925347) (lf 8707556838504631844884) (lf 1925347) (lf 1925347))) (node (node (lf 9961593097067773902854) (lf 3408231) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1450033) (lf 864793392700719162) (lf 1450033) (lf 1450033)) (node (lf 15034024080) (lf 1112516663121346608) (lf 15034024080) (lf 15034024080)) (node (lf 2056419) (lf 107764756545596) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 136352529252472) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 7084324429206577840156) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911)) (lf 9372081034554964132026)) (node (node (lf 52228882915343) (lf 878300895061114926) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472891) (lf 8265006130714777223212) (lf 139101174472891) (lf 139101174472891)) (node (lf 61029808365639) (lf 9445372553860781031436) (lf 61029808365639) (lf 61029808365639)) (lf 70926621089889))) (node (node (node (lf 10134560903) (lf 3473719) (lf 10134560903) (lf 10134560903)) (node (lf 15704998062) (lf 711652313672171544) (lf 15704998062) (lf 15704998062)) (node (lf 1026937276495052932) (lf 16577036300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307833233580) (lf 122055723565076) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (node (lf 97318524526761) (lf 1135043455203901560) (lf 97318524526761) (lf 97318524526761)) (node (lf 117112149942421) (lf 13154803780) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564533) (lf 8560181070686570725444) (lf 7852564533) (lf 7852564533))) (node (node (lf 828746454143238280) (lf 878296495806578716) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 9150422815860589019164) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 8707529810309797806088) (lf 140202833862815) (lf 140202833862815)) (lf 16980598973)) (node (node (lf 6509813785) (lf 1026927929504596020) (lf 6509813785) (lf 6509813785)) (node (lf 139100905906333) (lf 9371954901322555981888) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129454243941) (lf 108861046964236) (lf 62129454243941) (lf 62129454243941)) (lf 1157564759124410592))) (node (node (node (lf 84122371432583) (lf 3260741) (lf 84122371432583) (lf 84122371432583)) (node (lf 12685025453) (lf 783712106733486108) (lf 12685025453) (lf 12685025453)) (node (lf 40136939708425) (lf 693635714461679636) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344877742) (lf 8707745992987516633114) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 3473785) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 9150341748868272947224) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1112519963132674118) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2040055) (lf 129755660517446) (lf 2040055) (lf 2040055))) (node (node (lf 981886983818403986) (lf 900827138461597726) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 9150611967044938924060) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6913040483) (lf 8781442887394336833544) (lf 6913040483) (lf 6913040483)) (lf 115457138711704186634747966)) (node (node (lf 15369412781) (lf 963877535526600768) (lf 15369412781) (lf 15369412781)) (node (lf 8523341871) (lf 1117015860944175200) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642313) (lf 6936669404126758780942) (lf 66528037642313) (lf 66528037642313)) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 1135023667417153620) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557171377) (lf 806222407751811080) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117020815994978472) (lf 140747018862606) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1206988890263601156) (lf 3162463) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524477583) (lf 1035920282936459304) (lf 97318524477583) (lf 97318524477583)) (node (lf 15705260226) (lf 891797393312735258) (lf 15705260226) (lf 15705260226)) (node (lf 1007715) (lf 108863462883376) (lf 1007715) (lf 1007715))) (node (node (lf 7822122132367603810436) (lf 107213927612460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16443154581) (lf 9150296715071022415900) (lf 16443154581) (lf 16443154581)) (node (lf 16980336853) (lf 1062977063395098728) (lf 16980336853) (lf 16980336853)) (node (lf 8389615675) (lf 9445804950002544263272) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684861589) (lf 1144021519011135528) (lf 12684861589) (lf 12684861589)) (node (lf 35738221977645) (lf 9150485872852442087464) (lf 35738221977645) (lf 35738221977645)) (node (lf 134706081112293) (lf 140746616209416) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808625))) (node (node (node (lf 1155205) (lf 3244337) (lf 1155205) (lf 1155205)) (node (lf 101716705222793) (lf 1144039662764933220) (lf 101716705222793) (lf 101716705222793)) (node (lf 55531042054213) (lf 1112511162878771208) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129722662957) (lf 8707655917696434176020) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 96216999387271) (lf 3539303) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622121) (lf 1116998270368809024) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 891816085010481203) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 108864268189756) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 878300893584719896) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 8264925057125391384604) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 5682236760618164142088) (lf 69825498701911) (lf 69825498701911)) (lf 70926889492541)) (node (node (lf 122606218043535) (lf 1026927929101942830) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399599773) (lf 9298059827641410191404) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407277777123) (lf 84671790792716) (lf 131407277777123) (lf 131407277777123)) (lf 116061638510497148122693696))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 837753103238774808) (lf 59926672416781) (lf 59926672416781)) (node (lf 98530627489893313900199942) (lf 806225706689396750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 140747421515796) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 97318524493969) (lf 6346382606463792283672) (lf 97318524493969) (lf 97318524493969)) (node (lf 134704470204565) (lf 1112516664463523908) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 129755526299716) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673631771) (lf 900827138327379996) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 8265006121918684200988) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479638) (lf 7305604282303086018568) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17249050861)) (node (node (lf 6510092317) (lf 1135014320561684532) (lf 6510092317) (lf 6510092317)) (node (lf 9298023808194401632412) (lf 1144019866925006912) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66528037642343) (lf 129751768203276) (lf 66528037642343) (lf 66528037642343)) (lf 1157564758855778496))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992653) (lf 954848892573876252) (lf 12684992653) (lf 12684992653)) (node (lf 110514274869385) (lf 846758101792555028) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946281) (lf 127553684439066) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417811) (lf 7084360455804573614104) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 16577708126) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 8707908146763358076998) (lf 2039929) (lf 2039929))) (node (node (lf 1946378253) (lf 1026927928028200990) (lf 1946378253) (lf 1946378253)) (node (lf 12685107355) (lf 9150620974244193681436) (lf 12685107355) (lf 12685107355)) (node (lf 15772459235) (lf 8560136001704948105224) (lf 15772459235) (lf 15772459235)) (lf 141304358985951)) (node (node (lf 125355869667460) (lf 107215269527616) (lf 125355869667460) (lf 125355869667460)) (node (lf 12953575583) (lf 9372063005305799114848) (lf 12953575583) (lf 12953575583)) (node (lf 108807456308923179341512744) (lf 8559982882616152113166) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293453)))) (node (node (node (node (lf 1089541) (lf 3359011) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 117660831318102) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445602264933595545776) (lf 1112473779482869768) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255299691) (lf 9445795893325266255886) (lf 8255299691) (lf 8255299691))) (node (node (lf 95118293082253) (lf 3440993) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221903) (lf 864785696119324716) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 1153019921233346586) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 127555160834096) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309060) (lf 107215269789760) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516135) (lf 8264898035527627112476) (lf 516135) (lf 516135)) (node (lf 15101239453) (lf 1153057310265835630) (lf 15101239453) (lf 15101239453)) (lf 16980599019)) (node (node (lf 2080595991) (lf 878307491996762156) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311917) (lf 1026913081534218280) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 9445732839631948070920) (lf 15638241477) (lf 15638241477)) (lf 70927023743041))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 12550791341) (lf 1144040762276560998) (lf 12550791341) (lf 12550791341)) (node (lf 11953940565910645915652) (lf 1152996279987888136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 8707709960891962720276) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95668115996815) (lf 3195245) (lf 95668115996815) (lf 95668115996815)) (node (lf 62125695672361) (lf 1117002668415320136) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 1044938474622779443) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 129754989428796) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893641) (lf 954870333587488792) (lf 1677893641) (lf 1677893641)) (node (lf 2023575) (lf 9150368772665060474908) (lf 2023575) (lf 2023575)) (node (lf 69825364451359) (lf 8707502788712033533960) (lf 69825364451359) (lf 69825364451359)) (lf 14020102025499227553852)) (node (node (lf 999903581552459926) (lf 1116999921649516590) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557138589) (lf 7822284277342989189172) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407143526599) (lf 96766418878476) (lf 131407143526599) (lf 131407143526599)) (lf 141304359002305))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686285) (lf 1035911486843437080) (lf 11879686285) (lf 11879686285)) (node (lf 127007083520135) (lf 1112497969141694478) (lf 127007083520135) (lf 127007083520135)) (node (lf 69826438291503) (lf 7231970438291049119770) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403094675) (lf 3473779) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 702645112269930520) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 1153029268759904324) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 8707908145663846449220) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590957988797898440714) (lf 1035935127148740636) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622837) (lf 8412670146501176623132) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 8707556831907562078216) (lf 1843297) (lf 1843297)) (lf 139104664527037)) (node (node (lf 1297089473536049180) (lf 954870335869190202) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362592315) (lf 8486529204579442917448) (lf 4362592315) (lf 4362592315)) (node (lf 66527500754985) (lf 9445795892225754628108) (lf 66527500754985) (lf 66527500754985)) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 1116978479159509020) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 12013699092) (lf 15638012101) (lf 15638012101)) (node (lf 62129856913457) (lf 8560289133987883630618) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 3441021) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 9371954879332323426328) (lf 1482805) (lf 1482805)) (node (lf 1827035) (lf 16577790056) (lf 1827035) (lf 1827035)) (node (lf 13872496543863466164280) (lf 129757271130206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025421) (lf 878296496611885096) (lf 33537051025421) (lf 33537051025421)) (node (lf 16845856923) (lf 9298275991627431346204) (lf 16845856923) (lf 16845856923)) (node (lf 59930162520133) (lf 8560172030501967134728) (lf 59930162520133) (lf 59930162520133)) (lf 140204578824415)) (node (node (lf 3154452519) (lf 954873085252239432) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 1117019159479058534) (lf 17114325179) (lf 17114325179)) (node (lf 128108608659625) (lf 103363622961166) (lf 128108608659625) (lf 128108608659625)) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 548869) (lf 548869)) (node (lf 11745419399) (lf 1117002671837872200) (lf 11745419399) (lf 11745419399)) (node (lf 4362592305) (lf 9372081032898448162936) (lf 4362592305) (lf 4362592305)) (node (lf 136904835899561) (lf 9445615749340171108366) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793767399558) (lf 3293515) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049777679) (lf 1008893187614048286) (lf 61026049777679) (lf 61026049777679)) (node (lf 745551) (lf 1062947928283119636) (lf 745551) (lf 745551)) (node (lf 70926084153393) (lf 103365904662576) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 99516339658901) (lf 3473791) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 9150620972045170425880) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846151899) (lf 15973376110) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284712) (lf 140753058660456) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86322065875085) (lf 900827139132686376) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 8265006123018195828766) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134604255219359170628) (lf 8560181037701221892104) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 9445881518900173848766))) (node (node (node (lf 4630618117) (lf 3457321) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289447) (lf 1117015865977405536) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 891787497708085256) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 84672327663636) (lf 16040943843) (lf 16040943843))) (node (node (lf 94568470126724) (lf 3457381) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040452239) (lf 837768496401563700) (lf 16040452239) (lf 16040452239)) (node (lf 15034024080) (lf 11811577904) (lf 15034024080) (lf 15034024080)) (node (lf 2023651) (lf 8781695110963702595632) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 125357412974692) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 9371702679952213475356) (lf 1515687) (lf 1515687)) (node (lf 138553499271324) (lf 7305541231908302716936) (lf 138553499271324) (lf 138553499271324)) (lf 17114816699)) (node (node (lf 4228112399) (lf 1116999921515298860) (lf 4228112399) (lf 4228112399)) (node (lf 106115557187765) (lf 6862999537914772619308) (lf 106115557187765) (lf 106115557187765)) (node (lf 9003074085041039229124) (lf 9445795890026731372552) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70926889525345))) (node (node (node (lf 2617368583) (lf 3359031) (lf 2617368583) (lf 2617368583)) (node (lf 15704899756) (lf 1144050657881211000) (lf 15704899756) (lf 15704899756)) (node (lf 954873085387358340) (lf 9395658764) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104127639725) (lf 9445615752638705991700) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956873) (lf 3162479) (lf 9731956873) (lf 9731956873)) (node (lf 11216124835161333678124) (lf 136349106503792) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531287650685190164) (lf 1112519962461585468) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8389566549) (lf 8781650081564498575420) (lf 8389566549) (lf 8389566549))) (node (node (lf 828746454143238280) (lf 1135014318682636312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 7084387479601361141788) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 81372987424776) (lf 123710025195679) (lf 123710025195679)) (lf 141304224768189)) (node (node (lf 4362330141) (lf 900827139937992756) (lf 4362330141) (lf 4362330141)) (node (lf 103915996946589) (lf 1008911877164236864) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870068535266164902) (lf 8560172032700990390284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304224751809))) (node (node (node (lf 9740205152082650513412) (lf 3178821) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684992653) (lf 711654512695427100) (lf 12684992653) (lf 12684992653)) (node (lf 1035945575395639430) (lf 1112511163281424398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411994799) (lf 8781496940485470027802) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 7084306412609045069848) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118211661586583) (lf 16577511494) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040503) (lf 9445804930211334963268) (lf 1040503) (lf 1040503))) (node (node (lf 837756402579759250) (lf 878300893987373086) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 9150593952646429409308) (lf 16711622825) (lf 16711622825)) (node (lf 17248821471) (lf 8191147077034557440008) (lf 17248821471) (lf 17248821471)) (lf 70927023726687)) (node (node (lf 15369347241) (lf 1144021520219095098) (lf 15369347241) (lf 15369347241)) (node (lf 4228341791) (lf 1117002666804641864) (lf 4228341791) (lf 4228341791)) (node (lf 66527500738633) (lf 81373390077966) (lf 66527500738633) (lf 66527500738633)) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 1035944475614822484) (lf 1384489) (lf 1384489)) (node (lf 8657575985) (lf 135802974158899) (lf 8657575985) (lf 8657575985)) (node (lf 1117020816129425576) (lf 127552879132686) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 221195) (lf 3359063) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 774711504548495400) (lf 12819243183) (lf 12819243183)) (node (lf 1794243) (lf 846761396367941658) (lf 1794243) (lf 1794243)) (node (lf 13577380161132188991536) (lf 8707746005082144538672) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 117110136316053) (lf 107212853870620) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058197) (lf 7084261378811794538524) (lf 12685058197) (lf 12685058197)) (node (lf 15101288661) (lf 17181892736) (lf 15101288661) (lf 15101288661)) (node (lf 1153058410315186360) (lf 8707908159957497610334) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12684861595) (lf 107213658914856) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860085) (lf 8412616109902717845544) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497681093) (lf 127552476479496) (lf 130307497681093) (lf 130307497681093)) (lf 70927023841393))) (node (node (node (lf 1122437) (lf 3457327) (lf 1122437) (lf 1122437)) (node (lf 12416524425) (lf 125357412712548) (lf 12416524425) (lf 12416524425)) (node (lf 1728707) (lf 9127780360) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 9445426601454356086804) (lf 2056427) (lf 2056427))) (node (node (lf 9961593105863866925062) (lf 3424615) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189365801) (lf 1135009370343440442) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 1112519961656279088) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 8560172059089269456956) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 138551552508028) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 9150359765465805717532) (lf 1466535) (lf 1466535)) (node (lf 53332690034775) (lf 8781280757807751200776) (lf 53332690034775) (lf 53332690034775)) (lf 2072701)) (node (node (lf 87421577519247) (lf 878304193596047406) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 864785693971841068) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (lf 70926621089857))) (node (node (node (lf 11208302727) (lf 3506487) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 756688309945958424) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1112519959240359948) (lf 1630279) (lf 1630279)) (node (lf 138554371817644) (lf 127553281785876) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 11879456909) (lf 3309935) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 1144050654458658936) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 13154312260) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 8707755023276515573828) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338640520) (lf 878297595318222876) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120705081) (lf 9297996768450533867548) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612375) (lf 8781316786604770230280) (lf 140202699612375) (lf 140202699612375)) (lf 141304224719085)) (node (node (lf 6510092319) (lf 1035935128759353396) (lf 6510092319) (lf 6510092319)) (node (lf 7084401006900703232156) (lf 1026926275673751616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66527500755045) (lf 9445624755439914237964) (lf 66527500755045) (lf 66527500755045)) (lf 1157564759124410560))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906250925) (lf 837755302262030364) (lf 15906250925) (lf 15906250925)) (node (lf 57729259986953) (lf 1112485874916261908) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017663150) (lf 108861986488346) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46731190542357) (lf 3506553) (lf 46731190542357) (lf 46731190542357)) (node (lf 434227) (lf 9297915701458217795608) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 1153057307581481030) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089207) (lf 130855172161606) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952621714) (lf 954870333990141982) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 9298185919634883772444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181475939) (lf 7231970428395444469768) (lf 7181475939) (lf 7181475939)) (lf 115457138711704186634616894)) (node (node (lf 15369412741) (lf 1008913531800387648) (lf 15369412741) (lf 15369412741)) (node (lf 8523341855) (lf 1135030259722092640) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642281) (lf 7305604285601620901902) (lf 66528037642281) (lf 66528037642281)) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145800) (lf 1144030866671910996) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 141300197728433) (lf 1112470480947937288) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925227) (lf 8560289127390813863950) (lf 1925227) (lf 1925227))) (node (node (lf 1206988891270258698) (lf 3211615) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403519221927) (lf 92368641327144) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 10335182874) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 8560181059691454447664) (lf 1007699) (lf 1007699))) (node (node (lf 7822230220957885309074) (lf 107214061830190) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 9297870667660967264284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586269) (lf 1112519965414375528) (lf 14698586269) (lf 14698586269)) (node (lf 8523833403) (lf 9445804952201567518828) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684861581) (lf 878297596391964716) (lf 12684861581) (lf 12684861581)) (node (lf 35738221977629) (lf 954855487496159272) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 8560289124092278980616) (lf 15906709733) (lf 15906709733)) (lf 70927023808609))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (node (lf 128105521225897) (lf 126456924340326) (lf 128105521225897) (lf 128105521225897)) (node (lf 11953940565910847266882) (lf 1044933528968298504) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 68727060930605) (lf 7231970434992514236436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938927759) (lf 3228009) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695688745) (lf 1135012668878323776) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 12616958003) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8560181066288524214332) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 878304192119652376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 8412499009715336232988) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 6493893499862860808200) (lf 53332690001951) (lf 53332690001951)) (lf 68727329366077)) (node (node (lf 122608365592719) (lf 1035935128356700206) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021037) (lf 963865985285799982) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608643271) (lf 8191048000041778364428) (lf 128108608643271) (lf 128108608643271)) (lf 116061638510494949099438144))) (node (node (node (lf 13355835527) (lf 3440955) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723149) (lf 864774701003046936) (lf 59927477723149) (lf 59927477723149)) (node (lf 98531217785703672605851654) (lf 1112470481350590478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 8781695095570539806740) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783057) (lf 7084252369413516525592) (lf 106114751783057) (lf 106114751783057)) (node (lf 1098995421161226388) (lf 1062957276212330564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114357) (lf 130855037943876) (lf 16712114357) (lf 16712114357))) (node (node (lf 85231410240267290920763402) (lf 954870333855924252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 864776897878818844) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708973726) (lf 84671522357256) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304224653501)) (node (node (lf 6510092313) (lf 1144021519816441908) (lf 6510092313) (lf 6510092313)) (node (lf 9298010295745849426076) (lf 9298276011418640646208) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129454243913) (lf 130851279847436) (lf 62129454243913) (lf 62129454243913)) (lf 1157563659344150720))) (node (node (node (lf 92919001391241) (lf 3227975) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906349229) (lf 1008892088102420508) (lf 15906349229) (lf 15906349229)) (node (lf 15638012103) (lf 882803943187972116) (lf 15638012103) (lf 15638012103)) (node (lf 70926084202605) (lf 129752707727386) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 83418980732527781374738436) (lf 3375485) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 7822284261949826400280) (lf 1482931) (lf 1482931)) (node (lf 6376087635) (lf 15570108467) (lf 6376087635) (lf 6376087635)) (node (lf 13872528070710259515496) (lf 9445777909713082318918) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 4093878299) (lf 107212987826206) (lf 4093878299) (lf 4093878299)) (node (lf 16845873339) (lf 1116978477548830748) (lf 16845873339) (lf 16845873339)) (node (lf 15772475619) (lf 8707709954294892953608) (lf 15772475619) (lf 15772475619)) (lf 141304358887647)) (node (node (lf 125356406538372) (lf 1116999922857476160) (lf 125356406538372) (lf 125356406538372)) (node (lf 17114341567) (lf 1035953266137808996) (lf 17114341567) (lf 17114341567)) (node (lf 108807751488355205353373736) (lf 96766553096206) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326221)))) (node (node (node (node (lf 872488965) (lf 3457315) (lf 872488965) (lf 872488965)) (node (lf 11879653543) (lf 1135024766928781398) (lf 11879653543) (lf 11879653543)) (node (lf 1153027620231151800) (lf 1112485874110955528) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 6493947549655459119124) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907479523460) (lf 3490145) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745419407) (lf 1008900884195442732) (lf 11745419407) (lf 11745419407)) (node (lf 6375989263) (lf 1153057304628690970) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 129754184122416) (lf 2007267) (lf 2007267))) (node (node (lf 2080579607) (lf 109964250185800) (lf 2080579607) (lf 2080579607)) (node (lf 319511) (lf 8412471988117571960860) (lf 319511) (lf 319511)) (node (lf 16980385949) (lf 5460866824533992112136) (lf 16980385949) (lf 16980385949)) (lf 16980599003)) (node (node (lf 2080595983) (lf 900827139401121836) (lf 2080595983) (lf 2080595983)) (node (lf 33538661785629) (lf 9150611973642008690728) (lf 33538661785629) (lf 33538661785629)) (node (lf 134706081079493) (lf 8707908112678497615880) (lf 134706081079493) (lf 134706081079493)) (lf 70927023611969))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 15772016813) (lf 136352529055856) (lf 15772016813) (lf 15772016813)) (node (lf 125908377215173) (lf 1153019920025387016) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429788193594314407980) (lf 8781496937186935144468) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95668115988614) (lf 3244397) (lf 95668115988614) (lf 95668115988614)) (node (lf 62126769446957) (lf 1117015862554853472) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043744303020015894674) (lf 1044938479656304700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 130854501072956) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410057) (lf 1026927927625547800) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361316282518) (lf 9297942725255005323292) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 9445372551661757775880) (lf 69825364418591) (lf 69825364418591)) (lf 14020088513050675347516)) (node (node (lf 999903581552459918) (lf 1135014320159031342) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472885) (lf 8265006138411358617658) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407143297191) (lf 7231970430594467725324) (lf 131407143297191) (lf 131407143297191)) (lf 141304358969569))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 83572548304920) (lf 15906250925) (lf 15906250925)) (node (lf 127008023044231) (lf 9529876494) (lf 127008023044231) (lf 127008023044231)) (node (lf 110621361578709332567834702) (lf 7305757414586021543962) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161191059) (lf 3506547) (lf 14161191059) (lf 14161191059)) (node (lf 106114751733905) (lf 9371648634557661675544) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104422856248672278) (lf 1153057307447263300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 8781695121958818873412) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008792731) (lf 107212853608476) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 954848890426392604) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 8781343808202534502408) (lf 8657838175) (lf 8657838175)) (lf 16980549821)) (node (node (lf 1297089473536049176) (lf 1035935129162006586) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592303) (lf 1026930673720262728) (lf 4362592303) (lf 4362592303)) (node (lf 57731273269289) (lf 9445804899425009385484) (lf 57731273269289) (lf 57731273269289)) (lf 3318163))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189316623) (lf 1144000076923781148) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 9933086740) (lf 13490495625) (lf 13490495625)) (node (lf 70926084202545) (lf 8707908122574102265882) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 99516339626131) (lf 3539325) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363716799950966136882) (lf 8486529178191163850776) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794259) (lf 15838576691) (lf 1794259) (lf 1794259)) (node (lf 13872528070710259417144) (lf 130856782774366) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946329101) (lf 878297596123529256) (lf 1946329101) (lf 1946329101)) (node (lf 9224227824150620029082) (lf 9372062967922403770396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971973) (lf 8707745983091911983112) (lf 59930430971973) (lf 59930430971973)) (lf 140203773386943)) (node (node (lf 6912548903) (lf 963880284506996808) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 1144040757645934694) (lf 12819226783) (lf 12819226783)) (node (lf 136904835915977) (lf 8560136005003482988558) (lf 136904835915977) (lf 136904835915977)) (lf 3260687))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 1135017070347386952) (lf 15503581351) (lf 15503581351)) (node (lf 4362575921) (lf 135800021213210) (lf 4362575921) (lf 4362575921)) (node (lf 128108474212521) (lf 108861181181966) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454317793767399556) (lf 3342667) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11142328850567662002214) (lf 1035914785378320414) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 647179) (lf 1112518860265586708) (lf 647179) (lf 647179)) (node (lf 13577380161132323242088) (lf 7305793455477668479024) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 117108525703317) (lf 3506559) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859493557) (lf 1116976278525575192) (lf 134702859493557) (lf 134702859493557)) (node (lf 14967070875) (lf 16577839214) (lf 14967070875) (lf 14967070875)) (node (lf 9445854497302812360888) (lf 130857722298476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186389) (lf 1008913530189774888) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311931) (lf 864777997390446622) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132963) (lf 8781541966586139164680) (lf 130307766132963) (lf 130307766132963)) (lf 9408965512754617893054))) (node (node (node (lf 4630683653) (lf 3522857) (lf 4630683653) (lf 4630683653)) (node (lf 12416589993) (lf 1135030264486920288) (lf 12416589993) (lf 12416589993)) (node (lf 581699) (lf 891811141637423112) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 8191048004439824875540) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 3539301) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 864790094165835828) (lf 131403384938639) (lf 131403384938639)) (node (lf 1638544) (lf 12013928496) (lf 1638544) (lf 1638544)) (node (lf 2023635) (lf 8781713125362212110384) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 126456924602470) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 6641602571436743295004) (lf 1515671) (lf 1515671)) (node (lf 138553096568988) (lf 76974940848136) (lf 138553096568988) (lf 138553096568988)) (lf 16846250171)) (node (node (lf 6375596047) (lf 1135014320024813612) (lf 6375596047) (lf 6375596047)) (node (lf 106115557187757) (lf 7084360466799689891884) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 9445804897225986129928) (lf 1892455) (lf 1892455)) (lf 70926889525313))) (node (node (node (lf 4764852231) (lf 3408183) (lf 4764852231) (lf 4764852231)) (node (lf 128655344124076) (lf 1144052856904466556) (lf 128655344124076) (lf 128655344124076)) (node (lf 1026930679425286276) (lf 12013633548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127590573) (lf 108861583835156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11879456911) (lf 3211631) (lf 11879456911) (lf 11879456911)) (node (lf 11216124835161333678120) (lf 138548129792112) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14295916741) (lf 1112497972765573188) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 8781695117560772362300) (lf 8389566517) (lf 8389566517))) (node (node (lf 84122707067016) (lf 1144021517937393688) (lf 84122707067016) (lf 84122707067016)) (node (lf 8120639541) (lf 8264979100320919928860) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 8191020976244990836744) (lf 140202833862871) (lf 140202833862871)) (lf 16980599021)) (node (node (lf 6509813789) (lf 954870335466537012) (lf 6509813789) (lf 6509813789)) (node (lf 139100905971885) (lf 9150593972437638709312) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870067985174806694) (lf 8707745985290935238668) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304224555201))) (node (node (node (lf 9740205152083657170950) (lf 3195205) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906349229) (lf 756690508969213980) (lf 15906349229) (lf 15906349229)) (node (lf 1646665) (lf 1153057303823384590) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 107762474844186) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 864788446912512144) (lf 8264898033328603856920) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 122609976533143) (lf 1044943972181000243) (lf 122609976533143) (lf 122609976533143)) (node (lf 974951) (lf 122059079008326) (lf 974951) (lf 974951))) (node (node (lf 981871590655615122) (lf 878304192522305566) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 9371954881531346681884) (lf 16711622809) (lf 16711622809)) (node (lf 2105569) (lf 8560081958509419560968) (lf 2105569) (lf 2105569)) (lf 69827243663455)) (node (node (lf 15369412777) (lf 900827140743299136) (lf 15369412777) (lf 15369412777)) (node (lf 8523341883) (lf 1144024264971518024) (lf 8523341883) (lf 8523341883)) (node (lf 66527500738601) (lf 8559955861018387841038) (lf 66527500738601) (lf 66527500738601)) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 116561319690324) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268288241712) (lf 806221308240166920) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1049465172316979368) (lf 129751902421006) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 11879702671) (lf 900812294115098664) (lf 11879702671) (lf 11879702671)) (node (lf 1925315) (lf 846775146571595802) (lf 1925315) (lf 1925315)) (node (lf 1007733) (lf 8781532981377116962864) (lf 1007733) (lf 1007733))) (node (node (lf 117110136348821) (lf 107212988088350) (lf 117110136348821) (lf 117110136348821)) (node (lf 16443220149) (lf 8264852999531353325596) (lf 16443220149) (lf 16443220149)) (node (lf 16980386011) (lf 1112519964743286878) (lf 16980386011) (lf 16980386011)) (node (lf 2056315) (lf 8781713156148537688168) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 1116999921246863400) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 8486403086197690269736) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676963) (lf 129751499767816) (lf 15906676963) (lf 15906676963)) (lf 70927023841377))) (node (node (node (lf 13221568645) (lf 3178801) (lf 13221568645) (lf 13221568645)) (node (lf 15637881001) (lf 1117018065000661092) (lf 15637881001) (lf 15637881001)) (node (lf 1859779) (lf 16577003528) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 96766955749396) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105864873598986) (lf 3457383) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622125) (lf 1008911879311720512) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 882808893070671932) (lf 5704933395) (lf 5704933395)) (node (lf 2056371) (lf 8707746011679214305340) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 139651064135806) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 7822203199355556839452) (lf 1466519) (lf 1466519)) (node (lf 69825498701915) (lf 9445363544462503018504) (lf 69825498701915) (lf 69825498701915)) (lf 70926889607277)) (node (node (lf 105014032031887) (lf 878307492130979886) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399665309) (lf 9150449846254446313516) (lf 103916399665309) (lf 103916399665309)) (node (lf 108203214782563847118798886) (lf 81373255860236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 70926620958785))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350157) (lf 774702708455473176) (lf 33538393350157) (lf 33538393350157)) (node (lf 56630687899719) (lf 1153019920293822476) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135037413930598572) (lf 129752305074196) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879456905) (lf 3342703) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526737) (lf 1144052853481914492) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295802005) (lf 16577495108) (lf 14295802005) (lf 14295802005)) (node (lf 16980582645) (lf 122058944790596) (lf 16980582645) (lf 16980582645))) (node (node (lf 101165338624136) (lf 878300893853155356) (lf 101165338624136) (lf 101165338624136)) (node (lf 3825541145) (lf 7379562406379015110684) (lf 3825541145) (lf 3825541145)) (node (lf 122610245099679) (lf 6493947543058389352456) (lf 122610245099679) (lf 122610245099679)) (lf 17249050869)) (node (node (lf 4362313753) (lf 107214464221236) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808194401697964) (lf 1116998268758130752) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 57731273498697) (lf 122055186694156) (lf 57731273498697) (lf 57731273498697)) (lf 9482770506747171569856))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812916909) (lf 864776900026302492) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259970569) (lf 846758097833058324) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017630382) (lf 8191246166121964421146) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 483379) (lf 7084324427007554584600) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 14898937907) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023655) (lf 140750776959046) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 963877533244899358) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957909018) (lf 9371972895929856196636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806307) (lf 7305757404690416893960) (lf 6778806307) (lf 6778806307)) (lf 115457138711701987074490430)) (node (node (lf 98967590600836) (lf 1026927930309902400) (lf 98967590600836) (lf 98967590600836)) (node (lf 12953575611) (lf 1144037459111051360) (lf 12953575611) (lf 12953575611)) (node (lf 62129453998121) (lf 84671925010446) (lf 62129453998121) (lf 62129453998121)) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 10920940896786848227366) (lf 1008923977362178134) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 141300197695665) (lf 693629112828510216) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449976939) (lf 8707908115977032499214) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 3277151) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015240155279) (lf 1116985076229275688) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 12013748250) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 8707755012281399296048) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230218758660702340) (lf 107214464483380) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516153) (lf 6420223628153316507676) (lf 516153) (lf 516153)) (node (lf 16980336797) (lf 1153049059969204328) (lf 16980336797) (lf 16980336797)) (lf 8255266875)) (node (node (lf 846763051944411276) (lf 878300894926897196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311925) (lf 1008898683024703528) (lf 68723839311925) (lf 68723839311925)) (node (lf 134705812644037) (lf 8707863076682223829000) (lf 134705812644037) (lf 134705812644037)) (lf 70927023808577))) (node (node (node (lf 1220741) (lf 3326257) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 1117019164512288870) (lf 128104984289417) (lf 128104984289417)) (node (lf 11953868501719538221060) (lf 1112516660436992008) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68726792429613) (lf 103364025614356) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86871083442310) (lf 3309929) (lf 86871083442310) (lf 86871083442310)) (node (lf 62126769446959) (lf 1144019868133081152) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 12617932860) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 122058407919676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 878307490654584856) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 8486285986010308657180) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 78074452492296) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672658419772)) (node (node (lf 855771350710796430) (lf 95665028186123) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021021) (lf 1008901981559586862) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407277777095) (lf 8559982881516640485388) (lf 131407277777095) (lf 131407277777095)) (lf 141304359002361))) (node (node (node (lf 13355901063) (lf 3309885) (lf 13355901063) (lf 13355901063)) (node (lf 1450157) (lf 954846693550620696) (lf 1450157) (lf 1450157)) (node (lf 98531217821732469624815622) (lf 846775145766289422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856897071) (lf 9445795896623801139220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570256915) (lf 3359091) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766697) (lf 7379400274593406222360) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 1112518863486812228) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 140750642741316) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590831888008332066826) (lf 1008913529384468508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 9150449837458353291292) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479582) (lf 8191047997842755108872) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 17249050813)) (node (node (lf 1297071879068287000) (lf 878307492936286266) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9298023808193998979228) (lf 9372062987713613070400) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129454243881) (lf 140746884644876) (lf 62129454243881) (lf 62129454243881)) (lf 3162371))) (node (node (node (lf 110511187435657) (lf 3260743) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218125) (lf 1026906486611935260) (lf 15906218125) (lf 15906218125)) (node (lf 13490512009) (lf 1112496870032703508) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946225) (lf 130852219371546) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86321931657363) (lf 3391869) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532083) (lf 8265006119719660945432) (lf 1532083) (lf 1532083)) (node (lf 8255168603) (lf 15570722920) (lf 8255168603) (lf 8255168603)) (node (lf 113643749955258445950943288) (lf 9445795924111591833670) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944730714125) (lf 1135014319085289502) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393243) (lf 1134992876326748188) (lf 138001394393243) (lf 138001394393243)) (node (lf 1053968771944571074) (lf 8781496930589865377800) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304358887615)) (node (node (lf 125356406571140) (lf 1135014321366990912) (lf 125356406571140) (lf 125356406571140)) (node (lf 12819325103) (lf 9150621013826612281444) (lf 12819325103) (lf 12819325103)) (node (lf 136904835916005) (lf 8560081961807954444302) (lf 136904835916005) (lf 136904835916005)) (lf 3162383)))) (node (node (node (node (lf 1409359877) (lf 3375401) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 1144031966183538774) (lf 11342766217) (lf 11342766217)) (node (lf 1153027620231151792) (lf 846775145363636232) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906726115) (lf 6936669407425293664276) (lf 15906726115) (lf 15906726115))) (node (node (lf 85771571798148) (lf 3514795) (lf 85771571798148) (lf 85771571798148)) (node (lf 16040452263) (lf 94567664582700) (lf 16040452263) (lf 16040452263)) (node (lf 7449731087) (lf 882803945067020336) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 130853695766576) (lf 2007251) (lf 2007251))) (node (node (lf 5838675991) (lf 116561319952468) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 8486258964412544385052) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16980287645) (lf 5682227753418909384712) (lf 16980287645) (lf 16980287645)) (lf 16980598971)) (node (node (lf 4228112411) (lf 1026927928967725100) (lf 4228112411) (lf 4228112411)) (node (lf 68723570810925) (lf 1035920280788975656) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443613413) (lf 8781695088973470040072) (lf 16443613413) (lf 16443613413)) (lf 70926889590897))) (node (node (node (lf 1006706695) (lf 3473717) (lf 1006706695) (lf 1006706695)) (node (lf 15772115117) (lf 138551552344176) (lf 15772115117) (lf 15772115117)) (node (lf 117111478853765) (lf 1152996279988445192) (lf 117111478853765) (lf 117111478853765)) (node (lf 13429788191944845590572) (lf 107762072190996) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 97316511015053) (lf 3260781) (lf 97316511015053) (lf 97316511015053)) (node (lf 62126769446953) (lf 125353990160484) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1044938475629772860) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 140750105870396) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330428896601853558792) (lf 1035935126880305176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 9371729701549977747484) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 5682263782215928414216) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14020102025498824900668)) (node (node (lf 999903581552427150) (lf 1144021519413788718) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557073053) (lf 900825486107148352) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870068535266394310) (lf 103363488743436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304358969537))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 40134926082057) (lf 40134926082057)) (node (lf 1548461) (lf 1116976280136253464) (lf 1548461) (lf 1548461)) (node (lf 1035945575462789314) (lf 12013649934) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 110620845065368920025317422) (lf 103364428267546) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 3539315) (lf 10403111059) (lf 10403111059)) (node (lf 7084346957107568115856) (lf 7084261376612771282968) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104419007622332438) (lf 13288128563) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547829) (lf 9445777908613570691140) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073885339) (lf 1116999920441557020) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526425) (lf 9150539909450900865052) (lf 12953526425) (lf 12953526425)) (node (lf 193522637217886) (lf 9445426594857286320136) (lf 193522637217886) (lf 193522637217886)) (lf 16980484285)) (node (node (lf 1297089473536032792) (lf 107214866874426) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592287) (lf 9150611991234194735176) (lf 4362592287) (lf 4362592287)) (node (lf 66528037642341) (lf 5682263785514463297550) (lf 66528037642341) (lf 66528037642341)) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 3195211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637904994319) (lf 756691608480841758) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595131529) (lf 16577101844) (lf 128106595131529) (lf 128106595131529)) (node (lf 70926084186217) (lf 9445777885523826507802) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 1026904285441196056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056411) (lf 15839158380) (lf 2056411) (lf 2056411)) (node (lf 141303956283625) (lf 140752387571806) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093878293) (lf 878300894658461736) (lf 4093878293) (lf 4093878293)) (node (lf 1548349) (lf 9372080982320913285148) (lf 1548349) (lf 1548349)) (node (lf 64328745918533) (lf 9445615746041636225032) (lf 64328745918533) (lf 64328745918533)) (lf 9445881521099734106334)) (node (node (lf 6912598055) (lf 1026930679290298440) (lf 6912598055) (lf 6912598055)) (node (lf 17114325167) (lf 1135043453861691504) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915945) (lf 8781496933888400261134) (lf 136904835915945) (lf 136904835915945)) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p33942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6479880480cf01a40008066a15b11ec25150ab866610623f3c2c90fce238441950a58852429429050a9899a131c84850a7824a3c9a852c4cd098e424a7fec6f11ff9201e47088069137239c44d50a3901a23c443250a1885e18ac249509b8c5a426a84fc049018a02da84ec42f0031426e31586b6a13304ec243909783ae20344788814a12b0a948305093a122124a7fdc6f11ff5424631386250d6d423e20381daa11b0d5420c508b83ea0c2419e5089858a076c843c27b033202f2842c13b003e03540794fdb89f6415c7ed8556a10704dc08950818a0e05a283fc7750cd9419e0199066a0fb10bc35b507b8c5241e61308244a0ef0d7c20c500786ba106a243c487090a401a83ac491049541ce214847d205941c60608f9584c23e5282dc03320b541be283816ca0db1594254506b8092031405c47f590b21fd2834c2a52095419e13080a4a0cb1dc4336506383b620664658818a09b0a9482650618c5219b282fc8ad11d2240a82ec6290925416e13081eea0b313ec2ab505789f641563ba85630aad414e15286290489414636c8760a09f036c7d5504d86d2412e314824aa093036c2838166a08f007404950458de21bb42a95043865a1acc2e048b7916e10e2820c29b01711c0638086b6a07f0bec0fa503d803a019281dc37302d140e608983bb022d204e0b9902b01aa40023a8c8cb10251d163a287510d6d40de1488244a06b40c4049503385f20062818cf310c793de600e82131ef140be15280b8906b226441a4ff9804a3fe2816c039099e1112815c089004605f40485029810201fc1b18148a04f07f478b50258046025c798863a91832264460502386c60532810c4910aa9407e09684ea9f831bb41fd8fc08f071bb43c1501d86ca08e280dc7110dca1e3432c876aa0330bd4082835906291fde3fb88f10fc5221e443848aa02f0fd420d4f8d8dd63e3280ac7ef00ca3f8647087e68e1b1bac38648ff9fc223fa45dc8f311753d563758f54a0270d9c7aa436d85de054c1b6501185de0db2807c327064606da806c90111fd402e27c81ab02ad40261998420a00f03540ab50059fee024a801c7f910cf23cc433500182ae3ffe79a87ea9ff33fe40484f8d8c123e327fec1311ff712c42764ff9886e3fde3fa885910dd3fd643a88e10ff52186430886311f920f6474883c9fe703bc17f4851920221427f8c2030b853fbe2c386b69fdb06f417f4fbf8dd60d947df4feb8dd618143834fe98dd63efa7e8c6e3068e3f427a2c3ff0cd5223637186bf1e5a1bec7f0888c9087085c18f8f45103d1f7e3ef884285ff0bb417f4fe78dda1c643bf4fe591ca222647c88889fc70bd41de83550db60c527f0c90111c53f661a886e31fb1209646a88249fbf152c0dc4fdd90be239e47488e69fb71c643b04fd984361bec7ebc82511aa23aa7eac2f506aa0c5270fc1731c3d3f4e1a886e305da1b047e8c6fb05fa06f641d88e4837306e419981bc9f9f07647e6c7ed11e6205a7e5c7df10c13f261fa84209f8f15c42d248af91aa22ba7d9c6eb0da23f14192870691af1bac36a835b0e0d1f863f088d70d2d202e7d9880a9f8b15c42e14fc390ba20ee47c883a9f831c943c148458fc2211418f482391d2208a454c90111513efe367870691a723544694fbd8d5e0cf27ddc7190d6d3ee617b86ed0e4a1ada7dbc3e30e260dae177836a9f6b22a4480881e9f6724044464fb18e321e027d7c6230489202646588089f5b12c426a4fab8a02059a7d4c6f1025212c42754f7f8dd61b447c244238dd63ea20a7c6eb1efd051e0a78327028d107e2118323083d3ea61b286d30e153e9e5e58bef0f5a2fca7d2cbcf17fe1e446004fa381b6059a7d0c035013d3e7e36e85a49f3b1f041fa87829f370d8c11c4417882e104419e4f999ede15f445bc86d0be61f763ee88b69f2f09dc7cac033014122f645e886991c221a27c9c33108353e460188191013d21261b0870c905700d4223428985120c7c41588e91091118e21584629f1f1bac7c6c3650e193e267c483330f0920b646a882c9f1704a40a64f898dda13ac356877e9f0f080c2e24f8586ca1c2a7c1c10d09a93e061b3870c9eff0d9c3854f7d840e15c42e04f7b8da21c127bcc0931eef0b0c7bac7ed11e620c27abc46d1ead3dce3408f6c9ee30a443354f6f884a15f401084388fb7024c3f787db10d210e27b6c57d0c753dae1aa841c9ed31b5c35b4f678c46124a7b2c61d09253d8e134864a9ec318743254f5f808e3d7614180ac9eb7141c24940938112024a7acc0cd1ea53d5e02080649eab1b3c38440ad811602b27a9c25b01413d4614780b89e9f08dc0404f4d86be10827a5c8f911b121c647888709e9319dc31d4f47863e20e47a2c90110893d0e2358eee9e8308a40404f3f8276076279ec04701593cee11880808207100438c81029e731fac79bc8f10fed3cd6478880c9e67203c47987f89e63230444c87f2913b227c44e4f2f87b60bbc1c1836a9e5b12b426e41038dda152c3dc878281ef03dc08180189e571bbc101833c9e530fec392837c9e4f0d7c0a646678dda199c792c2070b8d3c8e32b81ff050d3c867908bfb0bc62e82790c5cb0ba22e8a2e7c5cb0b9e2f9278fc2030b813c762e5856b0b0508d609484ea844b08d4112833c9e37015c2324f1986820e042074f178ad616ba37ac6e30de9) (ReplayFast.packedGroup 6 0x43cc87086b6a30b09b41159106a30745ec86e5181a1ca02428bfc61d22fb09b4325517ba1ca411a8bcc7ef1fc2018a8bbc1ab015545d6131864aa2e73ce479e51718ff21fb404a454d896e1534275516f86ae1b8418a516d8fd6025a8b5c03b0b42112a8b4cf39012d459e3ea87d30e321e1a7f7c5931fdd459633d8f78a2c715c42e05161915e206a8afc4b109d544ce24f913289171d44245515d851e447a8adc7eb012145664388864a2af1654325515584f6447a8a9c3f7217d454643887e2813b00cc04e514f8eea154a8a6c72906f9452e19e91498256451e0978018a28b3cdc055514381aa055a0f0c57b03c1450612d9036a27f16dc22f513da17e43aa89dc27b015944e60278018a26f11ac21b5135a20201f204ec25b013944ce01f8f5c91971244334485d919622aa429c85310b944c614780baa25f015413d80bca25b132c35b512b8072112a894c5910b461ada893c8cd0cbd449606a815aa24716a422a512188aa197c886c8cd10f14306016822900f942ce00e8090a15f00e4267844a91e713e44795099807e02aa832c253208d409e2c585b30aed409601f80aca0170154817486190c21ce2800c05501793fe606d811283c3078440d4fd185063cf27ccc1ab11b63e2600380aa9f07185c1418660846716dc2314223844608cc19e4f2d80aa02da78cc03f0fd63cdc0564f17809e10ac8864843803a210a485c2f7216522de21288b692131a8c860490181123fe2409c08d102523e60b8909891ef022481247db804a1f6a479c023200123c621290ae91c31b047e848df88de3e6246ec62720c9236e046900a91b31b9c81348d58dc23e0a44fc6ed1f11218e3738f168b631b9c2d845af8dce16ba21bc425086d10ee212843a886b109421a4439884a10e21b7c2ef06dd137637484dc8df31ba479646e38dc61be237ec6e30df91bde37186f68df71b8c37d44df8dd2137a3b6c6e50ed91dbe372876e8ed31b943b4476b8dca1daa0aac08d02a9056e046815a82b302340ac4451884e114222bc42708ad115621384548b9f17342e74157811a055a057c08b015d0bf617682fc86030bb418040a9811602a2055c08b0155114e213845290b30f6c78c40918112024204ac0890129025e0448096904f218c413480190b22002426c8f31099224644f88909117227c44541e191aa0782452c8d51149232e47c88d8918b23e447b48a391f2228a429c8f910a51f6648087d89053240441448999132242a42bc89910ad22d6465890880172384005489391c222d243ac8e110e92076478881c8faf23c43eb488591e22312441c8f111251a5e46f86969103237434b487f91b61a5a245c883091521f6440848a909b21fc245484b910a122a40ec87d09150c7e426831e9037212c18f41e1903a07823ecc81b03c1002e3ec800a8faf1f5c00550ff884a11bc2be802121fd3cf624c808b1e7944460178446a0271bac809501b87d6406a7f8c6ef1fe1407e25c901e9f631bb47d84feb86ca3faa7d9c5f71f653f163778fc49f3b1bb47ce4f818dd63e027bdc6eb1ef5212637588489f0b1bac7c24f7d8dde3df27c3c6ef1f0d3dbe2378f6e88cb10ac232445f8856117a78dc42b1e351dfe376877e8f0f1bb43c347818dda1e0225ec42d09791c2e375870a8e0f1bac38347058dd61c123c2c6ed0f09039617c80e48e131bac384431585ea0c522e1c6ef0b853c963778f248b8f1bbc2e345bf8dde16fa78fc6ef1e3d170637785c08b8b1bbc2e24461885611822bbc42f0aed110e2148442889710a4225444988521122223c429088d08d6378823489d31bc427444f18de213c2275c6f109d513be37884eea08710a488846a98d52410a816c4292059447e1318fae9eff18147bf482b885220aa88ec4bf0a45446e02a8f509193232444bc8cb112d4006044817701aa400404b511984ae091288bc8670fc9445612b81f2a22707bc36f8fd4a22300ec26685a3089543ce27f90f2a21f08342bc81f2a21b00b400c429385260cf2466c8991199442e3b28660a2130a6c3355107806e07ca882c71f049144060259100a20700b411481f2a203013419e4843a07a018c1a788429f6b3ed410b50ff887222f645e863a8fd300a404f408790b21fa2042c085001a021a87ec6d70ec140de3149036a1f7159c2544f4b808240f2423c31f0d2e3d2c42350f9845e0cf287bc053054e02e287ac1ad067943ce27e86b6909f0c7c431884ea1e341a47949094901f23cc40750ef84c2414a876c35d083143ae315824aa1d3184c30885710b8d11162148444a1cf084c03350e58fca1fb647987eca1c710345df50e1885a124a86fc4290076111a86ec01d216d436e2068ebea1b319b41258f2985ee3ca286bc4fb0a4543563918782a1a7007410980931eea0b22868c57903e9433e150833ca19b1bc402884eea1671494291871f0db242ca865d0ab02890df617b83f906f9432620c83270375431e7e09068a18b0a9405e50c387fa0fe482550c18d56189c2e18670955f2adc5578795156542fe17b837c89db1bc427650bd9032075a406c80d01ea23c440150bb880e0b1285cc62d0d6d23a61308248915b23a4456483790b220da85bc2131ead236646c8696a16b169c30650b3899242c685086b6a15f00942be87daa05304948144bbf956212845df504983624122402c0f50fca)) (q (ReplayFast.packedGroup 6 0x2e9a5c7d2f31726174c5c74ba984da4a525d2c03f24de01923a8c0d500461d440ad4b2996522e941ca8ba8a6233b4c775846b1b1d4c3e090888ca61b097c122530b824e048c00c5309a202006255fc02501252a4654885ed157d4c1e30181f485470a7c151833ca60b1d5c294530384c616927cccf351e6e12747cc53018afa10e297fc26304914bf62c390f29a4b00fc0238d24a3a300948e852fb825a006255dc5db157516ce24885b30cd51d463a887f1012d4be63a786dd0a512e3601f80a88bd317a45c6523b8d8248ea97bc7df11f92dc62ed8b70a5eb214447a52f38bda175c5f14ba18baa17ac2f78ba0a5e300948028436a5df1bbc3768668a5db00fc03252eb82f60252974c05708c54b9e01b81108fb710943ed52e5891a0cbc971c05b20654b862fe870aa37f46fc46dcf3311b54b7e2fc8fc4a48f00dc08a811305ea491a96ec467094517a696e85e90bde17845ce45e9a5ba2e8c2f48bf8a5bb17ac2f885e517352e365c692dd17ba179c5f252dd8bc617b45ef4b8d97222e4c2ef8b8ca28b00fc8a287eaa5b7094c33b863ca5b306642aa4f899f12055a96bc04708a94b561628831105e1fb479b8093000202a2912c171244948ae141922aa5a705cc1298094a5a312440b1824aa59f0de41bd8780a59b04bc092807ea5971fd44675031a062025a964c04708a54b1e3118248a58b007401f9025015640f403183e9023a0ab40fd8842a5871fcc3ff8093000202aa960c37304914afe0208452a44f00940484803827605c406a80f510063cdc79a9226a57b01fc040812504454aee106903ca573036c95bc37302d54ad63c2877f06464ace34d8708a56318247c252af8d7a1bd27ecc05f0be23f62956c7191f3b151c7ce471b8e361c7424952ab87d61daa23cc479009e08ca224cf7f08461122954c7d30fa21b3c7c252a78c524462952c6c10df5404638a9010a5470fbc85f52a18d8a1ce294fc05501714a76388876aa5371b141a583971fe54a6638f90bf07ee447a353c6990d4e135294bc3c9203149de35f879724ee1b8a94ac61d0c994a4e38c8782a5230334051524d811606ac27c924d01554a3e27d849290fb109c43e47dd8b5217cc3ee8878a51b095c248850109fe0914124828d217d4a2e2008786a5131cb429052878316028a7a9c0331ea54a16810855308021e02941c61d0c914a06412883ea46748cc7d1527f842e160c4518820a4fb1244291527b80a2105a93cc6f724ef3f7420752758ac6453a939c031032202928e7c01f239d44b6269912ca4e314040b5526fa28a1f8a8c2c595230949b6375860ca3631944325871b236149ae00587eea4d3124432452678c42187c932c4cd098e1ada43ed0f50c2e21f2931c04123f700748fd5261803a18ec92fcf31012549760118092a4b7071416252599e6e20ba92bc57108c5495624e81a7015d494e28381bea4a307ac08a524f8c3a19b2926c801110d492e010849908d64264924d0030871491e06c833c9097449c42552458d0243fa921c71f217d49060438064836706cc05b522d8a0a48b291fc047093202aa43ec87510f9420e010843700c612fc841523d850602ba064c02901913d7624f8f5ca4770d1c37b5237a46e03d291cc5250a461b6438d86b6a46f001c031523581aa47fa1fdc72507f61e02919c3f902d548c646287368b3b09c4050458d8b1a167435b522f8082007c23690f522a2473a916c62d092548ae0ce849f015e197c914c8cd0ffd489e01f91e8a44b007c01f91cf0fca1f8c4078f3723d140a6814807ea447067484c52218b3607d2064c0c91ea5487e30b84f3103948763fa8096a43704c42774f498c2e3d22061c049018548663f6902aa42f13ec7b34293816e0a4c05c521586b20c52423c43313dd136e26d8846a42713248d950cf853a433a149c3fd0525484625c84ec8187030c7a8520f8312036c0b5520d89f61482905c7e50fda42ca271c4e30979482606e84e10979481e41c82fca40b0684901c4f91025480619181baa3ff068427c8156a3fb100c17051fb82fa46048e751f980a2448e029833ca1eb125c891488f835e43d2440c88b1101137625684dd0986222444751f7828644028fac845103e086a416c82d050d47ce2158f64a3e347948f7c1d923db20643fe4ff983123fe28f5c0590679479624e91e4a3d30674243c4870155479e06a80f4a3cb069c05551e388d2474a8f0c047093206740b991df81563ce404851dd899212f28edc75909a2149a7adc61d1eb547662d090aea3af0d640a651d5807e018a8e9c0250afa47468db8090a39f04ec03151cd88aa3fd405551cb8c523d6a8e4c245049208041fb82a8a38f09dc01980a4a38b09a4052519b8daa466a8e1d1b51e7947061458244a37f12740d580aea37b036c00c51bb81b63c5a8dcc093236f3fdc21c51b58ff21fb404951b38c4246c630f86b6a35f03540bb88daa35b07bc0f9859f062946ae22a827b0b4e19aa8d4c7f5110d469e87986b70c42124a8d2c5790871468e4268894a34310a4249519f8a160dec0b5519d841a01928bbc49d22ed466e1ad8708a333037425e51978b42437a8bdd17b1e9546568838314a327455479e411b88aa3fd479e41158236003c08a519184c607ca8c7c4ff0a0242fa8c6c6430925462e152911ea31322ac4518582a30f1924870c7590e8e) (ReplayFast.packedGroup 6 0x948c98c0c9927013c23b8f40981b08a40168425223e4a9c13d828b03e6340c8b1849f28ea00f49be862325fe0bac6498c0d06f64dac21680e3003151d604582f305e2002c3fd80aca3270094212808b05e60bc4023800b0ff6464aa39c02d0c463c5c97f80e303e60dec9b5547188ea129aa37c50128a551b6067946b8902129aa34c125037d519e23b84a69fff0bcc1778173033a489c7ff8154a8cb10ac90b54638af2193aa30c72d0a4d3256a1f8c94a8bf033c253545d881a0b12a2dc75f287d516633b865ea8af188c326545584620212a29c42b1ecd3d3e0678f4e9e8300b47a043a1849e0e82a28c6df0b49513e4508582a89b036c01b9082a4d70bcc178802524d6489a7a2cf450cd13c7e2b885fb1e3d4d469ac9351244d512e2128900a89304ec079504f8312413a888c4732221511e23e9110a88b159c25143a185de0bb40c083a0a8871f0c80954418d0218ea1d0c407074150fe280818d0a4d50f612c8371051a090aa1dc56112153d060678f40a87311a48e84f5f808e12649d98f5ea86f00b411894358b2a07caa19c3670e1150c62d488b688ff00bc23f8f4ea85f09a401447e981961fa2a16c0f90031143e2878492a857188c3255429807e4792a13d19b0c2550962158018a84709b43119156a8430624841541f818e446aa0ec4f528371f8447a8738a833094c478507d885a41f2920c46f042649047b7541784c249ca91ac1712469505613b864ea82704ec8f3c17123cd504623884a6a81f1b4c382540da3561f8a849c429098e1434849540b88f6502a7b8c6291ee1502e2cd90dea813007486e90e526a5501e335866f0802189c2a58782a80b11b443e5403805e11cc222514d85f605bc079416382c6453212dc25b25214b2623592c8a803127405553ff8062029289dd13b04894906920886ea7fb12c427453fb88da43d29fcc6170ce618ea9fbc47d094d47c60d391f09213242485f41bda7ba06f491d53f581b605929f9c42b00b20062953c291254d4fc63898738a7df1b2c17f53ed8dc2043490a53eb8d7a179c9f4c3510ded2ee61a98bb8a7cf0d442f686fc8c7f18fc7988094a7cb214441c5279869217b436087ad24f14f8e36992b0a7c31aec2f686f6a7bf1b1c17f53dd8d820bf29edc7c506c23d529ecc105032d4cfe360933ea7af1b3c38253d58db61d828a2c7110ed93e3e7c781f4a16745148594661893e19829e9c7150ed94f460d38e70a417007401f920b00c94f3e2bc91d0a79b178c8e853cb88ea08ca9e4c6d506b61c2a8d5c49923554f1e370810f1fa94f160b9817d1c494f0e4118216a78306740d08e0aa77f1d7c32653bd885610b498f492392460062966c7b71ea9405e1b087bf202d432e1af90ca82870ff403f8081259a40a40a18201067900a60658028a777000c0ab53b985923dd404a53b78da6053a9dac20705514ece7fa90f4a7633e347c0807ca75f0efc20f53ad815e496416253ab805a0c0c11681ee85870b0c1a482c49d5f3abc1278dc6a75306549ca52b78a024ada9d3c75d0d6d4e6e27d939aa07714040c6903aa74b0cf4867837104854ae60c392b8a7470c3401b81eea743015400c539f8a4a148c249875d0e96132483e539d860608bc0f7539b8ac2155a9ccd13305064e5a47cc179033a101c09d88f8a62712749895397a4b20b0a9cac033272923e647c81d723da42629aec03326b94e5613980a4a72704ec20381de8ce318a433846618cc202b2967d2cf02d94e460278080a71f0de4121538d808e43d29c5c13703bd4e2614d929ea6c7096c9b142159036209410a41a38086068c0555387a4de018a9c2c00d03e519863ff88cd0cc14e0e24b8454a70300b488a537f8b7e171435590eb21420cc428390bea6fb11dc0278462a6f715c42df4029805202829bcc4d70cba169c22f5151808211b47ab915121e94dde7bb8094a6eb062c3f4537380aa08ca9b8c21f03dd4dbe13a936d8c464b029b5c59f0b1e1ada9b4c34706014d9e17783e5109d4d960fe856b0b612e960d38ba4848f0dcc12352d989324b62111c22307ee4bfa111c223055146ae0238f3710e246ac0565363817e0a3c050800d01714d8606280492052427a9afc0cd1ea54d7613280a0a6b7060404b5359804a10da9abc471088521762b5857d0c32217443152d990e23cdc02392c90156135c96c4455808211529aac56109494d4e1298092a6a305bc88e534f826213aa9a6c5950ca14d2e2388444a693038c25e53478aca128a9a2cfff01214d0e209822705d11be609086f8898b1b1426253418e221da299fc3470dc547ae02b91eaa67b01d41b18144a67706c40b65339807e47ea99bc1df1f9a40aa803c2dd200d4cd60bd8f98a66700d42255331808211ac031532f841a4c5a996c21726573f5c37d5329806e07da5ddc4ad09852d4616a824495e72d4457980ed01d62eea579caf315a92bd6215849295e72bcc0788af4a64f05cc913532580aa1182991c30110762394952532186be107298fc12909d94c7619983230299228e45188e4a63706f4180531985b6107a98bc03703e94c5624c92c896a32b545a180ef16a14c4e0d590988247048c07252f3832604525dcc6bf0dc5042e2a584010f0903ee08580fb00312cae8948b298076112a1cec399073a0e3c5dc4b2796522e4c593838116552e4e59483850716))) (q (q (ReplayFast.packedGroup 6 0x127c1f486609087166436d81f087d340943199248850b0a643bb866e823b04741f48285108554b612b82e09ee316dc7b8552b8fda219c9a8552984560ba2a93c5990b161adaa92c173034252e2a91c0250a42149425f816f1fed548637286e70cb9547e280818d0a4952de72892631dd9529e18694a682870124062906b0286427a875c189296d42e612590eb217148362b0920c82ef05dca80916caa3b036408c50b58e0642d280ec201203941260c49048a89f083417d81f0a60b064c9824f6d8c2e19cc7b654318afa00943398469286132ee2358f4a81d303a403147d9892a32ea2b7c56f0fb2513aa8dc21322a154664479000a68b05cc9a2950caa2f10340ef41dd8aba10340ee551585ea045aa2ec68328b9186e30d84f71039544e2f38b68aa23081c2e2550f8a0205b2a86c17323fd542e0e482c4aa1323fc3b54f779eee4d4aa83c62d048954161aa833caa0715e43ed4f3b805a3ceaa80c49b19751c0635b85990e01212e30b884aa9ff0c2408a4701867a0884380860ca9fb1eec7d854fb87ae08ec1e854f9a7da0c5436d8528a9ef0fc420d54f589f221f2a79c0d9003153c60cc904ea12f068484b9234a9df185c24b881ca9db185c24b884ca9d72ac456494e987ea1e12a73d32f00c953962a49238a9c7068427c853ea9bf15e4a6f4f8b984a046408983591f152eee05a866e910312b44408bbaa9c3185c31e54df841a5376019826103e503a607487d6a31315ac8c485ae8ce31bb437782a50ce122de24b85a9116d449e1e281f4916f15f433b8617087222f445b886d055a449aa6dc3f3077e1062a6cc2f503e9535e30a863ca9ab0bd435086b30b4a07d2a69c02b02820364089415581aa055210fc22d043e0cf2a68c4d10d6d061e0c3816aa99f0c2497350bb84a242eaa66c87121e9058600c80d9219d04ae0958160a997097c9d154c98326148aa63c25f20a55316447904ea96300b411694b0a25f0b140cc912ea987097c9fb52f3861a4bcaa60c175211d52fe6128018a97b058c125514382e2450aa56d4ad0c8152ee06f833ca97310342ae81daa1f3223c05a820a8443088487c54b78a02149aa5ac17f03bd52ce1b9825f048552c618481ee901b04ec91a817101aa2032a57c18b20cd122e04684f9091648d2a56c2c9295722ec41854a98eca2f4aa53c0db030e4b9a65dc08d197552962cc86b6a9470fe40dd54a1a472124a78bcc251e2d527e2d286df03dd52761f9841882c30fe40b081baa937103416454998e9e43caa4bc18103b5483e280920ea92b10240ed54938092015424142e5852e02ec1f982e483db07b400c549183e23f8c174548f801e07caa46c2f503ed467601e919d2709522e79284750b81387e0c0817d1c3d06ce02881b2a9131244326429380a60a4aa43c6ef0de2521602a84649fef025c7fb8436a90309bca40517d8c4645f2a41c26f277d33be24b92be997713e440e4cb38276473c00380f2992b0104a3b4303844e0c0a646c4f903420562605c2f505ee0f52603c2f905ee05aa1d0c12b024a4b9a175d07d0031088e28092b882b700940ad8223285615e4603809123a21fcc42b859f0b1e0e841754c098ace1482175c2eb181632ec31190f308d2124c2158cb2980f05cc0b782eb030205f46058623191a31bc2cf850101b6124c0b5837b20f9056e01294810af21d7c60380910fd61fbc79a8869087612fc0ad875f1929056e25f82f305de47fc0ad84f30a4215846774c07a6de05cc2c7859f05d6301c8798feb1ece0dd42168c08a9031d7c328547f81b6061c01b830d023151f6062946a8447088c6524cbb8b2a32ea8a9c24922a60912a3dc1f7204e193aa3ac48d003151ce248864ea7ef00dc18681f68447088c8ae8c5ca7c300440f74303860607c29eec3cf02ba0f5a936c6ef24d9442e24d910a97fb16a433c876517f94f4e2bc9102a78f1d945645371824a052293cc30d03e1493624e924ca4ef0d3493b51e982e247a28dec03723792e9615f9278972712745d2439d873a2e4a3a8c1770ea13e0e33b8f829e9f12047a752c989324b220dec34703794d6e3cf93e0a5d700749ad4803803e200a5d0c25525d52e3e5d08b8ea5cb0cb4972536984da455a3ecc2f10fb1238617688e0a6cb033c9fb52ff87e64c82970c34727b94b5e0169370a583126496b52a587ce4f4a94cc5d126c94a5e3609368a327097c96050a38da64b82813c3b12531407e1a392a4a0230f9c80848d98ba2236245ec8bd08713ffe1dd93c69fd7188c97f4ce7806a111265ac62b0aed328e36d9296991718948134c258de2407a60bc6d11fd53036851843898130bac603936a8447088c567c2670c464efa3accacd156e1e8c567422384461d648c98c0d196a3ffc012842501160bcc1788c090856322c12780930fd61f5c01f8c25182d322e6458c258a023d9a604c42501160bcc1788c251946339c01f846f04261f5c3f180648447098c6068cb51ffe0094053947b28ea3c5c88f862305d6322c604850128e6037c8f9821f044551ee8c98c0d196a00946519475849e024c3f9885707411d661318623181a029c2ca911f25fe3d8432783f70eb20aa41928221232b46540f8543784c650da606d11f251a4a9c13d8d03181a464c24f8025084a51d401f94531849303612e8c0ca8f3140457a547788d243d2606d4231ffe) (ReplayFast.packedGroup 6 0x2af2640c24d04560ba40be90fb2abe3512629c22b051a09ec12680a9004a0b54629809123a21fac2bc8f3703e215e462c9445284d316623a8d371e7a360262ad4450e12184a629c22b04aa09340b7817302fa04746108c1f251a35446a18fa3241e441c06d943b06f616642c581bf0d6e04c48ee411d84564e8caa08c15233e34fa055c2231a9102a63178025086202ac2e48f6f10de021c05480c711e2093414780bb0172003401e805300a2467481e820d05be07bc1f98c570dbe04725c6d43d2996087421580372996089c19e91eb29e502a67b7886f010e1fd44328f37004a474c478816f049a0954054902b02e6314c01f91d5207a070c1069099093e2e349538e5098a7314c6f08c591bd600dc06d91190a02483c1bc904f2876123c8a381be98a73204a598dde81533dbc432886f0fea021c8e988f1049a09540b788711e6e009413d902b02e602a46298de118b237ac01b92a7051a036c280920f209e37fca1d8c95037e37e4097942498a717246408c531bbe3154953828b051a0dcc8c9903b0a0237a4315816b192a170400980df01c6378c23294e5037d32069d1820d00ce04dca538dee815300fc8ea81c3015131ce24184a698df3d543848c6b8da6149a634c03729b201448454aa388ea5112055caa3018e009405580930fde3f843ed857918d2031c01e8f5098d340f4106957495472a8c6348e0d007e47ec7264c6981562a8c01280930fde3f843ed85792a961fac79b87f310ae0aac75c8e0d19f233d40c0803f2a624794a738f031df20bec9e48da11e0a1dd42b287d30f96100c1d1c72d07452ece10691149763036ca104aa381562ec254fc579153e52443188aa2976308ac01280930fde3f843ed8579254e095c88a919d03e200dc17d84e51762031caba4bb1804a024c3f78fe108ea52dc40382ab2ae2379463e8c792a6113962bc822b04ae07c417a9115006e4a9c936860f0c262ec436a835b0c6246545d9943d1fc60ec41708249051618ac316833d1e4a1adc272846098af0bd4a8243e98522412a055c255049a18bc01280ab07d2031c14780b9007a47ec62b809123a21fbc2bc8fe12339315e147816f02e6315c71c94b31c51315e14780c70176090c17b91190c56124405c80532a3a3304730943b298a089c89143e981564a9c12a824d055600941f4809123a21fbc2bc8fe1100e32cc62b920b2a42083472a94cb1d8d315e6fe93f71bcd0fa605592a704aa09340b7817302fa213462b8e291902395471c8c8329660dcc28083e9287a0a2c0b582272975315e01f817302de00945c6820d00ca2e4c3f28867087215e49fb8cc11cc23b04946943b241d21366fe8df30446379a055c24d045602ac0639562815708ac953824d05560094055809123a21fbc2bc8fe1100e07cc0f8803705f655c46f295211ca102ae11592a704aa0934155862f004a05bc0b9817d18ae2e344268e3d18e631bc70f849f258a02ac2808867087210dc9a88579097e159c0f8948f27aa149a426c24d04aa08ac5c6817d254e394411583e9893e093412a8b8d02fa05cc0b782ab004a21346358c6901560fa2426c02529660dcc280827b02d64094a47956d0ff10fa624f8617049a0094044842518d631a49628867109a10e421b84f30af212fc9a881f12a8615842b3827b1c4e38b43b283e8971b00fc0b9816f254e009401b93a3222a15e421c886510de3cdc04391e523aa070c84c8b8d093e09ec6628e651d8a090cabdc5012875315e62b8de118aa377c629919fa87a55ea62bc22b006e4e8c8838c571bd631642cc928d01b6413c907919f20fa00641fc812f287606faa90c617007e0094044842524d602448e886330fe62334055849f2a4155eea5983730a020a2c0b5800f01be4e7419e544f851e52ca659c13b1965418614890609967019ca278cb2aa3b10c401b94c3061a532c2bc8f9f0b4a087411391d10d324e940b7951ca24700dc12b911904864454a6581ef091e18b41fc90bf025607b418481ad224555e643887ea848f4ae42488246aaef3f34048556baad640daabac257051e4e1405c55739a8652cc69f557182fa32caaa1c16f2a8555be3c581bcaadb219c8d2555f806e532c0f7830908393686399840907452af6a488637158d2abe3b18aaf0f2e1e7455e4d89aabe36842348d88aabf11bcaaf556b8536412c84a82590e4a0df2954d16725523e1434d8786aad3185c2be8673117953d624d94f4aacf1cb4a9155358e6654d2181c26b060549e62bc9278a65b0d4499655659b1611ac7735563851e0b8aab0c28f2231557e2358ef4aabb3c142378d92aab73d0c6c95559aab2556c2348d80aab73634aacc46f08d63ba292fd25f0c81555e2db913f25d219a47a284eb0d5a1e0aaaac259206d485636f9214aaa70ec4124538184524e02aa8c0ab0121553e61b8c35067955368f584e708c9552e13593f6aa93185c33a8638aa8f185c3398638a70f00fc9c355458dda19ba962c7e50ff24b12aa1c2430762149aaa0c2f505ee0f32a9fc25705c554f612b8248aa7713ec96c55398cea185ca9b53d5a33e4f52a9bc733030640c2a9ac67529c154ce2bc9114aa6302ac823527984d649e28dcc579237154be37586ed0fa5047635285a48157127c01f87eb0fde3cdc7f080ab015a0474031525f804a497a924c48109550fa601f80250c2e)) (q (ReplayFast.packedGroup 6 0x2e36114802d22264e021bdc37b198630245c64d7582fa060471d4d5b998215843f5886526a1330e1bd80a9183e32166f08d8e981302a40be8e4e89cb089c10e833c86f702ac2e4837b049a10c460480ae86f700dc60f80a906f613946c74abd851a4e3a272d1d10af232121bdc24d183e0dec05484e5030235d2272c0a902e605bc60f824d004a060401f8cc31cc6483c280943b1d862e4c8f2820d157a1fe21bdc30d015200940c984e5274621bc10682270fea021c976809102e6356c827837b294d32165d9920a981308a49d140ab9bfa32140558025181209348be857923a205f40c081731c724db47144dff809e11dc2304dfd990a387a6f3c019040a0cf2642d4231909356632894891ab21492642c0ab0152379c11b8c1f019e3214240802501261fac3f7887110d210e42bc860f0b4e4b04a388eea990b08dc067824d05c60ba41f88481010a0d7c20184ab0ab604dc1d080a9190a05f499b4c85990a44047a04de78152363c0558c1f1bc300fc8fd80a91c9d377e0cc903a9adf219c076843682b744148a940ab815600948dc815a9a271edc2a9415ba2fa056a688caf5090533062b0953a997f09743264cbd8ac212a2604c0930fde21a47134bb18922149a0adc0a902b651b4780415b815602a401282ab02b634446898e171b3a54c49538f0e82b708ac01b8c090157056c05581811bfd056e055837f0152009421882ab02b634446898e17254e00dc0578f0f1b3a127c01f9551258a05ec4338e7d209e2ec40cc926e82b702ac0c0815a971b2e348e8415b806e08aca9991d0815702ac6b78ddf1bfa056c6b98dff019e00ac65e8cc102e63784730803d008e483c8278eb507f211dc95e415b997e09340ad8025055600fc6f091d10af23d84aa88ec69bc33304012816f02e63984907850122fa50ec2bc8ec10872400c8f24ddfa30a35be0558de6909b12749c340ab815621326acc16f279d21366ef8e55109a37fc126802502e60c34732886f010e35bc6f08d589ccb10e42bc9480909b39546ef8dff01ce213272acddf015200946ce8e171caa08345c992ed24163c343f2816f02e6219c73e84370a02158488e4e559caa49e48e84e55815205cc1118e7c9c7b158486b4abd90ce2af2713c4390af245f270fc0a91e0137fe9e7917c9bf30ec408c4de98a0e4ae26f3c0a91d75378e0a091349bc3529c827875f214e4f72426c1731099377e126822b2745368621c8579265135be01293a3041a4bb2327c75f0c9d35263119482983f383c054c0a9183d2e362bc9380815f095c6a440a9849a02a40578b8d045200b4067938103de1b7c7ea82e8971b02a40578b8d049a18bc2188d49845200b41bc938103de52c436f85a50d4a10bc355857322a6091406d828d261134e6015808123ee0212662c42b22712e3605780a9046e00b45c680cf09023d3c04283a1009a012c641824d1966540c3094cb386ce0522641c37905c60ba41f884172641320612b828d05c5316619e812f05ce314e1fa866c983f24040544c1b87f206fa5c6cb8d015200b411b8c09aa661f6a5c6c0a9005a08dc1268379019e12047a782e305d20e84a5883f122012af66418438825f0a540974a9f85f25452485c18d02d60ed4a1f40af815202bc480d50327010e8637786eb0c210de617a81ee824711dc9c840af849a02a43178431019e02bc1bc8229005a4e04a1e93ab03de0bd418785a50d4a1ac42178573226a440400c919302450de6114802d019e12047a79343010a012c0a4412f85320cf2057c0a9015708a4a6540a9815623c40578025015615f421c886510e202a412a92a71aee04bc063911b051e35bc1bc80b8825f02bc05580a9025e21b48e940af815602bc478437b87420532057c0af0156172421880c7223631ca057c12f004a02ac2be843910de1fd44328f370152474c81581731a6234fc953903b296635340cc827b093e02ba055c0a906f602aa436c17d0302350a272c4390af2552a1bdc0c7051e095c05d80b90486014c02883f90606089c115954e86f300f487a4303851e54fa175c18d256d055625f920c825f00dc12a8025015615f421c886d118202a40aa8c21183e4a9c94691d31aee05bc0b995471aa21cb490780db209e43ac1bc837b287606fc09784d105d5055612680ab274608348e9817301524a9c1118c19183635745c694311aa502ae05480ab1b19047679e8657258102ae055822b015200940448425254e095c08e80970fd61fbc79b8869087215e40f89385222a139401b8d910c2e34dc24f8a9f18b22074250827b09e60b847f19522823b095c11580a9023a0604170911909220c0a08ec16f04ae08ac054818102e605f43ed8579220e2a7c6a182d5023902ae0548025049a09540558901186a30dc69c8d73048652cc1b48d5902e647840ce80911b0a1fac5c68f3502aa3522480c0a9049a095411582e1084a4464121849107de0c0c8e889010af212fc88381f106aa0e947f18c0908390c0e121816f02e605f4ab983ef2996557c6108567121502ae13d825501524a9c145828d157a34e46b98d9f0156185c24f8255015235cc61b8c35004a02448e887f30fd615e431988cd1e6e0c0c32f8f3d015e553c2d38d85034e55346ca40ab82e605f40558d58957b0a340548c53190208ac12691d1157a320e2bc9106957b09348e885790c66) (q (ReplayFast.packedGroup 6 0x19a410385c2ab7f13ec85784cf0852532490691a10dae1c6c32187608b1b00e42c68446ab7b413c90781892b0a306aaddc1731f321fac9934f33a35e3ccc98955b98ac2128aadbc6d91f5956d63119152ab6712d4259816aa7ff09e49ff473f9f82412a156c1fb055a085a39dc73b0d1e1cfaad8c2f506ae0cf2ad7c5f922c556b63608fed2475552e2078fdd24753e96aa68fa52a962f4aad5c02f08e6013c041554d8ec65532937c38d24dd451e23491468fb3109c3ec480d803e20329a1c26b2685522e103948a9f07127c7c154d58b1e5352919c0db246531c60c08c7086031b3418043e787ce52da9adc0c721f50c2e117830a9d833b0c76052098a0648229a6c26d269948461a8935a825b04b4908539f83264e7a42ec57f10b948de00f923690fb125c43e5239892248e2ad4c7210925569e3f59226ab4b11a41bd55a38db607d2ad0c7710cd1567e7999234ab3b185c24d9458a9df109ca7751a7885241722c3c587234d53562dd94d4a4f7410487b927aab37032ca3555998cd23d1486a540d88d65032acbc26100514b6e30b92daab2b00d47ac5593a05e18a41528015092602ec0b1904aab23133cac7c0392695563623a84a2ab1711ec816523d893e48f285ed0bd0ff9439e23790e6ab13031c05c537581964dd2ac3c13102d9561602b80df08c204c47d5558388be4ba48af5569804e55a2ac0c25f04913a467488edb1dc61a147464e91ab023a2c33f8e90ab031a0c3408edeaaff466c088557da5b21faa886d38d221a55d633985a90c2e125c32f5573877e55c61d48248aadb381c2348e0ca24f449c0f9556387fe1e0235ac6b509d9557e0778e3eaaa3552c7d28c05aa963012aa6d5511f4a552caa655518f261e6c3c68bd4980b1e9c602554b8f5a1e5caa5554f8c623c22aa6c7930f162f42aa5c7a31805550e19786b509d54e5e168835d29ed49de1f09276815b4e5c0565219a4321fe2a9fc4670151199628081890a45142e33282072339061e28581869bf337e4a1f40e9803e03a20c1c255030623daa9dc50715e9471601891c488c7013c2318f1f010153262b094c880b3003402c9163088d54c623e9354aa4319dc85d551d8362155aa8ad0a9297d541606684a6aa073cb42528549264953e600e80969bf3064c06d8df9241d53ce06180aa968b0d8436887c90e112d0e990841f07e24c7403b82e296830bf4940821886030d140778300964f1684a23439d964e0e745a28b4107062d0a5a2c39307122d125f9d4f329f22f1c3cd8bf2a9f31e643d88bd6a9e71eb43d587931795539e0928127016d53963c58ab4a9ab187c2bb54cda54e3af2a62c4691ebd3ff627d914f1ffa415aa5fc429251d52ee05c83fd016d52de38a836aa9231d4c94a548f82f6093c04b5489897204b40725401807e5002a40c6d30e1150ee1fa83ef0e5550c617b936ca44300ec1159220a84f01542315423901e055a04cc32d0642508c04c85950471026617a8f9704ee471c04c81f6a84b0bd498b542385ea00cc13b81eea7430be421593a0a843187494754058ba617b454953d5a7aa33fa9fdc2ab065a0c8417a824d007607dc0f7859b04714f7617b9068991f1e1c3e54c7185ee05f40b98c71241e323a9eac2f71fd54f3e1269390a74f099c9c8c2f7258d4e3e11885a496a7101c4cd4af784c20cb419582f70486092431482a895572aac0e581c316a52aae57b81c715a92a9e5538aab071a2ad29c2d25921754b1601a827725894db612b8242a66f0b5412143e985ee0fa2994c13b14954c2695b8ca6a5fb133c54f4c0b8326302a962c2f50b4207da95ec2dd06f141be8378c30a56f0bdc12e92c69c77095c71d522185ea488271dc2291c754a3609d8c7a98171d7c6055289853618743354cc585f23312761c0491d8541be0cc906ea4f30634603526f8d8e4fc2929c06b0299301e2808c06a43b044c1ac8118a3ff0f240f851f782c640028d3c593234d47ae17091dd864a0cc420e51d580aa10ac8ea400982e600228ead4bf26490dde0b98d5480133cd4a80800923fd061e06d8377030d46ce12a9534a33f15e4594519d8aea17028c2c6df0d6d0c2e185859903e145660c98526a28f55a47b68001299a22e289cc59325f944d67c3937b03e538a6714887899cf037408c48bf897e339a45ad15921ad1ece39995350f6622d445f512386b253e288ec1b10179197632e872d0ec61f2a889c50703621552883d0430076112c2bc85910c7243cc94446518ea6194286bc04127f522560d0923509f22252845c623234140f60d088f2a04f11ac931500389ae33ba7eac041092e50127ded21d118532567b7915919293d061a882169e1b031c7a84ec7a366193a762c37904da5352761c429005e40ca760c02f08fa050a73ec6ad0ec1399609484ee9cc70e9c0b54e559b9611a46e84e3b805a0de244ac80f112a14fa71cc49b09151226244853e9b8305d46e04e2b82e605f47154e29919a1972711c1250375387e38f9027217e0edc0884e178ebe547a6d0c7572a3d1d2e3a593a6990b05f40b98e22983f096412246a38d463ef25f2c4c901ba044a5d9c30d1b4124065c78be517c2176c5c8437b86f6240460f837b176602a46424bb38152363c01b802501261fbc43484390af23f845d992ec9bfb05cc0c08e629bc300fc8e74cc3a4a605aa604c3c5022d) (ReplayFast.packedGroup 6 0x2d0c53c8a6714ee177c35141a983f61b941a893e911c62144806884506de06a48a245d59206239c37a41698e3a0fcc18183590baa12440b4810502912d86a6e81e3267a02825a1ca7514ca14dc53e48ff8dea23fc95245e796ca2d842f38b1a8bab105c181824a8b9f173c2ea4a95a7da0c0c0378417152a107c3e3816f1762092a54ac16f082e0c0c9f68b4281f30c4c07c810905ea4bd484e848d091e4ef454a4b43a4fa092a38ec06f06b2106220bc06f06b20fc420c414586b24bd400c802d0289082e1f981ba83d30d6407c8bda825f3b7ca798dd8813b38140558daa80df01bc38e80f9021207a404e8b71025e0aac9f683591686079c20b894912aa082c35f8bfb265a07f44ad4b438e3a04245b8835917ba4454115807b1cf64bd220bcbdd0031082e4a6894919022552037c71d062604245b8835905ea2d0c37593c90c06182438485fd082e05340f9806f059a082a5a1c1e9013a2dc41ac814d00ee29ea38ec35902960d6418a86df270107a60f48b71020a07b40cb80771ea507b61ac8cc283d30c0c1ac8bf701f204149fa8bf50186053204ecbf7013a0c0c907409d82de2dc41ac81e9013a01dc5f1814483d307a40978b9e83d30d64115871d0dbe0c540f48b4301f205bc5b893ed18ae2f740f64c57891a148a5a1c33502de2dc49f6835917ba4c8497a87c7091a149a0f4c35904561c7436f83150b1607a40b78b7127da0bd48798d3905c60fc462b820525ea41f42938743168534e618181e9266d1c760f483590e3a183436a91948e3b07a45b88bfb17f20b8a0f4c16f27da07a4293848d16e20d645ee92f5029107a61818fe3241e05bc16d809d03d234e413681eb1fc61b6c16b812f27da0bd45cf926d0a4649f4246871d21e61d842bb95e5082d34e67f1816f16e204bc1818359029a2f743e392ff27ea3d3c5cf4c8183f63d041a886bf2655316618182428df314f437c4be39f220b6c9394b7196e21b7c1ac83132bc52e8e9ed87c90a512e7e5cf8dc11b6d2e7e0b981811cc12e3e37586ed0f952dce2ca861296e32dcc5c7932107e20c0c5b88c80971f4c841f8830317c52dce1ac8b73045205325b9c12f16e60e8467d4b7386b20bd420883150606475c5b98d38825f17249e48303025e2dce16a8b7185b6090a480cba312022e3c2ec85f1173d16f62de861d152219b258fcb7316e22c7c2e98b2096e317b45b84b7396462dd42eb8b7297eb0fcc7904bdd80de053254ac4bd0e561ada548c6ed07ea315a097ca9517ea0b8c5ee81eb152204ba560c0f9213a4bd421585c2952b04bc5fa8bfb152a17b42ed8ac0952b501454a412f97ea31645fd812f17312fee1f886ef040e315a097cc5917ea17241ac82f5025e2a5c56285d7158504be377812f1ef92e8e4808b8f17f617745d14f2182ca06da22dc5712bca116c2e14c598606090c5fa8bdd0b920d6417a81eb145e17a45cc86ef17ee579497a845b0b8617143128c58998704140a24bf58452475a5eec30317ba0b445f1c2d70485178659484828b9f173c2f08be30bbe2f825eecbdd17ea2fe603b8f2697eb2f742bc8bf5059a2e643778b9d17ee4bd4af2806f08b6315c02d83f301752e762bc8f2117392fde1ac814897eb54cc01b910297bf543c0cb4bdd8af217a25edc3150d3e03922eacbdb0baa2fd42f58bf68bab17642ea8bf897b72f7c5ed85d317b917862f085e517f5059666181649e43179c2ef898c973b263c51e85e3145d2e665cc8f2117f22e745fb55e584124bd2af0c0530171429e7a086bb1fae1bd2351c3510edd0c0e1ac83ef0832095c18186a30516541a181c35907de106412b910306265794af095e703ce429c0df828f06064464058848f25e9429e1f79321214e158caf450a786b20fbc20c825722060c4caf295e105ea41f497a9101214d57a69f683ef06b21064af295e102c649f48229119051e06faaf3c41904ae46549c09022abcb0d6480c81050dbe578e9c08144abc3578c1ac83ef0832095c14591032a0e578495155e386b20fbc62b86a30d324a8c8278314abc30ce418982f51f46123439485092bc24bd435b81eb041232d2af0c48d09224bd41028244abbf1164276542d86a22232757ceaf04a2094c6de510386b20c540a286df22054bd6084942c87cf4bd41f342af87ba0aba45fc467117d4b6696c87e2abbb159485655db9eb63ada426c1a71099576679c91e4a36b00948da91e49ab713ec6ad52898c46098c7f5864b0c9a167c2c7815b0e3e41f435b8509092546de01091b7208d43de30e90f705364a2496f80bb0cda040c3244f7b8e0a3dec36786489e5f031c2544853834e48f2157c2af1e5e214c20755d78d7a177c37b476f8cb21e4c1f586f711fe1dbaaeac7210efd574e10082a8aba300ec88c82572a0e18ac8948b2b0d6e1b840fb55cf88e236027dec0251f7a3db232ec46f015118e630b865d0c71433679690cd016d4f469e093d11bdd5736360923b246348c447255cb8e52454a018c0311eb139ee215842909052e762eb8b9c9737069c0ce8e7a97332e64ae58b9b0b9a2e7aae5c5e70bb62fd25ccc5ed0ba6177c5cc55c98bfe3fc2ae3d5591da11176612801908ba04cc277468b8cb21dac34588ad91a62412348c6570d16234445688e70b5e1a4437b53ff831e4ffaae2c26924e549060109240ab8718748d055c18cda))))) (q (q (q (ReplayFast.packedGroup 6 0x3425aec8db26252cde1008b37047112d6a0584b496b74c4c0d584f901aa2d66a1187f8896b11c49a584b1096612d422f91a715ea4fcc8ce4b4da996036410f43758c5a0dd4ac04b4b81ba00dc0c9830d099204625a4c50309252d1e24891db24252d0e3118feb0b4200eca3d4b3f88e2465a59ec67b04264e6259dd4bb03752ce601f9240966f0c8c1544b35a81a4bb23fbc03f25da1fdc7ae4b318b6e560a0a4d30b0291147e28d85150a3e4292597c4cd21252cb633685750b852c9601d8f7d22c6574425a93f2963f3cbc0638a7305364a7c87b42e58172014417182e509c9058601b816087bf0bb41ef8f4716152c6e1f787c70756107258cc3610e0d2c5e1b087c929012c4e394815f25450ff61fe914a96171b1c1cb82fc920f1b4ca1946958d1e1a5426146f98a7a0fb437c91451122241a57bc6bd0df504ce09992fa9017229441f413f823e12b407784df101604fa560c3b724852ab6aea8fe70c992aa68e385a122d6499c28f9414953f188c13892910c9a062c0ad4a9588ee128a53cc3e9199605960b2930919fd29d623580aa879f11ac22a439d819a12a20b2cca726be329c0b280a9188d059652e8ca708ce0e741e78a75184e29cc012832b065e0bdc17c8c1323c2011c60c816502de489c3f58f3723ca41bc91f43cf981e11ac621439d88ce56e42338a9514f2550c9928461001a0cbc19581bf194e0bd425384a3079e0e7416e81ee873b0bdc17a839d2a8232da1e7cca705ee0be45ef851d079d2a561978a5d0642053417a82f92b72550c230800d153e044428d84a295230834a124a7b85b61f5253cc257194d221e30b849f110d29d62358ce094bb38ec65343e9994e38ec65383e9244233da52dc2f705f2141c99d46b39e7250021f4cca70d660fa2354c173033a29921e7c2f705ea09ac95e83ce87d3172452d83e90d51296e35083210b921c2c52d941108e22404169943094b700ec1978a748d67329c06386a1064217243858c2b0d660cb419794110b8600ec0a692fd251a297c52e85d314b529d6214832d25c529ce06384a6917f489445f880294db174c494482daa9a55445ec482b89f6344c906476d9e32411a38ec46f06f51a1e00e951a8bcf13b42ac45bd803a16f404945d5a08e3cc47a445cf83fa2d02056c283093e02b22ded0e5197515c6a7787ea87cf0f9c39c445b88e220aa20bc0c115ed0f9601d94d887c72aa41c08aac86df0134040436d9c8605f46e34303804a401421d42938e5641f211acbb1277d07b61f882d5084107a61f1836a83530fd43c14169814a03420a5c3f50f7e1082037c6131e56182a035c35900de01aa07cc17d1c8101c619c829280df0c340a4406b86b201bc0358331083101b61f2836c80d706a42e493c9035205a403593d903d22a5403780f90b923e6c038806d00f6079c08481230bca257c00c412392b20062084c953003103e60d4816900d64f6454a841727da0d6407c86df046a0c5207cca9502d201ac9ec81a90bd22c7c2e4835901f20c5434e85c317f2052c016812281f3042438e833515220c0c9f6835917ba03e2084c1a902d201ac9ec8a95082e01bc9f686db1fc61a1c11a81090bce4fb420b8a9502d201ac9ec81a90db63f8c037823503da042608485c91f3601b403d8ac10b9d07b69f684170e3a2a540b4806b27b206a436d8fe300de1a1c11a85e903da0fcc5488bf906de29ea11ac1090b92079c58f8fc50ae217042de8fc708562b0422d844483db06a40b4806b27b22a5438e83f307b2105c54893ed046a1a3c0f686bf16ba2d6c2f681e7163107b65898b7d16762dac5ba853703d6079c3cc86590eda2cb45918905056207ec41641a982d201ac9ec8a9500de0d640d486db0d0e17540f693ed14da29cc35f8a7a8bab1f1438441ed80de06a4343816900d64f6454a871d07e62a4418185d503da29b61ac86a3829a01dc25141ed94ea2d0c0f68a6c8d0f1f1c20f45d580de17543c4841e8bab2a5438e816900d64f645488303082e0f645a5824316fa1c540f186a2846b1af43648b5e83db23fc53e41a986062a4420b871d02d206a40f491d717ee4fb419a80f9009e0c4c9f6833505ea07b412590b9092212f20f6c3f3263e399425b8556835329e40f5816900d64f6454a871d07e60f6420b8a9100de0c0c9f6841f0f121f2458d81a9165e2c2c59f8b3b166a2ce436481e3162e4fa4471900d228a4a74295853d0ca619545988b37046a399435884590c2617020d4d3ed07b207ac58d81a916de2d6c5b48b6b203607b42ea41a987b207ac58d86c30d0e2dd45a48b1116f206a40f18b2083531c4c17781a88d0f0f640f58b1b0d860d643438b7d03c62c940fd835127d20ad4475882504362cce02e814c8d0f18c432c901b120a234c3434b1b969a2dfc59e8b6d16ee2dec38a86590ed6240c47392ae915b18c4456868891ff1e5447f4a79882e31620f6c6bf0d8a2dea035c06b203204140f686df005a2d82535cfd7028b0d440fd821880d701bc9f6841f17460d6420b8a9502d207a4037841f0f122fdc9398f9114f24fb438e83d915220c0c53587c7029a149c035848d028929ae5a38b6703c61c545354a79a7da0d642ad912318ae3e4492992f494ef4f0c4814a6b96ce2ccc5ac8b6516c62c6c35f86592a1217b49f446a396fa2cec5ba8b23056a1a2a1b7ca6b14fa) (ReplayFast.packedGroup 6 0x3bdc2478b350fee3c529d5d3ab27523afa9d5d35f080e3a829ccc9c3071a275a423c84713d13d660088f58a69f28b44c485ed145d4d069a08383070e269a9a0c99b072227da1c4d34113360e244e1534187060e044cb41cb839607244f6533da67a265c4e9839113814cf699d8999073e278a99dc389071a269a99bc01101420efc04f532d85563afc20f840713e54cae882907ca647123c2ca8f62a613245c1c089189a37123c68d53038bc610e297fc42b1ddd4bf6247826f17bd1b8637084d4a5f73d440554d1ba5de346a971c2130fed4af677285a9124d4abe4fb89d30702278a37ac6bf0de94a967c6919b260d4a86008801527614a0636b85a4a4cf10a476b5009864e402292bc50123e5494e27d8429099a131c7634e7d8d3e39f2484c291121105b600b8167076605b2921c26704914906290810f0a4948862ca8dd0a3f3163c2cf85a10b2a4c0ca2b51f59e423f1433451db892a115245ac8b50871475e282936a82b7056c00886430a1e128a8e2cebf049e3a820adc6470c8616542d0802d0ebe3444280815aa373084c5c951ab8f72128a7bbc3310b863d123bec5c30b8a15d43be866c815b09b42d240018cee094c056828300023dda8d1d5d92055465e03a9022a243125c89048618692218480f51958e321b3c3db8760a3270c8c19280b5184e0aa429586532681452e3c587112541448e7ee8feca22f0fc416a9076a223097c9d55103845a00b4042835903dd43de283951ca1633a6c70680c31b1942961f983f10175424e35d87a10dc541be1f882d10841414636382fd25020ab2405c2fd10163c7280fc7a7057e103a80cd1a30a7d2b060938e8487f305741fc8ac0a00b0d7416b84189ffb177c0de4fed87ba103a7e3c5ed03793ebe1aa83b908313dc609d93229ea713ec2924933a3f202f21a2c34527bd03b607880ed12653d1e9e28dc29e771b040758fed203d3cbe1aa83b908353cae807949c9e4319a4103866c9e3316843254ec7a45a42c2730d09d0b85390e1ee81fb069247d2720c2231d7533161ba8cc49c77101c0c093b89c5300bc2224e278522307a484c6292096307c79489089bf3099c3264dc1804a4d4a11ac75f046936de13a8ec6846708cc89f800d1f1533168578b4b22512d1e27f871b0a4d08d69df8b4704692fb61ba936a88e72fac5f687a31789013ea0184c7099a44440278473005e13fc3788cc524ae1ada69cc7650936344e2d48e2921ad330e235837a996f131c641d0f329411bc637886ef08bd161e13386231ece161c3274c59a22e439a62bd3531e723d72621d0f3098e42448d04c27864e0c8c0df4c19831603040dc42ff81e20bfa604cc090225304e01c84cf1bf1161e27e8586831f063c9ca456389f6158c7fe852088c711dc2314bfbaae202925fcc35506ba07d25fbc48f07de2fd61f8824a97c7123c13c8bdf8e9219325eec3af04912f6e1a395ac97b3123c217842d0b3217e4ad086b6974708ec395475b8e821d3483e47498e921d6c83e4b8d853a3eba5bfc62323262d0a5bec71b20a12dee198832304712dde12282d329952dbe012875f277e192412691b88a9f153c9a74b6d83f60ad47a04b6787e606fa31cc1fb0566085a25ac18b04b5049e25a8eab024e3aec5b680cd018e033c6df8dfb06f635c432e846b1d723acc31c8b6696db12d475581271d764d7c6df8a9f8152119c25348798152119c53941418c2e38e2093c127153e36fa093c12722ba37ea093cb6d08ce12d475580a70156049c6b884771d6621e40a08ebd1c6e18748d587eb2055049e5b68467096a3aac05380ab0b92009402e8e7b024e09b475e8f610af210e48e888651e6e05cca1495db1cbd2db6a668a7310f337ec31cc4b5024e3aaa25ac4b526ca35c225accb9196e12d46fd80c7254e3af45928eb90c7221e446694111d662db475d957504f60b9612b82e496db32e465b9288964b11ec53944b5896a533231cceb921ae50447594127a6be36fc65c86391ae22db4067802d0452120479d9455024e013412b8c828c73127c9af8dbf004a029c31c87f90fda219c59284671c4e0dea592c025164a19742378e271d752c9691380ab08d63acc0b9902b1cbe38dcadc95bc8c734d7c6df80a7204a09ec88f837b08ce50a4adc8eb6896b4d7c6df849f0076502c75c8b6d1ae2007425a84711d6645442d490d7041a21cc43c887b11762334400902504f62dbc12b911f26da0b842bc82e303de3aec1aa83ef09424f243398639083912d69af8dbf28162db46b88eb9007610a424f8653197232dc86f844516ee1fec43a90d71d6612d45929129245a560a5bbd02504f6131cae84b6fa88e35c400e803b21be4454238820d22a23aca45cc2531e9222e44618f370fea3d74000935296db3ae46498eb3028208a4067825716d32e34174414196da0504067807716d22dba0a0cb6d0282029c8398eab004a478472f8cbd16e30624280904f246606fa5b6cb6d019e2da48398eaa96db2dc475e84a7014e00ac23e8eab004a2db45b491e100fa569472f80150c3a14042494b71808e029c5b8846708fa43d47af8eab10e63a1401288672b4a10e413693d296e302145b68b6fa05a3aaa5b6cb6d04623ae25b6c22916d311a465c8cb71d0a50649448eba96cf3dc475e4b6582b619325b1c18523892d863df878080db1c4c0364b5f816a)) (q (ReplayFast.packedGroup 6 0x2862148ed70142072c0b6842b2ab602a20e5c0a108523b5c0b6842b2ab63a84129809d25fe05b43ed85791346072c33b86311a36269c04e842f002210b4a46874a82db10ac777809d0022005405082151e9e499c0b684691e090856247809d04920bdc75080a10852004476b8d0d034600941b98e7902e6478470980c50286244c486846704a60edc8e894631e11081e2478bde83474714750809d1d7e107c5a9416d819e005400880c3091e10a4216837b0c9a08a486082e903de23540358fe31946534a097c35d20dd027604c8dd7013a123400b812f02da12fc485416da4ce093455f87ef10d24d6423381a3025e05b404e801124f234340a141a3a4ce10acaad809d025e068c61e8c41049a499c97884bf03b310bc216874b287d068e04e92ff049a499c55f87ef1fc20094008801708d6409c99892f1026e12fc6048e52825f4bfc0b69267049a004409781d903464bc406284bf040e357a0d1c12f25fe05b4933809d049a00440ec92f1123a12fc1038d5f034612047508e7f283209d47404207825e4bfc1269267157e1fbc7f08025013a004400b9027266238b409b8c0883b3327464d846708d6050c6af412f849a499c55f87ef10d204bc25f935908ce05cc0ec890d0a3612920ecc16d018a499c1268abf0fde21a425f93590856556a097c17302da09349338abf0fe2206404e8207042a0764933848d085604bc29184a12ab6254a097c16d24ce0274246842b07960efc29084a12ab6051c4f3812f12d6072449c41d986fe123400a80b7121a247c0cc83cb078a0efc1d98521125a245c48d89190ab61b141a0926f03b223ec41e8ff2842b081c0b9816d049a499c55f87ef10d2009404e848f002208541e580c526c224b4233843912522dbcaa74215818a2432103c09d091a10bc2168d0d1a161d2c8ac416d88563bbc709824d24ce2afc3f58f37004a02748f0923f033239e4246816c83470274137926701862a7c6d2412f813a004400a8017123a04245018a73016a0efc75089b1056e279a04ec429013a3b5a08ec3bb1e25027600a8c3f023a0b3c0508215085e02742158f25059633b4253846725f5047604e80a1187e4bfc04c842900220054ac4811d019e3d3c253820708ce04bc9c584292579047600a8c3f2b120274050821525fe3afc12684290346119c6d58d7f1c0a3b9497587eb1e6e21c408e4dab88ce028461f80ab0b9239ea676c5c9085e10a4843898b0bc617b45158ced146d068e00a8c3f2b12028410a824d0856129c16c9267157e1fbc434955b004a02ac9818984813b10a476b92ff042a30fc050809d1dbe00548478dab2b12123c335842f08563fc42e18325066210741738ff5019e0aac234898513ce068c4d84ff5819e39ea6d5c42f0022005421582cf05960a5425385c31b563e0403e8e7a9dbf02740508c3f08523b7c7fa82cf05360b2c99180aa9feb10a476f848f085e005421595890cd602ac7f88d89019e4c8a04ed08f014230fc97f8ebf049a02642148011002a10ac2e48f4f1fea562404e955b1dad442602391b4813b027405592c11afe21cc3f692ea9feb00540088c3f1e9e172484780a125fe0264214827b059e0a6c2538467013a02ac24c92c11afe3fd4812508f814230fc24784290b4e442433582cf0596129c233908f0b9202ac76b508f814230fc10a8429210e02ac76f5087885e10a42e985d70b96263c67689889eb3174c2eb898e840f10bc008801508563fc42e1807d0662081c99082e69b57123c3358a37059634f62f6898a99db1b440564c3f8142085420f8ea125fe3afc12684071236072c0628c3f130601e49338e130946011c8da85611dfd30fe20f82151d423afc12692ff080e246c0e580c5030210a415a8c3f1c0a45c479e4c3f856a08340088015004a2afc59a91c30fe2386440c848119da128a0e5c41f1d423afc203818112360264214842b01a2072c4f384a30ab634f43f88c3f1032077c02f955b1afd34f69758abf1afd30fe20380150fe61fc441a88190582421c84741cb88ce072c1068d9318774bac8728f4a8397101c48d84a108ce06042148983056a26bc05a8969039630ec6bf801d008245e49754c3b926e119c4a891d10af200440a38105820a07d210ad2ff01324cb47508f5912524c6416c82cf019e27cc4c689b924ce068c6d58d2f093200842358a030942288c0e681d5270d068e97f824d157e1fac79b81fb07ba0d2475093ab187e30ec69e8499034608529d5c46b271709b41bd5323802200542158467010236227acc0c7125133b6041855b27152cd62f793cc8b3b080c2e343bb924e195449740a19bae0266acb8b3501323d6405080cd0775028600880a1013e16749d74099966a09a404c4c67876e09225f1c2bd0572280c303898c813300449d58b350142033475080c12b2e499c2158099264636242158be319da346c68c8f5f18cd4eae00880a1019a3a842038ebe9eb32cd499193a91d7e2cd42478011275602844cd8f59019a275c750864b13e60e2415d81e713054eae13b8b349eb30bdcacb8b35091e004421680a113361934066871f1d42192c4f9936b05760ca419c823913052cd6acb8f5907763a8478493ab27523afc128826113350eee247848d0022107c9ca827307760ea41e193e103ee0d74210833506560fd45bd872b0b3241f23fbc0210856) (q (ReplayFast.packedGroup 6 0x3d1a4a5c0991f023d3451e83f50f162902450c2651e8d20f61d58248814b10a40778edb107a029416d8e91114209946e248a181f22572052c48f085200440528dc501f2252c1298e8b03b30b5488c40f98852334466980f902e639a40c381d909a241f241ec48f2ae5072e19285c281df03bc450883d1a36107a077cfeb039610a40778cd119a6228441e8e1b04763b7a45ac48f248522361d2824881df123c07785950c9108560888f47121903be077820d116a228441e848f078208541b08c9e842b20f445083c1181203bc106864724da123c217842b0c1a22342e3924f042a53da446c0ef041a228441e83f51e5e223245ac0112869228645a80ef1142098c4cd82bb13e538b60a98e5a9a7b27dc04c842d085605b44f98fb30f4a1e344f889ed13f2113c10389ea914320f44504bf793ce180c0b648b5907a22d44504af782da180c50141a38346281a45ac40d0131229e1e39552914310a4744488d802216540fa40ef9d0603bc375848f085e3d5410ac32121c103be10a8e83223e34f40e5862f0132123c217842b114222d433383ff0c96183430592930476078c29580ef069a1ebc3d68a230206151c4ba8a1b024222342c0c519141d03be5178a3d146e27844e887b10ad60d041c086cb144a160445387df27de03bc28c8a1081df039c077894300f6051a45ac099042a2fdc45a48a1842a2fdc04c88b51d06191c69e8593091e10bc21683199f72092210ace8317ee34f404c848f085a260c18c8e2d042a1bb438c864b27223fba10ac21513e50c761a98af686332fdc4c18e83013227cc18c8f7704290c665fb8e831306078c4e1864713de1b2c4f9911f039618bc04c842f0856199c1ff89f11f624a4c2b586530b02228445485af06320c7478a89f51eef0d947aa4f158a561eac4f6854713d63c4e446851913d13a0e88f8edf04763faa702c409081a3a0a5fbc83d091e38141ae8c9f17ee3c461338edf891e19325fbce0506ba20f42478bf71d1f106c740c3ab1cff0f041244e2d891e18143254e059c5a264c7028099131a1e4c9ed898e9c5b38b4702883d0dda0fd420d874907824e42716ce05107a0ca41908e1b8e92107a702c83d013226444c6879f0f1a263c4c98ddd86c2052a61ecd7f187a26426bfc98d06ba27ca64fd4f7193e106a6afd259058d34f60e584291da1346e24782670489327e1f7824a987b1e7c4c74c09864a3e4a103c54709d1072e2e4848f1ef610a441e809903961a1464f85c91812081c61e816c98a328dc2ef8a2a840f172441e84290132072c34286791d1e336c103842f08563144192835d0b8634f451b4cdb891e10bc2158f7698a320f421041cb8b92081c41e842f085628d47f885c3064a0cc46288b9d039610844f942079afe357c68d80990b9230246bf8d5f0bb6169c41e848f0852377434285d3193e336c4fa8a2f1e8a0d7420d81e5040d377604c85c9181235fc6af85db085228b46ee8ccb187937762478ddb83ca1932604c48f25de30222edcf590bb628f26afc5c918a2357c1b089f31b57175c4c14d7f8b92123c7bd8d7e9b13172c2e8898c9aff072c68dc5cd0b9628f20e5c403107a026468d81ca9abf0d9462841cb885210b451e816d145e1a1410a8c9f1942072a68dc403013210a421686f30f5a1e5c0b68a2d14821bb438c8ccb26d534663768d178e3241f2585c341161533b600881f2998f10a42158cc70b52336266dc42908563a3c2d48e86989f290c1cd89f497bf10a42158ea90b523ac241ec2ab14f2026441e8c4f18122f7c9444c09885610bc2df8429198e334c6048cd89947305c0f74c9d947a28d42edc5db1319326e4dc89bb0f3e26f2628c48f1fd21c1c3688648989f0aac53c848f25de30f465f4c4185b6027261ec48f085e43825efc83d0132123c2148bdf19a630f461fd2ef19b130f6214842b198e1bbc604c5a90cf228d25efd3a725f92d4e10a8a41147a1e5c4f94b1f85b624a254fc48f091a0d84a1d841c82db05b451f8a3d0f4627ca4a9c015059a0b6c05c490b92162894513879f144524364b0895d0f3e257a485c90b147e1eac521490b8f4a1e8451e48b5842a29043cb8a3c907b123c9b44215842a1e6c3d68a448fef1fdc3cd87a7148d1fde5208791147d08564fc879313e9068e02f894482db05b44fb879f13e905b63d687a7148504763d68a248143026404ec92b0f3e24b204cc429023a02847718cdd19b64a2404c8429014204747718cdd19b64bf204cc429013204746e480a11dc6337466d809d091e068a08ec0a11e120474247809d22ad04760b68099023a34bc0108dd90142376c6288c4f0856362497f809d091e10b4325864d0af24dac38c91f5116a37720e5c71926d5047608e80a1013a123c0e58d171a323c440d1cbdf0345072e0b6811d1d4200942158d8925fe027424781cb0c9619342bc843910de1fd40438abf216e47146208c3d0e91072e0b6811d1d4210ac6c480a125fe02746d282130d0e1fdc78a90531c350476215816d1b12028404e848f085e00540e58f1101561934063958929762c7c4948fb11e4a04720e5c42b02da3624050842f002a072c1bd80c72b1202dc494904109523c9478a810b0775072e97f82ab02ca08540208025085605b46c4809d091e192c2bc843910ca21c487a8d1b03950856050816d188236940e5d2fd2511) (ReplayFast.packedGroup 6 0x3c44ea40a1885e10a42168c770141096e17e816f00da02642178429002210b400b89f50fbe1464508825b13a204641ca80f118ee31d447e425b81320bf403689f501de210412d48fd8e9638d2420c6db0e3e0ec43b0425b82de1234214801702d627841c288411cb6381412d888b82e636f2420c48f0e7b0f1c12443198f5e1eb451142fd86320bf4498806d01321cf40b687ad0f5e1474511473d86320bf449880990e7a14743efcb1914491cf618c899e8b9f10bc21494508633173c17e893101de026418c851d232a130647e87b10f3628a218cc31905fa01b40778099085e10a4008842b09822f740fa89530da23ecc3d385a5286628d44e78941131a172457b81fd06820e5c363805f1681130604c82fd0fee173c247842f085210b436a8fb92a7a381218cc2fd0132123c217842d041a1f7c3fb84c103c61b5418c44c181320bf410687df0fee305c26089308b9f0bf404c873d0b9e21043fb45cf85fa0264498873d16a22f744a987a706fe01b4077842f0852004421591270da23ecc2d294330b922bdc4a089cf131a28d402f834b0d8e173a420cc1705fa0264498873d16a213065ee89530f521e9c4e78a23145a1b2c585851b040e21045078a1b111612b42604bdd8022328c0fb4b519262123c5a8411d963204745114b198f621ebc51e47df9262147417e80991eee1f7a47eca410f3a288a3efc98d0f62261a39ec6eb085e10b42ffc74b07670c847aa42fd9262004417e83b30bfe0f241e581f687670ecc2ffc06d05fa27bc4fb80ef013210a421589f302da1e943c6863113da27e4766820713d61cf48cd85fe8e7b004446b8f8e876724c403680ef013214744f689f30f321eac4fc919513e90bf6498806d01de026417e83b30a3a1b5c3b089ed0e320f164fc879913e50ece03680ef013227dc2148ed30e663aaa17ec93100da0dfc58c83cb078a0ecc13581e513ee270c4eb89830d8e1c4c1a182fd0fbe23f439e806d01de0264214842b13e63a443418bf71a7a3a1a58cc93100da123c58c8b51013200440f78c1702d92c662478b1896a30f145ee45ff813200442ff8bf713ce2c7e30481f48bff004469e844f03ea17fc4f84207885a10ac1034b198796319a4cfc06d12af05b404c4955915219d446c495381de02642178429002210b400a895303d6305c36889d31322169430187f7147e3ee415f89e3070250cc0d180831ada09ac6b049538852004400b8a312336274c0fa83652902284c4a98945022e557a4a9cf8d140e1b2c1a08099085210b42158f81045617fc98f8a3f081228e450e880b089e1a0c743494f885e10a42d2860527c124c60368951013224c44af87ad12b924c60368951013224c44ab87b112b924c603689511296510c498851912aa005c00881130852466caaf894e929702642468429002210b400b89610a4e1e8c4af890723361b4c4a3c11109a91e2e51e8a410f1628fa41ec79514790b3636c84d4842b123429240a198ea1d2a036c48f01420914036821505aa24a2050c06d163e0852036c215091e028441e894700da0b6c1668953095232f428e894b0495266e00886d72b45252e246801707de1c7c85f8b1b184e059a036c0ef00da123c217842b048a092481b82d11e4a1c7c87e860c928f02842478e80907b4f6c050467f877a3daa050c83d233620f41aa8215091e19fc050483d842a01b404c883d188208ac9f0490d891e22861f88c52907b0d8410a806d091a1c24a40869b0a4248340d4883d114217f425083bb08523b52450c215091e19fc253483d891e19b433482d50bfa129a33fc2db19390f561b083f525661e021d3c631133d085604c848d0852004400b841f042a4ebc1dc83a7078205ac1ea842106c20d7c486811111410f562478bf4842b123c10a842107e2091210ac41f042a123c41e4215883e00441aa835f06c202642478bfb091e10a4008801704920ea41b982148757269c0e5c9a50f3e268a0e1c963128e070c4bc40f9891e0912052c5991f7101b60e580a50756123c0368248814b123c03681cb2ae20264424890b091a005c07c816b02ce029451f8a3d0f16290416bc54b1f81029642480a5014103e604c8849121a01b405281cb01de10bc2148011002e19fc07c83a502323e7c14a40f980da072c1ea830d039501b642480a503964cdc1bf80ef0132123421784290022005c1dc83bf074e0f040b5890d0cfe039c088811906be3e7c0368e9105ae2e7407c8dc480db026448589cf147e28f44ef8a2d0f160d1c9f78a4110720fd4428842100da254c7ef89748cff4cdc2148f46852b00440fb41cb891e252c0e5939705ae09120e5c09901de10a44cd894b052a3b6c33a8edd0522072a14ac0a5013203bc214899b129610bc215867f0cf23b8466d81cb083a0a541b085c31eb2249a4cdc0a51251252e05280ef08523a4449440a5814a4c642478b511295072e247842f0856336c33581cb0839252e20f80a5891e55cc0524637945a18dc51f40a5814a03bc246894b1336104c16e830f173a2c647f48c6a973b2e749a7430f885e10a400885a5061e07ba4cdc94b014a03bc24784291d22266c6048c9d83da0912604c42f08560c941ae85c31939266e46b83611fd20f541f78420929703bc21482db1d222574077842905b63a4400b848d074e05ac1e083b9002228fc4a58111272a)))) (q (q (ReplayFast.packedGroup 6 0x27604c80ef1216027407580990f3e1284494413f891e0fba04ec0ef147a026407584a1013903ae077813f063202840368099085e004400a842b06860fd40e58a05147a0d14210835d06be30f44a180830bde017c07589bb0cce1844aac40eb81de04fc04c831906860fd4210835513a20d7c4a180a106ba30f419f841f06fe28f415a81fb20a2086c1d58821275e20ec075895e868b072c09f848f068a0f541f7c2db04890f56077892a868b0b5425341cb827e026418c80ef06860fd405086bb0f3e280c1a282ab07aa10741bf83ef131a0d442f886fb11c621440e58c9b03da129a0e5c09912520b6c0e590511f6e273c1e289de87df04fc04c831901de0d0c1fa80a10d761e7c501834505560f5420e848f20de307a1eac42f08560d7c6bf89411fb207ec0fe8c9b0cce28d21a2c0990f3e04fc18c80ef06860fd4050841f08420dfc1aa8d7f139e17c47e940eb81d60d121a1ca450f3e290218ec5e5063a017c535431f80222fe20a5c4ad00d903be18f810b027e0d84375831900da10bc21580ef153e1074195833107ea0fbc486907d233627544f285c70d721b441c683df1f1a0d0a077c31f027e0d8418c848f06fe0f540778f8d0bfa180c8cd87090d721a6c1a183f50296389c5b043439482264c51d8a3313aa18c41a1880a87ab0c7c085813f063201b41ea8b4507bd0f5609f831f06c2052c260848f0856129c0f682db07aa1cf467644c1821601b460b82dd095b249448e8433123d0c7e09f83612902081e2468520827f028404c831f12ae028425689c30d8e02644f9813f13ce03bc7c686030b9217f44c189ef13e20d0c0fe86310ad649fc33e9188827f028418c89f9040e27ac08589e900da10cc4f78c170da234f44c19433068624dc02f813e895b466c4ab431f93da1e944f941ff83fe245218cc0990ec60c6418f878a889f15240dd43c586aa0fbc1d2841c8527123c246833507de0a4a1c5c429085a235218fc7930f1a290a18cc06d0132004418c831f02160e2c8cd844f168a28c421983c5140d113e04c831f02161e3418c806d00222d140a98a03078b3e340fa438b94261e34507431f863e1e343c78a22863f28fc3cc8a268633028404c89f70f1a27ca050c09901421d8c3fb42fd942610cc51840a18132100c050816c83473ee44f140a18142291c04c842f085a10ac17e8c170da23ecc4c88fb914720e2c51f8349057e07f44f186e70bae081ca1982ef07b628744a2811f108a207c10d81a30c0603ba17ec0a100da0264518838b147e042c50986c90866281c0778f8d0b9217f44c88a3906920afc0fe856b042e49fc4aa881e821710a4008842d002e241c36994810a360d6c4a340ed802207d2050c0990716042c05080ed06320bf404c87a700da10bc21587f7141e28b40a982070cce1b145018a1b146a3e3437484ad1b1215ac8cd89cf05da2c2c41c883f0fc22294397858285fb02643d38403085e10b42158c170da23ecca1987f7141e26344a08a35040e3ee436283490dce07f450d89df095a047c17783db070e211418f883911223fcc26f89cf089e2bdc46b410b814203b404c82fd078a0c643fb80990f4e01b4247842b021617fc260873d9f6619aa2ffc0ef0bfa501a260c15314050f7e5048a33086628521e2c38b01310bf604c838b01420bf218cc51b12950bf607680990f4e25743fb89b912ea146c1038a0f14361ba409082fd145a1b44a1981c912810bf604c87a700da10cc5018f8d131a466c1a481fb07be273a050c099080602840b6816f0022005c17e89072336046217ec16f0022005cabf417b8c062c7a0a9ca2d0866283a077ce7b09424a82076c099080605b2050c16f0132100c39e816c813f03b44e380eb127501b617e816f0142210439e87df00da026404f888b017f13041e2409f81421bac217842d0bfe146405094430d9e210418c82fd02de01b40778099091a10a400b87610e3e05ac0bd80bf013e3d5205fce3502ea388204fc16f0022027c00b848d02d610a457981531c0a02fc807417b82f605f46de81791b6105ee71a8e2102f636b2445c7df00da02641c2c4c113d9054e0b78017091a059c2148af302a60e144e080eb1269210618c80a105fa05bc008801710811f7e18c80a105fa05bc00880170fbe210608c890702211f7e3ef80a105fa05bc39e47df81420bf40b7848d0d9e34641908c6e8e7b1234214842d0a4e1b4c26a46e1944e071c4bb438b871628fc3d88a2687171e9c3d48a228633466c050c06d013202840b642cd84960994794425b82de1234214842d0dc2149a050c25b014203bc42082fd002e05bc246816b091e1cf40b7906708520b340c081751b610b36214888b1cb5028617e816f00da026400880170142046436c8519063210a44f687951996333c68b89f8814301b405089c3013203bc03682fd07160b344fc879513da14644f480f1085238fa1c5c42919aa27cc3418a78859b1c64376816f091a10bc214842d002e1d2c83e86d913d2148c07881031c6a059c1c58f2913ad028604c8429085a1e5c3d682cd05fa05bc04c848d0852148c05087df081238d23efc16f091a10a400b87df0206059c7948153070a270407889da870b0e14716415392ca03c44b640a1891a05bc291842f085210b400b875d01421f7c37681031f721d2c0b38c9112ea054c4ef47df942a) (ReplayFast.packedGroup 6 0x280c3969211133e1f344778fcb10ba276439289b5138a0e5c7e341ff942228142198a2e829707fc04c814b125a246c49482cb0f5a24ac1c9c6cf1a320e1619092cc85a310bc2158954859707fc04c814b123624a43cd892e83ff12a40a5892d091e10bc21687890f861ee441e82cb0b4e19a448a834d03fe0bd436d83850b0224a449783bb07c20e4c207868f0d6e1c3c38f876b1232240c1c188e712260b444ed468f995a3454115952903d618322c0c5a70bb6079c4b6439390b6403442f88e7107a0f8448a834d059624b425487890dee1a3c35f876b0caa16021c2c1ff107a052c5a841ff895224b43dc892f122a0b2c2d3883d095224b43dc878907c207fc48789210e2a24a448b83bb0ba6255a0ffc91505961e241c2891703fe240c4738a6d247507fe41e83e1122a0d3416585a7095224b43dc878912520eec48c85d30ed648ecaa5869311c60e4c45489130b5e08ec0ff4385907a24543c4891707020e1442c4915895224b43e1892a859712a449687c3059624aa488c2f50db61ada165c92916862d044938b49059620f4254892d0f721e24497891712220f8491d8ba511d60e4c9848825122608ec3ef891485972d244af86ef107a12a449687b90f12123c217842d0b3a17ec3368a790e8a0b2c48b892512260e4c7fe42cb907a08ec16593091d09257e41e84a9125a1ee43c4814b12ce243c2ce8921125e245c32983db12bd2d464b381e3121d2d2649686ef0db610bc21682f5168b1d0c35b4b41895224b43dc8b40968712a449687b90b922d06278892696330e4c4cc4a258a66286a4edc1eb1249248e9ea875a92432464494823b056e245248fc23b13bd202e40581f6870b3f0c970411d823a27b44fa87ab13e502fe05f8384921f244c15e8928907b052c48d42d18d7a173437b414b925a052c48f86d905a2123c7408605885e10b420f8743095a1adc1908b18895b0ca419a841885a300440a5892d091e1234217842d002a005c15586050f761f1c53c891f124624bc49486d905a21d0c35b86ef25de41142564605855624b40368165121e1b6468c86048f3320f43cc8793144920f641e8a22921f052c48f48ff8db234623b7c7930f5628a2278c42f085627542df414b829624b42178011085a005400b84f101321dbc376871907ea243c491892911fe1eac35b86cf1255243e494892d0ede040c48792ad124204841fa84f1252614ac38c86ed02960834217842d11fe1adc36b86cf173a50b449548ff80da24b4190816505560aec20d83c112251dbe2788605813224b449789290f264f6c49544f182960834496842f002210b400a80170f761f1c3e28929125e248c49585ed06a21afc168876f11fe245448c82f70e3e13c44cd86b689e324bc00b8011002a248c1688929091e123482292ef085e10ac79284ad8776343a168c4f113b5052e25f892d1222052c2c1892f12520b443e384a885a324b404c806d0f2624ac7df86090c0a12b20a5c911097e123c0a589d50cd21804253414b921a052c1ae892d091e1eec747414b925a123c217842b05a219b433587bb1fe217ec300814a91ab2d0446a8a409683196432d8a34963f0ce4196875a96330cac20c4b13a79207d2278c52b0a6613c44904b0b9152195446c4af7942618c4507412382462582554c48f0c9207ac3264a9f93e2273451a8397203d29ae0fe8f40928f1b044a34a1f891e19341874a15947e273c1cb89f2908321044c849f98bb6262c51a85ed146d27a644592ae93cb2644318898c93b714dc48749d5891e004400a801708563c84730866892cf244449482bf1235259604e8789085e10ac4b38631145e272c0de85c91fe225924b3c42f0856273c51e81bd0b923fc44b341238022005400b81230c6225724dac42f085a0bd48c2488b91164e624cfc6eb0dda1f32496c92d21f602724b6c965147a259e4b28a350b9a28b24b2cc510b96174c517495f8e2a255ea84923a92631814498459d885e10ac2ce4955840618042e14953864e0cdc11c494f891a10b421584e9129713b40988556928f0d1c98d933e89e310b4215813109e1250e36386bb13a124ee02e8482926f0fdc7f549358cb64aaa1b5c71307b60e1c1b540a1814202744fb4319813a0c64523407b80f639ea498c48f085e10a436881e50c9a16921d3c637134e0e9c4d146378c6e247631a86331461241e51f848f0c9a268c2e789cf073e06f247ec967071a259246bc535143d086e1a8821a91ab195c51d48ad8caa26d2448c8ef1f962172445c397070e270210dc21b1fae484242ec34907b60e1c80f45f78b9202743c4842f08563c942fb865313fe22b43b5484192fe0e5c4c1483f802207d49e48b9c9073119c1bd468b945a175c51543eb87d61a2a410c4912509130612a84c085270fd414940bf8ab602fa405c6d1129d1fde010933085ff1b3417f47e1885a2d2231cc3490c711f7e2f68b6c8f1f0b545af478da58a2aa23c5c47d2b9d1cf63cd8c048e5f4fec1f446fb89f653221a1c0230685186e01284388bff09d45bf45ef84c62d0a2f2c47d1c510ea61d48b128a9f12dc2a7458387ea53f204ec72d0139152605890f882ef008c0bb44df8c2e2172260c0232a6d0fbe0298c6887ab109493543ab874243a21a2c01f28910d0e12a9538867f126c30d41cb82e2425a077c42729d903ae217842b2b91)) (q (ReplayFast.packedGroup 6 0x26d439289d703d607b49a081e8814b04a40b689d1025205b44e7806b0bd602920b6c1eb0dda26d439281ed03d20e6c1c38998814b04a40b6842f085a086c0fc8287014a222a143c9cf013a1e241a686bb0dee238c428814b05960b6474282b7135608ec187421b939e123c32689970c6a0e6c75d41f9813a1e241a686bb0dee07e40f2897e83f3273c4778fcb11c620a4217842b057e21744e0823b135607ec1ee82871e46194c2df8a9e82db04a404e878900d6052c215837f055e273c4a189c313a217ac1a686f711de3f2c0fc835312fe287c15f901f02da0c6c4d5821b059e11ac74a4353813a1e244e785eb069a1bdc47288c506a60dfc04e87890e7507e64e7806b13a217ac1bf842f085a0b2c0fc8713014a27020fcc37f013a1e240fc83538c6a07944cb430f86d62702165c9d1139e02743c4842f085625fc30882bf0cce05b44d542af86fe07a416541f98d760d3491886f683d3027437689b50ee21e24217842b0cce16fc2ce85c903d227cc51e89b9131a0acc0b641e9813a1bb44da87710b3a10ac21786670e4a07a44d789bb135a25f4448921083d3027437689b50ee216740f482b7056a260a0f4c42b085e027437689b50ee216fc2e485c703f21674392870f0f1207a44fa90a7130507a604e878902da27844c78349055e07ac4d2416d8d760d3489186f682531bb4217842b147e290c4e989b5025202840b689f70ee20d340f4837f0596199c2ce89bd13220adc7f68fdd27cd07a60f482cb83d607b636f848f085e10a432685a503ce18420f4c6ed136a02843b889f70e4a278c51f842f0856199c2ce89bd056e07ac17093411d0904a637689b50e4a278c36f8a3f00d6290c2f5842f085210ac0948aa903d6079c2d289a7132218441c782bb0cce25844de8fff1902284a094c35507ea1bb44da872513c61c3c5218a3f029610bc215813f013204a43338c9b08420b744c881e910aa208c3ef413f8f82128a094c35505ea052c20e842107724bf416e8611061d04267e9899080eb1b5c68c406f82960b54037406b80d6128a037c13f029501ae50181ed0596281403a8a090f260264037834d06a60d1c4f38939138a1f1c1c5806b140e27ec094812513fa1be44b5406f940a280c5048793013216040a5806f13ce0b743e3835d140e1aec38886f711c6239480688c5203626c41f8841906fe1ce2037ca05140628243c980990b02052c24784030f9a0eec47188ef10a23f2c1c9838313b20bdc38f8109138a01bc16991188213004400a8017072a1474084406f940628142c0842f085a1b6c1ab81e30d6e26740f3833b066a0af40378caa87070e041c189c503c626721c9c3e10f26103c15b82bd1362267411d94b713b101d650181ed059628142c083930f121ee43e08a0713ce1aec1a686f711de3f2c03a814b05560b64169899d13620e6c7f64581885e10ac2e485d31fe2280203aca0303da0b2c50283930f82279c0a5848f085e10ac2eb80750b023fc47cd8a010402174c33589b1056e195c7524581940607b41658a0507261ee450387c113ce1aec1a687890b921bdc2c085f711d6234c0f2899d057a1a322fbc63503ca26722c0ca050d760d342e486f711d6234c2c08a028baf0b2c5028a0303da0e4c3e089e7069a1ee450386bb0f12175c4fd85f70b921bdc47588d30c1e16064ff86310b01183e1658a05140607b41c987b9140e1aec3e089e7069a1e242e486f711ca2314217842d0dba3ee44ec838727e117de50386bb1406123c217842908563fc450085d30dee23ac45285f713fe376c7cf45f7885610bc7f88a010c623c722ebc93913ce281c3c48a051406123c5dc88eb11ca234c41d929b138a079c4ff86490c6216042ef8f008b03280c217842b0b92182c333859d1362194c15b86888727052c04c87ad13ce0b741ae8fc885970b2c50487bd013a0e4c50342cb83da0d941658a0707d71f0c7aa42cb891e07b407587630cd2280c50086550e5a24c44ff86490c623c1a0f6ca03130a0b2c50281ed140e02743c487c90f7a279c5048349057e0f841f584f1140219542eb81fd14ee4a721f5c2cb140a07b4503809d0f92279c3de8a0907c21c444c28a03057e0d243c483eb203e216c806901b0ed626c432a85f714010fae501898503da281c1658a05013a1f244f387bd14121c441f08581138a172415f8789073626740f5860f0bee0fac4d84581813a1e24363839710c107b61658a051406052c24787c301320e4c504879b13ce0d840f68b1b04950b2e4c28a0300221bcc165861313fe1604503871501321eb43c989e714120fd433f81f48e2b280c3c487b927d6282427888e3161628022c0c9ff140617b4247872d013a1e7c90886310c9223ac46985810f82279c15f868c8b03280c50484f113aa280432a8f0e859726145018715059616044f388d10f8e239c9088a068e2b280c04c809d0f5a1e4c50389e714121b5c35fc3f51a320c84347c165055610822c0ca03130a17b40a5848d085a005c21587890596279c3e387c1140e282490888e3201a406c4d882d507e2159427489fd0b022674347896b016a464c0dc841929b6398a347c3ed0a7a45122c0c63505761a32165c985140617b4217842d057e05941658a070dae1ee45048b451406123c37792ef0742345432a8a0087771bdc35f851913f50b2e20187890de6) (q (ReplayFast.packedGroup 6 0x1bcc05284670296123404c809f0a4a05bca258a2712160c3c4e983470d8228fc37188ed113a157c295853512ee306418c899100f20b741ae878f1b76536c4de82b1134d0c6604f806f01320c3c4e983470de6242c36086e311d620940528a3f029617b46e884810f1e1f7c4de430f891a3ffc292409980de052c58b830e80df100c04f831907ea0e142e4838900de0adc3e08421083e026404e835506ba30f41bf8a431fa6274a1c7c9410c6224f21c5c4a102950e2618c814b091e07646ee438586320adc3e08849061e052a18cc09f02960c6415b87c9061f128405241178022005c08b830f21190d9619390aa863f1a2c4c4430f8022005c81c42b7813e081a0ffc64d101503b6217842b12da3fc45ce409f813e1d3c076416d9b1e047609d8e4e813f052c04f80a5094204740f68d19013e029418f814b02da0594155846700220adc2bc860706f209343ed81fe856f027c052814b063e05940b68481185610ac67082ab00225364a46820d049a16f40ffc417188d05b6215832d0022005400b810b1cc225b467b411d823a052c04f80a50942123407687bb129e154c0ff816d07e61d0c3ab831b20fa0cec62580c116cd07fe6788cf303f31d0c83e411d813e02940a580ed08ce0c7c08e87570c090476063837a81db052c04f80a50942026408e81f90d7e027c052814b0942026408e81f907ea1d74076410b885e10a494040eda00e266a04fd3db013e0d4c2479580817f288c4f682bf130d027e367831f013e1f0c251835700221d0c18783210e161824a6c409f817e0d4c367848d0022005400b842b0e0a404c8cd870906ca03b4301806b0106128c097851d0216086c0b592e7013e070e71281751c6d03b6367870906ca466c07640bf817e3d54155816502a71d0c18740bf8296033c18f9195038602640a981ff017d070e247848d08521f0c3818d110945054e18f9195013202fc18f8099002e0d9c1ad8011022e052c06380cf232a123c21584a10ac2147403581532aca309c15b8fb3013e19a40e187651ca10c7e0a5848f063e128405286cf0f860d4c04c810b070a34641c4836102a6191c124438982960c7c25083eb01490e160a5831f094202943e183b2863f0c7c38c8389070a0c3a1c4c75301320c7c376848f085e04741fa90e105ee0c840b282ab116a106a18fc753063d0e0e03c82dd04710c7e04c81f9063e02621b5c62f12450d5e21784290c0616921a9c2f70e3e0c3a1a6c95d12920ad44a6431fa7b602fa18dc32102ca0aac20c4317891e4462187c6eb0d9e41f217ec38913ae2c644e042d783d24f82165c71903d207d215eca3f13ee0afc4c8415380d6211c0a9879b07bd0ade4ae89510f36258a149c5cf27c1086e4a48951057e2572084c32b0525040e41388ef0df90296052810903da159c0814169856a0afc4d7410982d204240814169814a05a4081413f827e290a0b4c5670f9504be749846b1ac5040e08180a5029610bc2148011002a026418c86d716a60adc10d82dd025e0d74210841f066a0fcc1e183c10e9202f49c781688437029404c8b5302060c6436b842f0852086c2d2864727c20f147f5421b8132052c5a98319091e10ac10d841f05aa19b48ee83aa856f0c84195868e84370f041de93e08207040c052821a855f0a0c143c0252385086e25181ff8a32159c18c41f98f3229143b78a4083db04743e9809882db05b451488d712f105b60b689710a6625ba0b6c5370a7a285a094c48d129e154a081c0a507be07fc03581530f26026408185670fa5040e08180a507be07fc03581530f260264084c7c70945040e05283df03fe01ac0a98129091e192417e81030cd2182c780863114561954781410383fe01ac17e86bb014a0f7c38881530f2602643e6814b09e2184c1ae82dd0b3a194c486841906fe040c50586310e6e23ec47a88e7201a575c18b929c82070bf40a9879302521bd447288c5229502962518103014a159c05083f502da0424210416d863e0282084c0a5091e040c324806b029610a421581092ab2184c16c83a726210426067814a8207128c28c84a30f72026408180a500d6054c3d681fe82071bb438c81e9014a01ac08481031396270c21989c70a321eec0b6809883d310bc216891082db273c3d589c88213029451e81ff13ea05b447f41038e320294035810311fe211c3dd95b90351040e1a391ab02ca0aac195832105ee01ac2478099020639fc20d40a58dda01ac052871900ea26d4190832b02ca0aac084812903d2273c1a381ed13e61eec20d8f4d07860dfc4a08f3b12b907b6052807505ee07a44ef86ed0e3226d44e7806b021204a41c088e083d3042405281e90f5a07b20f4c1e900d6042405280750dda1c644da89c3068e040c0f6d1ab0131040e094832b0e321e2408e87830206151c295896913d6048478941e9814a01d40b6c7bb02d90426052807502ca28f4084816d8132059434193d4821328f43dd89f5057e0af40844129885e10ac2e485f10bb217ac094898c821326940f2898e814b01ac05284a30212159c050413f947a18d44d241299fe228d2084c14b07ea1f0404e8a3f148617ac1a3812913c604fc98c90072676042209fc7c1013a0dfc51f85eb11c104a63e0809d085e10b43928fb91f820b5c7ce86dd0a5625dc50e930f14250296094809d027e04a437680a51386) (ReplayFast.packedGroup 6 0x3a2c6e28103041a01e48bd8d7a820700440fa912707720c3412d821a8133093404c8103052a18dc156c42900d63b4a14ac099027e093408185a7025e183414a824d00d6123c214801103ee08ac650910503d10a56126806b085200440fb822f0db6071c18a92731d5d07ee4518584827f169c4b6412f80d601b40a5842f085210b46698cd11db61d14756825104aa3a2c0668dc48207123c3254099849a123c081864d02060264106824d00d601b42148011085a1d042ed83790b2a334c9b541038132083412693e1027e040c0e3812f049a01ac036848f111a267a0e3c24d091e554a09fc1c7049a026410680a10b4e01ac036848f085e10a42168a3d057604fc03a8669148a195466c87451d6104fe037806b00da052c214813f1d763a3420a8294838f093404c820d01420a4c037806b00da052c214837f020628f415d81c7189e04fc66b8e8d17b20b5477086571375071e126837f020628f404c820d27c202842d3806b091e10a403a8669148a195466c91051369040e1268099041a4f840e381fd00d601b43c4835102060934106829300de119c10b82ad05562f8c15d89b913e60fc484640a180220de204cc24d00de01ac214801103f60264668860706f1026604c82b103f60934037806b00da1e240a584290142181c0f38edb094204fc3ea890705ba18d474589d304a206f2050c099131a0ac44c8863501423aec035842919ae093409793e0814301ac214898d0562264431a8cd7049a0a4c037806d085e10b41cf839112fe260436f8fb917b202844c942b1849a169c037806b091e10a4008810b0dae181c1bc898d00ea19a44c9865519b24caa04cc1fb049a01bc035806d091e10a432680990c0e3344669875a8133123c126864d279e26342d3806b00da123c21480750eb619a404c8992851301ac0368755085232bc658875a83f709340e385c900d601b4247842f085210b42ed864d0dae1d540f381fb25de27543ad87bb1f720bf465741fb80d601b43aa8b1f0b9201bc0a58cc717be1d6c17b832107060bf20e3c5c9049a01bc0a5848f091a10a414981a380f234420b4c06b0852370a097c3751369048e035842908563b2208fc42900d63b3a083c169056627ca082c06b0ace01b2052c8d51372235445689be81431954770409f8e724bdc9ef409d871e251204cc65519b101be035944500d901ae04f806f014251141c5806a810728e432b89bc80ef0b4c80e406b80d6026404f806f0142052c21584a30faa4f8c03c86090bc101ae03b809f00d6123c04c8649091a33fc290842f013e01bc05082b1014a1bfc21680770fa23ee4035848f013219244cf848d08521354920939f038e3aea035c06b01060ac404f806f01420294381814b0d4601de04c806f0562027c05080a50dfe1c0c1c58c5480d7020c03b842b013e01bc05080a5085a4c7c04c8789024a01ac5188a1912e6282c15b838b0f7a1be41ef40778562027c03780a1014a1bfc2468429085a135408385670a4901ae03b809f0106049404c801115ee10cc035838b028e02740828122813b027c04e86e080ef027c03780a10562029437f80830e0602640a5807718a9020e04f82b100de028405286ff133e10b4215808309d213b4197907d0ee615943e840838132027c1d382b100de028405286ff0b9204bc4fb8991057a251450e83490dd2047c0418217104a068c40d82571949068e217842d07c20f6c0d18a46810701bc04f82bd13220294158814b03f607f44de8a39059e17f4041412f8132027c1d382b100de028405286ff0e060e3c09789e50c6227cc50d86e9023e0a2418c82ef063e0c6c0fe8a350bfa315218fc42f085a0f841ed8a411f72277a18dc11f0dd201bc4f9834f056217240a5881b104a086402f806b0942075451142ef85de247a144c06f13e60d3c04c809f074e0ac42e48289137207ec1ee8639103e2114a968ca4851301bc4f9834f056202942e4814b059e329404185fd146a07f410b881f108a0f6c48f412f8132027c31b83a700de052c4f78a2d1312286415f86e9023e0a244d982cf0106119c3ed8dbb0136073c4ac408380220054215806b010604ba144c09f00de028415880a50dfe267c04c8a2d131227bc15f816520fa1724215827b11ba0a2432b8659145628cc2fe87bd09450a261ee81fb06923bb46818e4305120724925431980de05a4159c2b31371048e04c809f02450c3e18f8d89146a178c4c542b18132004458980a481330264052809f00de02843019444814b027c03780a10296029414ac4a10fa907664c68a6b1469071e037809f13d10426247864d0525026600880150856026403580a52ab21b440a78f850105026604f806f0142052c25087d50da247e41ab406f813e0264246806f0a4902763188a23038e25d2037c09f00de076436e8099061e0ac404e81090f960fd414a8011077e40140fa41d9813e01bc04c830f0562027425181090f960fd43768467097e052c246842f085210b47dc84d5241e14940c9819102de0c6ca25907d0ee636fc6e78db3267a068416d90c911f9042604c806f013e052c247848d085210b4369836102121354292819303b21062158c09900de027c00882b114861b4c1b084a327c61c2c18793068563027c0378099144e1bcc485830f13a610b421582b1143a13a4295933f1136157a158c06f097e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc3188e8914560b3c32b89b2815b288c5138631144102869e48074802301d4247801103fe02fc03a806f085e10a407689310da20d5c0568f11014103b6037814b085210ac09f801500d610a41878ed0817f01d4037801102f50286201806b08523aac7448841057e285204cc06b00da123cad0401780ea1bac037806b0296123c24684291a223b446658079061e1b4483e401580ea1bac037806b00da10bc2148011002a005c21582d109e239842df832d0ee241f4368883f1da101d603a809900d601b408287d480eb026403a806b00da18bc9ea825b0eb5026603a806b00da026405086ef06d50286035806d01321eec03a814b01420b54052821b04d61d6a050c06b00da026403a8755095a0daa04cc075091e19343248099014207944fc40a18142123c03a806b00da192455480bf0f821bb4246842f0022005400b842b0b7e39843b8832d01d90266050848f00ea01ac0368649155202fc3e086ed091a10bc214842b19a202642df877101db41f40818520813301d4035806d01422aa43e08099085e10b451c89cd01da0e344ee8fb90206081a076c06b00da01d40508aa90f82123c32480bf0c9a10a475683bf042902fe03a862f013201bc035806d0f1210bc21685c90b2617e47dc8a37147227344ee8713071a5732050c06f00d601b410b814a80eb026403780bf01da01d430382d1146a26845158633055901d607680bf013201bc035814b0852004408385f9014228d44c589a10576042431a8a3903de071c07c807507e2445c7f182d5022e32840fc4075817e041c050809901da01bc2fc89a1146a262c0848635147200440f7807514760aec51b89f103d614645069277073214744ad410980de17e451a89a10576119c035806d0296123c214842b19ae3b347468bd91dc2125c0638e03008e4b0443d88012275041e05f8cec81db02fc035806d085e10a421581a305262e7408480ed19a64f841d385bf09e21dc40f440ed813202fc4d08a3501da0424097891c817f01bc0a5848d085e10a425080bf0902041c0858f9f0a41041e0a580bf00de120403c806b08522e7476840bf817e01ac2148e890296093404c80cd018e01bc233806b085210ac7648d791b8638048239579258102fe04c81fb023e048c05f8a350cee01bc0a5846700d6123c2148dc31af23b5406080410cd6380413d8499023502fe03781d90bf20b44155814b094210bc008842b017e3c9433381ed121a0aca05fc06b00da047c247842f085605a408380bf0662171c3bb866c820f052c04d80c100d601b4247848d085e005c21583250b8e41fc3368c2702ce0b3205fc14b00de128415581d905a209cc1a68295056202fc08381d313050ac61e08418852b01bc2fc806b00da0b440a584a100220acc3ea427380d6047c0a584290136370a08fc06b085210ac08f8ec884331a04869411f849a047c214806b1af1047e037814b09420264233806b00da12342148041208e1fac43884552706115c24a84d7023e453c76a41fb80de052c250824d08ce01ac036848d085210ac7668d7d008209846e381fb08aa4e0c22b84951dc2135c8a78ed883f755e482341eb85ea01ac03682b10fa90426035842901da3b6a04cc09902123a0a0ecc4290856120c03741bd803a4054a7c4109813201ac3a9806c813301ac21480991da5040e24786d90dba192204cc5a70c5e040c0848a3d0132268c0f581e50bb626340fe81fb139e01ac0368789247623ac41288e3201a22a42bc8599037a076410c872d0c82230c41b827313e6041c1c0891e84e7169c035806d0f12100c3dd82c51482235449a86930b5d08664e7806f00d601b40a5842f085a28fc1c689df1f72085e25087ca83f7273c035806d0f1248ec472883b11d620944c68347085e10a40858f9f141e06f40ec8219252e0c041bf8a150556017407390cb12810426081806f029610a421581090c0e04fe03c84828213040c2d3810903f604fc0358429199601d209fc06b091e10a4334813e83f7040c084806f02960c5c16a82cf014201d41c581ec8213176c04c806f00d601b43c4814b02120aac25087d505aa0b6c4d2897b132a0d440fe86908213176c081809900de01ac036842903f626944d3810912f6028490881fd06a223ac41282170cee09ac5ec8ed483f701bc035806d0296123425087d503f60efc29241fb80d601b4037814b09421f2c3ea83f50dda18bc217842908320c841038f9f17b204fe76a86771d11040e2d3806b00da004409f810303f60e9c14a860d020a09cc3e587d505560fd4159cfaf03e90a561d3814b00de01ac03684a10f961f541fa900484e70e9c035806d029610a4745810514f507ee139813f013201ac0368789147a28b44d1856b0d7a0a544c681fb27d50ac636d8d1903d90a5635e806b00da1e240f189cf03f648ea139c06b085209cc33b86550cae3a240a58011052a0b3c16d82d9137e096c16542958132052c4d489950dda1c6416982d6834701bc0a5848f091a10a40d142738b4e086c035806d091e10a476a86690e9e34620fcc06b00da1b640fc421b80d610a466541038436040a135c06b091e10a461f425b80de01ac036814b094254ba10dc06b0eae01b2081c3a706fe04fc04c85a700d601b43c481030c1a078c4b28a43037a274a081c3a704e609ac037846700d6052c214842b1d96) (ReplayFast.packedGroup 6 0x8d225dc24f1c75124e37384de891f0cc43be4011a74e004212cc25916ed1236045888688e715844154071866e01c222ed4312ba107060fc81c081c30384271422fa3363d5411781f088a30ca419c8238888f51d425e442f8e5212ec35b441b883610bc3d387ad159510be559879f156910b628191d6882b1e9420a442b8042009c0128d1c885300b4116835900f90e5e1cb84290f5a1e6c5664429958a1e5c564441d80ee3afa20dcac7158a1e8c5584417a912006220ac7ab0f622f52207c473081e2fc43d68bc8881f1e9c3d2879f178d01de3ac807729ca2aca1fec40100dd0f8e0128ff6870f0e1c1f18ebe87e700dc8c843e3955e1d621cbcab115661e4c55b4387954e0f8c1c3839715490fbe13181f687d71b647dd43e197e63e9c5f5879717890e061c083e10bda544a1f0cb750bc62daa1efd54d105a3e9439e879f17ad0f760d3818107290f6e59d80b6878b205c40a880f1e6e3e221dfc4cd18850e7e1cf833c877b101ca4b43bb8da21c2a1d9d10106990e9e9fe84e909fa149a0e4c50103910e7e0158de2873704cc2764399830250e21cac55d29290e4e08d8f99000645b21c8c41f15010e3e438882e84f309e49df410584d204121c6c46724c50e2e011817d22d247921c4c61d0b4245d21c2c40d2111040601b83ef213a07d40ec80fd02020b521c0cb21163a177c5914379881a375a0c2c18505b10dc6190832d04720de21b5c3311f8a3d121adc25504a63a121abd17320550d4ea1b8ed086a3466484d434d81b60062187c4d12425061e5a5947f030e5342151d233061d07b618680370c52097cac09111261a4b5c1b882a303da44045a681e9026604d21a5c13309dd0d26263916a801f003c0fa42d18c420b421a3c1f712a656c203ac0751cc10d0625b84e8863f36440618e10863715e430d431996b248fa18bc4ff02450c566a592b91d750c3e0fc81be860339cc9b78eb8857b0af4a1542fd91e638fa179c53110390bc630e907e85df18942bb42dd89f64114a8a41058c464efc08242dba122048a16cc17b0c52045a08dc04702350b5e134810485ab53fc92342d18a0a048a166c2d50fa502be11494cb015d0b2e0288160857f04ec6d742bda27204a215dc50102510ade31182670c9d0ace09d8de4856314040bd42ad8eea2eec82b42958c52052a149c4c909a2426a0e5c40703950a261248ea108123a12139c40d283509ae37386e908a1099609d884c84b73f4414193848493101c86d42258b2e162410dd0f302f500460088586842f00448c6421580222d1a104c0111d8d081e0088c8283ff00445be41fb8022143a0fcc011229107b600883fc83d700446f34133802204ca0a4c011029107a6008930a83b3004497a41c980223d920e3c01108b906a60088f5a82c300440b040fb802203ea0d1c011242d05ee008905c82f300448e54169802240ca0a9c0110e35052e008928e827f0044916412f802246f2094c0111ecd048e008849281ef004407b40198022006208fc0112841046e46d9176822f572c124410b853602ec82090c30c52092c028822520c255ac1738725036249ec0d441098022410c22384450b22147c5978cb6820f0994ac941058c462d92081c7570ac503e6008906123963ca2076c6ef2a8903ae0bc8b5a817f0fd43dd9292815b13f42639348814b13ec93a40a1a4e6133c0c89251215d027617882f30fad026610185fb1f89020e55581cd0392071456c407b9bfe4df4a2385e51e3e3ea4ad540778f221e5c56540758022082400c406f80224354ad4878280db06ec499406b8022158424990a1208a48e202cc47108c2016422f4017a4a638f200ac46d24c5004605280110d7201bc03a80150c5e0d5c0a5848d085210b400b84d500d601dc250924080d7004435c806f00ea00543178357002e0e9c03686eb00d6123c24684290d861b1c39a8a2d1466272c17a835b20fa428c395866914560eb432a8eb080db004435c806f00ea0054317835700d601b42468429085a1ef43db801709aa490403b86c30d8e272a00bc011002e28c43648a12802f0044362801680ef004451886cb13a5005e3618a0a802b029400a848f0c920ab200ac06f00221ae403a835723f201d4035806d0f8a0282008c0a5002201d4375806f00d601b42478429002a180c37f85fd0c92332c769907d074e026476a808313e61f243df80ad0252253c5208a251d9d005603a806b00da00541b087bf09e201d4385869b002d0056008806f00d6052c247848d085227cc6888ed1002a01e46d589f0802301d4037806b091e10a4008834906960d0405280bf00ee0274075807b126219341d38941127a24fc2e58eda813b027403a40bf80ea01bc035848f0852180c304864913122794769407780ea01dc04ed3c912fd01de03a806f00d6052c247842901d601e403d893105b201dc04e89410c9219ac76d8ee10cf63a32008c011014b01ac03680750852332c0a940a180ea1b3c1a986eb00de01ac03683570e820a2432381e905f9004600882f500ea1bac36a907d00de01ac036848f091a10a421580a10c0617f43248ec9199233347698099074e3b5404180bf1d9e1dcc5d180a4817f10b4215852b09d203b2041c06b029610a433b80bf1d120b3c04140ed85ea01d437586d520fa1c3c51a831f143616b42d584d909b502fe035814b0852)) (q (ReplayFast.packedGroup 6 0x840f58dcf2852213492687f90ff604ec6d988671fc236bc0c4944c83d7349ca058dcb0be2349466087e3239e36bc12b856109f641141158037222a07bc1e485f70b32490418482e10412139426480dd01c22f940f583f888bb0e9c22e850908ce1c1c6e8445d874e1174284cd271ba2374c6e58c95245e370c8168dae88bb0e9c24183e91b760e9c241803b08ce127c6938c4b1ba2374c6e586170ce64e34886922f0a6221ec13d8daf0ec6200422e84cf2852426427e91991b9e066409985610a1113960f4814c87f304fc2b084fb208a4db41fc83b720b243f43bc858309ca54b21d3cda90e8250dc24f86b9074e4df42d38dbb1ba60a0c30b86770cbe48ac4678db3106e200485d923d1bbe36fa297c31303e90e9e3a082312816120435c802d0ca636ec6e18dd31b960a0c21286170cee011c12d85db0cc236fc29c87431b9e493429787651b66375c0c68757074e1c9a29cc76309e6135c29c8dcf0ac2154a3a2c5671b411d0ea2283c98ac213ec09f8123104204cc2768ffb0d3e483471e876107920f2c0f747419b521ae40168dbb0e822c9c6e187151ba2372c72a8f5e8e8336ec6e88dd30e7a372c39dcdff26fa11dc39d473d85063f4491495748e6f069c39b473bab72071a39cc1ef28a207ca21ac43502ab1cb40aa42378ace13ec822847d21be179426391290ee608dc2a946b9805a194c0678229192651b435c826d197a0ba489a90fb29d21ce46e58dcf17fa375a39cd22122f91ae66d4946d192608a40168dd31b96374439c8dc31caa451c886824d04f64e0435c857322311ce6649865328da374411480cf08fa410c86f8085029e4dec4804737833a36d239ac59316111cae23a95b88e4f159c5f447159bfe1c549be45fb8a0217ea392c5611ea51c8e6ff937d08ee4d540e346fd8ace1bf21cfc47d0bca1464255428b84ae52c416f828d05160e7a16fc25705bd1c7e2b08e3d03fe3d4a23fc4752a0908de7fd81312735012e0258f4e809b11ec11b80cf08fe012e042804d009632cc1d545f19a4e370c2358dca8bbb119c10685f10bba02149db8ac28e37511c23e937b15711c6601a805908e24d2c26381332b7213aa38ad465038d1c3e6e1846f1a4d14f63b2853c8e0f3d7c6e546ff9c7a132403546fd88fa12aa2b1c563299510461d7854703dd0b86208828d05c10a660ce91de850b0a6424782848df308a4016938104ae48540f74417882e475237bd3f71e3e4e8a37ad1c122c514262ab85590a06141428446ed803e20140334417a84e105c7be911c8dd3399c71f862123cd1b9602f8a488dc7309417546e18a0e048a36fc13b1ca1175e2eb91ac8dbb4ea4314817b04c251e408b46d98b6e44fc97484ea8c6f4c9c0ce86368dab00f400c46d39fd6447c09483f7231d1b4689781d687e708341f943ef84c63fac88f919107de2e341fb95b08cc71b9437386628d9f430c48442dfaa0e4db495182de8d9700dc88f83ef06120582185c37504be0c2c9d246c786ea530c5a594a48d8b107c1448af88d83419c8a6905a837f13e46aa40df85d640eca1e80df037d0f4e3a583d28d7f1d4c34546bda8ca3b3a35cd49f22291ace612958709d51a8e30a91068d374114929469380260baa348c20d2a591a3e26786648a133fec5954167984a13ac28481668d1b00ec88f85a104c62cdc0f9468b8c4632fa32bc7270cad1a26355913c8cff132c904467184ba188c78c466da2ba374a333c13b1c8d1966311953a86170c2c35b413583d204d232bc7290245096e33b825a8cab0004307464f805a087c03e464b849e094c75d464789621482320c253060518e61298001012518de79c923c80031fcc00087ea8c6b3f8c0fa4461a23e24dc9da4417882e1182319c5632321178e2f18c8e8bf706242fd4631827638ba310c13b1c7d16262038588830f00dc0c34001906a233479b80008c274b4c7334607831a1404303460f84a64972305c6091d55061e06d909d030d0a8e151904e8c134cd43f58ba0825704ac85c4607a09e48cca3494a68547140401b81890545181624e84f902ea0f14a6045fb9f4648cca6981be8bef0cbc196805b02d11236212848d226517b60b891be8bc71f541fa87ca8bb712347e844b9896e12e40b5409f8d8e027a2ebc3250551173e90d90cc87db30941f681188b5f04ec4a3436f8a16119204ccfc501320dba1f6cfa9022104360868148858718a486c4207847e08ec8fb81228087134426482068003094c33b86170506127c45c80011eba3e0c7e8923d0586197c0fe929900860fb48b045ada792108c0fa45aba47a1236400848c86930aac1f4826d208616841a491b08a7b1e245f794e91fce14f420745a5893e488a2ced5251f9a4c9a2cbc1a7285247b41ca4593abaa1dfc39181228b1304eca5a4587883e0a245e2426f84de143a2c2c27b23f916063599046857b097415e439788363f9c1cb43e197e60f842c087af0f3a30022c0c3e117e62f4c3ca8bce8aef124427f84fd26d619222b1d11f0a8f24dcae9453d8f0a1dfc191869b0e0d14dea439518830f49e40c3406b89f601aa298c4971a25042e338810a89b71b0426d450f981608d2217c2f7085d13c624895ca87d71bb41f541178922045a1c1c35d070501c6196807087ab02241ea40e18a060382271c6e91101137ea88937e89b704f47b842358326) (ReplayFast.packedGroup 6 0x2c320adc61d05e24d1c2b2906d0eea19a40ad82ed0bfa0b34068415ba68e15943ba83bb0eaa1d3430e866920da0bc4977855701a2120c16982cf08b23d848a7815b1d8a10b22abc77520da159454a80cf2b82155c35887d30e160c9c80785e68777187433486490fa21f2c2fc836107751e3e23a95568e331c648fa478d8c3a4bbc6ff8a952a86048c0fd85768eff149429492f90966135238cc7830e320cc47e2477d8af245fa3bdc1890dfd0e461558a850ace09241c842b5856a2f023bcc13703aa1dda2acc5010312036c9198a6920ee3ebc9734557883e0d9479587750aca4d1c2ac8557096e577c46546ef8196519a0c2c261030a419a2ddc2ab06b6094469144e99e2e37fa188c4e91cca2f9210dc02b26fa37fc23b86ef0b7656e40c983ed2a860c4410d477795c22e140e78b0e8ee738f4adb87248ee314340bd476f8ac22a523b5d5b309a91d8e2b082ec8eb720d4a2e416788ea1b6489f95850972306c0b346d783262d2c3a58724846711d4119847516610a1627d8561099e42bc347958b0df6483436b8fdb050a02942a9877b21f90a1609881b709da0a1473e45b1819e54c2086c0cf021910467e7809484b73fac88f841107ed06960b9817d1c39011633b86170506127c203825104b642ec9d68831105e069c0d288bb1e6e221431e95351e923d743638f830af601148a2905f0b611d660b786fe8e9313cca3042ed8902128a079c17d00460a0c24f867704a6183c62b87490fde001c331880701e60bb432a474f890251123a4c8c7119e23343f688372586496c04a4743a41e0624abd82a28e830594611473d83261bfa035c18d05d6037c071806a84af025479893f883df05f48f8410d84520214016825703de440c086471b8302095439990308bbb32f4adc80cf09050e86a23847d0b9200bc04c85e507422a3c55d871a874317242ee808515264edc2ec8a96851b4744887920a815f08a406783a1015d096664980370c464a24146825926861392345d40b007611c41e4934b0de2494a146c0370c4645f47f5911f25121a2c1468af50b3e163c9b7842f1c3d1cd689490de829b0cec194814c8c9b47bc84c43b3894229221d0c48107420a2a025c0cf192608a4016804a851708a401b825729960a2c55e94b10765012e240804a8baf00b43118263223e0fdc2a381ef114e19321fbc62304c63fac88f91c907ee175a2cac5950c4645d2391c623027e1b8439146c78c2e51622c5c6c70b16530a376d2b70dd91c9e23488b6857b4adc15e472384c656d238cc4912b31042e9ee810a80e30c9403847158af22e621c3c7cf070d04063528100821300ec084470786b6411a34dc4fb0d351bd60f9916f03ed0976311917d04ba1bd2376d17d0c4604fc3f08fee826712c409946b980561c52330c50d02511946071874a8c3f19d42edc7650e69160e1a18e84873f033c1cf868a8a73095404b4435a88a3a82099c13309d50e3e9d480a126be0e3c6fa8e011c1a37ec21a8d370a121b4c70745098cf6185c12890fe886b383401980cb00523e447cb8723049a3794707956d2ad10fe610980d50dd90e3e9af80a12752194c38c8df51c1a318c6fd8e070cf61e342038e0f04a2565c69b821321ae0e3c16440a1ab2e4d7c0508d8d1d360fe4a578e7287f34ea475c88f9282e39320a7c407033a05d40a740a1ab2e0284a5793a926be505c2c183f90a7210d4284802108de4b8a29cc2830a722ce46b843f99ac638bc1fc8e588b0735e47448eab2266084c141867b080e357a29cc67b04a242eca558f6c829f42f491e40a1a752194cacb80a10e32053c141853922661ffc41a858319f63ae43c6825b1e01160e9d48ce91d6a1e34a908ef28a734ea461b8d731b0a1e3412d8d9c829f4d7c74d40a1ab2e4ea432980a10e3214e4617878d029d14e633d82832266084c3ff87fb106a21d416390d7080e3aca0a7cd8f0e7a3602050d5970ca64d7c38c80a11ac63a4c9178e2e81434d7c82193a91f220644050902d099e4c740a784a11c7a085483b878722ce0f84750450984d249cc6a285091b0255647af45098c46519457a8d8b0a02214cacf8d54886b393c73a8ed31b1e0fe6237922487e737fc0e3937c874f0344253422f8a0e04a2115c73317a107ae0f58da8810f21ac4378809010e48da0f5c1eb074e08ac06881a31a4e36ec6e7828322661ffc3fd88351fc208bc6e89221281651c46e185f1004237845c983f31b5d08be33d8213058e103487d8dd6845707ac329826d086a08ac2ca934d26d23524328822f0c3e2dcc306847507f110d621a81eb04da0e9c32986bf155a375c6258dd11b9e19e42ae876506921c3c5648bef091b12845f3445d959e1b4a21ac1a303d50fe6a4591eb0b8d07ae0f58da885c3164c5f341eb83d6127c1d386531a4e374c30b82e11b9e069ca1487f90ffe1ff443388cd112e0fe423a94450946375c2ad86750eca4de42a043f9879237447b78dc285c31cac693803f093e37441fc8dc30e1e0b843f287f9239e169484c8daf29e236ca1fccc4b188e00ec929934a879311c486f803b00b24d2c2c884b109d60cdc2e092e885c315f445d8867086a551a0f5c3a71a4a1174a0585f103d6349c6dd8dd31b96370c1418fd10c2e19dc24687fb0cc221d429c931483d70e9c22e940b0be234943298d271ba6372c6e18617084e))) (q (q (ReplayFast.packedGroup 6 0x11746e940038006046e0c280c88007373c6e58047254e36ec8f287fb10ea3f840d38dc3084a31141588db3249a000c2f88d2703ba4c5401092ed2496136410784928007370c6e5804723ca1fe443381a703da36fc30281750ab6046c17680031ba2395498041ed8192311c62581ec83bb126402391cc83874dac7b141b7a18607e40db4105a34a45fa064c0c9023e070c08280c90c3a4bbc6658e3f1d9e07747998e6704e34dbc94441dd820a38fc13881c383ba04146bc81051d9e38fc064861d0bce399c27c83190f1a3b22082c0c9023e032430e827f020a392cadd85e71c49041613f81051c9636bc064861d0bce026c13c82f11c6e070c2cb8e5284ff041413f803f019218742f3817d244e1fac79b8f35014e4f448f284871ce109fe0828271814e032430e85e727a206e402e814704e209fc04d827905e2107c09d828915bd09fe02e80a701a24ca2138c61d0bce520c09382711b9e03ac6d9410583ba0a1c0128105019218742f382cf1c4a478413f42cf9a8e56ec69f4287820a03246a2942f1b5d041608281dd823e0322082c1dd019218742f3810504fe362cadd8d5484ff032430e85e70f1a09f677395bb1cd90416064861d0bce09f40828d2684fb0324167878d1b95077606480470932009c30e80a70bce4f440ee817d23bd0776053861d0bce4f4491f87f9101e077416781231aaa13cc18c41dd9b9e48d46d940c9852a0322074d2d91bc103260748e3f01d2032401f81dd0493468c76741dd819203a400f8dc31d9e188413281a72852119c3fe94452a0a206476b81dd1d1103a60748e4f04fa03a4064803f04fe09246e9427f84fa03a4064822b244a52bc73a427d81d2393c07480c904fe09f477d8f330f2109fe010827f2a0a511474e8efb0f463c2213fc46704ca3bea13ec0e91ba509ae0688cbc849347ec115c4672b7107864018e5881d30a54074416796723be2074c22b01d2392cadd879681d30324115816701d22ce4155808f00ba029c06881e11df251c477341e1804217f49a941678456032401f81e102ce092432e8ef884933a8c23791fa82cf00fc02e80a71d320dec09d817d2056119cab287eb0fe251142518f371e6a206477f855b23d2077c738840902ce063409341e1819208ac090c03f234503a601093530fde3f843f588711e6e094c01f808b09320a1c91f92c904fe09f40908021084a0274438825308d616f48db92f104d603a410881e0845703243268b390d8a36bc3bf8e4d0556391c23a94450db24ea4729841f049239f471b868304551dfe06486c51b5e11ac0108e4b034e2e4ca6f924a8d8b03243268b390d8a3be459c802104ca1e8c23394451e091b16064864d0efe1e7c155805d028e1e9c7738475027651149d486c50d063bfa3d3c0210dba09943d18467288a3bba3cfcb39055601746e880a71b960344a38477f819219343bf879d27523adc47c82b11ce11dfe6e7879f0efd1e8e09d81a7285247b40ee479f88d6126401080d5262606ac08d87f91ade4e1a326c0c90f461e9c3268e991b763a4c01080a7285209943fc846f101e3a6c91a8e590316059a326c79f2282127401080a71b9604ec0d3942904ca1fe4233846f101e128c6e892350ab636cc326816f02cd1eb606a817116b91e8e06487a30f4f38bc8a08dae8f471e8c3ce8e988f471e743cfd35f1b9d1e76235802104c91e6e2338799aafa40aa3aacd811a8a011c1c8d1a31b15032614a80c90eaa36040648d45008e03246c591e50ff2203c91a877c863303540b8819d06310326953875501920e447648e3f0046478421cc2b11ccd0e467448dc30fd2032c0539375032a1d349e8839081931d5406484391c8e00948f08797856238923cac37b0f27119ca2f44398eaa032421c8793052a3b9a3c9d5bb056239b221cc0c9004a478421c8791856239d221cc02523c205f48f184390ec60ac47394439a0561fac79b923f014e0ac49e840c98eaa032421c80a70f22032c3f49375032a3894717874d27820e460dc83908f2336bc21cc027014e10e406587e92b364dd40ca874d03724f441c88e591d323a4c74d923508d2204443493011d390e461c887378ab612a221cc629056205ec0a584f31b961cdc91f87f9101e450c6d940c9819e517ca358cbd08ce03246d780271ba637446e7857d0872219479a92350eff0ac46d94779834e52e23aad2a70eaa1de46bc8d8f1ac635143bf82951b151dfe6e087eb1e6a46bc3bec2b11aa91de6016862902960fca3bac55d0c091d563aa86dd1a4d1d563b784e889e3426c2f3436ba3ea0dac03744478b220efc9a5442fa152179a14fd12d2b1d07de8a091a72816016e31480350bee098483d88e920ce0a7c394815f09e20ebc82d81f712a611442c885a32252016c21784b3096e111a2a6c5b708ea117c33492e90a9906160c781848e9b032c65e4271813609c22fec7eb1e6e50a22fcc685151117ae3be91d08bcf1404091456583f619222abc54323e5151630e8545024511663aa8df8885b029c0dc802b08f237fc23b83ed288a4f2420f8289085a2e7c22c81a70e6e060475b445997062e242f58b86885b2d5c5aa8b4f161a17ac5cd43bb8c3a033c5d481fb09510bc63a985670a4a1dfc934409b8c3a048c28885170952026c94a427184e24a42167c61d02461fa4065851109510b360418ad10ef2) (ReplayFast.packedGroup 6 0x8c1c58ce319be18e413c438b8ac213ec822817d0046011c8f08fd118ae1fe43f68097049e0e2c0d18cff0c9639d40c680168717399c7698e171d5509fe11b80f302fa09fc776852b09561fac1c8427f84fe08dc0118eed1dfa3c2c02391e1071639dc12787451d7909fe11b80f31dda05f4023827f07221fac77e84ab8ac24b7466043918046183c04b824f1dfa0e4478385ff1d790e460d18ee084ff1de48f691e4846f09fc11b8ea101e6008c74f8e931d12478472c856109f64114653908b002e3a740c68582846f03cc749827f194e3a7c74495dd1d3648bc11b8d6284ff3a4c02391a31d3103ce079827f1d2609fc079804723463a64218810520561fac079827f1e6e48fc0cc802323c213ec2b08d5b273615542338e59025a5114967427fa0561fac4388431020a09fc023902723460e44a3b84691ab63bf21c8c0470721124e2378de084ff40ac3f58f370862039c24985c909323b9c13f9429234649546c0803d04f6033c86094b30df1126621885dc8927029c0558ee908ce51b46c095b928523b9a1c8c0a70156119cadc839128da3be2079c431020a03cc24c849304f6447c78344998932094c8848431020a03cc77e84990456356a24cc431020a03cc776449381e640ac3f58f370862041479e8eec81e70aac81587eb1e6e44cc7e888530c6e03cc12984931dd503ce81587eb1e6e48f431b88531fa244cc15587f3106a124c77582830cee542c07944938862041405380e70926068c73744938c464dbc37083f7005a360a243c0a71b0239b4016936f07ed11e633a910a88bf127c90c9024853305f40118298887300ec222441ba9d62b242018fe7256a106a167c0031da60b3c76a442d88de3c02204c3731d750fbe84c9401093e3bf21e2d5b91df10e4e30b86731a710c662388e9285e319c434642ed9d9e3b5c7648bfd1da10b3e7448ccd1992195214ac3750e690a1e0278d9084373c0474d8cf919ea19520f7c0a70bad07b633b86731acd06de12792ea830b09ec29b416d861a00e41ba94c32996097c2cd85a30b220dc422886b7225a339a0b3cfe1100e48da0afd16b0b4200ec2ff82630dea00dc365805107dd03e60278d8f007e000c856958b0ab605b40f78e4e80b70a44aaa80f92095013e02d804f014e000c01d91a7254e023c0688185281618a415894bf036e4f440af8167185e114467d821314fd0616a0892e482cf13fc27e9129165642bc28a93c514c9057e27f84fd00060fa46548e5916561454354404f8006469ca23847d281618a4a5f804f09fe511438c405b82ce000c8d3940b254e029c0af86dd00b5057e3148003297e029c15893d1007606dc8d3816702be502c9538dd101a21a04544415fa54e18a40018dbb1ac623a40c290671c5e057c45f8e5882cf000ca2385e50b22565c6258c47077d056e2658444823735143cc8d80819305cc85940038192000ca3281050236370c76781a7093a000c05382b11cce05cc27c8f99078a1fac0ad8e892a4a3b5ca2290fb08ee03420adc0c90c3a04140018c93290635e475594f907ba0934a488ed681930a540828ecf093a069c08d8dc3019235e48598173087103260828ed30236370c767800301920ac4733821b0c15041614a810502b6023c0b380030192029c15881b9038618740f6828705da1fac1558f3701a20b3c25384a90d52144468842ed8006059c08280c90562070c30e81ed02b60a1c3f58f37059e56ec77c8d8b08de05cc2f58e98859f39c4a148d5483db11d4a22878e83873becadd8e7482b7029c064816705624f440018477288a056c15581c3159e128c2ad8105011e0a1c21682890fe205bc83141c382ce041477d95bb0f21056e0018167020a056c6498e992b76495c72c415b800611dca2f8e9c820b03240828167059e070c0c282ed0556029c6e98dd101a206a40ad84a91b66375c2a2819d0bf1070e0b38105019205940f68031027e3a74654861d0fc2070a0f6c16703da0412176c00308ee37fc3778dd30aae128a082c2cf02ce032408282ed05e257146c78efb1e020084109846f17250bc66938dcf1ba2008438791b885db000c23b86ef1ba6128c2ad8dcf034e000c92b8acf1b6618146df410582ce03240828dbb2b8a3a72082c00302ce0bb416780c90062374c6938dcf1ba20084a14870f0ff2219c08242ed8dde324c6dd42cf82ce000c23a95b9000611d489f93cb001a11e406486d9096212dc7c591f30322374a0b3c295059e009417693530fd63cdc155808f0006029c31482f10632059ca1495bb0ef90c6600180c900560fca178c479279616dc23a955725de034402b845f0cd23d1425595430f7a088430842ed8c52052c16792a71d3256ec1588e58859f03240c282ce82cf059c6c542cf85da0b3c1558003014e349c0688b3928e23742176c2cf00061bbc1768db300061bbc0ce847701921dbc10d94451b9e36fc3ba8dd685db000c8dd80c8859f032495381851b7509e60d18eea80070a5413c8003056209fc05393d1247e1ff440c87f90fda03241438ed3199e3b3c73381730726093428794911d560f7476b4287a64e489c55f8e7519320604126850f1cbd09e605382b127a2000c13c827f84fa3b2213cd23f0ff21fb40bd84f304fe399c6e0827884ff48fc3fc880f23c205cc9dd4279a54e39620f6c11f1ba5000e14a811b0006)) (q (ReplayFast.packedGroup 6 0x3324a0e40df9c9e41cc76940c9809a069c07382830ca6037c064867b080e4b52073c653009a093c064c0a70191037e593835281932c9c0908e3e8117447c49b8019040a0aa202bc0e700ae362c617804d1a8a029c0458d792b761d0c6aa408b809a3514857902d2b1615e4233878b1b1a022c8ec8d8e81174e3443988bb008e01346a2808b221a21f49fc827b09f2093412a8d55048e35c202bc0e70ca6032406f80f300ae03e4857857902363becac5861724c219cc77c411b807e576482340f9807e3b3c82387eb1e6e0fbc8bb8199209e399a02bc0f301ce032406f805719e633c47678efb04aa331475b405781ce032407980df00ae562c816959108ce046c7808eeb0b5203e208dc01d007e315c39782551582532c662820d19f64544672405781be007401f80a71da6333c6658c5704aa3a24560830d2996064c111858b006e0fb4106821d044e3b44a1e9151067a070476480d900ae04d2079c59501ce032406f8653014e03cc768811b1d122cf412781218ac63aaa08dc0f30192039c6658ccf01be194c13686bf155a097412c82ec81f3069c0ee40f381ce194c05382f081bf013471f804d1c96194c04580df1c9e185ca0583c91c9a391c23686731faa16a4298853b03b9037e02680df1c5e31fc1a440df809a007401f8c571c9e0a0c24f876d049e17fc71b40c981ce127c02680a701be392c0798e9901f2330c1bd8ee708ce56f473893d1019103e606f80e701e63a64679804d1c96127c053826f1d6e06048598199209e4f42079c04d1c96007401f849f0ca6029c1558c5705063bec3b68623049e3adc98685472995037e00e803f01ce127c02680df2266315c14187f90eda1fb4127922701e6393c71b936f278903ce07380df093e0a0c3b6824f003a00fc62b82ab0ca6029c31b80f3241e10249b78cb90e8503ce0538c971cbe326473a803716962fb431940df834e039c24f804d216603cc71780df030238da06fc0a701be4f12079c0e7093e42cc0c08ac101f21604126850f01e503e6053833b16e256ec64c40f38ca60fbc3fc8867093e42cc0b78165014e03e4661837b08ce11bc07981c31dd656145b840f3884a00fc0538617249a181c07940f982ca3a747b7858b1d3503ce2c58e7281cf013407380f31ca23bf424e80f91d7a046c0c090b2823706640d5904f1ced03e607380f301f23b5477e811b2b7639da08dc0e701e601341118e5081f3039c0798d051a0e3bf40268e5101f23c1c08d8e770c12331475e411b809a394405382a281f301348ec8e5081e7000c027801d009a01ac77d8e4f01f240b49538f0108ce46e474e40e7850e363c6c8806b8712000a026c17d00d612740d390b300d614ac09080f301ce01340538d791b2240acadd87eb0fe2355479b881910a6358c280811b28a620e2035c12101ce029c0358d791b16086c6b18237053308ac1bd423781ce01ac6c594650099086e079812101ce01ac6bc902b1b1636446168c29009a18dc0008d550cb2363a035c23700d60a6409080f320560b3c3f78fe10926086c7814299846e00fc15e829880d708dc090804d00d61af411b803f057b47ec233846f078901ae155803f01e6039c053902b0fd61fbc79b8f351fc247a46f08467288a0af40b284932aba3c0c7808e73068601ac56042bda0561fac79b80f3007e3cd48f481211daa3b4c7338ed708be0d0c13d94b315810a6609080f31daa455422f427f8de20af211bc04d08ea03cc073808f014e40ac3f58f37046e03449aa8efd22663a6211bc04d08ea128c079813b007e008c81587ef1fc2018410687f110321fac79b804d08ea05f42ad8237049a09fc0ef8585204909fe24f827e846f156c09d817d29f21fc440c81df01e6013423a823704ff56e477e4237880605f4a7c87eb1e6e127c812827b027600fc01187ef1fc21a440304121846e0a64090827e853308dc079804d035317241e44121824206a211bc04d08e256e20d4c04d01e6039c615868a8237039c615817d014e362c7cc94451aaa364c03583dd024d03ce04780e7009a000c23880a7254e0e9a073c04d0ede13a4026409988c24df2040d36500050136073823701e606a4329811b06ae0a6401e80470f163b9c6c081a7019e511c017804d013202048148ee908922a0c54385d915150a6614c8357023606a407982370556039c560838b0686468c3aa8eff019e1bf21c5c23706ae046c07991a31b160e7c77d429981e60a64053823705560fa403542998352127c14c811b234639c21abc03f023606a407991a31dce48bc13fd40b1df1046e115811a84cb3c049178eea82374ce407982370b62158427d80e72b72119c08d4249897e10e20d4c0f30046092413284fb0ac209fc8f081a91b2208ac07441a98ac213ec02795b908ce03a46c781a91aa909fe27d8eed009e570c7754265849208dc0be92a704ca3bc46c3849d034e42ca132d2a7008e468c77e424981e64d9411b40f384fe08dc0798249019e008c8f080471cce14048d18ecf0ac21e6c9aa424981e635e413f80f3004609242338de104ca1f8c6608ece849309fc02380f32b72092213fc0f31d9109e67768ce319be18e4775423788ba08dc02780231dd647843c8423784f209fc11b838b05060d5a1c5c2830046039c7738ce319be214c31c87f91dd6203c91a845f090d09e611b827f01e6) (q (ReplayFast.packedGroup 6 0x3ac8338191031603a2075d597000101ae03580dfa82e0002053d40b014101ae00094af000201ac001804f024e032c0538e770f5a3642053c001024e032c0a381a7014e14ac0dc811b00d6000c9d480eb0cee0a0c57180df02763552075ce591d0a03ac6b141279f2a000208dd35f0001037e06a85ec8003000c0278001014e07ac6ea406b800236bc035935f2752037c086c0031c7e02847178e370b92011206fc0030c5e502c05080de80d7000c0278e50800701ac00191c704ee00cc9af80a7275249cc04d83f681d3364475e8e511cee23e474f400380d64d7c05380e902363a7467f8d011b1e3bac9d48ebb080e000c783838f050644cc23a87ff288a20d4784867d021a0b1c77d820d029604fc27d856110421384a6e85990411000e0198003088e116a090c6ab0c56454a08dd59700d503a6035959701d21134035935f014e3a746c7846d1ebe3c1c0fb800281d3363c226806b02423c04a05931109f61584074811a82433bec780940b00d63b4c3ce811ba82e393a035c00100d6374a086c7fd112e1ffc466849f0eca15740d38489221501ae00080a703d601ac6ea41058d621a742c78db681f31d942ae8bca81eb15441fd908081e704ec07a40e7904202642a940c99cce396472f8e6d1cea451c02240af8d5a141404c894b0aa5026628287210245022e7278f0704ca363a040ce4d0276363202bd35f1d3d013633e94a88097188c22c40478c2e11e2002d3ff04ee3e5c8e380330c4641e47f5825b075e0b4c82d4001800200140d180568003001402b80a70002012c74e8561008e3b4c96e837a808f012c0028d8f007e015c2b0804d1c9e011c81695910d1e562c2338eeb1cea3c049d985a48097012c02386170002001402b8081215e133c2bc920d1c7a1bec396816f1582095431f4081800a015c0258001008e127c0538081033a05cc8598d630e8235e41bd93270dfe119c3f98193288a230409391b31b2502060258001000a015c045816501021dec6aa408b99961dec7334081800a015c025800102ca1d640258001008e127c0028057014e42cc0cc904f05323962025c00500ae13ec0238653009a15848228c7b1a8a00740258e3f002e1a2c0b78e47012212ac3f5404b80020134717800500ae029c14c4001808e127c002804d0506012c129876d1a8a012c02388b90af242bc023849f0506094c3b682ab000a35e40008dc080b7025479892da809700146c7804b00b6011c89987f90fda001402b958b19fe3b4c3ac922680b70134727404b809a393c023800500ae012c02d864b167a3c0202dc6fb099e3b4a025c04722661fe443387ed000a015c27d8561085a4d42000c047000a30a461680011ac5011e0028057008e016c0254059ab220a12025c0a7011e0014068808a808f0204776800500ae011c3958f02808f029c0478005013203440408eed1a0e01347288d05008e015c02c82d100963b54237803704da0a340b7814b061e38f2025c47100950166053808f000a026406885c901023bb4683804d1ca2341402380570e3a039c33f958f08e2016426984a30a86082204cc005011732f402b408582de38f2040c047003a478473b8d07009a39440538742809700e40ad858c808f3644002c0050556297402680470102033c7288d070515011e0258005019e011c1558a5d010a11f4045408580960014067804705562974042808b999e0a2a042c5e5021a0012025c04d008e38fc0178005019e194ca23846308fa1794114940b010a39349db83a0808f0094002804702a2012c8f0808b093209f2025d46d0009011e002946d0096026402380af23ca03243f5887128ee39cc1178ef881930264023804b015e3cf413d8005019e2afc126822905c502be3fc87fb0fda21d4913947703020c02025c04b086200141558a5d015d012e00280990ca601340538e25019256940258e4c81930134002917d26de15e4a368e370732393204cc08b000a33941558a5d009a391c067828a8117324c002c0050116026472c80f92b763a6204cc2bb0191022e079802b019200142188105014e026408d8e7701b6022a08dc0050862041404c80f92b763bf207cc0050862041407980f90191026600280f3019210c408280a70132001431b802b019210c408280a7011650dc06d8e73298a39b2079c0c9000a10c408281ee819303cc00280c9004a10c40828d07014e046c77691e10e8639da08dc47700560482064c0f300560014064873b02350486adc83f2823700147498ca9004a029c8f087431cb103260128431020a032408d8279008e0abc7e8864b0ff621d4a65947704623c0208dc0c90c6e46ec73a40c98506127c0128431020a094c06482af0b4e4df413c40f3800a009402680df1c9e31f463c86391c5d03266e092cb0d8d001600280c881cf000c76a4005809a039c00280f3164e3b3c0268e3f0ca603e605385630e4503ce02680f308fa511c2f285791172393c67f8d011df6132c09f873481e701340538e3f1992333c6668ed300021d0c3094005809a0014073ce8920e638ba06fce51009e393a002c0050193037c0278003164e032206fc04d1daa41cc72840c9809a037a002c04d0192001412980de800b214c3ff88cd106a1fe445d87ed0506069c24e804d01be19dc45c935325b642ec7c186c728ba198c2bc80050d861d9c2b594470b56) (ReplayFast.packedGroup 6 0x594122849b01ea12fc02582710c2e19dc1298dc125e21fcc3f58467119a0024a1393251aaa169caa184b109d6197c1938337030908ae6c88155848a08ac267815500960ac41bb80950fd63cd46c58d55246a3512117c04b1b1508ae25f82451af2055497884670ee2128a0aac03f049a0554829823682ab0934076825320a608ba081c6832935021602580ed007e35a46cb859d1b49012e0af804b1a4d01d612980f4809703b4138804b04a6358a025c0752b7211ec6bc846701ea4bc425f808504e2052c906872d00b6012a052c683206901d6052815f020605546bc8165185640b4238856102960b74adf927d00ea43ea0aac27101da36346b186810afa497c0aa8640820709c407a81031af237043f988c104e236347b9819d8c2a052a081cd8d01ea09c4081860f1a89040e6178c2b0fe6230407a82710d0202942b0814b05ba1a8a07ac0ed1ac502960768d631b2209c46c680a506ee3ef46bc856109f641146158016814b09c433b80a501ea1fcc46082710c2e18f439685612a3d03d6138860f1b8202546bc816f182615843a2819d222603d487b40a58ac208ac13880a5241a38f4396816f00b602546cf87f302961a0446094d6814b12fc9788d79094611c4267886d099a09c4076869b09be0c841968c3518721c2c11c871504ad01d6052905705ae040c156812d016201d40cb4267818e41b4038829b095202eca03854b165903b601f8d8f07ba362c0b280c700e24d6c1ee8267164a504407685930b8a0c6a076c0c70952504415583e900e229cc9ad829b208203b405d800d165e501c96f844a84cf057c1338164808f1d9424d80c700aa3cb494f9471033209ec17688c9008d0f760b283c9818e32f2035c765091a01aa1e2c14b0c8a1c921e1c1531ed10e862b3875305e109160af8d26820f0a943148107048909c601f8d8e84cf349c43c8d7882bf41c40b2404b8c52364201fc6230096099c01f8244809730bc6159288807f05946178c2b02be099c31181231af200fc39492c6807f00fc693804b1b2609c46aa8165051e358c31181230742140c2ce8d8a874330bc615936b056d09c66178c2b04e10e7e370850b22390e66012801d1af10e46129956720690e2e73e8646868f0fac3ea41f3868e07ca1c4c38915ce1284526438987122bac3d58ae887130e2457693db15d21ec457243898f4a2ba21c2c13b1ca50dbe2bc935686af489c87290e686a70a9431490951f82092a1a4c5c30cdd087602a8f2d264a52ec098844e82ff0a94a6382c282eb0c7c10e80c102ea34fc0bf935d1aa105d618f821d018205c40ba935d1a85087610e817103390c7e1bb8d1f02e2347218dcd8d1b2636445fe8d808603085c5cc42f19ab2093455f95230fde1244434831b0c910bb629f854109e6135c1b78d1085c71d9433a8ac8802f494c00b920d02de09da16bc50703624152169c2a5205e02ec02890c325a206ea0e5c781036a072a168c567288a119ca9142cfa81207ba165c47b03810b1e23880550076105c86f42bd87fe01ba134d28b0f0e072e1ff80ba807f00fc002c005238d026e09d81ca800b026c0ec935f0009096e5bd90ec806711bc0c8400584d2194c0028b6320ce00cc12d400585ae194c00242b398b23dba018d59702ca00c4acb93a9014e070c33b8251282e051c000826115e10aa645d886729c2055421b4031ab2a00c406684b5071e11fc65e82a8855f19cc33a818a8553185c0e081ef03ba03a41238425092e122a14cc0410042101c3f38064851b53548c3428ba7ae503c9064287991605ec87985990a5d0a1629183c30a410a0e129903c84fb301c278427982fa1042085c28f00e2446c08586cf017501d601c807484ef1cb402d426f8d060e12000c00105650996000831e84b300048584255800255b2123c0011bdd08de0008d3a84630004701422f800234d2113c0011bd508760008d32843700046f64209800237ca102c0011be107de0008df683df000470341eb8002316a0f0c0011b5107760008de483b3000470841c3800237ea0e0c0011c0106ae0008e08834f000470a419d800234c20c8c0011c19062e0008e1882cb000469b415b800231820a7c00118c904d60008c62824f000462f411b80023172007c69f001e0c4c07240e186760384104410d8312156453740f38eca126c2ae889481d7007c07940e98002382a02dc25300b5032e05080cb0945039e0008e0e81bf000470940cb8cfa00042b38e128143028405340c986b63ef2053c0011be902866548a5d005a050a035c6530a56157429e4057805a0124835827b018a19dc04a93770fe60834460807d1e9215e40fa842903b20522027c0c10951011619e82cb126500fe0608f968053039c0914003879647fa000c0570556013c00093a9014201ac001862f014e00fc01480cb26ea1bbc2409455049a03249aa8137029e3ada01fc001009e029c02b82ab2752037c0868283000619dc022803f003e44cc09d87f90ffe1fec03488351fc242ec030820d295e397c06a86c0808b015c000804f014217249d480031ae201146bc4057809e0004050806b02363a642b080e9282e015a074c0cb2491015e000804f0236029c0358e99000652bc72c8e2f1d12358c0f092250b4a12fc21984670ff24834a2288bb0e5a5524750404f8002000c02780570006013c00082ab2752))))) (q (q (q (ReplayFast.packedGroup 6 0x516c136822916d106fe074846907c60934556825d17f90616155825882ef0dec649825482eb13ec0bd80ab02ea11f4adc4175838205d40f0874d09f605ec055417582ea006c3b18175003607740bb876f04a905de0d1817d23a206442be80e682eb158427d805d015656e4233952b0fca00040ee802500c600f43fb817d205647440f787ef0af24f2c43481911ede0d5c073917f014d0596004915a82c72bf42e98b0082bf01bc1ef415582e60604113410d8d621a7426a40c9967e032423a827e8193006c0ec80ab01d206440e0846f0742037c33c80c90b2601aa064c7650cf2106a055c0ab0b920764064838f03c1032606481a301cd03262b084fb208a02ac0ec801b0192043415583e902821a2c0f741418ce6185c86b846d24c621cc0ee88bb099e441a086c0c90036023c05580d1094e11c407ac2cf014d0326055801b038211bc32e9419014d02ae05580ada8160642055c1d9019202ac01881e12b72119c05480ac815706442b084a308ce15841ce81e109f6411405586ed046103260ec80c9071e09aa076c61707210326053801b03b20324073803103c20074068861704a619dc81a872d0ac213ec9aa84672a460b2a064c00504d502b616581908037006c0b240958d061302042d43f031a1d2c05680e324363eaa025cebf2a4a3ada01fc629054a469c8258163218a40040068053088a112c96f866a80370504086801b009603b401f815f010a156c2b385930512107c04a80c91a5634846968d2f1a4616ec33b87650f6503262b380951af203b401f8399019235dc6d18d6b1b4e1674341871b1aaa18542f340c981da00fc0648d691d0a3a8430b86750e350326076828902aa00fc3258abf0fe6230441a80c9009a3692064c6771e922efc16482c508660ad204ac04b01da00fc0af8d291b2e359475b8d991dfe0e6430b86770e3502160a0808502aa1484396852302de09140768d911ac600fc02d8d8e810b0504086801b02be13cc2808d55010a02540648d270282043400d8d79007e0e640b9864b012e1fac6c88425007e540430b8d8e819302346bc842501da00fc0af8d211ad23a146b5839902e6185c24d91a90a7102560468d79009603b401f815f1a52365c6b28d99073205cc325809701921fac6ca94ef288a11d46c140858a0235540a0810d003635e404280f502ea35540af80951a4d05d602580ed02be34a46b28eb71dfe36640b9873300b5050608682a505620b0a086c04b030a159c1a9810d003635e40aa804b037e50fc0ba8d5502ee05046c54177809605dc6cc41bf9b221cb4086804b01da00fc0af81bf1a52365c6b28d4702fa016a0dfc75d030a1474086801b1af206fc6aa82eb01c630bc13e41bf82a205d40a04185821a006c6bc815502be0614294927d0a461cb43ab85e709e606fc0f6822b1aaa0c7c0a0422b82aa49f42f380ed007e057c6d18d6b1a9a35741418d2c83db414c1da9068837f057c215804b01da00fc6948d971aca351c6ab8d9b02fa094c341875120620da430b90691b3106160258d8b031a35540b7801b1af204340a094c702ef03b401f815f1b4634b46b582831a990506212803f02be05dc69581411a3905de27c81a1007e05dc30b88131a9505de21295012b4d0436122801b1af2055403a82231aaa012c0768d631b1602562ce8d92810b00fc0af80851a5501d62b39304803700fc6c7801b02aa091403a8095021a44ac2bc8d5501ea4b4c3f988c11e9243c46c8416d89fa433c85c4095812a04360bb8d44812b03b40c9816c803705dc0aa804b02be0ac428090a1021a06140df80950456006c6088c0f03da3472115c50102aa012c0768c1d194e35040f6d12b2b1e036c82790eb0786486c25e409582aa49e4609943f05d63054328401b8bce18542808155009607b446187f526a6025400d816f030221b4638934b08960c442938c2123320f0a0f6d19f0c750436280815501da00fc0af8d2b1ad2352c18a8665205a304c12784070302128408641bf82aa03b439781ed04a60d6c60e81be83db0554076815f182234840df85ba82ef05dc0af827100ea349a0bbc03f02ee363a0dfd43f0ca20baa0bbc15502ee0ac42f38615048a05f40c2919f11ed061607681851ad607b433a847b0869061633b86830d02369c6cf8567215905de122808924ba1fcc3f588c11e6a05dc11581bf030a05540768d5d1a9e53bc7a4836f1aa508ae0aa804b01da35946cc919f1e91061606a8f35011254340aa804b01da35946cc94ef1e920dbc6c1417782fa05ec2798d55209a44920aac24501ea12fc0bb8d7904e2094c9788177030a09c41228399011203d40aa93530fd608bc6a28c2b185e364426884c9045653ba117c22f048a05dc1cc80f504e24d4c3f58f35046e48d46aa422b89e608aa11bc04b1b1605546c88501048a05f40bb839901ea09c49a987f110321fcc44c8835118235e425f864104a60614226867725b61cb4168955b0eca10342ae945d05921ed418e81de82ef00fc6c7817702aa185c6c8417782aa364401f8d8f01ea091412982ad098e13342678185084e30ac6178d4502ee08da156c4c7099a133c0c28245011203d40aa804b007e365c6188c331b32351c129909b2342497427985708457426c09141859b02012c6c5822b030a35e423881550096059499295430d1508de2788d54830b) (ReplayFast.packedGroup 6 0x179c639919d2909049e6758c4d19b2409c644411f8b96177c582411b8002031c14b81af017503d68ae800081d312d462540e79b660afc1fc8dba81bf0f2400040d1997a000463d8c7f018a0304063801b1b5e38bc0a580cf0c2a39340688e470346393c12992451c7e11c408482c681a30004062801b018e38bc0678e4d042603046d7801d22a25024728811f1c9d033eadc80010ac213ec0608daf018a006c233847b08ea38fc723952b0fca21cc7a5820d000605e488990031ca1000e9e291d1289615e425f920d1c7a000c0cb40cda3160002065ceeb1dd21a0474940c98dbe19dc08e40ab800200b49b040a7800201541cf9426814300040d880c72261026e27d8561208a1d5c3a584e10051020e838800080f3158427d87250ee61d5c014403382fe0002018d32f0b790016878800180621654041843100661134018800503c2000404d846709060e8406780a10002020c018800503c2026c23383a109420bc49eb875f00661134218848300f2029c15880ab23a215e41c085170251029e0008083006200140f0809b08ce0e84019844d0862120c06784a105e21d7c20f93d70e8e01e406f83e10b26558c7d884fb091e0c0204dc08300661134a22819108d2026c0ec80df0b5219e45f08f870b7e4dec34e87050bd1026e0198083032211a4018800503c2187425185e716de02ac8e885790ac900062538cbd0066113404184310906000405385fb21f6032406f81b90062064404d80e927a20eec0ec8aad0eca19e45c540c9997a43ec0418431006209b404d40ab806200140aa81e0814f12a43308030810700c400091d9038100ce019819103de00c4041861d0a9a47ca050c031000a07840fb82bb0346032a019c033000202840e040338b9210c4053846700660954a2295b90036324c04d40a7810600c430e92ef0bce00140f0812703de091c0b991d10af20a32050d59103dd020e0188005000207bc06495910106017405580d121f6026e018800503c2070405380e901be0aec07a4083800200c435c801a80b3094c2ea4031800200c4a0b81e080630004018958b0322133c83980e70136020c02c80aa81070004ac58191099e026c0748083254e0762041c0012b160644839801b2b2207bc09a81270726037c2b381408063039c0e0803103c2020c05080cd0236064405386810afa094c15894190606497c1238467097e1cb4a22920d01be1674074411b819a039c0e0803103c2020c05080a70ec61d3c07482b101be03d62ce8246819b039c0ec8617038200c40f080830142029c1298425000237043f987eb11823db40c88763054603a4a80824681431e4c054408381ce070401881e10002006c04180a701521c7453a8467006607bcadc95bd288a03a49e882470372037c99381730fe220641ca81c3032608cc588867503b1020e00d80e7038200c40f08425026a000483287eb01060764055861701d254043a182468107070400d80e70062078483287ef10d23dbc0c88253055604d40938001074e11d40f785bd006e083414340318062076404180a08197069c0c5859d041102b623b801a8137000401c85e5269603d400d4083831e000203dc3130ec100d616680830eee07440e98ade803f0a4439f90608003026c000801f215a11ec093813502360894221401f80f607bc00f809b015a511c00d8001019601040ee811b23f64ccc0f0401f83ba01ec0f7809b032202b4a23807b0036007c251846724c6078200fc09b288e006c0ba8001006a4ccc2fb81dd003e3e8409a851e803f0514066801f014d051625f81eb035610bc406821a803f007c25f90b70fca01a40a28135101a10bc1234145803e12fc0a7842f28260812056c07b015a05d400085670c520daa08dc127026a2cba056c0010c52026c00084a308fa01ec22085f7087a4bbc8d084fd09fe2caa03dc09b08e2437c2c8803b269600043788127077d000604d8175015a06a404d80ad167e026c000940b1e01000604d940b02ea0764056809b00f6006c000814708e251140d3818b055e176a056c11b0036076405681ef245e077208dc1dd03b2026c05685c9071e0784a2385790bca131c23e811b164e039a08dc135024e185c3398183052a070a056c0ad0135032e2368190819300140f08c930191028613082b105b1026e0ee81c102ea02840a3809b03b2006c09d802701d200c40f0817d204e07bc04887eb0fde3cd44349235048e1404a2980e71ede064423a944501be164c1a187650386063456e4031800a00c4073409b8142006c09d814702ea03a415881b927a2091c27c817115a2204c0f0819503864d7c04d80a6814307040ba80a101d2032c073814503c21e5408d4145804e4dd4377959b048e064412a92350afa303208dc0a704a640f41588246819703a4002861d03c2179c9e89203048d02860bb85d702ee07040c280a12b360782050c17702ea07040c284810142172402e8425011205f491387f30fd620d444c815b0236076407380e90196185c19f825300b6126c40e88f70d8613d42bd887f104a1d3c06f840d28ba15743b282c9028a1ed20c2c18503c205f40df847701420764073819104a63ef20dfc17d01ce06448f181ee830b0e3c0ec417780ba51b40bb81e1071e09920bbc0cf28da01740e0817502fa05dc64981ef030a43ec0ec80df01d203cc12381bf097e)) (q (ReplayFast.packedGroup 6 0x6c8578147070a052486f8155814e3bfc08080e5215a511c00d846708e2019c3f287e30fda21c400b80df0b4e476c00f8ea11b9a3bdc3078e488293007c75080e5215a511c00d81458426005a0a1d0950001050600083fd057a02ea094c11d057e007c31880172812199a08fc0e50951042e19d833503750406877800081cb18a407284a121bd03960008123014e0b4a06fc0df16062c1c2e68afe81bf047c0b140c79732005a055c01f0155030e037909481570c8411c94d8814f1584594800121be11c421f82dd09f60cbc35a8169095202c42aa4081802e007c7778ea12306375a038d053000100be0008ec3005e01240a180c50bca0ca403f80fb0291016e00f8f950036005c6dd8e850302000400f801d1d0a329c36995931d3a3a7c1ad85391f7a1fac74488710d16435c74940578d0219ec78340178002005c8388dd0802f33ec67b801700ae3c0413182350da5015e0008017006e023c02b80710fd6016c79a8f03056241a4a638e7306d22e7c6464071803e000474d92d320ca39cc00d80490699016e000801f0c2e015c74d8253002e00dc67d87f30fd623040048f491ce615e490785010bce06241a69233047e012402981f280af3be4000801f1d36005c8248e7325a61fcc46081730ac213ec129803719ee05ec39e8f031d723d2433b805b097615e4396820d004749040fa4017803e000474d8cfb19ee3934011817d00e23be427d856103463c04129925d0fde201c0bd8f030cee016c00b80570e5a3b4400d920d01da556425f84672826029c73940719c9a01c49028e7280e31404063800119f601c4760802d01863b42038c01f1d36094c726925d0fe623040558f031e9215e43f78071097e179c30a817d19f233d400d808102ce119c86f8ed10202571a055c01f00023a6c1298e4d24ba1fc440c87f3106a01c425f817d19f633dc2178ed125e2119c05594452ab23c1402a80de80e3007c2f386150a0239340be8e9b011233e467a8071005a00ec00d80811da2409c21292271dd21fac3f8881901ca3c04080817b1e0504060008253244e1fc440c87f3106a23043f584250112126c7a4867700b60cfc40e857b0afe1b4427a840704e5039600f85e70c2a3a6ca2d81c91d723c0c203939309360bcc0eb40c782523c02038c0011c9a01c4768852b0186006c04090271dd2031c23391d481bf157413740c782fa489c3f788071fc247448fd80670af2001c106903f0689030e0008e4d02fa33ec67b80c50092427c05581412976119c327821f23a24dc41ac90d080e3000467d8ec1088a4d2c00d838d1dd1011e2f7804700e2000400e90dd28121f9473a8f070fda531ca478eba80e3000400f817f1d3d011e00f846d008202243438e591d3253d474e401f80024574080807100020514063801f0216558430a8eed1cee000400f810b0186006c023801d02e602443f587d901be3bf2038c0010202051415583e9018e01c430b828f01ca339417240e58002031c061801b008e2c9400e815502e6039404887eb10e2435c06f8ef882ab000414780c30036011c00e801f1ce648bc8a88e25041a532c16f410180024d6c0008071008e21e400f8e670002011c061801b003a3b5c0b980910fd6220c06f8ecf02024a9c76a40e58002030c00d8047003a0392038c001283e01c20a2c001018e5042014c56109f600a2038c001028a01c40618ed31df6031c592906d04ce56fc04541458002051403880c300363b4c7758b251e024a9c78390d710ee225c00080c7020243ec78440718002031c87d8f09003e39d40238cbd094e3bec23393270fd61fbc4418fe1020201c414d8f06828b007c73a410189361d942ae94e281cb05cc0b240718002031c02380c3003602e4038803d2575011e00093630002011c336408d8002427408080e480e30004063801f0289011e000935f008e031c65e8dce808f00049af80c700e2007c061852b02aa0154a0893891e5a0f6c09893251e3611d42d3919d21f612a4688855b09e637540008475018e4a7c13d801f0186126c0238dd91b723724339808d084a212a0aad35f1b9600049af8495084e056c27c808d018e068487d84a91bae156c000852b018e007c08581551baa18543b2901882b74d7c00f8db282ab0004063801f051e3d4405d80512946092a0a7c62506910516ac482e701760144105406d80da000209ac3272401046e3c380f58e420c5a074c3c307bd02a6207841501521ea43d08bce815310545e887af17fd028653886e514cd007e000935b0142007c05480010186031c0a08f27028e408c90782e704760ba2054c001028a04d40748b25023602843c280f5018e030c00d84b528e202a477d8f071ba63bac7698765204e298c727818914fa06040e78ebb08262ada054c00114e6119c063814f05c6373c0548ece829f37540548ed4828b000409a8b2501ea3b5c78484b514e654fc6eb40e98002031c0748141800201440d680b681d3000407a811b026a2c940a080c700e2030c00d833d290e34046728ccf08d602a40744141855629e209ac001018e44c409a814102ba0004147936c8283000453985e701ea031c06182151762050488d85e082830004a2790fc826b00040d680a1018e01c4061915f026a29cc254843d087e146c85785e70282004c9388145047e1bd20a2c69302833c3400041358002) (q (ReplayFast.packedGroup 6 0x424a00ac0df0102168400380831ba61a04017801b042615e4a088dcb08da04a46ea82350415001ea05802f0036001c0a28015099e0644a0580170102168400a8a790af2331401c803f029100e65608181035608e412b4015800e00bc00d80df0426062c038802f0036001c06f821302ba00bc00d801501bd001e017801b003a502c01c804700c2063c0be813b20561fbc7f08807000d01860238039005e006c00e80610fde3f847ab807102b9018602380a70072018481581ae80e3502c08f826c80c3011c01c8a79005e006c00e940b0102099c049902b01221644126818502de0694038837524ca38f41368084808f037c01c802f00360074ac8815d1eae029c3f287ed099e29e400d8047198a05349794047803a2b0413392eb035a09348a88071036500e606f808100720184023843d0b4200bca058cff1a020424136808a808f02042d0803900c200bc00d801d023a011c3258d751d76025c20387f30fde1fc441a8fe110320b0486e81d704f63bac0cc81c8808f00e40308081008e159c3ab852109fe13f42d1859119fe340435b4047819600e4030802f003604740a3940b010200ec2d1859126961114075824f008e0794123808521e638ac1d98522808f00ec9a5818d005e006c0238eea81d70e2478440cb80720184017801b023a007471e816f00761114233918100cd00e6075902d08ce133cac88039281600bc00d80810b4204b47fc92f3019605cc0c08dfd28123972065c64b037a010406584bb1d6504b604085910b46133c01c802f09ca0ca419090f306a2048a075d59100720d2cac8821701d604b48168467099e00e4017801b1c7a1bec0b7864b0daa06f210bc4fb068103ae2679591205a020410b8521241a128413540a78b420202030c061005e006c1299409014e391a030c02f003641943f788071fc200740be813b000f019c0308467000e09240754103a0ca3dd408140e781a2392a00fc01f01cd032e00f80ca80030874000426984d20002138c2d30001096e00f825a8397072c000416d82da000201fc03f000109be1a9800084db0b1c000404f809e0002135c5cf00010116022800084cf007c38341a5803e0692132d00b0001081e103800084c71b4400042618616000212ec6cb0001096600f863084ab007c2c3424f803e1142123c01f06e109161ed80008473007c1ad4237803e0a2211ad4c70001041e08380008467007c1b24231803e254a117c01f095908ae87b8000845343140004227803e4022112d0a50001087e52d80008437007c750420bab260002104d4e700010816a1380008407540c0004201a97600020b0c161000107de824800083e751f400041efa64a00020f6d487000107ae817800083c3152400041dd911e00020ecd49300010726800800083874a7c00041c1a6e600020dfc01f202d06e67968000836b41a400041b3803e3a9a05ec0bd000106c600f8ca4816702cc000405380a60002028c051000106be00f8e32835b007c74b41ab803e3a720d4c01f1d31069e00f8e888323007c654418f803e38c20c5c01f1c5d061600f8c6c8307007c72c417f853a00020bbc2a5000105d600f841882cf007c20f4165803e10820b1c2a10001057600f8e92818b031400040498092000205dc0bb000102de05b8000817302e4000415b836a00020aac1ad000102c60588000816b02d400040c18182000202ac0550001053e0be95168293007c74f41298fba435a017c47d005d047e000803b290e11c49d0810881bf502c00b40a7800211c4992801d010215e434080930fe63de4460827b2882400430a854f02450206000940b002e029c0608081288e006c06f8dd5215e36bc91782c71b95037e00f944700360204a058017023e04a48578149029e037c33c867b1d420c64a22414f800242bca058081058e391a06fc001288e42bc0a3811f2816005c040801b0276053c86f8b29058e4f8c7c380de829f511c857814715d10526000944700360204a058017023e04a41638eec8253007c00e846d1e9645443f28e9f0fda50240db8f07056e3af208fc01f2816005c04094470036084c86f8e9f063248bc8578e2e81cb433c00040a7a816007c040944700365044061803b1652005c2d68b99014e3e6c06f80e5215e18c2080c01f1b75039600f8f95288e005c0409411018600ec59485ad1732254c00d902301be42bc15f86df0d0e199a061c0012a2257842e240ab80023fec0d993fc815314a4a4c8522814f0004029820101710206054801f019a029c0728081094611c408f8101215a511c00d895308a2408c01d8b2901860bbc0a480ab0252189c89641298252037c00b40ab865a02aa0a4c00105de128c091866b0cd212cc153838301560d1a061c4a31fe2057431287d5017f144c09140a987ca2ca4053808101ca410c26380a90faa54bc28982da815342bc01d863500022ca41f2808101ca2e3c217817e814f03948568b290846128c21f8b128103000407290ad014e020438683230185020608080e5215a511c00d80bf015205247b0824d0101052685790df01520524a23801b028e0e140aa40bf81ca053a054c0a901ca029c00090c707c102a600080a9014e02fc84a40a981ca02a40a7c471094502a6000815b01ca42b405380a902c6030c1f883f5029e22820b1c01f064a0cc4210415d84060e0a0add283288e) (ReplayFast.packedGroup 6 0x1c7c71e8087061e210c7d64087878a1c7a03fc4a9009b15842b3807f0282013203fc1010ace375c20685611b9e001c6e180c50942013403782bd07fa0fd40e48dcb08d62efc5c186830342374c15d8db2809b050c2b08dcf0ace375c0808dd50b2619f43b2804d00fe031415f805d161101fe6eb8dd50eca040433e8ac8809b159c6eb85611b9e37543b281010cfa164c56485671bae15846e78dd50eca040433e8593081a001c6e180c509420134170816708de11ac0c980171b962de410281ef0b6a01fa00fd46f188e312c6d9801f0a1a159c2b0812302f6375c6e7830f1baa03cc6d7401fab1a01a400b84bf188e312c00f830f0246144c0918c47189615da00fc0071b8611bc6d98daf02e2007a034c0c5015a129a013cdd509f6048c2b080071b8636bc01381791b6604046e9867700d2005c393857d1b96021c25f920d050a1d5c00a83791799021e013843b10d620248f39413026e00b406280ad003501a60038dc31ba605e46d98daf02e2009c0348dcb012e12fc05580c508d60afc0439136815743ec0558028812f15846d78dd300d202bc03c84fb0202311c625920d050a1d5c1db875d0796375c0708243081a0394ab1939d273600b405a82bf00ba2952034c56109f6001c6e1802702f236cc623805508ea080c04b8205018a01a42da9413013612fc29041799bd205e40c68078812f040423a8191012e1034a228dd6832311d4102802f028f097c37b407f806e0c346238c4b02de1b5c1f6405d80ba051a00dc07f003501f603e801a831f08b400d407380e6006a0c3c481003500ae015801a818b031400d402d805a006a024c049003503b633b80ec82bf1e240af418588d60a62025c04b158101e60038078824f07b4093415d86ae011a0abd165008d038619780e082a7001c3b9414da1a6011a06dc2b3008d020606d808080cb01942c9414582e24212082c6a5020904b6284804682533abc01c411f81ee4542086c0f711bd042607b8f56802b190c00a40ffa812011a03fc04900fd01f6024807c81ef084c02340f580aa1192075c0071995037e0038ccc819b001c66740cb800e3322053c0071da9025e0f9801b08ea07bc9e58007057e36bc04b816f02e236cc03c86e2812f231c40b81012796375423a82050b6a16e42d381ef188e312c0eb8199017a09ecace8dcf09c2139c130409386ba0592045c11d057e094c478862080d7011c00b405b8aea48e2023c047007e030401d81ed00aa04040b9818102fa060c56081870315011e01f80c10202011c01c846f23a603340d54047807211bc8e981ab034600e4237814923a215e401d81ed00aa29e40d4825d007e00e491387ef1fc211bc2e48259008e019c10d8593166a01aa01fc03b28e200ec1328cbd0076070c0bf805500ba00fc2809479233a090423286b30972063402d403f8076129c0e1817f00aa08040dc805d007210c401f81bb026a04c411884652b5e142c2e0869d021a1c2c02d825f2b0207c41d783a5076214a42b3815f043500fe0e181b903da015453c813502c100ee01f8f950075021607a82688103004c06c824480cb02640e5403b820201940ae8039007611ac0208081030605cc99383d5289647443f587ef0d923cd44388fe119761fdc038834f02721374677845308ae121437381fd11b222ac4598889109e130c0cf84af02ad020601d82bb0bce185406d818903ee00e401b81ab036206a4040886f0fea088c1334081808211ac0448021084a44dc30d90830fc621c403040658076062a01fc15d018200ec01c802108d6010401f87e510e6018c0328137027a04e4080820d031600e42358a79010207dc827818901b606440d4849508aa169ca6781e0810300e4020846b010215840c181b1035205cc993944b010a4742040c03908d6022c0448041084a020409185230c2a05bca2583d5244e474436487eb00c21374677845711b217440fe8fb4811700e425f944b02e6060a040c4fb0072062c020846b030606a40d88173264e0204a25808580e21faa040c491007247440b78181022a14a44538ac080e33cd436484950fb23234229856d0e2e138a030c6c90082125422a8453103a15ac27b84e2807f00ec0c588670fda00e42358021007e489c55f8181049a2ecc560403f8182040201dc15d0076030401f403b807632f40d4403b80760572023c3a1007100ee01d803f8072409c080403b808200e423591cf0fca203c91a94af030500e600381a6805f11d40e040158ae64a02003c083002a001c0804015805e006c06f821301021684003940b0af2020c6e98681002a079c11881e520463dfc01c8dbf04b6101c1288baf174e52b457787330b5d00e600380831896311c662802f01be001c04180390035005604085a1000e020c6e980df005e006c00a82511b7e532c01cc23500e236bc6ea922f1b95005600a80df0102168400380831ba61a04017801b042600e420184071b7e00ec2508b9703aa07340e98ae917022c840a380b101ed00ee00380831896311c01d802f0036111401f8dcb08da2e4201fc0810b2200ec02a8071053e0c3432b815307a203fc00c4039807211c48168070807300bc00d80df042602042d080070106374c34082c91066224c7f08579295a00546e5804108da473c03385f30bea04f42d386f312020204218843d09422e545cb84c51fca)))) (q (q (ReplayFast.packedGroup 6 0x400d824d0056505c00280530dfe00dc04280810032044c08881e3061201a425280a10ace1464a40818102ce1072034c4bf000e117423381d925e243ec9528ed702ce07fc03b405384be006a026c5010bce08fc11e816b002602e2016c01b000200fc87d804906fe1cdc52c85610282298c0168a55081a014c5308711009a0eb48cd8a5314be1aec1f3404da1f61cdc52c85610282298c0298a610e22000401f801b009200b452a840b081a0dfc5248a51013e03c452b850d009a048a029c053000200fc00d90fb00921cdc52c85610282298c0168a55081a0dfc524800708ba0f1c7aa851914a2297c08a8a5701e2395c72280db17b5014e5248001003643ec024873714b215840a08a63005a29540e28a4b007e102c1bf813502a2014c1da83c70a32294c5288a5720224f9417f40538e6e29642b08a490002006c87d80490282298c0168a55038a292c09a85e7000e50fc02683ad060a0c1c3b5404da1f61cdc52c85610282298c000801b009200b411f83d0805b0dfc04980eb06c20ee41e08a4d14be294453080f72add006e000803f08ba028c00d802d149e192c002404982ce08dc52a402d8036000401f80a308ba001432580488037028c00d802d009329a400081cf03a22a6c54e82250ace024c0b28a8d06c20d5407b8aa109b62a6200dc01b149d00b6002845d000200fc0158253005a047200dc37f000200fc00d82b914aa012487d80ea809300fc15c8a5501ee0d841aa8a5f1fa6294200dc0a3000200fc00d82530009006e5268a490146001422e802b02fa006c715802d861a4b9c37f8080803700ac22e85010e8a0bac1b982232142024c0718c8707a500560028e6705fa3b3a000c001018a12a2008c0b9048a08f40a54001818a01241008561016e004471180530002091409a8567044e006c02480c5016e158410081eb0ace001c0c380c30e1a057c0fd801503f201cc0634011805a012406281eb00a600442f3823d048201340c3920f0a0242842b080b70ace001c034807d1f1a024c1cb406988ba4dc41b18738809b03142534001818a15840568069009a0002029c0c50ace014c008856108ba04342f3823d04824a1c90780c50436012405b81990ab602ac09b8f091ca6001412982788157031402480b7005634340ee802d0155043677f8049018a02dc0f58007048a04d419d810d1dae043c08fcf0b0c2e3c22087c4251cf2394c71c8f0a821b0044015804902c104160928b32803700b400d40b1802e11bc058410183da33747a192f081fb07a48cb40f98d0a0532079c2b1006500960128089084a03b424d921e81df09c40bd40eb844a0592049c225012501be87d806e81cb11ac77540cf81060012027d0650fde21a47b780168057039410f802b09520314251804f000e03ac0028c9702e6033c0ec801702d2057401b928c819f00ac2518467009e001407580e5043e325c0b991d10af212a427d952b0fca031423a8ce1204e3d2c54880ce81cb0c8401584a9018a128c02786a105ea039438592b10c0611d4075800519c2409c98b8c7a81cb00ac07283210d5e0cac17b80ef02ea1d5c0da85e281df00ac072832b05ee06d48b340e586421abc350832b0f061c240b283e11a1500ae0158049005a05a2015c3210656159c0b286a10e12158453c832f05ea0be45998d0b081a057c28e851900562bcc63d402b822a0464599802a80a7014c0bf80b881c31a0c87140b188da3b22055c18f00f9000e0018004812f3d2c775407f8cee3c2a034c0ad03dd013602480c5016e055403484ee804f0df4794939a803f0d7c59940118092031405c40058022007c1588004803f08d4008c0071b8601fc06280210202311c6ea80970022005c33d811f1b96007c6e9810d01b6169c09b82bf01ea00dc39e813325e5007e0038dc300fe03140108dd50022005c08f8dcb012e01346238c4b003e1d7c08282750a4243cc2cf94728023312c04b80110156375c6ea807f018a0134623858b004e0afc02e8dcf0b261d942ae8afa81573754a2284751b96125c04b87451b66001c6e18425188e312c5678dd30c2e162c6d780270916373a04bcdd5000e370c03f80c5004204046238dbf012e375c07080b1002e511405586d308ce11d40a58dd31b96185433b82a9092e22f40c287e510e615e410687f7079e4afc15f85a709ae00dc37f860d03ea043c23940b19b7e01fc06280071b8604b405840e19b7e040412880b18da6374a055c0971bae511423a8dcb08ce373c6ea807f020236fc20380c5009a001c6e18c49188e311462586d31ba619dc0558bc5175a02c45e184ef042e486c0288123047a02f2058c5330a6a2f4c5c38401023502ae01086770c2e22f42bd857f0af20614108820f041a010424d823309de02ac058828101c21f9443987f7079e4afc09c85a70cb61364427860d0d2e1f140df87311805038645d886729c210dc39684bf0a5214841d49074816319dc4db90bb176e2ed4418852d01dd02ae13d80e5216a448204bc78902ce04046df84071baa013405580f9012e373c14583e081571e240268593013213ec01485512ac61e040e4833309da1b4c1c5409780fe1e240b381011baa36fc203804d188e312c07c8dcf09f6052c014822b2736056c09880b1027e088431180870716549a043c087032e00dc00c80fd03e9021e0a580070e4a) (ReplayFast.packedGroup 6 0x12fc71e826f0dbe409ca778e2509f2039a00ccc8500760174206866715aa2b4c12f8166801f0e143fb8eee801b002c0218013002200ac000845d0dfe00dc02d806f0ace09bc0398215001a04bc00c804501b230940f7803b1b821fbc7f088691ede01440b1800f003e045416a92f32336059c3b0815f1a19007e01d8007026e03f4599801f06ce1fdc1d580b101c23bd2007c00100561bfc039805102c6004c00580430022016c01b800d003230940f7803b1b821fbc4348f6f1fc2037406c812f008a0854037856704de164c34c869d02c20b54792813701fa007c1b387010fee003c0748ef480a300dc006801901ba04bc03a80bd0626014408a407380de159c01586ff0016010c0038001097e146428684c909a201cc09180750526015419483350dd600ec0b2815f04a6040203ac037025e006405e810b025501ce02d803700561bfc005804300260044000827b0166006461281ef0076094c6e092f1005a1fcc3ad8f4280df128c02dc03700561bfc005804300260044003800108ba119c250805b007624ec12991b725e215e425f94c3042a0034291927d0a52199400c84fd008a00cc06c806d02c601bc65a87010d3208bca97876080df171c300808c80db01cc05e405b80221284233803700561bfc00580430026117402a81ed08ea04bc00c80450066036406e8c2501ea016c8b181470b82048c11c869d0d5604849788207097e092c0b6852902c62fe43b092a90119002e0218013002200ac22e800b00aa07b4036806f0dfe00dc0978019008a036406e8c2503de03d4250847500b600cc0919163028e170408b8dfd040e512c12584bf02c60b5407e808c80df002c03a81ef02a601ba03ac00108ba04740058043002611d400b8e4f02fa0572037c00108ba047402e806d0016010c0f78ad7184a35d41758e2a80db002c021801300021174233846f03de081400b85b715463c1c784806d00ba393c0a9817d1df6227c3b2811d15b901b601586ff006e071a005c013000211740728001007611740058eeb0002004c010806f0fca042400b400b800200ec021808900260084212845d0b9201b4020806f0fca025c031820d041e04dc08e94cb006e192c55f92f1236e1fbc25f86c90226034c2b7800a80df004c0218001004211743f68867157e40ac126864b1766393a036c45d1dd5014e2da820480a304d40824045866e0ce4192833102fe01b2021c0110182001200ad0a10056001c29186a72471004e00880c1000a03cc00987890056005437f8153005100560038ecf0026000400e803900220304003845d002a010c83281b701220db47208e6a8087004c3f88819008605f40c080071cce38fc1118eaa8087157401c840d000e0004a5c81df1cce06648278620802b05ccabb95248027004406080070002004c02e8621002a010c7a3804515b215842b38efe808b010c0198007002a011427d8ece808b156c021801500261494022875700f23bfa022c001000e00440608f470ab6148c25f845d025253e402987ee8087000400380130c42017400880c10056117428085e70562011485080430ab6148c353923901c656cc175823f02522b4a00ac001000e004c310805d0072117400a850105620114021855b0a4a3b4c13b80a6808b001c0be81811c8a1d1471a40438072001c22e8ad90ace3b8c77280358cee2b6a00ac007002a068473340158022030400980070a5600e422e8ed304a60052009c00708ba3b4c0158001007200440038253208e1fac3f88f351032010c06680131dae159c3ab80750a4a0a4c01a84f3033202d412583691cce05cc0ac403580260dfc000803904a6411c06687f11032010c01586ff09a20a4c091851321e615a401a803904a6000482387eb1e6a00740038ecf0196037c7338ec902e606849a28c8d00aa2c5406b87130452506c05386c300b100d6279803904a6411c3f5808901fe53bc00b80a702ee16ca009c0010072094c82380cd0fe22064021806f006a00e41298001208e1fcc460800d045202f405380450e924b6a006c013001a014490e8b330225011601c82530002411c3f988350fd60224003827b02ee029c33b815729de0b1485d8ead046e2a8c754403580561bfc00884d10526048c289850d21e601dc0b18177016605fc08d804501f600d40b383610f9501de09184ff000202f4125868900a24a8c1918b33006901be01586ff0022066405a806f021601cc149927c80e752f40914043805600e42808223209e42840cc806f0cca0334021406f8ab6159c1de8ebe80d3393c0a78f0880a7201c000801d000e1ba2026ce47207a39b2016d2f10037119ca2240118002006c02e8cbd010208245998359065200ac00885e7241e0a4c1208119001a02e2008c001003601740168cbd010200441048b33065200ac122800d243a045c1498122805b004400d800104122ccc1ac832300ba007c01583cd07ae1bfc1118081048a388c00680bb243a090405f4011805a006c000820916660d64191801f00ba00ac37f82230022388c040800d0176487411e80bf29f500b600d800104122ccc1b383590646017400f8cbd009a00dc711808100de02ec90e823d0476048c289850d070d006e016806900e6006c029820a80e7000409d86df01a203ba034c02d000204ec01f845d0ca6006c06480e721f601949e383848037)) (q (ReplayFast.packedGroup 6 0x2c000816f00260034003823708ba005c002864b244e1fcc41a87ef1fc21fc440c8f09002a0e140c48e791a1a3afc3f5802b00aa00bc23a8f0b023e07bc33b8059001212ec2bc8eff041a021a00ac7f71dde098c017807e8023004c000800b02de005c00292270fe220643f78fe1000608dc003845d00221fdc0ef81d70aba066400a8efb1dd64e6c01781c90132558a00ac01300020034005816f002e001491387f11032000c11b801103be15743f78fe10fee1fcc41a845d0c96008434182631d66006477340118002003422e8017000a192c00e8103041a1a0c00a855b0036013c009800b02de489c3f988c10006004475b826f23663bf2008c45d001a005c002864b00210076000801b009e003400b8005000600ac22e8ebb1a023bec0a58629052618b4783920d0cfa43f43b084bb0db64cba00ac0010036013c009800d001605bc00b8005244e1fc440c845d0c96000c0b3823703b600540cc8efb029613ec2b0902117560e2c11e803703920e6a00dc45d001a005c002864b0006059c009800b000216742ae8015023a062473a40158206017c00a40178006059c11b8001282e030400d8107070a013c0328ab70eca1b7a00ac68301c20952003c0170006001c11b8001001a004c22e846f019e506432580f91e11001e000800d0026002c0b7800708ba06540c9801708de022c0ae8004801b002c006818d0326000401f80c1008e00ec009802102de00ac00280170316060c913802f08ea03543f78053268a201c0d4801528250036000803f0182000c10d80470076004c005816f08ba2b0400281ab002e489c01787f3029223048d94003801a020c009800b02de000422e8005244e05743f780171fc22a8ca2287f70076119c775806704a6083400e8eb30326063402680031dcd007600080130042020c005816f000a489c3f78fe1001a057400b944508ce018c01e87f7154600ec22e8eeb0fe220643f98835080e075c0cc80bd04f642ec33b80f31dd90036000800d0076011c5518016801b004c0418001001605bc00292270fde21a422e801d0312064c006801701ee3dbc75d84bb0066015a006c08300020014009845d001600740c9864b005a12fc0c4816f244e1fbc7f087eb10e21fcc42b813b1546511423391d10af2003473a8eeb19fa3aec04b8041080e083403893171df60bec1d1920c801b51142338aa3001600740c48013010605bc00292270fd6159c00680231dce009400f4023a88a119c041800100262a8c002800b0312159c01084fb01da007e0198eec801b020c0008005001605bc009944508ce47442bd845d003a064c325802d0d9215e42e48189244e1fc440c87eb10e2022409d8139027a159c3c48021084a01042de809d041a083c00684dd19de115c2d386e710c6183445588b1116622bc3818889113a213c48286950abe0f64202876903b605d45e593671e522ef2006c6c910e2000424a8061001a4afa00ec01301060004005816f000a489c3f788690fd621c4044813b084a117408e804f18f2094c7b7802d002e2a8ca22866708ce12548e88061257e15fc2bd800c8027001c00980831b85006e0009417018201740244013800e11747698001003a00e4005800704a641943f587ef1e6a201c0098193031a399c71f923528263b3c25f814b241a18543968757014a3b5a00ac4bf01364832009c0010072001c83280151d56002c00981890fd6094c7338ec900363b5c2b3944508ce30ec106801f015e00440138677036a029a00fc0071cce022476784f929de00cc0534011800200740a584fb0c2a004200dc039000241943f88819003a001ca9286831d9e00660ce871a802b00e400090650fe623040038eab080e005400b802f1546029c8d98ed6802b094c10c4013800e38fc005808f032e179c30a80390002001c0098eab012a3b5c764801b24c5004e005808f032e000400386211d5600e400090650fe220643f9883504a6002c0b78007080e1624131855b0cee1a04251847505623b72008c0370002411c3f988c10c7640d42bc872d0045003630c84e2801700641588001001a00440608007003e049c00580151ca1002e00c85012142002c02180130056159c3a280a9047212fc016401f8032179c30a82b10a020004006805d0016010c0098021003e03440c580e704a619dc81a872d0a4e0b4425f8e5325e2187c02f8102803f0004006805d0016010c009813b02fa036c00b8015154600d401d4015808640ac3f8881902fa000409d8019002a156c79f81df033240ec11b40158032179c280800d08ba1494291801503fe038c17540198002003402e800b0086004c010801900aa007c022804b1cee185c0c193c51cf2389412986770e3604ec569825f1cbd012e00c8055008a0004006805d0016010c00981730096097c03c80510dbe2b4c129814880a34c9c3f581730c2e00240278ad304a606a2027c13b01cd012e0098043264e1fc440c87f3118205cc22e801900aa011400f8001001a0174005871f02ce012c11b8ad5070a46cc36f404582ee18a411a806c803f00640008aa300d6002c0218013009e000200cc00d0016010c00980010076094c6e087f30fde23047f080190ace00b401984bf0a521cb496d86df0fee3bb200cc0430016004c000803b1b821fbc4348fe10fd6094c00680890042003c00c87f7226e) (q (ReplayFast.packedGroup 3 0xa4029920d09c21d2a008c01300020034005816f0012065400292270fe220643f788071fc21fcc41a818d03260dfc206801104a6040c3418211041e005409d804f0b3a389200ac0210fee075c1318e6d0336067c6718cdf1c8e051442294130d9a481a008c00d00260004005816f0012065400292270fe220643f78fe10326001c001845d023a01a43fb855d1dd61cac77d4009802e000c11b8007000200340098021001605bc22e8005244e192c3f987eb0fde1fc441a88711fc221a440c80111e12342400a813b070a062473c80091dde3d0c020913723a201c425f85791dfe00c49068561015e01ea004c0030022) (ReplayFast.packedGroup 1 0x422e802b001605bc0098021000600340038009032a064c0c68005244e1fbc7f0880700223c246868e531cf2003c1299413207a00bc23a84bf1dfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33942 : (runProg 6 (evenMask 217) (s33942,get4 s33942 0) p33942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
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
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [4] 0 0 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h80 h82 h85 h102 h103 h104 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z4572,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1598 91),(R Z5870 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2683,(R (R Z7130 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z190,Z3665,Z190,Z190⟩,⟨Z1157,(R Z4773 u8 8),Z1157,Z1157⟩,⟨(R u104 Z1863 104),Z6218,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2872,Z7396,Z2872,Z2872⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨(R Z1331 u18 18),Z5044,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z6644 u44 44) u108 108),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3093,(R (R Z7827 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u16 Z685 16),Z4268,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1501,(R Z5204 u120 120),Z1501,Z1501⟩,⟨Z2562,(R (R Z6849 u44 44) u108 108),Z2562,Z2562⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3509,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1019 82),Z4652,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1657 u80 80),Z5988,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2734 101),Z7178,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3775,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 Z1188 85),(R Z4810 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 Z2055 104),Z6456,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z2934 121),(R (R Z7672 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4020 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),(R Z5084 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R Z2376 u102 102) 110),Z6719,(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u16 Z728 16),Z4352,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1521,Z5409,Z1521,Z1521⟩,⟨(R u82 Z2586 82),Z6880,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1083 85),(R Z4720 u120 120),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1754,Z6028,Z1754,Z1754⟩,⟨(R Z2779 u38 38),Z7253,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u104 Z383 104),Z3816,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1222 u8 8),(R (R Z4894 u8 8) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6520,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z2950 57),Z7723,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z593,(R Z4108 u120 120),Z593,Z593⟩,⟨(R u27 Z1395 27),Z5115,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2407,Z6752,Z2407,Z2407⟩,Z3186⟩,⟨⟨Z776,Z4424,Z776,Z776⟩,⟨Z1541,(R Z5721 u120 120),Z1541,Z1541⟩,⟨Z2642,Z6988,Z2642,Z2642⟩,Z3300⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3619,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4749 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R Z1813 u103 103),(R (R Z6143 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2830,Z7349,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1249 u120 120),Z4930,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2207,(R (R Z6574 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u121 Z2982 121),Z7766,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z656,Z4184,Z656,Z656⟩,⟨(R u91 Z1427 91),Z5172,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 (R u104 Z2463 104) 110),Z6819,(R u110 (R u104 Z2463 104) 110),(R u110 (R u104 Z2463 104) 110)⟩,Z3206⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4504,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u27 Z1560 27),(R Z5779 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2659,Z7042,Z2659,Z2659⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z4588,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u16 Z1622 16),Z5906,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2693,Z7140,Z2693,Z2693⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3708,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1173,(R (R Z4780 u8 8) u120 120),Z1173,Z1173⟩,⟨(R u37 Z1885 37),Z6228,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2881,(R (R Z7645 u44 44) u108 108),Z2881,Z2881⟩⟩,⟨⟨Z499,Z3890,Z499,Z499⟩,⟨(R u82 Z1347 82),(R Z5053 u120 120),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u101 Z2320 101),(R (R Z6649 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3101 u108 108),(R (R Z7831 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u110 Z704 110),Z4292,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1505,Z5265,Z1505,Z1505⟩,⟨Z2570,Z6855,Z2570,Z2570⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1027 82),Z4672,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6001 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7184,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3784,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1199,(R Z4836 u8 8),Z1199,Z1199⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),(R (R Z6468 u44 44) u108 108),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120)⟩,⟨(R u121 Z2938 121),Z7688,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4036 u8 8) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z5090,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R Z2381 u102 102) 110),Z6726,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,(R u121 Z3150 121)⟩,⟨⟨Z737,Z4368,Z737,Z737⟩,⟨Z1529,Z5443,Z1529,Z1529⟩,⟨Z2600,(R (R Z6894 u44 44) u108 108),Z2600,Z2600⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4733 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1762,(R (R Z6075 u44 44) u108 108),Z1762,Z1762⟩,⟨(R (R Z2800 u102 102) u120 120),Z7264,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z391,Z3822,Z391,Z391⟩,⟨(R Z1227 u8 8),(R (R Z4900 u8 8) u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u110 Z2150 110),(R (R Z6541 u44 44) u108 108),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z2954 57),(R (R Z7734 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4128,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1399 27),(R Z5134 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z6760,Z2415,Z2415⟩,Z3193⟩,⟨⟨(R u16 Z783 16),Z4444,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1545,Z5736,Z1545,Z1545⟩,⟨Z2647,Z7000,Z2647,Z2647⟩,Z3309⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3635,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1131 85),(R Z4753 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1821,Z6169,Z1821,Z1821⟩,⟨(R (R Z2853 u103 103) u120 120),Z7358,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,⟨(R Z1253 u120 120),(R Z4948 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2217 u108 108),Z6588,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7778 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4212,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1447,(R Z5179 u120 120),Z1447,Z1447⟩,⟨Z2488,Z6826,Z2488,Z2488⟩,Z3232⟩,⟨⟨(R u82 Z926 82),Z4520,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u27 Z1570 27),(R Z5819 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2663,Z7051,Z2663,Z2663⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z4612,Z1006,Z1006⟩,⟨Z1641,Z5956,Z1641,Z1641⟩,⟨(R Z2698 u120 120),(R (R Z7156 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3722,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),(R Z4793 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1901 101),Z6254,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2916 57),Z7651,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z506,(R Z3988 u8 8),Z506,Z506⟩,⟨Z1352,(R Z5069 u120 120),Z1352,Z1352⟩,⟨(R u110 Z2359 110),Z6689,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u57 Z3106 57),Z7850,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u110 Z715 110),Z4308,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1509,(R Z5378 u120 120),Z1509,Z1509⟩,⟨(R u82 Z2577 82),(R (R Z6867 u44 44) u108 108),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1031 82),Z4688,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1712,Z6010,Z1712,Z1712⟩,⟨Z2764,Z7234,Z2764,Z2764⟩⟩,⟨⟨Z331,Z3791,Z331,Z331⟩,⟨Z1205,(R (R Z4855 u8 8) u120 120),Z1205,Z1205⟩,⟨(R u121 Z2093 121),Z6496,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7695,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4052,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z5107,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2386,Z6731,Z2386,Z2386⟩,Z3167⟩,⟨⟨Z765,Z4384,Z765,Z765⟩,⟨Z1533,(R Z5469 u120 120),Z1533,Z1533⟩,⟨Z2618,Z6922,Z2618,Z2618⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1110,(R Z4738 u8 8),Z1110,Z1110⟩,⟨Z1786,Z6100,Z1786,Z1786⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7276 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z3828,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1232,Z4904,Z1232,Z1232⟩,⟨(R u110 Z2162 110),Z6554,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z2974 121),(R (R Z7750 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,⟨(R u27 Z1403 27),Z5139,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,Z6768,Z2427,Z2427⟩,Z3197⟩,⟨⟨(R u16 Z790 16),Z4460,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1549,(R Z5748 u120 120),Z1549,Z1549⟩,⟨Z2651,(R (R Z7018 u44 44) u108 108),Z2651,Z2651⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z181,Z3642,Z181,Z181⟩,⟨Z1137,(R Z4758 u8 8),Z1137,Z1137⟩,⟨(R u104 Z1845 104),Z6190,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2858 u103 103),(R (R Z7378 u44 44) u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4962 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,(R (R Z6634 u44 44) u108 108),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7789,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4228,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u85 Z1475 85),(R Z5183 u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u121 Z2516 121),(R (R Z6832 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3239⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4536,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u91 Z1584 91),Z5850,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2667,Z7063,Z2667,Z2667⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3472,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z1013 u18 18),Z4628,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1653 u80 80),Z5966,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u37 Z2708 37),Z7169,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z284,Z3756,Z284,Z284⟩,⟨Z1183,(R Z4800 u8 8),Z1183,Z1183⟩,⟨(R u37 Z1971 37),(R (R Z6268 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2930 121),(R (R Z7668 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z510,(R Z4004 u8 8),Z510,Z510⟩,⟨(R u27 Z1364 27),Z5079,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u110 Z2367 110),Z6700,(R u110 Z2367 110),(R u110 Z2367 110)⟩,(R u121 Z3132 121)⟩,⟨⟨Z724,Z4324,Z724,Z724⟩,⟨Z1514,Z5403,Z1514,Z1514⟩,⟨(R u82 Z2582 82),Z6876,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1040,Z4704,Z1040,Z1040⟩,⟨(R Z1735 u38 38),Z6022,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2774 u38 38),Z7244,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3810,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1212,(R Z4863 u8 8),Z1212,Z1212⟩,⟨(R u121 Z2106 121),(R (R Z6508 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,(R (R Z7714 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z570 16),Z4084,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1391 91),(R Z5111 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2394,Z6744,Z2394,Z2394⟩,(R Z3181 u46 46)⟩,⟨⟨(R Z772 u80 80),(R Z4408 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1537,Z5587,Z1537,Z1537⟩,⟨Z2630,Z6931,Z2630,Z2630⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1123 85),(R Z4744 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1799,Z6128,Z1799,Z1799⟩,⟨Z2815,(R (R Z7336 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),Z3835,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1239,Z4914,Z1239,Z1239⟩,⟨Z2181,Z6564,Z2181,Z2181⟩,⟨(R u121 Z2978 121),Z7760,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z642,Z4168,Z642,Z642⟩,⟨(R u91 Z1423 91),Z5158,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2433 u103 103),Z6775,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u110 Z3201 110)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4476,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1553,Z5752,Z1553,Z1553⟩,⟨Z2655,Z7033,Z2655,Z2655⟩,Z3321⟩⟩,⟨⟨⟨Z186,Z3649,Z186,Z186⟩,⟨Z1141,(R (R Z4764 u8 8) u120 120),Z1141,Z1141⟩,⟨Z1854,(R (R Z6205 u44 44) u108 108),Z1854,Z1854⟩,⟨Z2864,(R (R Z7382 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z488,Z3875,Z488,Z488⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5008 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z6639 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3075 u44 44),(R (R Z7823 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z677,Z4252,Z677,Z677⟩,⟨(R u85 Z1487 85),(R Z5189 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2541,(R (R Z6841 u44 44) u108 108),Z2541,Z2541⟩,Z3247⟩,⟨⟨Z936,Z4552,Z936,Z936⟩,⟨(R u91 Z1591 91),(R Z5857 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2676,Z7119,Z2676,Z2676⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),(R Z4576 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,(R Z5871 u120 120),Z1606,Z1606⟩,⟨Z2687,Z7134,Z2687,Z2687⟩⟩,⟨⟨Z191,Z3666,Z191,Z191⟩,⟨Z1158,(R Z4774 u8 8),Z1158,Z1158⟩,⟨(R Z1868 u108 108),Z6220,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2874,Z7633,Z2874,Z2874⟩⟩,⟨⟨Z496,Z3883,Z496,Z496⟩,⟨(R u82 Z1344 82),(R Z5047 u120 120),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2313 101),(R (R Z6645 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3096,(R (R Z7828 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z688,Z4272,Z688,Z688⟩,⟨Z1502,Z5258,Z1502,Z1502⟩,⟨(R Z2563 u18 18),Z6851,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1021,(R Z4660 u120 120),Z1021,Z1021⟩,⟨(R Z1658 u80 80),Z5990,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7179,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3776,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 Z1189 85),(R Z4811 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),Z6457,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,⟨(R u121 Z2935 121),Z7678,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4024 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z5085,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z6720,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u16 Z729 16),(R Z4356 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1526,(R Z5412 u120 120),Z1526,Z1526⟩,⟨(R u82 Z2587 82),Z6881,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3570,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4724,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1759 u102 102),Z6066,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2784,Z7254,Z2784,Z2784⟩⟩,⟨⟨Z385,Z3817,Z385,Z385⟩,⟨(R Z1224 u8 8),(R Z4895 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6524,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2951 57),Z7724,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,⟨(R u27 Z1396 27),Z5116,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2409,Z6753,Z2409,Z2409⟩,(R u110 Z3187 110)⟩,⟨⟨(R u16 Z778 16),Z4428,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1542,(R Z5728 u120 120),Z1542,Z1542⟩,⟨Z2644,(R (R Z6994 u44 44) u108 108),Z2644,Z2644⟩,Z3302⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3620,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4750 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R Z1814 u103 103),(R (R Z6144 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2831,Z7350,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1250 u120 120),(R Z4933 u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2209,(R (R Z6575 u44 44) u108 108),Z2209,Z2209⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7767,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z660,Z4188,Z660,Z660⟩,⟨(R u91 Z1428 91),(R Z5174 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2464 110),(R (R Z6822 u44 44) u108 108),(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3211⟩,⟨⟨(R u82 Z920 82),Z4508,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u27 Z1564 27),Z5780,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2660,Z7044,Z2660,Z2660⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u81 81),Z4600,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u16 Z1623 16),Z5910,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2694 u120 120),(R (R Z7153 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3713,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1175 85),(R Z4781 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6245,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2884 u40 40),Z7648,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z500,Z3891,Z500,Z500⟩,⟨(R u82 Z1348 82),Z5059,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u101 Z2322 101),(R (R Z6650 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3102 u108 108),(R (R Z7832 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u110 Z706 110),Z4296,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1506,(R Z5309 u120 120),Z1506,Z1506⟩,⟨(R u82 Z2571 82),(R (R Z6864 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1028 82),Z4676,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6002 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7185,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3786,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1201,(R Z4838 u8 8),Z1201,Z1201⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u120 120),Z6480,(R (R u104 (R Z2063 u102 102) 104) u120 120),(R (R u104 (R Z2063 u102 102) 104) u120 120)⟩,⟨(R u121 Z2939 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4040 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z5091,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,Z6728,Z2382,Z2382⟩,Z3155⟩,⟨⟨Z739,Z4372,Z739,Z739⟩,⟨Z1530,Z5457,Z1530,Z1530⟩,⟨Z2606,Z6900,Z2606,Z2606⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3577,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4734 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R Z1763 u102 102),(R (R Z6076 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7273 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u104 Z392 104),Z3823,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1228,(R Z4901 u8 8),Z1228,Z1228⟩,⟨Z2152,(R (R Z6542 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u57 Z2955 57),Z7737,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4132,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1400 27),Z5135,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z6761,Z2418,Z2418⟩,(R u110 Z3194 110)⟩,⟨⟨(R u16 Z784 16),Z4448,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1546,Z5737,Z1546,Z1546⟩,⟨Z2648,(R (R Z7002 u44 44) u108 108),Z2648,Z2648⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z172,Z3637,Z172,Z172⟩,⟨(R u82 Z1132 82),(R Z4754 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1822,Z6171,Z1822,Z1822⟩,⟨(R (R Z2855 u103 103) u120 120),Z7359,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z3862,Z471,Z471⟩,⟨Z1254,Z4949,Z1254,Z1254⟩,⟨(R Z2219 u108 108),Z6596,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7779 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4216,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),Z5180,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2490 57),Z6827,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3233⟩,⟨⟨(R u82 Z927 82),Z4524,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u27 Z1571 27),(R Z5847 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2664,Z7057,Z2664,Z2664⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z4616,Z1008,Z1008⟩,⟨Z1643,Z5958,Z1643,Z1643⟩,⟨(R Z2699 u120 120),(R (R Z7157 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3750,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1180,(R Z4794 u8 8),Z1180,Z1180⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6257,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u57 Z2923 57),(R (R Z7653 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z507,(R Z3992 u8 8),Z507,Z507⟩,⟨(R u82 Z1353 82),Z5070,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u110 Z2361 110),Z6691,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R u57 Z3112 57),Z7851,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u110 Z716 110),Z4312,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1511,Z5379,Z1511,Z1511⟩,⟨Z2578,(R (R Z6868 u44 44) u108 108),Z2578,Z2578⟩,Z3269⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3547,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1032,Z4692,Z1032,Z1032⟩,⟨Z1726,Z6012,Z1726,Z1726⟩,⟨Z2766,Z7235,Z2766,Z2766⟩⟩,⟨⟨Z332,Z3792,Z332,Z332⟩,⟨Z1206,(R Z4856 u8 8),Z1206,Z1206⟩,⟨(R u121 Z2096 121),Z6497,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4072,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z5108,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z6732,Z2388,Z2388⟩,Z3173⟩,⟨⟨Z768,Z4400,Z768,Z768⟩,⟨Z1534,Z5471,Z1534,Z1534⟩,⟨Z2621,(R (R Z6925 u44 44) u108 108),Z2621,Z2621⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,(R Z4739 u8 8),Z1111,Z1111⟩,⟨Z1787,Z6102,Z1787,Z1787⟩,⟨Z2806,(R (R Z7277 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨Z1233,Z4906,Z1233,Z1233⟩,⟨Z2163,Z6556,Z2163,Z2163⟩,⟨(R u121 Z2975 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z621,Z4152,Z621,Z621⟩,⟨(R u27 Z1404 27),Z5141,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2429 u103 103),Z6770,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u16 Z793 16),Z4464,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1550,(R Z5749 u120 120),Z1550,Z1550⟩,⟨Z2652,(R (R Z7019 u44 44) u108 108),Z2652,Z2652⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨Z183,Z3644,Z183,Z183⟩,⟨(R u82 Z1138 82),(R Z4759 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1848,Z6191,Z1848,Z1848⟩,⟨Z2860,(R (R Z7379 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4980,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2276,(R (R Z6636 u44 44) u108 108),Z2276,Z2276⟩,⟨Z3052,Z7791,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z673 16),Z4232,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u85 Z1481 85),Z5184,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u121 Z2519 121),Z6835,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3240⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z4540 u120 120),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u91 Z1585 91),Z5851,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2670,Z7064,Z2670,Z2670⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨Z35,Z3477,Z35,Z35⟩,⟨Z1014,(R Z4636 u120 120),Z1014,Z1014⟩,⟨Z1654,Z5968,Z1654,Z1654⟩,⟨(R u37 Z2714 37),Z7171,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z287,Z3760,Z287,Z287⟩,⟨Z1184,(R Z4802 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1972 37),Z6290,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),(R (R Z7669 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z511,(R Z4008 u8 8),Z511,Z511⟩,⟨(R u27 Z1371 27),Z5081,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u110 Z2368 110),Z6712,(R u110 Z2368 110),(R u110 Z2368 110)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u16 Z725 16),Z4328,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1515,(R Z5404 u120 120),Z1515,Z1515⟩,⟨(R u82 Z2583 82),Z6877,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3273⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3564,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u85 Z1070 85),Z4708,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1737 u38 38),Z6025,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2776 u38 38),Z7245,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3811,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1214,(R Z4865 u8 8),Z1214,Z1214⟩,⟨(R u121 Z2109 121),Z6517,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2947 57),(R (R Z7715 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4088,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1392 91),Z5112,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2398,Z6745,Z2398,Z2398⟩,(R Z3182 u46 46)⟩,⟨⟨(R Z773 u80 80),Z4412,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1538,Z5599,Z1538,Z1538⟩,⟨Z2632,(R (R Z6975 u44 44) u108 108),Z2632,Z2632⟩,Z3294⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨(R u85 Z1124 85),(R Z4746 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1801,Z6136,Z1801,Z1801⟩,⟨Z2824,Z7343,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z437 65),Z3839,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1241,(R Z4917 u120 120),Z1241,Z1241⟩,⟨Z2188,Z6566,Z2188,Z2188⟩,⟨(R u121 Z2979 121),Z7763,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z643,Z4172,Z643,Z643⟩,⟨(R u91 Z1424 91),Z5159,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z6776,Z2435,Z2435⟩,Z3202⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4480,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1554 27),Z5774,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2656,Z7035,Z2656,Z2656⟩,Z3322⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,⟨Z1148,(R Z4765 u8 8),Z1148,Z1148⟩,⟨(R u104 Z1856 104),(R (R Z6206 u44 44) u108 108),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2866,Z7388,Z2866,Z2866⟩⟩,⟨⟨Z489,Z3876,Z489,Z489⟩,⟨Z1307,Z5041,Z1307,Z1307⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z6640 u44 44) u108 108),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R Z3076 u44 44),(R (R Z7824 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z679,Z4256,Z679,Z679⟩,⟨(R u85 Z1493 85),Z5190,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2547,Z6844,Z2547,Z2547⟩,Z3251⟩,⟨⟨(R u27 Z941 27),Z4556,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),(R Z5863 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2677,(R (R Z7121 u44 44) u108 108),Z2677,Z2677⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z979 91),Z4580,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u16 Z1614 16),Z5872,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2688,Z7136,Z2688,Z2688⟩⟩,⟨⟨Z192,Z3668,Z192,Z192⟩,⟨Z1167,(R Z4777 u8 8),Z1167,Z1167⟩,⟨(R u37 Z1879 37),Z6222,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2877,(R (R Z7636 u44 44) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z497,Z3884,Z497,Z497⟩,⟨Z1345,Z5048,Z1345,Z1345⟩,⟨(R u101 Z2316 101),(R (R Z6646 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3099 u108 108),(R (R Z7829 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z702,Z4276,Z702,Z702⟩,⟨Z1503,Z5261,Z1503,Z1503⟩,⟨(R Z2565 u18 18),Z6852,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1022,Z4664,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5993,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),(R (R Z7181 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3780,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1190 85),(R Z4826 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),(R (R Z6465 u44 44) u108 108),(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,⟨(R u121 Z2936 121),Z7683,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4028 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z5087,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z6722,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 Z732 16),Z4360,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1527,Z5431,Z1527,Z1527⟩,⟨Z2588,Z6882,Z2588,Z2588⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4728,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R Z1760 u102 102),(R (R Z6073 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2788,Z7256,Z2788,Z2788⟩⟩,⟨⟨(R u104 Z386 104),Z3818,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1225 u8 8),(R (R Z4898 u8 8) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6528,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2952 57),Z7725,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4116,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1397 27),Z5127,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2412,(R (R Z6757 u44 44) u108 108),Z2412,Z2412⟩,Z3188⟩,⟨⟨(R u16 Z780 16),Z4432,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1543,(R Z5734 u120 120),Z1543,Z1543⟩,⟨Z2645,Z6997,Z2645,Z2645⟩,Z3303⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3632,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1129 85),(R Z4751 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1817 u103 103),Z6152,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2845,Z7351,Z2845,Z2845⟩⟩,⟨⟨Z455,Z3859,Z455,Z455⟩,⟨(R Z1251 u120 120),Z4941,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2211,(R (R Z6576 u44 44) u108 108),Z2211,Z2211⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7768,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4204,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1429 91),Z5175,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2469 104),Z6824,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3219⟩,⟨⟨(R u82 Z922 82),Z4512,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u27 Z1565 27),(R Z5783 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2661,(R (R Z7046 u44 44) u108 108),Z2661,Z2661⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z4604,Z989,Z989⟩,⟨(R u16 Z1626 16),Z5918,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2695 u120 120),(R (R Z7154 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3716,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1176 85),(R Z4784 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1898 101),Z6249,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2885 u40 40),Z7649,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z501,(R Z3980 u8 8),Z501,Z501⟩,⟨(R u82 Z1350 82),Z5062,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u110 Z2356 110),(R (R Z6652 u44 44) u108 108),(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R Z3103 u108 108),Z7843,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4300 u120 120),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1507,Z5376,Z1507,Z1507⟩,⟨Z2573,(R (R Z6865 u44 44) u108 108),Z2573,Z2573⟩,Z3266⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3540,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1029 82),(R Z4680 u120 120),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6003 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7187,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3787,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1202,(R Z4847 u8 8),Z1202,Z1202⟩,⟨(R u57 Z2067 57),Z6488,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),Z7693,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4044 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z5099,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2383,Z6729,Z2383,Z2383⟩,Z3158⟩,⟨⟨Z761,Z4376,Z761,Z761⟩,⟨Z1531,(R Z5460 u120 120),Z1531,Z1531⟩,⟨Z2613,Z6907,Z2613,Z2613⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R Z4735 u8 8),Z1095,Z1095⟩,⟨Z1765,Z6096,Z1765,Z1765⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7274 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u104 Z395 104),Z3824,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1229,(R Z4902 u8 8),Z1229,Z1229⟩,⟨(R u110 Z2160 110),(R (R Z6543 u44 44) u108 108),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u57 Z2956 57),Z7738,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4136,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1401 27),Z5136,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2420,Z6762,Z2420,Z2420⟩,Z3195⟩,⟨⟨(R u16 Z787 16),Z4452,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1547,(R Z5739 u120 120),Z1547,Z1547⟩,⟨Z2649,Z7008,Z2649,Z2649⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,⟨(R u82 Z1134 82),(R Z4756 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1828,Z6188,Z1828,Z1828⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7363 u44 44) u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z3863,Z472,Z472⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4950,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),Z6600,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7780 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4220,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1470,Z5181,Z1470,Z1470⟩,⟨(R u57 Z2493 57),Z6829,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3234⟩,⟨⟨(R u82 Z929 82),Z4528,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u27 Z1572 27),(R Z5848 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2665,Z7059,Z2665,Z2665⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1010 u18 18),Z4620,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1647,Z5964,Z1647,Z1647⟩,⟨Z2700,Z7163,Z2700,Z2700⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3752,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1181,(R (R Z4795 u8 8) u120 120),Z1181,Z1181⟩,⟨(R u37 Z1969 37),(R (R Z6265 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2924 57),Z7656,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z508,(R Z3996 u8 8),Z508,Z508⟩,⟨Z1356,Z5071,Z1356,Z1356⟩,⟨(R u110 Z2362 110),Z6696,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u57 Z3118 57),Z7852,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u110 Z717 110),Z4316,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1512,(R Z5386 u120 120),Z1512,Z1512⟩,⟨(R u82 Z2580 82),Z6874,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1033,(R Z4696 u120 120),Z1033,Z1033⟩,⟨(R Z1733 u38 38),Z6014,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2768,Z7238,Z2768,Z2768⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨Z1208,(R Z4857 u8 8),Z1208,Z1208⟩,⟨(R u121 Z2100 121),(R (R Z6505 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2944 121),Z7701,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z560,Z4076,Z560,Z560⟩,⟨(R u91 Z1389 91),Z5109,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,Z6736,Z2389,Z2389⟩,Z3176⟩,⟨⟨Z770,Z4404,Z770,Z770⟩,⟨Z1535,(R Z5562 u120 120),Z1535,Z1535⟩,⟨Z2623,Z6927,Z2623,Z2623⟩,Z3289⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1115,(R Z4740 u8 8),Z1115,Z1115⟩,⟨Z1788,Z6104,Z1788,Z1788⟩,⟨Z2811,Z7288,Z2811,Z2811⟩⟩,⟨⟨(R u1 Z411 1),Z3830,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1235,Z4910,Z1235,Z1235⟩,⟨(R Z2167 u108 108),Z6558,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z639,Z4156,Z639,Z639⟩,⟨(R u91 Z1421 91),(R Z5144 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2430 u103 103),(R (R Z6772 u44 44) u108 108),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3199⟩,⟨⟨(R u16 Z796 16),Z4468,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1551,Z5750,Z1551,Z1551⟩,⟨Z2653,(R (R Z7020 u44 44) u108 108),Z2653,Z2653⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨Z184,Z3645,Z184,Z184⟩,⟨(R u82 Z1139 82),(R Z4761 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u104 Z1850 104),Z6194,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2861,(R (R Z7380 u44 44) u108 108),Z2861,Z2861⟩⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5003,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2287 37),(R (R Z6637 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3073 u44 44),Z7793,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u16 Z674 16),(R Z4240 u120 120),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u85 Z1482 85),(R Z5187 u120 120),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2525 121),Z6836,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3245⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4544,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u91 Z1586 91),(R Z5853 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2673,(R (R Z7111 u44 44) u108 108),Z2673,Z2673⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3483,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1016 82),Z4644,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1655 u80 80),Z5984,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u101 Z2729 101),Z7176,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3762,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1186 85),(R Z4806 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1973 37),Z6292,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),(R (R Z7670 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4012 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1374 27),Z5082,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 Z2371 110),Z6714,(R u110 Z2371 110),(R u110 Z2371 110)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u16 Z726 16),Z4332,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1517,Z5405,Z1517,Z1517⟩,⟨Z2584,Z6878,Z2584,Z2584⟩,Z3274⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨(R u85 Z1072 85),(R Z4712 u120 120),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1752,Z6026,Z1752,Z1752⟩,⟨(R Z2777 u38 38),Z7246,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3813,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1216,(R Z4886 u8 8),Z1216,Z1216⟩,⟨Z2112,Z6518,Z2112,Z2112⟩,⟨(R u57 Z2948 57),(R (R Z7716 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4100,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1393 91),Z5113,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,Z6747,Z2401,Z2401⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z774 u80 80),Z4416,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1539,Z5656,Z1539,Z1539⟩,⟨Z2639,Z6982,Z2639,Z2639⟩,Z3296⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R u85 Z1125 85),(R (R Z4747 u8 8) u120 120),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1811,(R (R Z6141 u44 44) u108 108),Z1811,Z1811⟩,⟨Z2827,Z7344,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z441 65),Z3840,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1244,Z4920,Z1244,Z1244⟩,⟨(R Z2193 u44 44),Z6568,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2980 121),Z7764,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z647,(R Z4176 u120 120),Z647,Z647⟩,⟨(R u91 Z1425 91),(R Z5161 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u16 Z2445 16),Z6777,(R u16 Z2445 16),(R u16 Z2445 16)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4496,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1558 27),(R Z5775 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2657,Z7036,Z2657,Z2657⟩,Z3326⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,⟨Z1154,(R Z4767 u8 8),Z1154,Z1154⟩,⟨(R u104 Z1857 104),(R (R Z6207 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2868,Z7392,Z2868,Z2868⟩⟩,⟨⟨Z491,Z3879,Z491,Z491⟩,⟨(R Z1329 u18 18),Z5042,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z6641 u44 44) u108 108),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R Z3077 u44 44),(R (R Z7825 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u16 Z682 16),Z4260,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1496,Z5191,Z1496,Z1496⟩,⟨Z2553,Z6845,Z2553,Z2553⟩,Z3257⟩,⟨⟨(R u27 Z945 27),Z4560,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),(R Z5865 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2681,Z7124,Z2681,Z2681⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),Z4584,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u16 Z1620 16),Z5890,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2689,(R (R Z7138 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨Z193,Z3670,Z193,Z193⟩,⟨(R Z1170 u21 21),(R Z4779 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1881 37),Z6224,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2880 u40 40),Z7643,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z498,Z3885,Z498,Z498⟩,⟨Z1346,(R Z5051 u120 120),Z1346,Z1346⟩,⟨(R u101 Z2317 101),(R (R Z6648 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3100,(R (R Z7830 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z703,Z4288,Z703,Z703⟩,⟨Z1504,(R Z5264 u120 120),Z1504,Z1504⟩,⟨Z2568,Z6854,Z2568,Z2568⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1026 82),Z4668,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5994,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),Z7183,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z300,Z3783,Z300,Z300⟩,⟨Z1193,(R Z4827 u8 8),Z1193,Z1193⟩,⟨(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),(R (R Z6466 u44 44) u108 108),(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120)⟩,⟨(R u121 Z2937 121),Z7685,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4032 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z5089,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R Z2380 u102 102) 110),(R (R Z6724 u44 44) u108 108),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u16 Z733 16),Z4364,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1528,Z5432,Z1528,Z1528⟩,⟨Z2594,Z6883,Z2594,Z2594⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4732,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1761 u102 102),(R (R Z6074 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2797,(R (R Z7258 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u104 Z389 104),Z3820,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1226 u8 8),(R (R Z4899 u8 8) u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u110 Z2148 110),Z6536,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z2953 57),Z7728,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4120,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1398 27),Z5131,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,Z6759,Z2414,Z2414⟩,(R u110 Z3192 110)⟩,⟨⟨(R u16 Z781 16),Z4436,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1544,Z5735,Z1544,Z1544⟩,⟨Z2646,Z6998,Z2646,Z2646⟩,Z3306⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3633,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1130 85),(R Z4752 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1818,Z6168,Z1818,Z1818⟩,⟨Z2850,(R (R Z7355 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨(R Z1252 u120 120),Z4945,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2214,Z6585,Z2214,Z2214⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7777 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4208,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1430 91),Z5177,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 (R u104 Z2475 104) 110),Z6825,(R u110 (R u104 Z2475 104) 110),(R u110 (R u104 Z2475 104) 110)⟩,Z3225⟩,⟨⟨(R u82 Z924 82),Z4516,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u27 Z1566 27),(R Z5785 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2662,Z7049,Z2662,Z2662⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R Z4608 u120 120),Z995,Z995⟩,⟨Z1628,Z5954,Z1628,Z1628⟩,⟨(R Z2696 u120 120),(R (R Z7155 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,⟨(R u85 Z1177 85),(R Z4789 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1899 101),Z6250,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2915 57),Z7650,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z504,(R Z3984 u8 8),Z504,Z504⟩,⟨(R u82 Z1351 82),Z5066,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u110 Z2358 110),Z6684,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3105,Z7849,Z3105,Z3105⟩⟩,⟨⟨Z714,Z4304,Z714,Z714⟩,⟨Z1508,Z5377,Z1508,Z1508⟩,⟨(R u82 Z2574 82),(R (R Z6866 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1030 82),Z4684,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6004 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,(R (R Z7231 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R Z324 u8 8),Z3789,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1203,(R Z4852 u8 8),Z1203,Z1203⟩,⟨(R u57 Z2074 57),Z6494,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2941 121),Z7694,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4048 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z5106,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2385,Z6730,Z2385,Z2385⟩,Z3160⟩,⟨⟨Z764,Z4380,Z764,Z764⟩,⟨Z1532,Z5461,Z1532,Z1532⟩,⟨Z2616,(R (R Z6910 u44 44) u108 108),Z2616,Z2616⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1109,(R Z4736 u8 8),Z1109,Z1109⟩,⟨Z1773,Z6098,Z1773,Z1773⟩,⟨(R Z2804 u102 102),(R (R Z7275 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u104 Z398 104),Z3825,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1230,(R Z4903 u8 8),Z1230,Z1230⟩,⟨(R u110 Z2161 110),(R (R Z6544 u44 44) u108 108),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2973 121),(R (R Z7749 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4140,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1402 27),Z5138,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2421,Z6767,Z2421,Z2421⟩,(R u110 Z3196 110)⟩,⟨⟨(R u16 Z789 16),(R Z4456 u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1548,(R Z5747 u120 120),Z1548,Z1548⟩,⟨Z2650,(R (R Z7017 u44 44) u108 108),Z2650,Z2650⟩,Z3313⟩⟩,⟨⟨⟨Z176,Z3641,Z176,Z176⟩,⟨Z1136,(R Z4757 u8 8),Z1136,Z1136⟩,⟨Z1834,Z6189,Z1834,Z1834⟩,⟨(R (R Z2857 u103 103) u120 120),Z7365,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z3864,Z475,Z475⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4955,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),(R (R Z6633 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7781 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z671,Z4224,Z671,Z671⟩,⟨(R Z1473 u21 21),Z5182,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2497 57),Z6830,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3236⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4532,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u91 Z1580 91),(R Z5849 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2666,(R (R Z7061 u44 44) u108 108),Z2666,Z2666⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1011 u18 18),Z4624,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1650,Z5965,Z1650,Z1650⟩,⟨(R u37 Z2703 37),Z7167,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3754,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1182,(R Z4796 u8 8),Z1182,Z1182⟩,⟨(R u37 Z1970 37),(R (R Z6266 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),Z7657,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z509,(R Z4000 u8 8),Z509,Z509⟩,⟨(R u27 Z1363 27),Z5074,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u110 Z2365 110),Z6698,(R u110 Z2365 110),(R u110 Z2365 110)⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z718 u80 80),Z4320,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1513,(R Z5399 u120 120),Z1513,Z1513⟩,⟨Z2581,Z6875,Z2581,Z2581⟩,Z3271⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3551,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1034,Z4700,Z1034,Z1034⟩,⟨(R Z1734 u38 38),Z6016,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2771,(R (R Z7241 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3799,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1210,(R Z4858 u8 8),Z1210,Z1210⟩,⟨(R u121 Z2102 121),(R (R Z6506 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2945 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,⟨(R u91 Z1390 91),Z5110,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R (R Z6741 u44 44) u108 108),Z2392,Z2392⟩,Z3180⟩,⟨⟨(R Z771 u80 80),(R Z4405 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1536,(R Z5568 u120 120),Z1536,Z1536⟩,⟨Z2626,Z6928,Z2626,Z2626⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3603,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4742 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1789,Z6126,Z1789,Z1789⟩,⟨Z2813,Z7291,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z424 1),Z3833,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1238,Z4911,Z1238,Z1238⟩,⟨Z2170,Z6560,Z2170,Z2170⟩,⟨(R u121 Z2977 121),(R (R Z7753 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z640,Z4164,Z640,Z640⟩,⟨(R u91 Z1422 91),Z5145,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2432 u103 103),Z6774,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u110 Z3200 110)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4472,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1552,Z5751,Z1552,Z1552⟩,⟨Z2654,(R (R Z7021 u44 44) u108 108),Z2654,Z2654⟩,Z3317⟩⟩,⟨⟨⟨Z185,Z3647,Z185,Z185⟩,⟨(R u82 Z1140 82),(R Z4762 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u104 Z1851 104),Z6196,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2863,(R (R Z7381 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z486,Z3874,Z486,Z486⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5005,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2290 37),(R (R Z6638 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3074,Z7795,Z3074,Z3074⟩⟩,⟨⟨Z676,Z4248,Z676,Z676⟩,⟨Z1483,(R Z5188 u120 120),Z1483,Z1483⟩,⟨(R Z2537 u81 81),Z6837,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3246⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4548,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u91 Z1590 91),Z5854,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2675,Z7114,Z2675,Z2675⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3508,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1018 82),Z4648,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1656 u80 80),Z5986,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u101 Z2732 101),Z7177,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3763,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u85 Z1187 85),(R (R Z4809 u8 8) u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1974 37),Z6454,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),(R (R Z7671 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4016 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),Z5083,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 Z2374 110),Z6715,(R u110 Z2374 110),(R u110 Z2374 110)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 Z727 16),Z4348,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1518,(R Z5408 u120 120),Z1518,Z1518⟩,⟨(R u82 Z2585 82),Z6879,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1077 85),(R Z4716 u120 120),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1753,Z6027,Z1753,Z1753⟩,⟨(R Z2778 u38 38),(R (R Z7250 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z382,Z3814,Z382,Z382⟩,⟨Z1219,(R (R Z4890 u8 8) u120 120),Z1219,Z1219⟩,⟨Z2117,Z6519,Z2117,Z2117⟩,⟨(R u57 Z2949 57),(R (R Z7717 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4104,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1394,Z5114,Z1394,Z1394⟩,⟨Z2406,Z6748,Z2406,Z2406⟩,(R Z3184 u46 46)⟩,⟨⟨(R Z775 u80 80),Z4420,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1540,(R Z5713 u120 120),Z1540,Z1540⟩,⟨Z2641,(R (R Z6985 u44 44) u108 108),Z2641,Z2641⟩,Z3297⟩⟩,⟨⟨⟨Z161,Z3616,Z161,Z161⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z4748 u8 8),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R Z1812 u103 103),(R (R Z6142 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2829,(R (R Z7346 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z443 65),Z3841,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1248,Z4926,Z1248,Z1248⟩,⟨(R Z2194 u44 44),(R (R Z6573 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2981 121),Z7765,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z654,Z4180,Z654,Z654⟩,⟨(R u91 Z1426 91),Z5162,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u46 46),Z6778,(R (R (R Z2456 u40 40) u44 44) u46 46),(R (R (R Z2456 u40 40) u44 44) u46 46)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4500 u120 120),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1559 27),Z5776,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2658,Z7037,Z2658,Z2658⟩,Z3339⟩⟩,⟨⟨⟨Z189,Z3663,Z189,Z189⟩,⟨Z1156,(R Z4768 u8 8),Z1156,Z1156⟩,⟨Z1860,(R (R Z6208 u44 44) u108 108),Z1860,Z1860⟩,⟨Z2870,Z7394,Z2870,Z2870⟩⟩,⟨⟨Z492,Z3880,Z492,Z492⟩,⟨Z1330,(R Z5043 u120 120),Z1330,Z1330⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R Z6642 u44 44) u108 108),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3089,(R (R Z7826 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z683 16),Z4264,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1500,Z5192,Z1500,Z1500⟩,⟨Z2558,Z6847,Z2558,Z2558⟩,Z3258⟩,⟨⟨(R u27 Z954 27),Z4568,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1597 91),(R Z5869 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2682,Z7126,Z2682,Z2682⟩,Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33942 ok33942)
