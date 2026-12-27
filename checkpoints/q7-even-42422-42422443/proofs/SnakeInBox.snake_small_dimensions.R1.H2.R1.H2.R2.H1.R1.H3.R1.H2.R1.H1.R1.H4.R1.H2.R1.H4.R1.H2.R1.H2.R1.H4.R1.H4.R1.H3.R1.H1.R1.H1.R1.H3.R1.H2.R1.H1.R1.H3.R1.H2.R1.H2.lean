import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s14130 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 655380) (lf 155655) (lf 155655)) (lf 11806492703664705568816) (lf 9224480056518695862450) (lf 1135030261064368224)) (node (node (lf 121506840682651) (lf 990888681219424304) (lf 121506840682651) (lf 121506840682651)) (lf 12618104422856248672278) (lf 141304358985967) (lf 1144046261780856928)) (node (lf 10920940896786848227366) (lf 53332555735073) (lf 3522841) (lf 122052099014664)) (node (lf 1466535) (lf 1958123) (lf 3195245) (lf 999883785980035084))) (node (node (node (lf 1310865) (lf 720660608143589402) (lf 1310865) (lf 1310865)) (lf 581699) (lf 974951) (lf 131954818400286)) (node (node (lf 999903581619609754) (lf 130849266335812) (lf 999903581619609754) (lf 999903581619609754)) (lf 16846135515) (lf 70926889590881) (lf 120952453488648)) (node (lf 3288719399) (lf 15772475619) (lf 3211569) (lf 1062934181702746120)) (node (lf 12416622761) (lf 1135039063399416012) (lf 3473785) (lf 1062946276330831884))) (node (node (node (lf 14429708439) (lf 7305703374689027883040) (lf 14429708439) (lf 14429708439)) (lf 876635) (lf 1153058410315186360) (lf 1144024268192858158)) (node (node (lf 123708011454623) (lf 9445723866517553774662) (lf 123708011454623) (lf 123708011454623)) (lf 12839492374438441811996) (lf 141303956250849) (lf 990890334647713818)) (node (lf 35737416605737) (lf 108203214782563847118798886) (lf 3178821) (lf 1153030364848504840)) (node (lf 12953542813) (lf 9372026984762366017742) (lf 810733704497758236) (lf 140746078945292))) (node (node (node (lf 981886983952629915) (lf 1071944679627030560) (lf 981886983952629915) (lf 981886983952629915)) (lf 2752593) (lf 14020102025498824900700) (lf 9298276011418640646208)) (node (node (lf 15302295720) (lf 1071984262045827152) (lf 15302295720) (lf 15302295720)) (lf 140202833862863) (lf 3326217) (lf 974928)) (node (lf 417811) (lf 132506789404873) (lf 3539285) (lf 1062971565098647560)) (node (lf 4362592303) (lf 1153054011731837104) (lf 109963646206010) (lf 10334978068)))) (node (node (node (node (lf 188423) (lf 130849266335764) (lf 188423) (lf 188423)) (lf 12953575601) (lf 8121131061) (lf 136355549151352)) (node (node (lf 1302559) (lf 122057602613296) (lf 1302559) (lf 1302559)) (lf 122609976533143) (lf 9445881521099734106334) (lf 1135043461646352504)) (node (lf 12416589993) (lf 141302345490653) (lf 3440927) (lf 140746078388232)) (node (lf 2023615) (lf 59930565189677) (lf 3285391) (lf 87965493886988))) (node (node (node (lf 11812470929) (lf 8707655920994969059354) (lf 11812470929) (lf 11812470929)) (lf 1630279) (lf 2023655) (lf 131954818482216)) (node (node (lf 18144022470681) (lf 15838576708) (lf 18144022470681) (lf 18144022470681)) (lf 14967070875) (lf 14167680482238152835136) (lf 120952453488652)) (node (lf 7449600047) (lf 59930162520133) (lf 3522869) (lf 10737680392)) (node (lf 12953526425) (lf 61030076833839) (lf 3391869) (lf 122052099473420))) (node (node (node (lf 18143619751945) (lf 8781442900588476366880) (lf 18143619751945) (lf 18143619751945)) (lf 1925325) (lf 8523833435) (lf 1117024661063794740)) (node (node (lf 123708011454617) (lf 14898937936) (lf 123708011454617) (lf 123708011454617)) (lf 9298167940976811344028) (lf 9482770506746634698944) (lf 87968916733984)) (node (lf 97318524493969) (lf 128108608413863) (lf 3293509) (lf 127550328799240)) (node (lf 16980074653) (lf 9372026984762097385646) (lf 131951865495580) (lf 15838576652))) (node (node (node (lf 18143888236565) (lf 129753110380576) (lf 18143888236565) (lf 18143888236565)) (lf 6107603027) (lf 141304224653533) (lf 131956429357152)) (node (node (lf 3154436131) (lf 129757136912476) (lf 3154436131) (lf 3154436131)) (lf 9371954918371161194654) (lf 3260685) (lf 127551335628880)) (node (lf 11363716797751741530132) (lf 136904835899561) (lf 3342685) (lf 96760244633612)) (node (lf 4228243487) (lf 974947) (lf 1116998270368809024) (lf 87965493886996)))) (node (node (node (node (lf 145138219294726) (lf 15838576660) (lf 145138219294726) (lf 145138219294726)) (lf 17248559289) (lf 7852564533) (lf 1144050654458658936)) (node (node (lf 86441664369572614550798358) (lf 8707854091473201627184) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6241869907) (lf 9408965512754617893054) (lf 12012584968)) (node (lf 1523886) (lf 140752589668572) (lf 3375401) (lf 5368872968)) (node (lf 1515577) (lf 1639378441399517228) (lf 3391859) (lf 1044923081459761164))) (node (node (node (lf 46731190542357) (lf 999883785980477466) (lf 46731190542357) (lf 46731190542357)) (lf 1035945575865450695) (lf 13872496543863466164280) (lf 9372080988917983051816)) (node (node (lf 53328528793625) (lf 1071977664975962180) (lf 53328528793625) (lf 53328528793625)) (lf 51133398294557) (lf 141304359002337) (lf 7986610196)) (node (lf 16040468655) (lf 15638241507) (lf 3359035) (lf 1071944679626637320)) (node (lf 16711622809) (lf 1648386740300070958) (lf 3383707) (lf 1044943972181000204))) (node (node (node (lf 12349284502) (lf 1044923081460056096) (lf 12349284502) (lf 12349284502)) (lf 128657491869900) (lf 17114816731) (lf 1144024269400817728)) (node (node (lf 8265006124671624773776) (lf 17180917840) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1826911) (lf 3227907) (lf 990888683031461936)) (node (lf 864788446912512144) (lf 9076843046387410583718) (lf 3162443) (lf 14898937864)) (node (lf 16980025501) (lf 132507192107185) (lf 131951999713310) (lf 1044956066809085964))) (node (node (node (lf 51129237069845) (lf 9445732852826087604256) (lf 51129237069845) (lf 51129237069845)) (lf 1744981) (lf 16980484317) (lf 131956832010342)) (node (node (lf 15503581351) (lf 129757942218856) (lf 15503581351) (lf 15503581351)) (lf 1843297) (lf 3211535) (lf 15838666860)) (node (lf 974905) (lf 9150666052578913616040) (lf 3514795) (lf 120952453234700)) (node (lf 17114341567) (lf 2056437) (lf 125357748519012) (lf 1153009474127265812)))) (node (node (node (node (lf 148437157003270) (lf 1153042459476590612) (lf 148437157003270) (lf 148437157003270)) (lf 141300197695649) (lf 16443547861) (lf 1144024266984898588)) (node (node (lf 122608365609119) (lf 1153030364848504900) (lf 122608365609119) (lf 122608365609119)) (lf 6107586587) (lf 70927023841345) (lf 87964353036296)) (node (lf 15704998062) (lf 140752589652128) (lf 3391789) (lf 129749619998728)) (node (lf 4362543145) (lf 139104396091597) (lf 3375481) (lf 891809487940616204))) (node (node (node (lf 5838675991) (lf 122056126218266) (lf 5838675991) (lf 5838675991)) (lf 1646790) (lf 1153058410315284712) (lf 139651399532588)) (node (node (lf 10625756967207516225560) (lf 13288210502) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 12839492374438441861204) (lf 141304358772929) (lf 129750358917140)) (node (lf 1450033) (lf 1099008067021611234) (lf 3408193) (lf 557064)) (node (lf 1564859) (lf 140203907735759) (lf 131956428505155) (lf 122052099571724))) (node (node (node (lf 10404369013426366930962) (lf 10738073632) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16040714439) (lf 70926889607277) (lf 9371954901322555981888)) (node (node (lf 1482921) (lf 1153042459476590672) (lf 1482921) (lf 1482921)) (lf 12913288357932669026334) (lf 3383707) (lf 1153030364848504883)) (node (lf 1080969475564830864) (lf 57731273498665) (lf 3244369) (lf 17180917768)) (node (lf 138551351525532) (lf 141303419347177) (lf 123154966773804) (lf 1153052355081388044))) (node (node (node (lf 51129505521677) (lf 8117459201921619902512) (lf 51129505521677) (lf 51129505521677)) (lf 16376307922) (lf 70927023726655) (lf 1144050658216755320)) (node (node (lf 57727112241161) (lf 9445732885811436437596) (lf 57727112241161) (lf 57727112241161)) (lf 70925010329681) (lf 3326223) (lf 84664140267528)) (node (lf 1515687) (lf 16040960235) (lf 3539301) (lf 84666958954508)) (node (lf 17114325167) (lf 2023635) (lf 138551888052348) (lf 120952453627924))))) (node (node (node (node (node (lf 1161964990027153414) (lf 120952453726228) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 11806492703664705568800) (lf 8389599349) (lf 1144037460319125600)) (node (node (lf 14832345243) (lf 999895880608383024) (lf 14832345243) (lf 14832345243)) (lf 122609976631495) (lf 141304358887647) (lf 9298276029010826690656)) (node (lf 10920940892388331929608) (lf 70925010313249) (lf 3162395) (lf 127550328242184)) (node (lf 1466519) (lf 2056427) (lf 3309933) (lf 1071941381091704844))) (node (node (node (lf 1441937) (lf 87971265249306) (lf 1441937) (lf 1441937)) (lf 178126521409602) (lf 974935) (lf 8265006128515753967656)) (node (node (lf 999903581619609750) (lf 140746078945348) (lf 999903581619609750) (lf 999903581619609750)) (lf 14832853147) (lf 70926889590849) (lf 12013142028)) (node (lf 4228259887) (lf 128658297356515) (lf 3309873) (lf 87965493886984)) (node (lf 12416622745) (lf 1135037413930598604) (lf 3539321) (lf 1071953475719790604))) (node (node (node (lf 117658348617879) (lf 792721500716531744) (lf 117658348617879) (lf 117658348617879)) (lf 181426532859970) (lf 8523849851) (lf 1080969475765305396)) (node (node (lf 123705863938201) (lf 9445732873716808532038) (lf 123705863938201) (lf 123705863938201)) (lf 123709890928845) (lf 141303419248833) (lf 792721498770374688)) (node (lf 1369121227842879528) (lf 108203214755541699262988326) (lf 3195205) (lf 655368)) (node (lf 16980123835) (lf 9372026984762366017710) (lf 864776900026302492) (lf 14764703756))) (node (node (node (lf 119859250954395) (lf 1153009474127659040) (lf 119859250954395) (lf 119859250954395)) (lf 22549364817) (lf 16980599021) (lf 9372062987713613070400)) (node (node (lf 2751782947) (lf 1071986461069115472) (lf 2751782947) (lf 2751782947)) (lf 140202699579551) (lf 3178765) (lf 120952453726259)) (node (lf 1482931) (lf 136904835915945) (lf 3359063) (lf 1071984262045827080)) (node (lf 4362592287) (lf 1153054011731804336) (lf 109964048859200) (lf 990876586591076372)))) (node (node (node (node (lf 319495) (lf 140746078945300) (lf 319495) (lf 319495)) (lf 12953575585) (lf 8389566565) (lf 138554572406908)) (node (node (lf 2214846491) (lf 129754184122416) (lf 2214846491) (lf 2214846491)) (lf 1108003719927611542) (lf 9445881521099734106302) (lf 1144050660901109880)) (node (lf 15637815465) (lf 123710025212065) (lf 3277089) (lf 84664140333064)) (node (lf 1368215) (lf 68726792429613) (lf 3309935) (lf 10737680396))) (node (node (node (lf 1812111379) (lf 10335322138) (lf 1812111379) (lf 1812111379)) (lf 1468229559387742274) (lf 2023639) (lf 1144024267790204968)) (node (node (lf 35736342749213) (lf 15972810820) (lf 35736342749213) (lf 35736342749213)) (lf 9224371956933029675162) (lf 14167680481138641207360) (lf 4563820564)) (node (lf 11142328850567662002214) (lf 59930430971973) (lf 3359031) (lf 990879885126008840)) (node (lf 16711688377) (lf 1648386740300103782) (lf 3416479) (lf 130849266237452))) (node (node (node (lf 31337759285257) (lf 87966299488288) (lf 31337759285257) (lf 31337759285257)) (lf 1794255) (lf 8523833403) (lf 1144024268998164538)) (node (node (lf 7084274890716363292816) (lf 15570108496) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298167940976811278492) (lf 9482761497348356702400) (lf 12013797408)) (node (lf 132503030849705) (lf 131407143526599) (lf 3342661) (lf 130849266335752)) (node (lf 12953493661) (lf 9372022478413690945710) (lf 1116978479159509020) (lf 15972810764))) (node (node (node (lf 18143888236557) (lf 8191345248612301635616) (lf 18143888236557) (lf 18143888236557)) (lf 14430150867) (lf 17249050861) (lf 1144037464077221984)) (node (node (lf 6912598055) (lf 140752253354076) (lf 6912598055) (lf 6912598055)) (lf 9371954918371161129118) (lf 3293453) (lf 129750358917200)) (node (lf 1515701) (lf 136905372803273) (lf 3162463) (lf 4563566604)) (node (lf 8523341855) (lf 1007715) (lf 1135012668878323776) (lf 10737680404)))) (node (node (node (node (lf 17985404941) (lf 999920069864292372) (lf 17985404941) (lf 17985404941)) (lf 12953460897) (lf 16980582645) (lf 1144052853481914492)) (node (node (lf 88521357615255) (lf 8707863098672456384560) (lf 88521357615255) (lf 88521357615255)) (lf 6241869851) (lf 2105473) (lf 7986053128)) (node (lf 1917102) (lf 123709958095008) (lf 3408169) (lf 163848)) (node (lf 4362543157) (lf 139104396091627) (lf 3506547) (lf 1062937480237678604))) (node (node (node (lf 46732801155093) (lf 1044919782925271066) (lf 46732801155093) (lf 46732801155093)) (lf 117661570236615) (lf 13872528070710259417144) (lf 1116998268757737516)) (node (node (lf 53330676293663) (lf 1153042459476590660) (lf 53330676293663) (lf 53330676293663)) (lf 68725718605853) (lf 141304359002305) (lf 974868)) (node (lf 131403519221927) (lf 15906676963) (lf 3391803) (lf 11811553288)) (node (lf 9150449853405299277976) (lf 140203907735787) (lf 3539327) (lf 1153030364848504844))) (node (node (node (lf 12349341849) (lf 1062937480237973536) (lf 12349341849) (lf 12349341849)) (lf 15906611405) (lf 17114816699) (lf 1080987068756918336)) (node (node (lf 8265006124671624741008) (lf 999920069864292432) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 53332690001951) (lf 3252619) (lf 12013142084)) (node (lf 1080969475564880040) (lf 9076870068535266164902) (lf 3195211) (lf 15570108424)) (node (lf 105565599989916) (lf 141303419363561) (lf 109962438246440) (lf 1071977664975962124))) (node (node (node (lf 51129237069837) (lf 96762392510512) (lf 51129237069837) (lf 51129237069837)) (lf 51132995510293) (lf 9445872513900345131228) (lf 1144040762612105318)) (node (node (lf 126455515512999) (lf 140753058660456) (lf 126455515512999) (lf 126455515512999)) (lf 53332690051153) (lf 3244303) (lf 999920075568562268)) (node (lf 974887) (lf 1925227) (lf 3375461) (lf 140746078453772)) (node (lf 12819325103) (lf 2007267) (lf 126457260146790) (lf 96762392346644)))) (node (node (node (node (lf 18119639046) (lf 1062971565098647572) (lf 18119639046) (lf 18119639046)) (lf 141300197630113) (lf 9298276040562678857908) (lf 1080980469271134236)) (node (node (lf 122608365592731) (lf 655428) (lf 122608365592731) (lf 122608365592731)) (lf 8255135771) (lf 70927023808609) (lf 5369126920)) (node (lf 59926672416781) (lf 6913040483) (lf 3359023) (lf 84667764260872)) (node (lf 8120705081) (lf 139104127590605) (lf 3408249) (lf 11811553292))) (node (node (node (lf 5838725143) (lf 129752707727386) (lf 5838725143) (lf 5838725143)) (lf 15570903238) (lf 9445854497302812360888) (lf 1135043453861691436)) (node (node (lf 10625756967207516209176) (lf 1153030364848586822) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 12839366271999406669852) (lf 141304224751857) (lf 130849870561300)) (node (lf 26941189365801) (lf 1892455) (lf 3440961) (lf 120952453627912)) (node (lf 1532059) (lf 140203907735727) (lf 109961364504600) (lf 127550328799244))) (node (node (node (lf 102815008792731) (lf 990879885126402080) (lf 102815008792731) (lf 102815008792731)) (lf 16040845519) (lf 70926889492573) (lf 1117024661869101120)) (node (node (lf 15369412777) (lf 1044957166320730192) (lf 15369412777) (lf 15369412777)) (lf 140202833862875) (lf 3178761) (lf 1153030364848906310)) (node (lf 434227) (lf 66527500754985) (lf 3293521) (lf 1044956066809085960)) (node (lf 138550948823196) (lf 132507057856689) (lf 16107307052) (lf 720660604922314772))) (node (node (node (lf 51129237020685) (lf 8560181059691454447664) (lf 51129237020685) (lf 51129237020685)) (lf 134155184283858) (lf 115457138711704186634747966) (lf 1144052857240010876)) (node (lf 31339370061833) (lf 53332689952801) (lf 3227925) (lf 4563501064)) (node (lf 1515671) (lf 15906726115) (lf 3408231) (lf 84667764260876)) (node (lf 1581121) (lf 2056371) (lf 139651399680126) (lf 130849266237460))))) (node (node (node (node (node (lf 73735) (lf 122052099571732) (lf 73735) (lf 73735)) (lf 11806492703664705503264) (lf 8121131109) (lf 131956831551590)) (node (node (lf 14832378013) (lf 1062946276331094064) (lf 14832378013) (lf 14832378013)) (lf 122609976631447) (lf 140204578824415) (lf 9372063005305799114848)) (node (lf 11879653543) (lf 70925010214945) (lf 3195163) (lf 129749619933192)) (node (lf 1564839) (lf 1941613) (lf 3342701) (lf 1153006175592333324))) (node (node (node (lf 11812470929) (lf 8117288053041151606810) (lf 11812470929) (lf 11812470929)) (lf 178127595151426) (lf 2040055) (lf 9150449844055423057960)) (node (node (lf 999903581552459926) (lf 14764703812) (lf 999903581552459926) (lf 999903581552459926)) (lf 14967070931) (lf 70926889394241) (lf 1466380)) (node (lf 7449485359) (lf 1876069) (lf 3375413) (lf 891800691847462920)) (node (lf 16711622837) (lf 1135039063399366860) (lf 3187075) (lf 557068))) (node (node (node (lf 1253401) (lf 96767761055776) (lf 1253401) (lf 1253401)) (lf 1695949) (lf 8389615707) (lf 1144024268595511348)) (node (node (lf 123705863938193) (lf 9445777909713082318918) (lf 123705863938193) (lf 123705863938193)) (lf 9298167940976811344076) (lf 9482770506747171700960) (lf 792721503333777440)) (node (lf 1369129474381430828) (lf 131407277777123) (lf 3227973) (lf 120952453726216)) (node (lf 12550840477) (lf 8855513644349823500462) (lf 1008892088102420508) (lf 14898937868))) (node (node (node (lf 119859250970779) (lf 120957017227296) (lf 119859250970779) (lf 119859250970779)) (lf 22549364817) (lf 141304224719085) (lf 9372081002112122585152)) (node (node (lf 3154452519) (lf 122060555403356) (lf 3154452519) (lf 3154452519)) (lf 9371954918371161194702) (lf 3195149) (lf 120954265763920)) (node (lf 1532083) (lf 136905372803301) (lf 3424599) (lf 84664140333068)) (node (lf 8523358271) (lf 1153054011597586608) (lf 1008911879311720512) (lf 1062934181702746132)))) (node (node (node (node (lf 581639) (lf 14764703764) (lf 581639) (lf 581639)) (lf 141300197744801) (lf 8389566517) (lf 139654084034686)) (node (node (lf 6375612447) (lf 140749300564016) (lf 6375612447) (lf 6375612447)) (lf 1794139) (lf 9445881521099733975230) (lf 1144052859924365436)) (node (lf 15637881001) (lf 141302345490593) (lf 3359011) (lf 87963077869576)) (node (lf 2023575) (lf 1639378441399517284) (lf 3342703) (lf 990879885126008844))) (node (node (node (lf 46730922074131) (lf 10335420442) (lf 46730922074131) (lf 46730922074131)) (lf 1468220762288046086) (lf 113643749955258445950943288) (lf 9298167911833444024360)) (node (node (lf 53328528793629) (lf 17180917828) (lf 53328528793629) (lf 53328528793629)) (lf 1810525) (lf 141304359002361) (lf 7986511892)) (node (lf 11879702695) (lf 64328745918533) (lf 3473719) (lf 1044923081459761160)) (node (lf 12416524441) (lf 1648378493627318318) (lf 3539325) (lf 140746078846988))) (node (node (node (lf 10330428900450345598996) (lf 10737975328) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1925327) (lf 17114833147) (lf 1080987068354265146)) (node (node (lf 8264866511433774596240) (lf 15838576720) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298154428528259072156) (lf 3162371) (lf 12013928496)) (node (lf 132504104607919) (lf 131407143297191) (lf 3162439) (lf 140746078945288)) (node (lf 16980123829) (lf 132507192107241) (lf 1134992877669023772) (lf 17180917772))) (node (node (node (lf 51129505521691) (lf 8781641058972081029152) (lf 51129505521691) (lf 51129505521691)) (lf 14698602707) (lf 17249050845) (lf 131956697792612)) (node (node (lf 11745435815) (lf 129757271130206) (lf 11745435815) (lf 11745435815)) (lf 9371954918370892693662) (lf 3326221) (lf 15838576691)) (node (lf 2007221) (lf 136905372803241) (lf 3318163) (lf 5368872972)) (node (lf 12953575599) (lf 111830139851395718072385586) (lf 1144019868133081152) (lf 990879885126008852)))) (node (node (node (node (lf 17985536013) (lf 1062970465587003412) (lf 17985536013) (lf 17985536013)) (lf 17248559281) (lf 16712114405) (lf 131954818351128)) (node (node (lf 122606352326811) (lf 13288128580) (lf 122606352326811) (lf 122606352326811)) (lf 8255168603) (lf 70927023841401) (lf 3422715912)) (node (lf 15704998062) (lf 1153045214564941984) (lf 3424553) (lf 120952453234696)) (node (lf 3825639449) (lf 139104396091621) (lf 3539315) (lf 1071944679626637324))) (node (node (node (lf 10182981059645553156114) (lf 1153006175592775706) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 126457663258823) (lf 141303956283625) (lf 1135012667535654956)) (node (node (lf 53328528777241) (lf 1153043558988234820) (lf 53328528777241) (lf 53328528777241)) (lf 53332555767837) (lf 141304358969569) (lf 120954265763860)) (node (lf 131404458762415) (lf 15906709733) (lf 3522875) (lf 990888681219162120)) (node (lf 1531963) (lf 140203907735783) (lf 3309953) (lf 655372))) (node (node (node (lf 50029859676187) (lf 1071944679626932256) (lf 50029859676187) (lf 50029859676187)) (lf 15839494349) (lf 9372081034554964132026) (lf 9150593972437638709312)) (node (node (lf 8265006124671490523280) (lf 1044956066809086032) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69825498701855) (lf 3326211) (lf 1466436)) (node (lf 1080961229026295952) (lf 1908841) (lf 3178833) (lf 15838576648)) (node (lf 138551351525556) (lf 132507192074417) (lf 1008898685172187176) (lf 1153042459476590604))) (node (node (node (lf 18143888187405) (lf 11811717168) (lf 18143888187405) (lf 18143888187405)) (lf 12544308438262509879316) (lf 2089087) (lf 136355549610104)) (node (node (lf 1384489) (lf 130857722298476) (lf 1384489) (lf 1384489)) (lf 70925010329693) (lf 3260687) (lf 1071984262649856104)) (node (lf 93696104730989123072213014) (lf 7449976939) (lf 3391845) (lf 720660604922314764)) (node (lf 12819325087) (lf 2007251) (lf 16107765904) (lf 11811553300)))) (node (node (node (node (lf 18119770118) (lf 1153043558988234772) (lf 18119770118) (lf 18119770118)) (lf 9445602264933327044768) (lf 991351) (lf 1080987066340999196)) (node (node (lf 855771900802187414) (lf 120952453726276) (lf 855771900802187414) (lf 855771900802187414)) (lf 14967087323) (lf 70927023808577) (lf 417800)) (node (lf 164933992316973) (lf 6778806307) (lf 3457327) (lf 10334978056)) (node (lf 3825541145) (lf 1135039063399416036) (lf 3424633) (lf 990888681219162124))) (node (node (node (lf 10671562903) (lf 140747824168986) (lf 10671562903) (lf 10671562903)) (lf 15570903238) (lf 1153058410315284664) (lf 1144050653250650156)) (node (node (lf 123705863954589) (lf 129755660517446) (lf 123705863954589) (lf 123705863954589)) (lf 12839492374438441861148) (lf 141304224686305) (lf 84667764465690)) (node (lf 35737416622125) (lf 61029942616135) (lf 3522881) (lf 108857020432392)) (node (lf 2056379) (lf 132507191861423) (lf 711654512695427100) (lf 129749620490252))) (node (node (node (lf 102265185861787) (lf 999887084515360800) (lf 102265185861787) (lf 102265185861787)) (lf 22549364817) (lf 14020102025499227619436) (lf 1135039060378615872)) (node (node (lf 1876137) (lf 1071978764487606352) (lf 1876137) (lf 1876137)) (lf 140202833862871) (lf 3211529) (lf 655411)) (node (lf 483379) (lf 66527500738601) (lf 3342673) (lf 1062970465587003400)) (node (lf 138551351476380) (lf 141303419314353) (lf 109962840899630) (lf 84666958954516))) (node (node (node (lf 10478164982626875818004) (lf 8707755012281399296048) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16376365269) (lf 115457138711704186634616894) (lf 1117024664016584800)) (node (lf 57727649128457) (lf 70925010329633) (lf 3375385) (lf 98312)) (node (lf 2023609) (lf 1941739) (lf 3457383) (lf 10334978060)) (node (lf 70922862469153) (lf 1859795) (lf 131956428898400) (lf 140746078846996))))) (node (node (node (node (node (lf 4764803079) (lf 127550328799252) (lf 4764803079) (lf 4764803079)) (lf 11806492703664302850080) (lf 8121131093) (lf 1117019161089736806)) (node (node (lf 120957017759898) (lf 120958090969136) (lf 120957017759898) (lf 120957017759898)) (lf 118211661586583) (lf 140203773386943) (lf 9372081019704308629600)) (node (lf 15637749927) (lf 12987084341976450695200) (lf 3522845) (lf 130849265778696)) (node (lf 1564823) (lf 68726792478821) (lf 3211631) (lf 792721498568917004))) (node (node (node (lf 11812470929) (lf 96767358402586) (lf 11812470929) (lf 11812470929)) (lf 1459221260487139394) (lf 2089207) (lf 9371810772940340330536)) (node (node (lf 1318945) (lf 14898937924) (lf 1318945) (lf 1318945)) (lf 16846151899) (lf 70926620958785) (lf 974860)) (node (lf 7449468967) (lf 57731139264581) (lf 3391797) (lf 87966299193352)) (node (lf 12953526441) (lf 1957999) (lf 3219847) (lf 120952453627916))) (node (node (node (lf 13745439023113) (lf 8707655924293503942688) (lf 13745439023113) (lf 13745439023113)) (lf 1794253) (lf 8389615675) (lf 1080987067951611956)) (node (node (lf 123705863905425) (lf 14764703824) (lf 123705863905425) (lf 123705863905425)) (lf 8265136760400524181660) (lf 9482770506747171700928) (lf 87965494042656)) (node (lf 106114751783081) (lf 131407277777095) (lf 3260741) (lf 122052099571720)) (node (lf 16980074677) (lf 9372026984762365821102) (lf 1026906486611935260) (lf 15570108428))) (node (node (node (lf 1286173) (lf 122056528871456) (lf 1286173) (lf 1286173)) (lf 5839167571) (lf 141304224719069) (lf 131955624050772)) (node (node (lf 6912548903) (lf 127558113624156) (lf 6912548903) (lf 6912548903)) (lf 8265145767599913156766) (lf 3244301) (lf 127550328799283)) (node (lf 1387172460663054386) (lf 132506789388489) (lf 3277149) (lf 87963077869580)) (node (lf 8523341883) (lf 1007733) (lf 131954281414720) (lf 1153006175592333332)))) (node (node (node (node (lf 145137145552902) (lf 15570108436) (lf 145137145552902) (lf 145137145552902)) (lf 12953526433) (lf 7852564565) (lf 1135043455203901560)) (node (node (lf 6375596059) (lf 8191345257408394657840) (lf 6375596059) (lf 6375596059)) (lf 6376104027) (lf 9445881518900173848766) (lf 3422650376)) (node (lf 1044936280432255142) (lf 141302345474209) (lf 3457315) (lf 108856348934152)) (node (lf 9076653869361316282518) (lf 1639370194860933164) (lf 3482023) (lf 999887084514967564))) (node (node (node (lf 46731190509587) (lf 990876586591518746) (lf 46731190509587) (lf 46731190509587)) (lf 1468229558381068294) (lf 13872528070710259515448) (lf 9298275998224501112872)) (node (node (lf 35736342749209) (lf 999920069864292420) (lf 35736342749209) (lf 35736342749209)) (lf 68725987057755) (lf 141304359002353) (lf 5369126932)) (node (lf 12819243183) (lf 13134604257418583777378) (lf 3522871) (lf 1062937480237678600)) (node (lf 16711622825) (lf 1648386740300103726) (lf 3359103) (lf 13288128524))) (node (node (node (lf 10738671766) (lf 990879885126303776) (lf 10738671766) (lf 10738671766)) (lf 1925339) (lf 17114816747) (lf 131954818678848)) (node (node (lf 8265006124671624773784) (lf 15972810832) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9298167940976408625308) (lf 3195139) (lf 990888681219186736)) (node (lf 132503030849681) (lf 9076870068535266394278) (lf 3227975) (lf 14764703752)) (node (lf 16980123805) (lf 141303419363565) (lf 1144000076923781148) (lf 999920069864292364))) (node (node (node (lf 15944730714125) (lf 9445723845626832846880) (lf 15944730714125) (lf 15944730714125)) (lf 119861130461395) (lf 16980549869) (lf 1144039663100477540)) (node (node (lf 15503532199) (lf 140752387571806) (lf 15503532199) (lf 15503532199)) (lf 9371950412022486253726) (lf 3162383) (lf 15839158380)) (node (lf 516153) (lf 9150666052579048063144) (lf 3375457) (lf 163852)) (node (lf 12953575583) (lf 2023669) (lf 123158725263456) (lf 1071944679626637332)))) (node (node (node (node (lf 147337511141389) (lf 1071977664975962132) (lf 147337511141389) (lf 147337511141389)) (lf 17248559265) (lf 16712114357) (lf 131954818383900)) (node (node (lf 122606352326807) (lf 1044943972181000260) (lf 122606352326807) (lf 122606352326807)) (lf 6376087579) (lf 70927023841377) (lf 16576053256)) (node (lf 1917114) (lf 140752589668512) (lf 3375405) (lf 127550328307720)) (node (lf 8120639541) (lf 132507057823949) (lf 3252619) (lf 96761587040268))) (node (node (node (lf 2080579607) (lf 120956614574106) (lf 2080579607) (lf 2080579607)) (lf 126458200178887) (lf 141303956185273) (lf 1144019866924613676)) (node (node (lf 53330676293661) (lf 1071984262045827140) (lf 53330676293661) (lf 53330676293661)) (lf 68725987057693) (lf 141304358904033) (lf 129749620252692)) (node (lf 1071961176731410598) (lf 16443613413) (lf 3350935) (lf 1062946276330831880)) (node (lf 1414197357364863026) (lf 132507192058031) (lf 16107307075) (lf 120952453726220))) (node (node (node (lf 10404368998033204142098) (lf 108862389141536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14966972615) (lf 2072701) (lf 9298167925027583557696)) (node (node (lf 1306097771362959395) (lf 1071977664975962192) (lf 1306097771362959395) (lf 1306097771362959395)) (lf 52232909938719) (lf 3547567) (lf 140754065293380)) (node (lf 1080969475564880016) (lf 66527500755045) (lf 3211601) (lf 15972810760)) (node (lf 1135012671697354908) (lf 141303419363505) (lf 13422952492) (lf 1153043558988234764))) (node (node (node (lf 51129505521685) (lf 891809488611885104) (lf 51129505521685) (lf 51129505521685)) (lf 14765695186) (lf 70927023726687) (lf 139654084493438)) (node (node (lf 26940786663433) (lf 140753327095916) (lf 26940786663433) (lf 26940786663433)) (lf 53332690051105) (lf 3293455) (lf 1342275592)) (node (lf 1564857) (lf 8255299691) (lf 3457381) (lf 792718200033984524)) (node (lf 17114325179) (lf 2007219) (lf 136352864796792) (lf 557076)))) (node (node (node (node (lf 18119770142) (lf 1071986461069115412) (lf 18119770142) (lf 18119770142)) (lf 565315) (lf 1040503) (lf 9372062967922403770396)) (node (node (lf 999887088878043286) (lf 122052099571780) (lf 999887088878043286) (lf 999887088878043286)) (lf 14832853203) (lf 70927023611969) (lf 1466376)) (node (lf 1433647) (lf 15504023779) (lf 3522863) (lf 990876586591076360)) (node (lf 8120639529) (lf 1080994218402152652) (lf 3449251) (lf 999895880608120844))) (node (node (node (lf 14429659287) (lf 8191345245313766752282) (lf 14429659287) (lf 14429659287)) (lf 1900745) (lf 1121531563521933496) (lf 1144052852273938476)) (node (node (lf 123705863954577) (lf 140750776959046) (lf 123705863954577) (lf 123705863954577)) (lf 12839492372788973043740) (lf 141304224686273) (lf 12013748250)) (node (lf 35737416622121) (lf 108203214782563847118798918) (lf 3547567) (lf 13288128520)) (node (lf 12953542837) (lf 140203773452463) (lf 756690508969213980) (lf 130849266335756))) (node (node (node (lf 119857371906203) (lf 1044923081460154400) (lf 119857371906203) (lf 119857371906203)) (lf 22549364817) (lf 14020102025499227553884) (lf 1144046259633373248)) (node (node (lf 1876149) (lf 1153043558988234832) (lf 1876149) (lf 1876149)) (lf 123710025162911) (lf 3227913) (lf 1466448)) (node (lf 417827) (lf 132506789404901) (lf 3490133) (lf 1071977664975962120)) (node (lf 4362592315) (lf 1153054011731837160) (lf 109963243552820) (lf 84667764260884))) (node (node (node (lf 10805813403) (lf 11811815472) (lf 10805813403) (lf 10805813403)) (lf 1761367) (lf 115457101795695841518534718) (lf 1135039062526099552)) (node (lf 57728185999369) (lf 70925010313297) (lf 3408153) (lf 120952453169160)) (node (lf 1564851) (lf 16040943843) (lf 3539303) (lf 990876586591076364)) (node (lf 11806208975238511067168) (lf 1859763) (lf 1117015862554853472) (lf 1153030364848504852))))))
set_option maxRecDepth 524288 in
private def p14130 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9ba14dc075132a240214cc299053609d4287c55f0a1d147628e812a89eb142c27a49af811a006a2ddc04f0b7526b600d890b0025245e1bc89169357001400749a9865626964d280129203012400742b985ea0ae220bc9411201069620b81a49347268c48649a7811e007a4d2c9410449268e27884e500292686015806f052d267e18f83c4933b03d400845ab86f209641e685aa834b069421e499b86f218c24ccc9830039265e4c1890c8af715ec2a9832e932b1624009499380f609cc145446588ca10024c8c2730445263e0fb845309212636122824d073d15f62be817493170de41e8839e93130a3c15d49878512010a4c2c4ed0025260e08f862692db120c1724963805601c402b492d9212006a2cbc3290b2d24ae1c382be922f096c48b456d800a246229cc56d0af514ce29985388a6b14d42d9492980f6005a480c273044d23ee24184c88cb70a4c02cc02b00b10cf619e822e8b6b0e042d8c2590b570d1c1e245a9800a006a2d3c11b00290d1612c823286630cc41a283228b4b001400e459781ae05d2000c001003516561ba8125075d164e00284e31212007227dc21f09f5164612d896c8b1f01bc4964577884223ea1a1c42106850cfe210833e868310841a04223843e088a113c21f044d089610f82248503108c140457188462402217c41d085d10ce20e8432885b1074216447d883e11f223fc41f08fd11ee20f847a84570884115422f844208ba29fc3570ce908b6110822c8a6f096c4b145358a7e14d228fc53f0a3d141e29f85068a0314fc28044d58a6e135227cc53709f1090e2d382428007169c001455f8ae2157a06bc58f01ad15d62c785768adb16ac2c8456b8b5616a22a9c5ab0ae914ce2d585328a3316ac28c44cf8b62133a28dc5b10a3515462b685b489a3165c268454f8b2e153a286c5a50a1913362d284cc8a5b16942b543ed8b2a0fb2287c59307d9090e2a982428a1b154412141758a5a05d206bc50f01ad133e28680d68007133c00144d589aa000a268c4d100051336266800281df10a40774369884e196a0d7c1af06d10c7e214831e921f109449443f5884a0fd247ec4291255122621384888923109c248448b884e122a21fc425087d10ee212843a8873109421c448f884e123a21ec42508790d4621483508823104447e434f88520d3a1a9c42906a512ee25d890e858f09c4163463184b20942150c2a10c61162e2b6858a93031374278800f0036011404480cc92ff0dd41d7497d8022003c0ce852892f7096c14e830b05cd138629b84e092f325d413049778102014a4bac55712e713940094971823e044a4a9c38112a5253e086818e8c630a7c200452f82ea14fc29745058b4e141221ac4350995162626e84e58b4e13922b3c5670b12151a317c451091918b6317862d093618c22cfc5ed0bca126c2f445918b220fb227dc32b09a500d601a859709f5140e28185a50a8115962cf8564886f0a744a7426b885609aa106c20d031e10dc265496f855201824b6c48705d525ae08f896092d30aa403244ed8a6e13b2285c5890a15259e1c0825092cb0a741754963853a120c18482ea92c30e040894119870204624afc247048a2576215842705c9256e1cc81dc92b3021406a4957837601824aac249048a0f4c1a383c092a704c4089421992060052106c20d0432063a481c90307212546472830110cd148e2b68522923f094c48f493180ea004a2c1c30104c90bb62b6858285d30bb412582e88773093412782e687670ee41d9825089df109c0fb8930891b109c24644db801e13bc2d284da814b05ec0bb80a4929f0c2c165494d8a86155a4a5c0151293097c4a3c4ed0a6e157226fc59709bd16062d385809227109448945af8b6216ba4a2c425035e10ea14bc297011e015a4a1c9410029150e2d385428517250c009426b84d60a2a4a1c223128313b429b854a8a7b14f429f85ac927f00cc0b445318b6214c249ec0730fb903be0778350927714e40ff492f884a06bc4974369884a0da421d4939884a24ba487c425035e104c1b6843a8b3b07e41e24529820205d4487851089af135c294416982b605a2295c427089a1222218c175086214ac2d88598830f14ec2cf859c8143149c2cd409f813e061c050477580e21dd249bc4d70a7924d603787ce8afb163c2be4933884a105c0d2843a89ff149c27f431f863e0d42293c5ab0a4d24c6229848c89b3136429581748a2b167c28a44fd809a05d448784fc925f104c21d47db80f21f6a496c07300d61fb2345c165084e114c2004689888e05722b1c5b10ac5196e226848a8c4f0df4089403f807e0142312c26b04f1014e151805e809f014c0bd804e8c47189c311849b0c49151632d868909321a2a220c5970a890fd60d5844084fb10940d78440835b069c0d680d284ef09dc1fa827c8a3b163c28e492b81e20c7c1a74929882a10e2290c14309ca169c290492782620f12492c21f06560892269c01509ce134c2a28224924713a4490c5890acd247e1be8250923b0a94200491b801a2466092801c922f0aa41284915800e0042489c413087924460d4821c8a9b16942a6490f8b6214aa486c00d0039242e27189098b4a13ba483c5a50a05241628285a709e1240e2c1856d09d506de0ef815d82ba06da480c267050123fe21480ef031d23f60c9816782b6059a47dc31b0681) (ReplayFast.packedGroup 6 0x253a2c3c3750aae161c13183af08ea28c2533c1bb02212996108805a904b0a8c03047db81060b222c7c58f0fb601d403d88248fb7163c3ed87e294c7084c0ee43a1848e093c1d0496384a60e741c983a28acf09cc2b389908a0726442818962928325044c849bf937e0982530c37d073d21c617982ff10e1297e2148236849b09141264a5d800e0aa252dc3db0ad123e60848a1a90630a4c147883080c70594031441985f60c1447c4279883209e2505ca0b0445292e1298a4a94b3091c12783a294af155c50e4a1b82d60382480c90104c9281e2158041031d016e0ea805b03b9277e1298471010a10da4a6c225129a28724e6c32508ae0e7229ec4990a7926ce0cd89cc888f14ac4ef442d881610b20cbc4a3088d00ce0ca8032830f100c0c340a1832e02824c9c21f1325035e0af80d6899f057c267435986b2286a32dc30f140d0dfe038865a86630dfc19841af882a06ba126c24d07411a6e17882ca89a30df410f816102be1344129847107460c94524869b000a26ca52ac325149117b630885ed0946184a51ac25314691a56109815889a31a5410f816102be1a8400284d109e62662529c1a506dd157e12b855e94a30c941d14a4f854602041654a4d8112255a4ddc4711375292e1be8471074529264da8224948f094c2388a4586fa0e824ccc005133129061ba83ac93c309c434ec9b504451a5634e8694826304c450c469d80f6087c0b0815f0d3a13342a0855504460ad412f86ae8d3b001434e4695843e271c01a80050d29271e0b0815f138e004a2cec59d0781056e08f8a18806b05840ad89e104e600d220bc41713c100d603d803509cd0b1e11182c70025157610f828a89ab087c0b0815f000a098426a855c937b001c00749bb8546020c16642f780ee0bda0dcc1b9025e044208ac37d037204524a0c9411251262608f85a4930315042a5890909c2279a493c005130116b61be8988879300144d740fd81fa0f244924535823e26f223dc38107aa249a225c2fb04bd0f264dd854a85870a3c28641e7858609da0aec1e70896057429a847a87870f2412683c28143290405085ac93bf123c27781f103b114f6221853d13bd10b61c5845c833f10141ae819f0859290e298868882d310340b444478336100c22382030a7b14f422e4a418812059a50ac409142907e60fc848e947f24b40094a3d8a4e059a480c9010aad28ee0468838932b00144ca801093b70f444ed4a39864a26923f5ca3900d601bc3f54a398fc201d44114a37811e022c4334a3588e20e82519c0710ef928c617882ea93af275c1304143828606640a24a25800a03f45124a2f854610f24abc2a30106255a516c089003128ae4848a0089ef13dc00e49c393860972514c00504c2155c2aa855909ca242426f80130036003c0338089008a033a27bc4f70b160eba513c005144b09844e0801092b309844e089148127084c4ac405f8126017a511c37d13c5288619b83330801287e4a489e0943b0bcc13149cf848e273a0d1c1a300a1286e073834386360d0a154c5570aaa15642a1854d09be0aa41124a19837604524c2c9b51249015e149806d00ad0e4e129824f07260b3247ec007045d0b1e03382c68ad30cd41ce435f86be23f215ec2bd130a15a250bc46b07390b1614e8309058928560cb842e9427001427184e71212137c00e801b0022003c01b81e901ca067427e49c9800a27240074a1184ce09d2507c949002510c61ae80f70861136e00284db0b512836035801288cf023c2d441d782ca058c0eb443588ce10d22bfc08503b1147e28f857e9417253412f4a09800a136c00e4a07810a281623682c883af021410b846d03ad280e04282c89403155413049ff89ca27f62ab82608b5f0f3c4ed4019800a00622b7c5af0add26d64a682608b5b10244da44d789ae16b24a1c943044527ee2148427078127e6002801093ef00144ee49f59212243214bc905052d27ce314866d06ba19d24f8c3750a1924b6002892d09c527be08d8390857701ec4f08923057527b62a1899092070a3c12142cf801a08ba164c2c9048e0b3a00bc903002d27ae006822c92c70a4c4b149e986fa045a2b3c5670575279e00285a50036004400781e9006e04ec072897c93cb09244f1c1bb022d278603d80129257001c11644d380e6004a113c21f04e601ec00984e309ce13a42868441124224ac113443d8376018a1d2c48f091205dc1f8843c873b0e7412483a4869f03c41a744af843e134a1b4c4af03f20eec1b449df8932079410143f98766122a1f7c3ef07f209e24e6c407093a27342174033806e00cc026418783c6128c0cd842f030e080a4eec261138a00724edc37907411466226848c8a27040408e85190a25276614e825b04a1275e4e2890c93ab001c19ec33d13a7153c13049d180f225d42c145538202154c19749cf849e0e7a2a9c5530a2527360c3820092db0c244b649cb80f2004a4e4c9c104bd25b612d896c938f134427349c589f215724e1c50d0aa92706270855c85530aa411742c588d20b122a7c54f0ab126fe4a3801485530d6448a40a38552028a4dec0f502a926ee270801093630a9c4d849b9801a006a4dbc125003d0bde13989910ace0bda4dac197085926ce26a854b044926c61c182509313094c1cf438f86ea0e3a480c4e51261157e14e891e85ef0bdc4c44285850a)) (q (ReplayFast.packedGroup 6 0x89419280be80a7047c1ea814d06c20dac0298743053300d45048a7110b1014e08f805313ee1d62029c11f006a0974010875706ea09842ab855b09ca162c00983af00ce090c18c831704ae08dc16f80530fd5097608f89f6848711d42cf849d093e17fa0acc10b07ba05620fbca410b16156c13041d785f209720d1c5271275053e49082be80fb071c08b403580fa13ec03e803512a604e44df87490dd21b9c0eb88e080fb00d40d1807d0372254c0a7838507be0cac11284410ab209842a482ed053207dc12188d085330cac11284410ab2098446742438426115c531824303b101f601a829912a6029c09c88e1100e1ba437387490afe004c03e806f023e299c419429992a610d43a94275851208da121c1bd1266122c2a284a30a1d07de1ba838c829f019c4d44093929e098201ac1f70126068c01a407d843e28242d284f109ca150c009822504460cb419483890062090c35786b104d20ac414c827500fa141c2b040f38aaa156448484df13cd031e26e84f113cd00d61aa80350426031c22983d504c213542ab855b0aaa156427285430b16242426f8013044a088c4f389ab07120eac01886ba818f042c10f82610aae15542728543002608941118067064a0e2413880e1018e14340a7828d056203cc03782cd94ce1c72079c7150226044412481c70599031e13085570a860894192810b02a6047c05fc0e1034a0dc41b7823906760d1c130855b0b1629043ab403586ee0f540a78743000a233c1ba8355043e299c01a80bf064a08944d285490a82152c2c589090a1a13841d5801b13ce015435e40bf810a04440b28113049e09240dc810b01c223e40b681c7017d00d61ba8a6b092215242a5858b09c20eac4f386af006a1b8a05fc2cb059a031c05f827107de18940218223031e1504079854d06760d2416788b886ef084c0858153023e254c3a188cf06ea169427c854b0b1a08941d683250676294c07042b3811201820fbc213137e042c00a84e709be138c48484eb0b1612bc4a183550272087c3a1800505660f540fb88cf070e0eac2bf815f005a1aba159ca770e85086e13089c5003d04b638889410e89024e10d83550346042c096869507aa23443a1821302a2047c09c80930dba1b84467857f09ee004c23b806f119202544164093800a084c0a8811f1012007427b84f3092211dc26f880513560c2c0228092825b042c10f82b304c2155c2aa84e50a862424009822500ce0c941c4850d051a04b4037843d0e3904b614680e102c6019c34b821311f206e40a8811f025a007c0c7805500be1c2a159c9f7023e084c0a8421b937e086a149c0150b1226aa10dc10b0e86005427189090426169408f815083ef005427584e305da24244b8839083af15fc00a41a3886e075c15983d7043e14e419582250a92150417684bd0c3607dc1c684570a1a0a340d1874505860a4c21241bb837625ba0d1c21b06ee02140a78a63012600f40d144bd865608942a584e109da1504484821b000a003c4d4804500ce1bd426989930036022406784bd03b206ec3ef46f5800a086c37a830f118d1bd60678089003515fe00284e309ce242426f801b003a25f4007403d807a0352159c1d7086e14e419582250a9613842a0821b043e15fc15682b30e8e254c0fb42b3865608942a482ed0a82087c37a89530e960dd4286838d05260abc159871b00fe18722bfc539065608942a584e1043615fc18787450e8f00144ce8a2c8aff0cac11285490b16086c37a874508da254c264857f0e9611d44c7897f053a047c1bb46f5865608942a584e10a822424002800f13520044022806701ea033c53d81528c370dd44a9874a8a7314e446a8993100d14e610d821f0cb611b4138857f0516201c0dd806f106500f601e80d0886f075c4a989bf130a087c21a876306ea09842ab84e50a86090c0098223056209c432d875a886b261413084d50aae156c2aa85590a86162c48484df044a279c1c483ab0de908364638273100107de186830f0e961d1c539874483af07dc4a983dd0436042c0eb815283ef07dc10644258e361d1c04ac09500c108361ee82770e9e1c4c139807b044e186c149807f0e39075e097812d061e10d4042846d0cb6075c26584c903b210944c7820d0c4a0a7421b8097048a0b9a224c4490a7107de08581f707ba086c2298a2c89ef00141ba84f6945b29dc248c4f10a8629aa229c9f7023e054c07a8a2683ef0c3c1ee821b086a042c0a9811f12a60c3c10d808508da196c2bf84c904e207dc22984910c4a088c14e84370a8209144848a2d05cd25c61b989710b4929ee0448019823e006253cc089019d25f601b81e9024e25f253bc5a5023e054a23dc259068e11ea163c4e50a860b1a1d5c41f08420eaa412c06f00251f6e1858a028adf11b43ed429985260a6223ec08110490dde042811304920b2a00bc07b08b6005a016c02d001d02e617e81fd01710a561bb82950a1901961518064860f11f42b783068a4314842d3406193c606ec03f824f00c129d61dd83bf06dd0ba6215842705d129ce1ba82c294d729ac4004a7180922002537c375048528460f8848e8af708fc11a43ed8a5e09a41f6450f892a197a133c2670a1e284222ac48508a900b601684cc86830c6c2bd834094db08fc2fa4a6b9322231a534c29313e128c617d8950929f27c42aa4107820e) (q (ReplayFast.packedGroup 6 0x13bc08c420781ca04ec080420588be0f9c230416f840e05bc102436186ce15141b0865e87af26bc4e2844a86cf11d41b34327893a0c9a1eac0a714610c061808870832f077c0cb429986660a62098c38102610ebe20e8430871b113c128434b823e16d2000c5570002155214cc34b05310e2613089c113550dee08d89be86bf0f042ce862e83530dd44f740d1876e0d7a066c0cd01a206a402843678a8a0d9c1b0c49d06c10d9e24a865c86c3128c3464349892e1952193c4950936195a0f2c1e51365029605281ac800314144848000861b0c3447d432388d616ba162c25305890c7604589b885b70b6c47582f311a10c5e24a85ea85c3090c30142db85ea0be446342a991de232417f88e485330dec1914293800e0aa4130428b85c20b6c12841ff93a623f20f1c11f02ca04420bfc0a3070a01741fd83f702ca058c109817f010a11cc0ea41d382160cd4070418384c227142b6418186f2094c4ec417f82ca058c10981d2814706643774065830205fc0b28111022e0e0409b405d8d96017404586a500d628fc34f405d8d7e1a9402e80670146138c27289090aae1a7c0028a3f135e0224032858303c5028e033801280cb059403240638aaa098a02ec17f0306059402e80a300c5078e0b286c112d21bca0ccc16513d105ce129899a82e3042c19a8a5b03a20382096c90314ad04764ea87c68063155c2ac84e50a86137c0098223006226f207fc301143d03e6035801309ca155c22540e9860a098a071c06b00ea1f92029c4e50a86004c112822300ce014a06bc3010831033e18188d2818f19d4338835b0c51000e001831c808f09cc474402f807a0142001c04b0032000c1498754800700643aa8003002613942ab84e709be138c48489a5064e087c1458019000a26544d589c701fe03e4130802f005a011c375895301ae238c0ba81290b4900be4d580a700321ae41b2400386c20d9c1098067014e006410f813905320894111832700061adc35c80c7102a0c5c15a825f139215641b284df13f1000e002802f006228244d584dd000603a408e84cf0a2d031e1098005003209842aa85591212137c00d89ab011201144ab80cf0fca0c2c047881a80af0424082818e8003022c00080568097012c063880f1326239a063c04b01c6232c05ac2610aae139400980670331014e192827112c5012e02980e307b600542738441044a0c9405a804b0b5a04b2025c0b500a600542738441044a250c00c821f0272012c40040b580a626fa025c40f002a139c26f804b09c5014e06380e3016a078c1ed8993027200643a2817100de20bc37284d106fa2794029839e82e3087c1d740c7816a038c063802102e2031c1ed83490032087c09c81ff044a088c192838914c227942c740c78426031c0b8c3db0692264c4bc806f14461c7a063c3db02e6019c14c82230062260c50440b581c60e34010880107b60d2405a870d13a21c5205ac34909a2006409c81ff044a0c9450b817104be02d44e882ff0fe102d635a87ed016a031a1a4c5ad069206620b9c995002603d42718153121226220b8c55901e6137c0b881730a2627e21c6c1e31002084c05384d10e261acc4068a1301e6004c12f8067056a0a64111436780322332071c0190eaa038c149c00500320e3414d886881c70d9c071404b8526001402589f881c7029c00c81390eaa00544a184e70882089420784df09c6087c149800513f206741ea80e300590f5635b86b914250ebe4d2828b0713004c27384df09c6103c1c4438d803220421c4c005132a26ac025c02d0096038a14cc0050a82152c220890909c2156414c436780320d9a1c3c54306ef00c41114367919a09844ba82610aae15542ac85431212137c1118367006226ac3aa43678e321adc35c89e685470a8c042843c86cb067400285a5003603941b2404d8a02013218ec019137e2332071c0e3063a154a1b2c03703d213f21b0c0190ea90d260338a38833329540cc412f825e045218bc4f11212150c15fc55504460ad412f40c792e6031a05ac0bf04be02b605680b509b507fe2a0854b121213840ff4053864a014a14cc9ab04be006c02282f114f106662388253042a066412782710d36282a10ac4710413094c1d141ff93f214d42d241e387b6291a0ccc47112c5040e0f883c68153251c4e54083810628ba029c9810449006601a8053033200643938749065608942a584ed020500660f189250a9613842768541121206644d481ff126201ac3ef89ab14ce02a400c41ff924a150401a821f12a621841ba8909000a14342d2801b023e0154533882083c7066402988ca8333014c0cc8035130a1cb4130855709ca24c438b4199937e014c4a9843482b30f7410a815280a700d4010805306aa042c055815502a20f5410481130706044424581bf038603841b383650bf217ec2ef85f7092a028205fc5570aaa1564272890909be004c2d480a91355014e01a811f00a602fc14c873d0e4e003400e84f109ca040e4988710817f014c08f803504ba09844ee8557001a139439289310e1d014e01a802100a602ae10a815880a7014c3a1829900a7014c12e80350042042c2e9811f06aa04e405f814d04c2277410d85e30aae002c0f1819909ca040c0098515015614ec0ff405380a61d0c14cc11f05310ac648485a480a7014c08f825d017f042c13085570a86) (ReplayFast.packedGroup 6 0x8aa140c0490869081600682610aaa27744848281137104ae12d89fb123a0942068c1e90255016602c885681230dd4006822104c20e3c4ee812d0aae155409482051212153414889b9045a00ec048405981a21e2c02c8019109903463c5805901a2000c42940d181a221321ffc30110dd03463c5805901a20ffc1e88379146a1cac4c9870c8807014c4fe43ff81a21cc4218804a87ef04944ee438f94d228021a6c41d05710a060ff80eb12b20e240ce834c81230a0404840d180b2215c00380d1071e034402c83f700061e4c4c2879087ef016409c8857070a0fda068c0d10f121b1c364835501e7098407989be81a301641aa80d0871f0e3c42842818a12159414043f794921a74130829303fe256418d840f0ab2039c26f8553033a26f21c7c33d12a6215202cc05910890a5614e896c80b301643c54267852a099a197ca490d3a103c1a0404d8a06208a01cc26114ba09844ac8a490d3a07fc2aa8559081e09cc18d854d09be0cbc49589bd0af200e40ce804c82c30984524869d03fe15542ac840f0636153426f832f125626f42b98039071d016602c89be82bf057c0b084cc87d7023c03989ac87cf126424e860e87bb271420c43d992ea03a21e2c51f02550e36317838d091908be1178260863f27cc18f80c6835306a44f843bd85e60a3c031435b80f20d6a117c54f045d0ebe07683c4808f011c4084111881a044426b845c834704f40d18410871f158c2b840c9819224420c5c17b0316043a1c1c42708a106ae12c81aa86db03ec1d74205844229ba0f6c08f1045040e0f6810280ef081403b4111832604421b4c3bb0c4d0c0e181889d060a213a1adc08d13590d4e46c82f711bd0d464b589dc869b11cc28881008643260c4eb40718ef61db403887b685ab28ac48d41d1866a08fc0e842b790160bd4402420d90320be4409420585aa24f43fc420381e20c7c1e04201841a226a0e8c471072a074452a87f7114a113c3d241df854e28820e8c2771136231c40082730ccd06de01185f4833f0d441a98321090e096c1e3419b82360494290416f884a24c206dc38b08160d740cf85a10b3615d42b5832f07d610b2068c04b0f1502de31c8679069a191406885a3126e166c2b585990a62194433584a7033606dc33d80b70c32071432581df0d1102de05b82b702de08140a0838b0c56036c33741b783a2186405b820303be071c32540d18ca219ac25382010c5618e40cf866f033610bc21983e708060d6c33b867b0ce6071c068864b036e1902100c6510336129c06d82010cdd0d3633c866b0ca2129c50a86790ca210240cd8a3d0b3506be0d7839c82d30d340b442c58fc601bc3bf419588ae01bc1624169832a05a21a6ca430a4903c61e080f1078d0ae61bc83cd07810abe15c82ae861b19f433f84a30ca50a7e4a485a683af085c186406f83ae01bc4164279885610a411841d785aa01d4037882300ce0d3441589df08e2094c0eb8a0305960a7c13c8a5883af0c3c41c883d03ae014c2ab434d869a01bc41d837b104d0d36037834d1056006441d434d88e209842ab805310550ce634286870946196216ac06f00f620da162c80d00e61f8215cc2b90c6a125431942b9893a126431d42af8c7e18dc251863c852f0a3c22d82b8830b06140bb810e851b046c1c7858509da169a0dec2f3143d045e14b846680b3046c02c886881430e0c0de811680b301640508a5510b107c61418236829b27a40de8a208143212c19a8851144a1c8a02cca4b06fa04e408989e91446163c0da8823010e07c4070814d08d6070c157839906d212ec050802907c6004c2e785c30b960ef44b384e3093a0a3448380590fe10abe09c80290b9102861aa8369097600a42e085cf0b8602842e5414d81da0e740ee81a7029a0f6408741f18236292c511808713d206f41be811303e6163c09c816b038e06fc1ce80290b8e17342e1840b028216fc076810f07b20f341b6848b0b96173c0cd853c83c70c2416240fd800a03f20d5c34d046906a615781a882ff118c2004167892e0b52057c4ad0a3100ce0cd8407015e00cc27f893e82cb06ac21d416383e218ba088c40d02cd017636a80a30dbe1b3402e80350d2200140f189dc80cb019408883dd014605fc35180190da504460cc83ff07ee05940b1833902220382050c49d0141052e2c980148223052c088449b8c4618b424c84a3094a1a12248c0150b122452103c00504c227741c48a270aaa03940ce8909040e006c288847383d200dc26c430385fe0c0c42544618bfe180424a8602829b07b40a6821c80db07c424640698b1e01b43bf877100d21e32228c451123901de3bc87a700e21daa036c06d0eea1d9a036c07700da1d9222fc45f00e601c43b9445f8faa01bc40c406b90d61f3c035883e88af1dbc51987c2860f06fc4f442d588860b540f5830688a7128424b861e87ab17142de82d50b9d0bae229866c85b70f544324245848a091c17542a985b60aa21b8c33506e1114e29f8670836f07840db444f80f625e221ec2610a9e27aa21bc07312f110d604684da8863003419e4425921626ba20ec59d0a31106604689b68403101421741b7827a06dc2998200858b094c14e8469058a0b2c13880670ab90aee13982ba87f703b409b43ef946e28ec41140018002160a031c9f100c50d9e4d0890508cd089e14782268233)))) (q (q (ReplayFast.packedGroup 6 0x200a014c04f05fe0be4162893504190036030830700520da401483cf062200a41bc825900ca0f44030816b014a0f3c4998039111a003418d819e801b00a41e883cf00c224cc1bc825900ca05ac0528397070a0034011802e809f117c3c2806f0fcd00e615782cf0936013c01c8141064e1284332402f805e0352006c06700fe008c15f8231001a09842ab84e500ee004c3ea82f30fad01de2ea85d90c02036c2ff406180520e5c1e880e100c2069c160406180520e5c07083cf03ba07540da84ef00c201dc18a406186f20964014806507a20e5c07083cf03aa13bc05281dd00c20322052c1850316043c47f80ed079501de03f806700520f3c13e8397070a0bc406281bf001a099403b8556801b003441a880b0e9a0d9c46f406180520f441cb81dd01c201fc030407789ca141400987d50f0a0dfc3b9404f809e0bd417f888280c3008c052404f911e0be44404029873a037c0144043846201dc22f82c50f0a105c3f3402992a606641ce825906f227ec06082db020600a403082110902288411f81ab0452063c027804280c30c9418a84ef03b6019c18e8231045a0c0c4d2806080530b6c4a980c100520c4c108839d066e10fc262402980520c54197831b0bf90b6e060837903ba03264f180868183254c0cc83790642082c1078217006209644fd80f1031e0cec06080c905b50cee11f8338865f0cbc2fe4339855219a2190c23f03ba0e7419b8259070a0c8419c8627077e08d219cc0a70992131c062843f032217e42fd85e30bbe103429e432186220774033839d064a0c82197c60d092e182a190c2a9121e0c34118431d805217f218dc0d710c6202c1a988a282570cdc14c83790255010e1438042846308c413f4291830a069c1484317892a1a02177c5e70c1212743064229835608a2174c95300450b5e32482d70c8d03ae0758340837f17b41f383170bd1032e12c82cd00ca032c17181bf054e1002171c25905060a9411b83b505dd0a9e153845485b7261c18841bb84b20ed40dd42d58bee12542fd42d38b9a114c2e242cf86720c9c34184990ca90b362158a5e8583043c0768626833f0c54014819f0bca05042ec42bf848617b215ac4cb09021192149c18f047e06aa148c18b021e23fc1d7427f8f8223644058417114501863db80610f71099e340867d093a194a119c23f046508c611889a5116a22cc0de87fc84631f5c3d6894d0fa908b611682f905e622cc4d287d4845b08b43e789a5115d08b617f881d0fae105c45a4229940e0d1206bc0d707fd088611f8230840b00141eb41ff92a20bcc16d4173854205ca0f6c00506b60bcc4c9825f139215541b28a2683af0c8c18841bb85c608da0cfc029062a175202ac27300aa105a0baca511491058603d82f5051e159a08ec40b0a79046612d8135033e1672079c3cf08d6075a02ac9cd0581003e02a800e81c709c41484091811a07b202ac05508e2024402984f1132d026604c85908123001c44d406185ea1f0202ac007118e003c1bc80070c4e278c08f890d09e21394269882c80730abc0a086610692198a018c4ef13d100462588518801f001c3da400d8f7a0ea43e04007801a27fc1308091002a001c11085550ab224242a6815f09be24344dc822b0022003c09d80e5006e07a44f3819d02ea275428e400d8e720c840188091000625e4006822104c200e42aa83f712121cdc48689b90126047c02a82cc80730244130869d1492155420789090a9a24344dc82cf03d203ac1a0857706f60f12018c0910642000c0188355130a038c39b403180c200e44528119012200c400186d111221b3c4c280f28233101c048403181220e142688030807306ec0b081390122018408e807b00721ab43558205023106ee4a9816180c200e4048840710e900e6048800d044225e40dd81610a9a057c1158039130a081a030c00d0122018439d81ff065e012a0ffc09112f21cd41bd827f0eb9018639c809112f2058448489b9011210dc38e822913a2018402c41618a820afa01cc09113a200e2018c00701220884130869d149207fc14985550062103c21082e9063615340b08267045909fe04884090e2908be511871c8377250c15a894a823b25e40484119916201ec3fd40e3812225e400682290d3a0984138843d13ae08bc2aa827f023e0cec48489b90112038c02c865b07ca046416a8a6700dd04664bd81190785038e04882610aaa24244dc80890aae1394033800d07ae24c407181bb1035024613085551212024418e800d023a2772148c2531375047608f8a670ef9024600689dd023e25843e584110452016408e80910f9209842aa854d12120d5437e8007125609fc4ee89b905220b4c08f808907721ea2048c41101210ee618583b9022510463e5811d0822107619a8a4a882304742088a5b03a7074c20cc1c713d110462088007070a0fdc3ce80390f2d104637d86ff0c4e047c48686f713da13c208ec11d08621c0a1d4c3cf142d02463e480910f850b5e253864285a708840ff82610aaa24242a6890d137224ac1d482d305ae270a1b2c90906c91026511806e880f256413089bf0aaa04ec4fa42d585aa207a102c9d504090cf611d85d2865f0cf44a9875e85d32564073832e859712fc26182ca85230b541ba82610ab6162c1d584d5040906360c68189013a0ba2095c25b136204aa115c4210846) (q (ReplayFast.packedGroup 6 0xce175810904b6016c1df81570042025c173803f01b20b5c333864f0cea188401986148133038449989f280db01b41c280a308e2012a036c385001e0034051804b00da026449780f50476061401185190bee178c2fd849d1176289c3a04099801a08ec1e88311067101b6030800f001a01b4038c23b018101b603083d101c224cc006800f02a604cc11d806c80b702dc02d826680c30e1405181d10095016e24f864e809700341bc804b04b601c404c800d047a016c1fa804b04b6003c1c283a7013606dc01185f70be2018420283bb076a177405285f281370f44008809b13e502664a9800d047602640db409b86f20a440a38105133e0e7202dc04b04b600341bc805b00e30f3c2418203073901b618f801080b7003411d805b017a0f4404c80230be2175c025800d030217e42f183d104b6003c1bc838500e201b406183bb014e177409e809a80e324cc03885f70776128c2ee813d1119030e2f185df00da064c1dd85dd03c2068a04cc397066e0ccc1e8800d0096003c1c2809880b70034007805b073a0f44060c023067a178c2f880e10bae24cc0a085f706ba21ea04cc09907060eca02dc04b04b60de405e83970182062402d8250818302f41cb83d1066e0ccc006804b001e0e1404c848507060fe205ec953036d012e02580af92a600341e78076814b0d5c075409b90ee1e6443c89d11081012e1bc804b04120cdc199800d009608ec1298953001e0e1404c842705420ecc0db409980460184499816500d9012e006823b00620ba4025800d12a6003c030c06100ff22ec3a088c5144a2232038c1a10149012e025807080db17e42ef85fb0bc6110c24c81108097003c0068325013201b411d807f072e0ba4025806102c60eca030c2d50bf1012e174806d001a08ec4a98385013613bc03080a70095026e174800f001a0c9404c806d037d026645d88c111322534461407f801a254c03bc23b036d01b64a98337087606440b28933001a08ec1c280230bf2178c2ef804b03aa103405384ef0a7a17ea025c315005e17ba008c7b10096225a006c00d00da066412c8347057211341e683790b3a27ec19a8299002209d4083836f082607c42004011879a09641bc83470b3a0ae44fd83350b560a6428c8011015e12cc53a82b5020e0a1c11b406d801a01a61e68568801b0e14051800c80cb11a4522400d801a0a641bc8215066e05cc12c82cc80c3008c2f085e30bf2065c2fb402f863600bc03b80cf10b9010e33e83170cfd003614c8379001a01fc021839f07460194237846304b20262021c07f0752010c034806d00c101a603f83a9008601a4030c31904b20a6403f8953033200340218061010e0e641bc823f004606ac13c810f0182038414482df02da01440658401038a0a9a043c37913f60e74237817e80c30a0c030406980fe0ea4021831902d601a41cc81d512b601fc4a983a900e2010c006829904b2031405e823f04ee0b8c11a841b0d160edc0df888d0bae178c09e85dc80d301fc0be819900d2003203fc23f06f2003403f819904b209e404d407f8086003412c83970736066403f80870086083c108831880ff09641cb81990736010c006807f010f08cc12c837913f60b7414180d7078e28840f982a680ff0de44f1816b073601fc04381dc80ff0e6c0b581dd0086003407980c3121e03740d94043801a0a6412c8379008601fc1cf83a300ca11bc231809981320b342004099854a18c203fc0430646254c006819900fe032404c821d031207bc02d85908133003402181990256032412c8099047e09e203fc07f001a010c48b8199031a0de404d407f866e0c94021832312a600341bc8199019210ec095839500460264213807f04fe05d436b409980b6026406d40c986f205f404dc63100b70a940ef404392a6003412380430752032402d806d043a07bc2c8406d834e286a02dc0c9033200344af824700da0e6402d80db0b22026c0fa808703b1016e12c817b02ee05ac2bd83b5048a016c04e40c992a6010c1d48071033200344af824700da0e64011809901b6083c06440db84b2035c17381bb05c9035e14482928193029c1c28191143606b40dd823f016e17e42f8811d0bc501c6499827d01c101b60218199001a257c034c29904b20e74237846308020a0c1194043801a0664021895f090a288414182590c4e0efc110404392be091c12c82e505060532014c1c313d10036006832306220324038800d064609641bc819900520e8c23181cd00da03c4070402983a200341918071066e059406480db004600a404f80ed1336058c021806901ad03c60d380a481af0b4c1ea80d711bd010e03485c480530324011800d064601c419b8165064a036c12c820b01da0e3402182d300521182076c071038227a2064c00d131607444ed407180e200340eb4071801a036c1bc80c9001a036c0388323064a010a06dc37913c501c6006837900e203261d1846313360aac13680c1847e0d1203fc59f04860b84253861080e30744038407785fa0bd442d407192a6008c11f85f90bde12942f1402f860a0c0417c886a801b00342358031001a11ac188802e80c3091c0f3826e807324cc4a280e0805f00341cc846b005e0aa42fe402f80460de4006839904b20f1c07889fb0736118c2378299027223e409a805d031e10041438232805300a4038806f056e) (ReplayFast.packedGroup 6 0x254c0104051800a018c3e2402f8f8a119c3be402180a21e94017802100d201944278261144e155c2aa80f509ca242400985a500ce047c313811302aa0544124824f05960f7a034c0210f4a213405587f700d222b2017c02f00a222943d2806b00db0974313406b84c215544848a2701ea169408f82131452054c18783de805f014445588a500d60f6c0368001005d01b6003855f112901ae45287a5000e22a43fb8895021602840dc806b0546229c1b3882a80d7001414e830b04ae02540378013135a1394044858712ca047c0ac848a80d301d41ec4065817e0982031c3d70f150186003873e80bf00343aa40578e3206f43b04055801a1d5a028c7a500a203fc3fb40518f4a1ce4028844f0fd10146227800504c2155c2aa84e51212134c00d82b30fb9013e24983d3001d012e00f85a68087242c4db403d87ca00341f1401f89d6007c271401780f6116c494801709d209040a7402f84a601944564029910e264c3fa4015840a2212007c029008600540078845040a1cca014c00f0f36003c4468029004600f2014c0150086003c44382f3143e1fd2012c8450e6601243fa401590fe003e00a800f1151007e291858b1212002200ac01f002a003c02180250e5e1c14225897500ea1c62012c00507ae21a200fc029002a003c47b89e10cb5003e0218015001e0dec012805714da098c2fa8555047224243c5808d00960f2400f834b0e0d003e00a8023005e003c3848183000a0d443ec402f804600f40144015919a010c00a8027005e020c014402f813e02442e8401591a2010c01480230f6a0c3c08d801509c61394484874308ce249c040882c805300a44548029005e23a2025c3dd04c500be017802900861d543e486f10dda07b2017c8cd005300a401182390be900a602a8255008600a4011837b005e1bfc07e8183000a1f4402787d2805f00bc50e85550a5a087c096837305e6029c53680510bfa0a3c12c83470c620f040258475097212c425a82d90bce182c0c386088053015402180230b6e00a43d386fb05e60a3c50e812d000a018c2aa83730f56242400e811f0b6229b202ac05f0f6a169c27584e30a46162c484874300aa0d2c2d2405f847e06da02dc0070f5d015e17d878a80a31f0c1de87ca8053046c014403d861e021410b846d007a035426581b100a1015636e86e10012233a021c0431111013e1a589dc808723b4464837b0f8900be18981ff0639002608d8375024a0a340cd89190b2a246c4db8143075a039c1ac800903d615f2014c0230bb5003e08d85da8003291c01480430f72003c42e8001110607f400688dd113e124c017831511a6013c3298079139611e430e84e9039e072c0e0850b00aa19fc323864d02d202ea021ca47001e0004249831500860c1418e4001948e288c000405580f2272c49180548087003c01488668003003c014805709260c54017800111a61ee4418807900b6124c0068a110c3a073c1ce8043082a05c40b2405b801a018403c865309320af2000c05b0f9e00043c0405b87b201e40354057892600bc3c7885d10d6017c4114029948e00a402d800f09260c54036800d00e201a423b82fd00ae1a02034c2fd001a235c14780690f7d01c617e849310e622840fe8477009d01b60078493062a016c17e8029001a018423b88d711421efc23b82fd051e01a615d880880c3124c027868103f614ac0fc830d035e054a02dc00f10b200a65238029001e124c006831505f2124c030847700b501863ca82f904c6155448485b90fa60004096808d003e1e0c1b9815a8053291c17c800f0926003418a806108ee1a04508852b061a00a417c8a5b06390186007800d00c20be400680691202274440b406990da05843f7406190aa22c40548a1c80bf01cc507405b809e1a040fd852b074a0c3202bc48f03f20452007c493001d013e3408a110ca500e64968014801f00e4006800f0a56008c4f4862703e60fec09b81790386015c1778a4713d2288c0e4804e80af27a449c8335038e038201cc03903a6003a01cc00f08e200e400789e906fa189c511807d039207440708149009f013c2e44039801a003c29582130c4e0df403e803905de05240e880e0807311bc0e88038801f15a40074029891e12240bb83f10875003e1d0824d123e003c1548311004608fc2f7400f873a0cdc199800d042604bc24780dd02a610e411f834f06c2031c479400d801a00a4007404b84960d7a01fc25704e900c61958206802310141b6400f80d20042006c01112a6008c1988335079a0e1405183790ad208541d489cf131a27ec0438031007e00440068239079a0dc41c2800f014609dc1428107090e0bbc45f403f834a244c08680e0806300441e68335001e00341d48379042a254c011803f009600c4177404b91761b6c36c88c10f6622643a081ed118500fe00883cd0ad20cd41d4898d00960d8c01f404b879a0de41a6403f80220f3419a856908320382008c0af070a028c0258029002100ce0e680e0802301b40c0801100da01841c2800f001a028c02583790476008c2f1807f00ee0e640388033125e17da019c4a7093a17bc14585fa802300340078011113223043d989930ffd0046006806107a208ec007801101320e14051804b125e0bac07783f307fa09ec036825b06f227ec082811900ae273c01985f50042031430b805f0329))) (q (ReplayFast.packedGroup 6 0xc600086dc805f0004370402b80021f7a014c0011069009e00088ca804b000446d40218002217a00fc001117100660008742802b00043dd40118002231a007c00110fd002e000885880131ed4000c0010e7200040108009000200844fb8125023e25843d5400986f60024000873880130004010800b00122894478400b80120004010800d000a28941fb88b68013000401088a90f4a107400688ab000a246427884e5114a288c269882a800f096c0374001800e003c00082610aae13942d386fc800f001c000805e800f000400487568003002400c8001000e002c0148051005226d4112800505a21f244ee84d5144e0e241308121024604fc2ad85550aa224242d480890f9614dc01b80fb0d4e00443c587cd0a5e02c425584a90b66116423f400b800200a401340078016000400c80070052002402d802902721f2c12c82610aaa24240388347009e16a40448005003a047c1c083cb09de11f4017400b800200a402d80090002001400c800704c21554484801d00521f2c12c800b0b52022408f8389008a04e401182550702259c0318259068e013c1e5831102c6034a003c001136a089451280050272001c004801f06f6277419484d5144e0e241308121024603ec2aa89090b52022401b802b0046016c3e58537004a0054210857d067d00ae000801f06f6009e4da802b0445007e00c8007117a00044da8223044a103c51280050272002400c800b004623d426a8a270712098407b85550682242400e85a90246022401b80150a6e009200ac3470be618141b580110c0d002e00c89b5008e088a004c0310032003c00487050d261a3c0928985000e087c13083f7012607dc2ad800b0b16292434e8595065a0ca41a182690891002600780310012005408d83750b4e0a7c27584e30a46162c48483ab024a007c4db814501661a6200ac019001e00c4004872f13a204943ae80150e42293410d4015941a022c0214009801e00240c186fd055a029c00a811b06ea169c14f821909d6138c2c589090b2a059c4db401580321d52004c00f03061bf400a800f0306087c092800900321d7404a8056802b003c00c8183043e005400c837b0d3a1d741398718802b1c1437f838f0df100262d3829f09d6138c17685230b1624240d480150d42002200cc01900da018200cc033004e01b4394855f14460062019c06d0dfa009c036872913a21d3a013c02700da0152013c06d004e277c0198701001e09842aa8909024a269c37c80e30d3900ce05a8027804e01b437e402784c2155c272806d004e08ba018c183000100ae3b782730f8500a64df8261144e155409d82b0802b107c21083b0801f003c0008021002a00a423882610aae014c37e40298dfa1d3c4c98712804f134c412871480331bf43a880f90e39005600186fc801f1ccc000c019002a003c03a802100320004018800f804200640008015001e00a4011802b074e009c4c2803c80570f840158261137e155c2aa855909ca242426f801300ce009c4c284470c1a107c26a89e6804f09842aa89091126119c2d48829011225da00ac0210032000400a80330032003c1d38027004a0d5401ec005144e0e2413089dd01ca06742aa8101121214442d4851b01a100ce0158031949226fc03286c30d8a00c44234015804227840108019002a00a2012c03d14d9005618587db0f3629241928a2701ea00cc514400f803200840008059004e124c0148025001e01d434e8261149226fc138855709ca004c033846d0592130425b84c3002a0e2c2f5861303ca183a00ac847002a224a012c0190042000402c8027092600a402e829d061201a41d3825b0a6e0a54241895d00820094138807300d608fc3cd888b035617ec4a1846d02ba17e42f0838b03ea17c40c7809d01be2992039c2950a6e010414e825b090609ac4aa8966804b00a4034801900b2009c039823f004a16ea039c2950a6e0104241830907a615bc236809d03de1322034c05900320084000802b00e609c4111855d0882156412f80ad109201a4423407380520c2450280210032000403b802a80d7001c43e898510f5016601089e10cb600a2015c7a300d21e82000c01900b200a4010802b00ea01ac4468073000101d63cf82050f0d01ae2348402805700341c2802b111a00041f1826106aa15544848005144e16a400e80e500d501ce130855709ca2924192869d04e2004c03380728057094c1878469149e01d43cf876900561dda03ac07500ef019c4bc4075861e11a44f082c880e70e4c10a405980e600a400c80210abe001c3cc805903c602fc074888c80e700a4185829d04a6001c00c80210abe1e6416389fc8057119c015808f09e2045c1c384da80df120c1e983c08053006401080290f35006600c802100de02d4001406f80da0084037807180c61f22037c02100de016c23d87ca80df01a43e4406b944e0e2426a8a490d3a067420781010aa614441f4847280d30dd4130855b0b160eac2aa8909130a0014513838909aa27742d48037033a04a409385288033254c00c4063930a1f1a00cc021003209842aa89091332000a00cc01900da1f2200cc02100321f2c010801900c61a74139876e80c70dd4130855b0b160eac2aa89090aae16045248329065a1a7410f86a9000a289c1c480310b520074049819d072207a401b8127088a0fb2010c8750e72) (q (ReplayFast.packedGroup 4 0x138c48480050616006c04480850199002e00c8009000a0a6c00540178236005a00ac0250032001400a801d00aa014c4a983eb008e00ac08d80610295007600a80250032008401a801d00be010402c82730236013c00b805c803b089c008401580a2016c012801900d203f400a8139043e0014027806304e6264401b85410a8e24241618921003a0dcc14b811f143200a201bc08f0a05008602d8025003200dc09c80fd0042013c0198049001500de01c83ef0502013401b4039850204c401e4025808a0064004806b004a00e402d402d8b4e139c26f84e30a9a242408d8005134626e44f58123024200ec016403982360d9c01c808912ee019a016c21f02be153408d8491095e250c115802d01f6165a012c019001201ac2d384e31212046c01c85a5023e0092035c06b006a003a035c005001605bc02d4049809202341e484f5017101a64a9800e80c3047c1c08a18804b0e0450c83ee8043009403082f70041016602c802501fa0102003c381000d0006000820080cf0004416406580022332031c0010f6d018600088d480bf0004469405d8002237a02dc00111910166000889e80af000444d405580022012029c00110050146000876c808f00043f9404580022002021c001119d01060008882807b000442140378002216a019c00111a1) (ReplayFast.packedGroup 2 0x48045000200c4017804300ae0014032804b0006003a002c9830032015c2d28a0909e213942a1837700250006006805700ca01140008019004e03f403440018032002400a800b006a008c007802d003e0d1c01f80050022000400b80070065001601a800f0b4e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14130 : (runProg 6 (evenMask 217) (s14130,get4 s14130 0) p14130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h36 h38 h39 h44 h56 h66 h71 h82 h85 h94 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s14130 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1628 u30 30),(R u121 Z2945 121),(R Z4887 u8 8)⟩,⟨⟨Z701,(R Z7661 u104 104),Z701,Z701⟩,(R Z2193 u44 44),Z3239,(R Z5849 u56 56)⟩,⟨(R Z1011 u18 18),Z2450,Z3439,(R (R Z6726 u68 68) u70 70)⟩,⟨(R u91 Z1384 91),(R u101 (R u85 Z2742 85) 101),Z3811,(R Z6927 u70 70)⟩⟩,⟨⟨⟨(R (R (R (R Z401 u68 68) u70 70) u71 71) u104 104),(R Z7299 u104 104),(R (R (R (R Z401 u68 68) u70 70) u71 71) u104 104),(R (R (R (R Z401 u68 68) u70 70) u71 71) u104 104)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 (R u27 Z3014 27) 57),(R (R Z5273 u36 36) u56 56)⟩,⟨⟨(R Z774 u71 71),(R (R Z7746 u98 98) u104 104),(R Z774 u71 71),(R Z774 u71 71)⟩,(R u101 Z2310 101),Z3276,(R Z6005 u68 68)⟩,⟨(R u7 Z1154 7),(R u121 Z2525 121),Z3546,(R Z6776 u68 68)⟩,⟨(R u91 Z1422 91),(R Z2803 u86 86),Z3862,(R Z6979 u70 70)⟩⟩,⟨⟨⟨(R u91 Z557 91),Z7425,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u37 Z1885 37),(R Z3103 u108 108),(R Z5550 u36 36)⟩,⟨⟨Z813,Z7786,Z813,Z813⟩,(R Z2355 u38 38),Z3307,Z6270⟩,⟨Z1212,Z2616,Z3632,(R Z6855 u68 68)⟩,⟨(R u94 Z1529 94),Z2853,(R Z4755 u8 8),(R (R Z7015 u70 70) u104 104)⟩⟩,⟨⟨⟨(R Z668 u69 69),(R Z7466 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R Z3184 u30 30),Z5750⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u86 86),(R Z7813 u104 104),(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,Z2416,Z3359,(R (R (R Z6603 u44 44) u104 104) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2679,Z3715,(R Z6875 u68 68)⟩,⟨(R u27 Z1558 27),(R Z2909 u104 104),(R (R Z4839 u8 8) u36 36),(R (R (R Z7181 u44 44) u74 74) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7270 u74 74) u104 104),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 Z1634 94),(R u57 Z2950 57),(R (R Z4898 u8 8) u56 56)⟩,⟨⟨Z724,(R (R Z7668 u44 44) u108 108),Z724,Z724⟩,Z2214,Z3258,(R Z5869 u56 56)⟩,⟨(R u82 Z1026 82),Z2464,Z3463,(R (R Z6730 u68 68) u70 70)⟩,⟨(R u91 Z1389 91),Z2760,Z3823,(R (R Z6936 u70 70) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),Z7340,(R (R (R Z405 u68 68) u70 70) u104 104),(R (R (R Z405 u68 68) u70 70) u104 104)⟩,Z1765,(R u121 (R u91 Z3040 91) 121),(R (R Z5378 u36 36) u56 56)⟩,⟨⟨Z778,(R (R (R Z7751 u44 44) u98 98) u108 108),Z778,Z778⟩,(R u101 Z2317 101),(R Z3289 u56 56),(R Z6077 u70 70)⟩,⟨(R u7 Z1168 7),Z2547,Z3570,(R (R (R Z6786 u44 44) u68 68) u108 108)⟩,⟨(R u91 Z1426 91),Z2819,Z3874,(R (R Z6996 u70 70) u98 98)⟩⟩,⟨⟨⟨Z576,Z7432,Z576,Z576⟩,(R u101 Z1892 101),(R u57 Z3117 57),(R Z5647 u56 56)⟩,⟨⟨Z822,(R (R (R Z7798 u44 44) u104 104) u108 108),Z822,Z822⟩,Z2378,Z3314,(R Z6311 u98 98)⟩,⟨Z1233,Z2630,Z3639,(R (R Z6859 u68 68) u104 104)⟩,⟨(R u94 Z1536 94),Z2857,(R (R Z4764 u8 8) u56 56),(R (R (R Z7019 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨Z672,(R (R Z7471 u44 44) u108 108),Z672,Z672⟩,(R u57 Z2070 57),Z3198,(R (R Z5770 u36 36) u56 56)⟩,⟨⟨(R u27 Z947 27),(R (R Z7820 u44 44) u108 108),(R u27 Z947 27),(R u27 Z947 27)⟩,Z2431,Z3376,(R Z6615 u104 104)⟩,⟨(R Z1330 u30 30),Z2688,Z3749,(R (R Z6905 u70 70) u74 74)⟩,⟨(R u27 Z1570 27),(R u57 Z2920 57),(R Z4856 u8 8),(R (R Z7192 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z7275 u44 44) u74 74) u108 108),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,(R u94 Z1645 94),(R u57 Z2955 57),(R Z4902 u8 8)⟩,⟨⟨Z747,Z7675,Z747,Z747⟩,(R u37 Z2281 37),Z3263,(R (R Z5954 u68 68) u70 70)⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R Z2482 u104 104) u108 108),Z3508,(R (R (R Z6756 u68 68) u74 74) u104 104)⟩,⟨Z1394,(R (R Z2777 u38 38) u56 56),Z3835,(R Z6942 u70 70)⟩⟩,⟨⟨⟨Z472,(R Z7372 u104 104),Z472,Z472⟩,(R Z1812 u97 97),(R Z3076 u44 44),Z5417⟩,⟨⟨Z784,(R Z7757 u98 98),Z784,Z784⟩,Z2336,Z3293,(R (R Z6203 u74 74) u104 104)⟩,⟨(R u85 Z1178 85),(R u82 Z2571 82),Z3589,(R Z6791 u68 68)⟩,⟨(R u91 Z1430 91),(R (R Z2831 u39 39) u56 56),Z3881,(R Z7005 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R Z7449 u98 98),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z3143 121),(R Z5716 u36 36)⟩,⟨⟨Z827,(R (R (R Z7802 u44 44) u104 104) u108 108),Z827,Z827⟩,Z2382,Z3321,Z6471⟩,⟨(R Z1248 u86 86),Z2644,Z3661,(R (R (R Z6864 u44 44) u68 68) u108 108)⟩,⟨(R u94 Z1545 94),Z2889,(R (R Z4780 u8 8) u56 56),(R Z7023 u70 70)⟩⟩,⟨⟨⟨Z678,Z7482,Z678,Z678⟩,Z2117,(R u94 Z3204 94),(R (R Z5779 u36 36) u56 56)⟩,⟨⟨(R u91 Z980 91),(R (R Z7827 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2435,Z3384,(R (R Z6643 u44 44) u108 108)⟩,⟨(R u27 Z1366 27),Z2699,Z3763,(R (R Z6911 u70 70) u74 74)⟩,⟨(R u91 Z1586 91),(R u121 Z2931 121),(R (R Z4862 u8 8) u36 36),(R Z7201 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z7282 u74 74),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,Z1651,(R u121 Z2980 121),(R Z5156 u36 36)⟩,⟨⟨Z760,(R Z7740 u98 98),Z760,Z760⟩,(R u37 Z2294 37),Z3268,(R Z5969 u68 68)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z2487 u104 104) u108 108),Z3528,(R (R Z6761 u68 68) u74 74)⟩,⟨(R u27 Z1399 27),Z2793,Z3858,(R Z6973 u70 70)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R (R Z7378 u44 44) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z3099 u108 108),(R (R Z5472 u36 36) u86 86)⟩,⟨⟨(R Z802 u8 8),(R (R (R Z7769 u44 44) u104 104) u108 108),(R Z802 u8 8),(R Z802 u8 8)⟩,(R Z2350 u38 38),Z3300,(R Z6223 u74 74)⟩,⟨Z1201,(R Z2588 u98 98),Z3615,(R (R (R (R Z6841 u44 44) u68 68) u98 98) u108 108)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z2840,(R Z4659 u56 56),(R (R Z7011 u70 70) u104 104)⟩⟩,⟨⟨⟨(R Z643 u5 5),(R (R (R Z7461 u44 44) u104 104) u108 108),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 Z1996 101),Z3160,Z5737⟩,⟨⟨(R u82 (R u66 Z923 66) 82),(R Z7807 u104 104),(R u82 (R u66 Z923 66) 82),(R u82 (R u66 Z923 66) 82)⟩,(R Z2406 u39 39),Z3341,Z6597⟩,⟨(R Z1253 u86 86),Z2651,Z3691,(R (R (R Z6868 u44 44) u68 68) u108 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z2896,(R (R Z4806 u8 8) u86 86),(R Z7036 u70 70)⟩⟩,⟨⟨⟨Z686,Z7654,Z686,Z686⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3220,(R Z5787 u36 36)⟩,⟨⟨Z999,Z7836,Z999,Z999⟩,Z2443,Z3390,(R (R Z6715 u68 68) u70 70)⟩,⟨(R u91 Z1380 91),(R u101 Z2729 101),Z3783,(R (R Z6922 u70 70) u98 98)⟩,⟨(R u91 Z1597 91),(R u121 Z2937 121),(R (R Z4866 u8 8) u36 36),(R (R Z7251 u74 74) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z7266 u74 74) u104 104),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1629 u30 30),(R u57 Z2947 57),(R Z4888 u8 8)⟩,⟨⟨(R u94 Z707 94),(R Z7662 u104 104),(R u94 Z707 94),(R u94 Z707 94)⟩,Z2207,Z3245,Z5850⟩,⟨(R Z1012 u18 18),Z2451,Z3441,(R (R Z6727 u68 68) u70 70)⟩,⟨(R u91 Z1385 91),(R u101 (R u85 Z2746 85) 101),Z3816,(R Z6930 u70 70)⟩⟩,⟨⟨⟨(R (R (R (R Z402 u68 68) u70 70) u71 71) u104 104),(R (R Z7300 u44 44) u108 108),(R (R (R (R Z402 u68 68) u70 70) u71 71) u104 104),(R (R (R (R Z402 u68 68) u70 70) u71 71) u104 104)⟩,(R (R (R Z1734 u2 2) u36 36) u38 38),(R u57 (R u27 Z3015 27) 57),Z5366⟩,⟨⟨(R Z775 u71 71),(R (R Z7747 u98 98) u104 104),(R Z775 u71 71),(R Z775 u71 71)⟩,(R u101 Z2311 101),Z3277,(R (R Z6070 u70 70) u104 104)⟩,⟨(R u7 Z1156 7),(R (R Z2537 u81 81) u97 97),Z3550,(R (R Z6783 u68 68) u98 98)⟩,⟨(R u91 Z1423 91),(R Z2804 u86 86),Z3864,(R Z6980 u70 70)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R Z7426 u104 104),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R u57 Z3106 57),(R Z5604 u56 56)⟩,⟨⟨Z816,Z7790,Z816,Z816⟩,Z2366,Z3310,Z6301⟩,⟨(R (R Z1224 u8 8) u56 56),Z2618,Z3633,(R (R (R (R Z6856 u44 44) u68 68) u104 104) u108 108)⟩,⟨(R u94 Z1530 94),Z2854,(R Z4757 u8 8),(R (R (R Z7016 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R Z7467 u104 104),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R u94 Z3193 94),Z5751⟩,⟨⟨(R u27 Z938 27),(R Z7815 u104 104),(R u27 Z938 27),(R u27 Z938 27)⟩,Z2427,Z3372,(R Z6605 u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2682,Z3716,(R Z6879 u68 68)⟩,⟨(R u27 Z1559 27),(R Z2910 u104 104),(R (R Z4849 u8 8) u36 36),(R Z7182 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7271 u74 74) u104 104),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 Z1635 94),(R u57 Z2951 57),(R (R Z4899 u8 8) u56 56)⟩,⟨⟨(R u7 Z726 7),(R (R Z7670 u44 44) u108 108),(R u7 Z726 7),(R u7 Z726 7)⟩,(R Z2220 u108 108),Z3259,(R Z5870 u56 56)⟩,⟨(R u82 Z1028 82),Z2465,Z3472,(R (R Z6748 u68 68) u74 74)⟩,⟨(R u91 Z1390 91),Z2771,Z3824,(R (R (R Z6939 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1786 u36 36) u39 39),(R u121 (R u91 Z3041 91) 121),(R Z5381 u36 36)⟩,⟨⟨Z780,(R (R (R Z7752 u44 44) u98 98) u108 108),Z780,Z780⟩,Z2325,(R Z3290 u56 56),(R (R Z6193 u74 74) u98 98)⟩,⟨(R Z1170 u21 21),Z2553,Z3572,(R Z6787 u68 68)⟩,⟨(R u91 Z1427 91),(R (R Z2827 u39 39) u56 56),Z3875,(R (R Z6999 u70 70) u98 98)⟩⟩,⟨⟨⟨Z579,(R (R Z7445 u98 98) u104 104),Z579,Z579⟩,(R u101 Z1895 101),(R u57 Z3118 57),(R Z5671 u36 36)⟩,⟨⟨Z824,(R (R (R Z7799 u44 44) u104 104) u108 108),Z824,Z824⟩,Z2379,Z3316,(R (R Z6322 u44 44) u108 108)⟩,⟨Z1234,Z2632,Z3641,(R (R Z6861 u68 68) u104 104)⟩,⟨(R u94 Z1538 94),Z2858,(R Z4765 u8 8),(R (R (R Z7020 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨Z673,Z7474,Z673,Z673⟩,(R u121 Z2093 121),(R u94 Z3199 94),(R Z5773 u36 36)⟩,⟨⟨(R u27 Z954 27),(R (R Z7822 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2432,Z3378,(R Z6619 u104 104)⟩,⟨(R u94 (R u82 Z1344 82) 94),Z2690,Z3750,(R (R (R Z6907 u70 70) u74 74) u98 98)⟩,⟨(R u27 Z1572 27),(R u57 Z2923 57),(R Z4857 u8 8),(R (R (R Z7195 u44 44) u74 74) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z7278 u74 74),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,(R u94 Z1646 94),(R u121 Z2973 121),(R Z4903 u8 8)⟩,⟨⟨Z751,Z7679,Z751,Z751⟩,(R u37 Z2285 37),Z3264,(R (R Z5955 u68 68) u70 70)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R Z2483 u104 104) u108 108),Z3509,(R (R (R (R Z6757 u44 44) u68 68) u74 74) u108 108)⟩,⟨(R u27 Z1395 27),Z2781,Z3840,(R Z6943 u70 70)⟩⟩,⟨⟨⟨Z475,(R Z7373 u104 104),Z475,Z475⟩,(R (R Z1813 u67 67) u97 97),(R Z3077 u44 44),(R Z5461 u86 86)⟩,⟨⟨Z787,(R Z7758 u98 98),Z787,Z787⟩,Z2339,Z3294,(R (R (R Z6207 u44 44) u74 74) u108 108)⟩,⟨Z1181,(R u82 Z2574 82),Z3591,(R (R (R Z6822 u44 44) u68 68) u108 108)⟩,⟨Z1446,Z2834,Z3886,(R Z7008 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R Z7450 u98 98),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,(R u101 Z1939 101),(R u121 Z3144 121),(R Z5734 u56 56)⟩,⟨⟨Z828,(R Z7803 u104 104),Z828,Z828⟩,Z2389,Z3322,(R (R Z6538 u98 98) u104 104)⟩,⟨(R Z1249 u86 86),Z2645,Z3663,(R (R (R Z6865 u44 44) u68 68) u108 108)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z2890,(R (R Z4789 u8 8) u36 36),(R Z7025 u70 70)⟩⟩,⟨⟨⟨Z680,(R (R Z7644 u98 98) u104 104),Z680,Z680⟩,Z2135,Z3205,(R Z5782 u36 36)⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z7829 u44 44) u108 108),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z2437,Z3385,Z6654⟩,⟨(R u27 Z1375 27),Z2700,Z3775,(R (R Z6916 u70 70) u74 74)⟩,⟨(R u91 Z1590 91),(R u121 Z2932 121),(R (R Z4863 u8 8) u36 36),(R (R Z7230 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),(R Z7284 u74 74),(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39)⟩,Z1652,Z2998,(R Z5161 u56 56)⟩,⟨⟨Z766,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),Z766,Z766⟩,(R u37 Z2296 37),Z3270,(R (R Z5997 u68 68) u104 104)⟩,⟨Z1111,(R u57 Z2490 57),Z3536,(R (R Z6771 u68 68) u104 104)⟩,⟨(R u27 Z1401 27),Z2796,Z3859,(R (R (R Z6975 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R u27 Z531 27),(R (R Z7380 u44 44) u108 108),(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R (R Z1867 u68 68) u98 98) u104 104),Z3100,(R Z5506 u86 86)⟩,⟨⟨(R Z803 u8 8),(R Z7775 u104 104),(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z2351 u38 38),Z3301,(R Z6227 u74 74)⟩,⟨Z1202,Z2594,Z3616,(R (R Z6842 u68 68) u98 98)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z2841,(R (R Z4741 u8 8) u36 36),(R (R Z7012 u70 70) u104 104)⟩⟩,⟨⟨⟨Z647,(R Z7462 u104 104),Z647,Z647⟩,(R u101 Z1998 101),Z3172,(R Z5747 u56 56)⟩,⟨⟨(R u82 Z924 82),(R Z7808 u104 104),(R u82 Z924 82),(R u82 Z924 82)⟩,Z2411,Z3351,Z6599⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2656,Z3694,(R Z6870 u68 68)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z2898,(R (R (R Z4809 u8 8) u56 56) u86 86),(R Z7173 u74 74)⟩⟩,⟨⟨⟨Z689,Z7656,Z689,Z689⟩,(R (R Z2168 u74 74) u98 98),Z3233,(R Z5788 u36 36)⟩,⟨Z1006,Z2444,Z3415,(R (R (R Z6721 u68 68) u70 70) u98 98)⟩,⟨(R u91 Z1381 91),(R u101 Z2732 101),Z3786,(R (R Z6924 u70 70) u104 104)⟩,⟨Z1606,(R u121 Z2941 121),(R (R Z4867 u8 8) u36 36),(R (R Z7255 u74 74) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z7267 u74 74) u104 104),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1630 u30 30),(R u57 Z2948 57),(R (R Z4894 u8 8) u56 56)⟩,⟨⟨(R u94 Z713 94),(R Z7664 u104 104),(R u94 Z713 94),(R u94 Z713 94)⟩,Z2209,Z3251,Z5851⟩,⟨(R u82 Z1016 82),Z2455,Z3443,(R (R Z6728 u68 68) u70 70)⟩,⟨(R u91 Z1387 91),Z2753,Z3817,(R Z6931 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z7301,(R (R (R Z403 u70 70) u71 71) u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,(R (R (R Z1735 u2 2) u36 36) u38 38),(R u121 (R u91 Z3029 91) 121),Z5370⟩,⟨⟨(R Z776 u71 71),(R (R (R Z7748 u44 44) u98 98) u108 108),(R Z776 u71 71),(R Z776 u71 71)⟩,(R u101 Z2313 101),Z3280,(R (R (R Z6074 u44 44) u70 70) u108 108)⟩,⟨(R u7 Z1158 7),Z2541,Z3563,(R Z6784 u68 68)⟩,⟨(R u91 Z1424 91),(R Z2805 u86 86),Z3866,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108)⟩⟩,⟨⟨⟨Z565,(R (R Z7427 u44 44) u108 108),Z565,Z565⟩,(R u101 Z1889 101),(R u57 Z3111 57),(R Z5616 u36 36)⟩,⟨⟨Z818,Z7793,Z818,Z818⟩,Z2376,Z3311,Z6303⟩,⟨(R (R Z1225 u8 8) u56 56),Z2621,Z3635,(R (R Z6857 u68 68) u104 104)⟩,⟨(R u94 Z1532 94),Z2855,(R Z4761 u8 8),(R (R (R Z7017 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7468 u44 44) u108 108),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3195,Z5752⟩,⟨⟨(R u27 Z941 27),(R (R Z7818 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2429,Z3373,(R Z6607 u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2684,Z3719,(R (R Z6901 u70 70) u74 74)⟩,⟨(R u27 Z1560 27),(R Z2911 u104 104),(R Z4852 u8 8),(R Z7185 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z7272 u44 44) u74 74) u108 108),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1642,(R u57 Z2953 57),(R (R Z4900 u8 8) u56 56)⟩,⟨⟨(R u7 Z733 7),(R (R Z7672 u44 44) u108 108),(R u7 Z733 7),(R u7 Z733 7)⟩,Z2276,Z3260,(R Z5871 u56 56)⟩,⟨(R u82 Z1030 82),Z2471,Z3477,(R (R Z6749 u68 68) u74 74)⟩,⟨(R u91 Z1392 91),(R (R Z2774 u38 38) u56 56),Z3825,(R Z6940 u70 70)⟩⟩,⟨⟨⟨Z463,(R (R (R Z7370 u44 44) u104 104) u108 108),Z463,Z463⟩,(R (R Z1787 u36 36) u39 39),Z3074,Z5401⟩,⟨⟨Z781,(R (R (R Z7753 u44 44) u98 98) u108 108),Z781,Z781⟩,Z2329,Z3291,(R (R Z6195 u74 74) u98 98)⟩,⟨(R u85 Z1175 85),Z2558,Z3577,(R Z6789 u68 68)⟩,⟨(R u91 Z1428 91),(R (R Z2829 u39 39) u56 56),Z3879,(R (R Z7000 u70 70) u98 98)⟩⟩,⟨⟨⟨(R Z588 u44 44),(R (R (R Z7446 u44 44) u98 98) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u101 Z1896 101),(R u121 Z3132 121),(R Z5689 u56 56)⟩,⟨⟨Z825,(R (R (R Z7800 u44 44) u104 104) u108 108),Z825,Z825⟩,Z2380,Z3317,(R (R Z6466 u44 44) u108 108)⟩,⟨Z1236,Z2639,Z3642,(R (R Z6862 u68 68) u104 104)⟩,⟨(R u94 Z1539 94),Z2886,(R Z4766 u8 8),(R (R (R Z7021 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨Z675,Z7477,Z675,Z675⟩,(R u121 Z2102 121),(R u94 Z3200 94),(R (R Z5775 u36 36) u56 56)⟩,⟨⟨(R u91 Z967 91),(R (R Z7824 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2433,Z3380,(R (R Z6641 u44 44) u108 108)⟩,⟨(R u94 (R u82 Z1351 82) 94),Z2691,Z3756,(R (R (R Z6909 u70 70) u74 74) u104 104)⟩,⟨(R u91 Z1584 91),(R u57 Z2929 57),(R Z4858 u8 8),(R Z7196 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z7280 u74 74),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,(R u94 Z1647 94),(R u121 Z2974 121),(R (R Z5017 u36 36) u56 56)⟩,⟨⟨Z754,(R (R (R Z7734 u44 44) u98 98) u108 108),Z754,Z754⟩,(R u37 Z2290 37),Z3265,(R (R Z5961 u68 68) u74 74)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z2485 u104 104),Z3510,(R (R Z6758 u68 68) u74 74)⟩,⟨(R u27 Z1397 27),Z2790,Z3841,(R Z6944 u70 70)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R Z7376 u104 104),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1814 u67 67) u97 97),Z3089,(R Z5462 u86 86)⟩,⟨⟨Z790,(R Z7762 u98 98),Z790,Z790⟩,Z2342,Z3296,(R Z6211 u74 74)⟩,⟨Z1183,(R u82 Z2580 82),Z3596,(R Z6823 u68 68)⟩,⟨Z1447,Z2837,Z3891,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108)⟩⟩,⟨⟨⟨Z622,(R Z7451 u98 98),Z622,Z622⟩,(R (R (R Z1957 u70 70) u98 98) u104 104),Z3155,Z5735⟩,⟨⟨Z829,(R Z7804 u104 104),Z829,Z829⟩,Z2392,Z3327,(R (R (R Z6542 u44 44) u98 98) u108 108)⟩,⟨(R Z1250 u86 86),Z2647,Z3689,(R (R (R Z6866 u44 44) u68 68) u108 108)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z2892,(R Z4792 u8 8),(R Z7026 u70 70)⟩⟩,⟨⟨⟨Z682,(R (R (R Z7645 u44 44) u98 98) u108 108),Z682,Z682⟩,(R Z2140 u44 44),Z3211,(R (R Z5783 u36 36) u56 56)⟩,⟨⟨Z989,(R (R Z7830 u44 44) u108 108),Z989,Z989⟩,Z2438,Z3386,Z6695⟩,⟨(R u27 Z1377 27),(R u37 Z2703 37),Z3776,(R Z6917 u70 70)⟩,⟨(R u91 Z1591 91),(R u121 Z2933 121),(R (R (R Z4864 u8 8) u36 36) u56 56),(R (R (R Z7231 u44 44) u74 74) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),(R Z7286 u74 74),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39)⟩,Z1657,(R u57 (R u27 Z3003 27) 57),(R Z5174 u56 56)⟩,⟨⟨(R Z771 u71 71),(R (R Z7742 u98 98) u104 104),(R Z771 u71 71),(R Z771 u71 71)⟩,(R u101 Z2304 101),Z3271,(R (R (R Z6001 u44 44) u68 68) u108 108)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R u57 Z2497 57),Z3540,(R (R (R Z6772 u44 44) u68 68) u108 108)⟩,⟨(R u27 Z1402 27),(R Z2801 u86 86),Z3860,(R Z6976 u70 70)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R Z7382 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z3101 u108 108),(R Z5507 u86 86)⟩,⟨⟨Z807,(R (R Z7779 u44 44) u108 108),Z807,Z807⟩,(R Z2353 u38 38),Z3304,(R Z6261 u104 104)⟩,⟨Z1203,Z2600,Z3619,(R (R Z6848 u68 68) u104 104)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z2842,(R Z4751 u8 8),(R (R Z7013 u70 70) u104 104)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R Z7463 u104 104),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R Z3180 u30 30),(R Z5748 u56 56)⟩,⟨⟨(R u82 (R u66 Z925 66) 82),(R Z7810 u104 104),(R u82 (R u66 Z925 66) 82),(R u82 (R u66 Z925 66) 82)⟩,Z2414,Z3352,(R (R (R Z6601 u44 44) u104 104) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2662,Z3696,(R Z6871 u68 68)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z2903,(R (R Z4816 u8 8) u36 36),(R (R Z7178 u74 74) u98 98)⟩⟩,⟨⟨⟨(R Z694 u30 30),Z7657,(R Z694 u30 30),(R Z694 u30 30)⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3234,(R Z5847 u56 56)⟩,⟨Z1008,Z2445,Z3432,(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108)⟩,⟨(R u91 Z1382 91),(R u101 (R u85 Z2736 85) 101),Z3789,(R (R (R Z6925 u44 44) u70 70) u108 108)⟩,⟨Z1626,(R u121 Z2942 121),(R (R Z4885 u8 8) u56 56),(R (R Z7256 u74 74) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),(R (R Z7268 u74 74) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1632 u30 30),(R u57 Z2949 57),(R Z4895 u8 8)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z7667 u44 44) u108 108),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,Z2211,Z3257,Z5852⟩,⟨(R u82 Z1019 82),(R Z2458 u44 44),Z3458,(R (R Z6729 u68 68) u70 70)⟩,⟨(R u91 Z1388 91),Z2758,Z3820,(R Z6934 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z404 u68 68) u71 71) u104 104),(R (R Z7336 u44 44) u108 108),(R (R (R Z404 u68 68) u71 71) u104 104),(R (R (R Z404 u68 68) u71 71) u104 104)⟩,(R (R Z1737 u2 2) u38 38),(R u121 (R u91 Z3038 91) 121),Z5372⟩,⟨⟨Z777,(R (R (R Z7749 u44 44) u98 98) u108 108),Z777,Z777⟩,(R u101 Z2316 101),Z3283,(R (R (R Z6075 u44 44) u70 70) u108 108)⟩,⟨(R u7 Z1167 7),Z2544,Z3564,(R (R Z6785 u68 68) u104 104)⟩,⟨(R u91 Z1425 91),Z2806,Z3868,(R (R Z6995 u70 70) u98 98)⟩⟩,⟨⟨⟨Z567,Z7431,Z567,Z567⟩,(R u101 Z1891 101),(R u57 Z3112 57),(R Z5634 u56 56)⟩,⟨⟨Z821,(R (R (R Z7797 u44 44) u104 104) u108 108),Z821,Z821⟩,Z2377,Z3312,(R Z6309 u98 98)⟩,⟨Z1232,Z2626,Z3637,(R (R Z6858 u68 68) u104 104)⟩,⟨(R u94 Z1533 94),Z2856,(R Z4762 u8 8),(R (R (R Z7018 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨Z671,(R (R Z7469 u44 44) u108 108),Z671,Z671⟩,(R u57 Z2067 57),Z3196,(R (R Z5757 u36 36) u56 56)⟩,⟨⟨(R u27 Z945 27),(R (R Z7819 u44 44) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2430,Z3375,(R Z6613 u104 104)⟩,⟨(R (R Z1329 u18 18) u30 30),Z2685,Z3746,(R (R Z6902 u70 70) u74 74)⟩,⟨(R u27 Z1566 27),(R u57 Z2915 57),(R (R Z4855 u8 8) u56 56),(R Z7187 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z7274 u44 44) u74 74) u108 108),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,(R u94 Z1644 94),(R u57 Z2954 57),(R Z4901 u8 8)⟩,⟨⟨(R u7 Z739 7),Z7673,(R u7 Z739 7),(R u7 Z739 7)⟩,(R u37 Z2278 37),Z3262,(R (R Z5953 u68 68) u70 70)⟩,⟨(R Z1040 u68 68),Z2477,Z3483,(R (R Z6755 u68 68) u74 74)⟩,⟨(R u91 Z1393 91),(R (R Z2776 u38 38) u56 56),Z3830,(R Z6941 u70 70)⟩⟩,⟨⟨⟨Z466,(R Z7371 u104 104),Z466,Z466⟩,(R (R Z1788 u36 36) u39 39),(R Z3075 u44 44),Z5415⟩,⟨⟨Z783,(R Z7754 u98 98),Z783,Z783⟩,Z2332,Z3292,(R (R Z6201 u74 74) u104 104)⟩,⟨(R u85 Z1176 85),(R Z2563 u18 18),Z3579,(R Z6790 u68 68)⟩,⟨(R u91 Z1429 91),(R (R Z2830 u39 39) u56 56),Z3880,(R (R (R Z7002 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R Z7447 u98 98),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,(R u101 Z1901 101),(R u121 Z3142 121),(R (R Z5713 u36 36) u56 56)⟩,⟨⟨Z826,(R (R (R Z7801 u44 44) u104 104) u108 108),Z826,Z826⟩,Z2381,Z3319,Z6469⟩,⟨Z1237,Z2642,Z3645,(R (R (R Z6863 u44 44) u68 68) u108 108)⟩,⟨(R u94 Z1542 94),Z2887,(R Z4767 u8 8),(R Z7022 u70 70)⟩⟩,⟨⟨⟨Z676,Z7478,Z676,Z676⟩,(R (R Z2112 u73 73) u97 97),(R u94 Z3202 94),(R Z5778 u36 36)⟩,⟨⟨(R u91 Z971 91),(R (R Z7826 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2434,Z3382,(R (R Z6642 u44 44) u108 108)⟩,⟨(R u27 Z1363 27),Z2695,Z3758,(R (R (R (R Z6910 u44 44) u70 70) u74 74) u108 108)⟩,⟨(R u91 Z1585 91),(R u121 Z2930 121),(R (R Z4861 u8 8) u36 36),(R Z7200 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R Z7281 u74 74),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,(R u94 Z1648 94),(R u121 Z2976 121),(R (R Z5153 u36 36) u56 56)⟩,⟨⟨Z757,(R Z7737 u98 98),Z757,Z757⟩,(R u37 Z2291 37),Z3267,(R (R Z5964 u68 68) u74 74)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R Z2486 u104 104) u108 108),Z3527,(R (R Z6760 u68 68) u74 74)⟩,⟨(R u27 Z1398 27),Z2791,Z3854,(R (R Z6972 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z7377 u44 44) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R Z1817 u67 67) u97 97),Z3096,(R Z5463 u86 86)⟩,⟨⟨Z793,(R Z7764 u98 98),Z793,Z793⟩,Z2345,Z3298,(R Z6221 u74 74)⟩,⟨(R Z1199 u71 71),(R u82 Z2585 82),Z3613,(R Z6826 u68 68)⟩,⟨(R (R Z1469 u21 21) u30 30),Z2839,(R (R Z4035 u8 8) u56 56),(R (R Z7010 u70 70) u104 104)⟩⟩,⟨⟨⟨(R Z640 u5 5),(R (R Z7454 u44 44) u108 108),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u101 Z1995 101),Z3158,Z5736⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z7806 u104 104),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,Z2395,Z3339,(R Z6568 u98 98)⟩,⟨(R Z1251 u86 86),Z2649,Z3690,(R (R (R Z6867 u44 44) u68 68) u108 108)⟩,⟨(R u94 Z1549 94),Z2894,(R (R (R Z4803 u8 8) u36 36) u86 86),(R Z7030 u70 70)⟩⟩,⟨⟨⟨Z684,(R Z7652 u104 104),Z684,Z684⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3219,(R (R Z5785 u36 36) u56 56)⟩,⟨⟨Z995,(R (R Z7831 u44 44) u108 108),Z995,Z995⟩,Z2439,Z3388,(R (R (R Z6714 u68 68) u70 70) u74 74)⟩,⟨(R u91 Z1379 91),(R u37 Z2714 37),Z3780,(R Z6920 u70 70)⟩,⟨(R u91 Z1592 91),(R u121 Z2934 121),(R (R Z4865 u8 8) u36 36),(R (R (R (R Z7250 u44 44) u74 74) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R Z7290 u74 74),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 (R u27 Z3012 27) 57),Z5191⟩,⟨⟨(R Z772 u71 71),(R (R Z7743 u98 98) u104 104),(R Z772 u71 71),(R Z772 u71 71)⟩,(R u101 Z2307 101),Z3274,(R (R (R Z6002 u44 44) u68 68) u108 108)⟩,⟨Z1148,(R u121 Z2516 121),Z3543,(R Z6773 u68 68)⟩,⟨(R u27 Z1403 27),(R Z2802 u86 86),Z3861,(R Z6977 u70 70)⟩⟩,⟨⟨⟨(R u91 Z548 91),Z7383,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z3102 u108 108),(R Z5508 u86 86)⟩,⟨⟨Z812,(R (R Z7781 u44 44) u108 108),Z812,Z812⟩,(R Z2354 u38 38),Z3305,(R (R Z6266 u44 44) u108 108)⟩,⟨Z1206,Z2615,Z3620,(R (R (R Z6849 u44 44) u68 68) u108 108)⟩,⟨(R u94 Z1527 94),Z2850,(R Z4752 u8 8),(R (R Z7014 u70 70) u104 104)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R Z7464 u104 104),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R Z3182 u30 30),(R Z5749 u56 56)⟩,⟨⟨(R u82 (R u66 Z929 66) 82),(R Z7811 u104 104),(R u82 (R u66 Z929 66) 82),(R u82 (R u66 Z929 66) 82)⟩,Z2415,Z3353,(R (R (R Z6602 u44 44) u104 104) u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2674,Z3713,(R Z6872 u68 68)⟩,⟨(R u27 Z1554 27),(R Z2906 u104 104),(R (R Z4828 u8 8) u36 36),(R (R Z7180 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u94 Z700 94),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u94 Z700 94),(R u94 Z700 94)⟩,Z2170,Z3237,(R Z5848 u56 56)⟩,⟨Z1009,Z2449,Z3433,(R (R Z6725 u68 68) u70 70)⟩,⟨(R u91 Z1383 91),(R u101 Z2738 101),Z3792,(R Z6926 u70 70)⟩,⟨(R Z1627 u30 30),(R u121 Z2943 121),(R Z4886 u8 8),(R Z7264 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14130 ok14130)
