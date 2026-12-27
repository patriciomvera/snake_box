import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s29495 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 1135030264486920288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027448519) (lf 999906881429028932) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 8707863083279293595668) (lf 1957999) (lf 1957999))) (node (node (lf 9740061028098481635332) (lf 3473785) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103916265447589) (lf 9150593952646429409308) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 8117206978352254140424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564565) (lf 8560226089090658467876) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822122132367603810436) (lf 878300893987373086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064504365) (lf 806225706286743560) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025097375) (lf 129751499767816) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224522429) (lf 8560280149878373056580) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6241624093) (lf 138551552344110) (lf 6241624093) (lf 6241624093)) (node (lf 8412670172895966150788) (lf 1062930883168067604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8707908163813707907236) (lf 8560280120191559106574) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244303) (lf 8707908158857985982556) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 1144050657881211000) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448521) (lf 1153030368271532102) (lf 14027448521) (lf 14027448521)) (node (lf 17248936169) (lf 8707709964190497603610) (lf 17248936169) (lf 17248936169))) (node (node (lf 147337511141380) (lf 3309953) (lf 147337511141380) (lf 147337511141380)) (node (lf 1515671) (lf 126457259802664) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 7231817306008113594376) (lf 14832853147) (lf 14832853147)) (node (lf 1040503) (lf 9445732855025110859812) (lf 1040503) (lf 1040503))) (node (node (lf 14429642899) (lf 13086588968) (lf 14429642899) (lf 14429642899)) (node (lf 95509714830349899919622172) (lf 990866690986631176) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510321745) (lf 7231790287708884205582) (lf 6510321745) (lf 6510321745)) (node (lf 140203773386943) (lf 122059079008326) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080563215) (lf 1008908580441292858) (lf 2080563215) (lf 2080563215)) (node (lf 128106595147913) (lf 12013748250) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143526599) (lf 84672327663636) (lf 131407143526599) (lf 131407143526599)) (lf 3293467))) (node (node (node (lf 172037) (lf 3293533) (lf 172037) (lf 172037)) (node (lf 1342130966965370914) (lf 6641539521041959993372) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1744981) (lf 1112519963803762768) (lf 1744981) (lf 1744981)) (node (lf 974965) (lf 8781587012478017601562) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 1134990678310223896) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 123158724870190) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 8707601867903835865096) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056315) (lf 120958896275516) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 107214463729708) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523358271) (lf 882803942785318926) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 8117306060842591354894) (lf 15772475619) (lf 15772475619)) (node (lf 70926620958785) (lf 130855843250256) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 2080612377) (lf 126456924258368) (lf 2080612377) (lf 2080612377)) (node (lf 1695949) (lf 891811143516471332) (lf 1695949) (lf 1695949)) (node (lf 15638257865) (lf 8560136008302017871892) (lf 15638257865) (lf 15638257865)) (lf 3440943))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 9150395794262824747036) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 1071977664975962163) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023603) (lf 103365099356196) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 963856091493089308) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341787) (lf 1144037464077221984) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976811344028) (lf 8707745983091911983112) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2072701) (lf 8191246189211708604484) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 136348770959404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 693635709898276884) (lf 1614019) (lf 1614019)) (node (lf 107598678058756990325784612) (lf 8707745986390446866446) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3318163) (lf 129757136912476) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 14832771277) (lf 12617932860) (lf 14832771277) (lf 14832771277)) (node (lf 1126030764565946594) (lf 8191291198819703324692) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3440955)))) (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 125356406513826) (lf 1117018061242564708) (lf 125356406513826) (lf 125356406513826)) (node (lf 16040714439) (lf 1153029268759904324) (lf 16040714439) (lf 16040714439)) (node (lf 69826438094895) (lf 9445795896623801139220) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1188972293469052934) (lf 3219847) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 134702859460773) (lf 9150611967044938924060) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869907) (lf 5682263782215928414216) (lf 6241869907) (lf 6241869907)) (node (lf 16712114405) (lf 122056797306916) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230220957885309060) (lf 109961767116830) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723570860077) (lf 846751500763291656) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 8560280116893024223240) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104127525053) (lf 8560289157077627813956) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186389) (lf 954870335466537012) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736546106338197510) (lf 1071938082557026324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 8560289127390813863950) (lf 1892455) (lf 1892455)) (node (lf 3391763) (lf 8707908159957497610334) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 10920940896786378440740) (lf 702645109048705048) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1843409) (lf 990906273405468723) (lf 1843409) (lf 1843409)) (node (lf 2105583) (lf 107762474844186) (lf 2105583) (lf 2105583))) (node (node (lf 1215997190170861574) (lf 711652313336627224) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466519) (lf 109963242799148) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 8117261021547782684680) (lf 14698569883) (lf 14698569883)) (node (lf 2089207) (lf 9445804912619148918820) (lf 2089207) (lf 2089207))) (node (node (lf 1677910025) (lf 13423370280) (lf 1677910025) (lf 1677910025)) (node (lf 139100906021045) (lf 999897532694511624) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490653) (lf 8559955861018387841038) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881518900173848766) (lf 140750776959046) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 87421577519247) (lf 1116999922454822970) (lf 87421577519247) (lf 87421577519247)) (node (lf 1044949476249747652) (lf 999883785980239898) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076843046387410583718) (lf 9445426601454356086804) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326241))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 499757) (lf 1035913683047612444) (lf 499757) (lf 499757)) (node (lf 64327672045637) (lf 15570722920) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007715) (lf 127553684439066) (lf 1007715) (lf 1007715))) (node (node (lf 82814444134824463330082835) (lf 107212853018652) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825541145) (lf 1008905279020466228) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 103363220307976) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523833403) (lf 130854501072956) (lf 8523833403) (lf 8523833403))) (node (node (lf 50031738707987) (lf 13086752812) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228243487) (lf 936847138313863182) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 8781388847497343172622) (lf 1876069) (lf 1876069)) (node (lf 141304359002337) (lf 8781641085360360095824) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6509813785) (lf 138551552344128) (lf 6509813785) (lf 6509813785)) (node (lf 1679499) (lf 936838890433151012) (lf 1679499) (lf 1679499)) (node (lf 1117020816129425608) (lf 8117450179329202356244) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 417811) (lf 954848888547180572) (lf 417811) (lf 417811)) (node (lf 9003002017000365523092) (lf 1112518865231642718) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859795) (lf 7674728330355460833316) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840616371656237074) (lf 1008913529384468508) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 138001528627387) (lf 1144040762612105318) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826911) (lf 8191246156226359771144) (lf 1826911) (lf 1826911)) (node (lf 70926889492541) (lf 8117504248913009967172) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 237595) (lf 139647305891884) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 882803943187972116) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 8117459183229922230286) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178761) (lf 129757271130206) (lf 3178761) (lf 3178761))) (node (node (lf 15235063971) (lf 1135023667417153620) (lf 15235063971) (lf 15235063971)) (node (lf 15906611405) (lf 1112516663926652988) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 9445669795834234535956) (lf 68726792429613) (lf 68726792429613)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3293515) (lf 548883) (lf 548883)) (node (lf 125356406513796) (lf 1144039659006836836) (lf 125356406513796) (lf 125356406513796)) (node (lf 16040714383) (lf 936857582130823238) (lf 16040714383) (lf 16040714383)) (node (lf 16040943847) (lf 7674584209669826576410) (lf 16040943847) (lf 16040943847))) (node (node (lf 13490004101) (lf 3441021) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 1116979577060065310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255168603) (lf 81372987424776) (lf 8255168603) (lf 8255168603)) (node (lf 16980549845) (lf 140748495257636) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838675991) (lf 1008893187278503966) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 882780301741817864) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 8707863076682223829000) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 114362497499206) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103364630364308) (lf 1026927929504596020) (lf 103364630364308) (lf 103364630364308)) (node (lf 7896134315035445444742) (lf 738675004706947098) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808365639) (lf 8781695092272004923406) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277077) (lf 9445795942803289505896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 3154485283) (lf 810731499300388888) (lf 3154485283) (lf 3154485283)) (node (lf 6107619411) (lf 1044949474772582480) (lf 6107619411) (lf 6107619411)) (node (lf 17248919761) (lf 7674737332057157451802) (lf 17248919761) (lf 17248919761))) (node (node (lf 10671480967) (lf 107212584779800) (lf 10671480967) (lf 10671480967)) (node (lf 1368215) (lf 1144016568389681196) (lf 1368215) (lf 1368215)) (node (lf 68725718605909) (lf 6936714436824497684488) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950943288) (lf 8560172059089269456956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84122774184073) (lf 125353654517800) (lf 84122774184073) (lf 84122774184073)) (node (lf 138551150198964) (lf 1112518859460280328) (lf 138551150198964) (lf 138551150198964)) (node (lf 1153045214564942032) (lf 6936669404126758780942) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841377) (lf 8707863110767084290118) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122608365592731) (lf 116557561364544) (lf 122608365592731) (lf 122608365592731)) (node (lf 1044949476249731208) (lf 1062947928685772826) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500755045) (lf 7674584206371291693076) (lf 66527500755045) (lf 66527500755045)) (lf 3408169))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 7315234853) (lf 85766202294300) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262509879316) (lf 15973376110) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395718072385586) (lf 8707854079378573721626) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 837755301926486044) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 1008908577555349562) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 8707709954294892953608) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 8707854098070271393852) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426366930962) (lf 117657073008684) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17114325179) (lf 990890333842407438) (lf 17114325179) (lf 17114325179)) (node (lf 55531981545509) (lf 103363622961166) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304224751841) (lf 8707908152260916215888) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6510092317) (lf 117661167542358) (lf 6510092317) (lf 6510092317)) (node (lf 1695883) (lf 990882084149420068) (lf 1695883) (lf 1695883)) (node (lf 8255299691) (lf 8781532965983954173972) (lf 8255299691) (lf 8255299691)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (node (lf 1466515) (lf 1116978477548437532) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 1071984266676387944) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 8781532974780047196196) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 1116999920441557020) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150620029082) (lf 135802974158899) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 8191291192222633558024) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658288700) (lf 8781587035567761784900) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878299) (lf 13086752814) (lf 4093878299) (lf 4093878299)) (node (lf 11953940565910645915652) (lf 936830094340128788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134705812644037) (lf 8560226076996030562318) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178765) (lf 130857453863016) (lf 3178765) (lf 3178765))) (node (node (lf 55528088969251) (lf 1135024766928781398) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449747535) (lf 891820490371940420) (lf 7449747535) (lf 7449747535)) (node (lf 13429788191944845590572) (lf 129752305074196) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 6912548903) (lf 1144040762276560998) (lf 6912548903) (lf 6912548903)) (node (lf 22549241934) (lf 990900781685899334) (lf 22549241934) (lf 22549241934)) (node (lf 1144045712696983758) (lf 7231970438291049119770) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123072213014) (lf 109963645501480) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 104576584825608357357961242) (lf 8707529810309797806088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443416757) (lf 8781641061171104284708) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671562903) (lf 1116999920575774750) (lf 10671562903) (lf 10671562903)) (node (lf 33538661785629) (lf 936847137911209992) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329681) (lf 9445795890026731372552) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711701987074490430) (lf 8707800060372300988486) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1302559) (lf 102263910039610) (lf 1302559) (lf 1302559)) (node (lf 114912455614661) (lf 891811142845382682) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608643271) (lf 6936669407425293664276) (lf 128108608643271) (lf 128108608643271)) (lf 3490073))) (node (node (node (lf 73733) (lf 3490139) (lf 73733) (lf 73733)) (node (lf 1342104577880981538) (lf 954846689523761176) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14295916691) (lf 1062963869255565392) (lf 14295916691) (lf 14295916691)) (node (lf 2105577) (lf 8117504225823265783834) (lf 2105577) (lf 2105577))) (node (node (lf 1712271) (lf 1026904287253135384) (lf 1712271) (lf 1712271)) (node (lf 1515577) (lf 125357748158508) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 90169080578056) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 108864268189756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165338640532) (lf 138551552344104) (lf 101165338640532) (lf 101165338640532)) (node (lf 138551150149788) (lf 1112470481350590478) (lf 138551150149788) (lf 138551150149788)) (node (lf 6778806307) (lf 8707556835206096961550) (lf 6778806307) (lf 6778806307)) (node (lf 70927023611969) (lf 120960238452816) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999886538786652302) (lf 123154631229504) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 745539) (lf 846775147242684452) (lf 745539) (lf 745539)) (node (lf 1621353597059760168) (lf 7231970434992514236436) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3195179))) (node (node (node (lf 882795696851320965) (lf 3457383) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 4228243471) (lf 837755296490569756) (lf 4228243471) (lf 4228243471)) (node (lf 134705007206597) (lf 17181892736) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 8781695098869074690074) (lf 2007251) (lf 2007251))) (node (node (lf 15944596496403) (lf 109961632899100) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228358203) (lf 125357748158528) (lf 4228358203) (lf 4228358203)) (node (lf 139103322218653) (lf 107761266884616) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816699) (lf 8781695117560772362300) (lf 17114816699) (lf 17114816699))) (node (node (lf 120409073901723) (lf 125353654517804) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 1062947927880466446) (lf 1597507) (lf 1597507)) (node (lf 64328745918533) (lf 7305793436785970806798) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162371) (lf 9445795929609149972560) (lf 3162371) (lf 3162371))) (node (node (lf 1297089473536049180) (lf 126457260564582) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1794187) (lf 1062947929356861476) (lf 1794187) (lf 1794187)) (node (lf 15906726115) (lf 8560181044298291658772) (lf 15906726115) (lf 15906726115)) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 33538661720085) (lf 8265096193911231774748) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 5682236760618164142088) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 8781541981979301953572) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516071190661) (lf 1144021518205829148) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738222026805) (lf 135805256138803) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 9445669789237164769288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067049149) (lf 127556503011396) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4093878293) (lf 125353654517806) (lf 4093878293) (lf 4093878293)) (node (lf 8412670172896167502018) (lf 990890334245060628) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 129751902421006) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293453) (lf 140753461313646) (lf 3293453) (lf 3293453))) (node (node (lf 55528894308389) (lf 1035951072684589152) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302181903) (lf 13154312260) (lf 5302181903) (lf 5302181903)) (node (lf 16980484325) (lf 8707854076080038838292) (lf 16980484325) (lf 16980484325)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 1144037459983581280) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966989007) (lf 1044942877702815812) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324327) (lf 8707908119275567382548) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1188963496369373188) (lf 3506553) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916265447573) (lf 9298167905236374257692) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 8190993954647226564616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8707800041680603316260) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309074) (lf 837756401438113822) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064504349) (lf 1112470480947937288) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 130851011411976) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527069) (lf 8707854102468317904964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4093878293) (lf 878304193998700596) (lf 4093878293) (lf 4093878293)) (node (lf 1630279) (lf 1062947928283119636) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 8707854072781503954958) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260687) (lf 8781695135152958406748) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 1144052853146370172) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206729) (lf 13959299123) (lf 15101206729) (lf 15101206729)) (node (lf 16040927441) (lf 8781496940485470027802) (lf 16040927441) (lf 16040927441))) (node (node (lf 1171471) (lf 9328681004) (lf 1171471) (lf 1171471)) (node (lf 2023609) (lf 136352864600104) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 7305604282303086018568) (lf 14967070931) (lf 14967070931)) (node (lf 974951) (lf 8707908128071660404772) (lf 974951) (lf 974951))) (node (node (lf 14429708439) (lf 107214463729704) (lf 14429708439) (lf 14429708439)) (node (lf 95509714816837451367415836) (lf 990890333439754248) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8657838173) (lf 7305577264003856629774) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099734106334) (lf 127556637229126) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4228112399) (lf 1008913531397734458) (lf 4228112399) (lf 4228112399)) (node (lf 128107132035269) (lf 10335739930) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143297191) (lf 8117261028144852451348) (lf 131407143297191) (lf 131407143297191)) (lf 3326235))) (node (node (node (lf 303109) (lf 3342685) (lf 303109) (lf 303109)) (node (lf 4094009381) (lf 109961632088092) (lf 4094009381) (lf 4094009381)) (node (lf 51132995625029) (lf 1153035862406725683) (lf 51132995625029) (lf 51132995625029)) (node (lf 958547) (lf 9445669799132769419290) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 1135014318682636312) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 126457259802670) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 8781388844198808289288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849851) (lf 122058407919676) (lf 8523849851) (lf 8523849851))) (node (node (lf 50029859676187) (lf 102263909990444) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 1112496869630050318) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 8191093037137563779086) (lf 15504007331) (lf 15504007331)) (node (lf 14167680482238421270592) (lf 140751448047696) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 4362330141) (lf 136348770959424) (lf 4362330141) (lf 4362330141)) (node (lf 1679555) (lf 1112497970618089508) (lf 1679555) (lf 1679555)) (node (lf 16712016101) (lf 8707709960891962720276) (lf 16712016101) (lf 16712016101)) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3260781) (lf 4764803079) (lf 4764803079)) (node (lf 434227) (lf 8264979100320919928860) (lf 434227) (lf 434227)) (node (lf 990909030104334484) (lf 1153042459476590643) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056419) (lf 8117414159328276348964) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 8254873627) (lf 1035953272043389028) (lf 8254873627) (lf 8254873627)) (node (lf 9298167940976811278492) (lf 9445615746041636225032) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889607277) (lf 8560181070686570725444) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8043618172539877081226) (lf 136352529055788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630403) (lf 806229005626982420) (lf 1630403) (lf 1630403)) (node (lf 128108474425541) (lf 8781532962685419290638) (lf 128108474425541) (lf 128108474425541)) (node (lf 3514795) (lf 130856648556636) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 1026937272601968724) (lf 319523) (lf 319523)) (node (lf 15906513101) (lf 16577429564) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 8560226080294565445652) (lf 1941613) (lf 1941613)) (lf 3195197)))) (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 125355399856260) (lf 1117018065000661092) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893165199) (lf 1153057307447263300) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538450182222) (lf 6936714446720102334490) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1188972293469052932) (lf 3375485) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 134702859460757) (lf 9150620974244193681436) (lf 134702859460757) (lf 134702859460757)) (node (lf 8255152219) (lf 6051198663690790535176) (lf 8255152219) (lf 8255152219)) (node (lf 16712114389) (lf 127554355527716) (lf 16712114389) (lf 16712114389))) (node (node (lf 1237015) (lf 109964250300446) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 846775145363636232) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265145767599913156766) (lf 8707854069482969071624) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513900345131228) (lf 8707863109667572662340) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230805) (lf 1008905281906409524) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023060679) (lf 1071955127537877012) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273482311) (lf 8707863079980758712334) (lf 57731273482311) (lf 57731273482311)) (node (lf 3490067) (lf 8781695136252470034526) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 10920940888539839889416) (lf 8264843990133075312664) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5839167571) (lf 990906275217506384) (lf 5839167571) (lf 5839167571)) (node (lf 1958097) (lf 8117450182627737239578) (lf 1958097) (lf 1958097))) (node (node (lf 1216014782356905990) (lf 83572212203544) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564839) (lf 1008905279020367916) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 8191047997842755108872) (lf 16846119067) (lf 16846119067)) (node (lf 2023655) (lf 7305793462074738245692) (lf 2023655) (lf 2023655))) (node (node (lf 1677893641) (lf 116561319460904) (lf 1677893641) (lf 1677893641)) (node (lf 139100906021021) (lf 1044933528968298504) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345490641) (lf 8707529813608332689422) (lf 141302345490641) (lf 141302345490641)) (node (lf 9408965512754617893054) (lf 8191345269503022563398) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606218076311) (lf 1135014320964337722) (lf 122606218076311) (lf 122606218076311)) (node (lf 936859236700815496) (lf 999897533902471194) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 6936714443421567451156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (node (lf 7315365933) (lf 1116978477548240924) (lf 7315365933) (lf 7315365933)) (node (lf 51132995510293) (lf 15839158380) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007699) (lf 129752707727386) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 85771235459100) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 1116991671687970868) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 8117414143935113560072) (lf 121510733455517) (lf 121510733455517)) (node (lf 8255135803) (lf 140750105870396) (lf 8255135803) (lf 8255135803))) (node (node (lf 10404224882845128286226) (lf 13422911532) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8523341871) (lf 9529876494) (lf 8523341871) (lf 8523341871)) (node (lf 57731139264581) (lf 9445471634152094990350) (lf 57731139264581) (lf 57731139264581)) (node (lf 17249067257) (lf 9445723872015111913552) (lf 17249067257) (lf 17249067257))) (node (node (lf 6510092319) (lf 139647305891904) (lf 6510092319) (lf 6510092319)) (node (lf 1695939) (lf 1112503468176310308) (lf 1695939) (lf 1695939)) (node (lf 1925227) (lf 8191237155624174780436) (lf 1925227) (lf 1925227)) (lf 3473717))) (node (node (node (lf 4764917767) (lf 3309935) (lf 4764917767) (lf 4764917767)) (node (lf 1482931) (lf 1008892084880932892) (lf 1482931) (lf 1482931)) (node (lf 1098999269653250196) (lf 1071978764487606323) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1859763) (lf 107763145932836) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840616371454885892) (lf 1026906486276390940) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001394393243) (lf 135798813253640) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690034775) (lf 8707754990291166740488) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889361469) (lf 8191291225207982391364) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 4093878299) (lf 139651063988268) (lf 4093878299) (lf 4093878299)) (node (lf 1459221260487139394) (lf 1112496870032703508) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 125909316706469) (lf 8560181040999756775438) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211529) (lf 130856782774366) (lf 3211529) (lf 3211529))) (node (node (lf 1017911383462019235) (lf 1144030866671910996) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695823) (lf 1062952873400696883) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517284) (lf 120956211920916) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375425)))) (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1144039662764933220) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1112503470458011718) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 90170288537626) (lf 17114718443) (lf 17114718443))) (node (node (lf 13490135177) (lf 3539325) (lf 13490135177) (lf 13490135177)) (node (lf 9002839869819446395028) (lf 3087368232) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376087579) (lf 8117233999950018412552) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 8191345250811324891172) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838659603) (lf 1026907585788018718) (lf 5838659603) (lf 5838659603)) (node (lf 35738221912093) (lf 891811141637423112) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690051153) (lf 8781650052977196253192) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 8117504250012521594950) (lf 2089087) (lf 2089087))) (node (node (lf 120956816408724) (lf 1116999922052169780) (lf 120956816408724) (lf 120956816408724)) (node (lf 8486430125394151096454) (lf 806234503587856410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 9445777878926756741134) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326229) (lf 9445804950002544263272) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 3959808045) (lf 109961363652632) (lf 3959808045) (lf 3959808045)) (node (lf 5839151123) (lf 1112516665268830288) (lf 5839151123) (lf 5839151123)) (node (lf 2105581) (lf 108861986488346) (lf 2105581) (lf 2105581))) (node (node (lf 13892837519) (lf 109964250251288) (lf 13892837519) (lf 13892837519)) (node (lf 2023591) (lf 13422297132) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 7231862342004387381256) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710259515448) (lf 8707746011679214305340) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715094446217) (lf 125357412614184) (lf 101715094446217) (lf 101715094446217)) (node (lf 1135011022429913244) (lf 1071931485487259656) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140752589668560) (lf 7231817309306648477710) (lf 140752589668560) (lf 140752589668560)) (node (lf 70927023841345) (lf 8781650087062056714310) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606218043535) (lf 116561319460928) (lf 122606218043535) (lf 122606218043535)) (node (lf 647235) (lf 1071941381091909658) (lf 647235) (lf 647235)) (node (lf 57731273498665) (lf 90169885884436) (lf 57731273498665) (lf 57731273498665)) (lf 3424553))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 7315365933) (lf 109961632120860) (lf 7315365933) (lf 7315365933)) (node (lf 121510330785989) (lf 15972884590) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023669) (lf 8560289133987883630618) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 878304192388087836) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 1116994970222854202) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 8781496930589865377800) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598971) (lf 8781641074365243818044) (lf 16980598971) (lf 16980598971))) (node (node (lf 87421711769747) (lf 123154631229484) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325151) (lf 999897533097164814) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971973) (lf 8117414147233648443406) (lf 59930430971973) (lf 59930430971973)) (node (lf 17249050849) (lf 8781695128555888640080) (lf 17249050849) (lf 17249050849))) (node (node (lf 6510092313) (lf 123158725681248) (lf 6510092313) (lf 6510092313)) (node (lf 1794243) (lf 990890335318802468) (lf 1794243) (lf 1794243)) (node (lf 909419) (lf 9445615752638705991700) (lf 909419) (lf 909419)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3473779) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 1144000075715313692) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1112519965414375528) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389599349) (lf 7674737337554715590692) (lf 8389599349) (lf 8389599349))) (node (node (lf 117108525670547) (lf 1134992877333479452) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126003273486450842) (lf 135803645329459) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 52232909938719) (lf 8560226073697495678984) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224768221) (lf 9445669822222513602628) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6241361947) (lf 13423370286) (lf 6241361947) (lf 6241361947)) (node (lf 125907840344261) (lf 1112503467102568468) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644005) (lf 120955809267726) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 140753058660456) (lf 3195149) (lf 3195149))) (node (node (lf 55528357404707) (lf 1144031962425442390) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436465167) (lf 1112497972765573188) (lf 5436465167) (lf 5436465167)) (node (lf 15906726117) (lf 130851816718356) (lf 15906726117) (lf 15906726117)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 1135043454868357240) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580942) (lf 999907980940656710) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040960233) (lf 7305757414586021543962) (lf 16040960233) (lf 16040960233))) (node (node (lf 17985404932) (lf 3441023) (lf 17985404932) (lf 17985404932)) (node (lf 1515699) (lf 13422297128) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 8781316786604770230280) (lf 14967087323) (lf 14967087323)) (node (lf 9298276040562678857908) (lf 9445723847825856102436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893319) (lf 1134993976845107230) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810925) (lf 936823497270362120) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 9445804897225986129928) (lf 6510338129) (lf 6510338129)) (node (lf 115457101795695841518534718) (lf 8781587036667273412678) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080595991) (lf 107214866481210) (lf 2080595991) (lf 2080595991)) (node (lf 128106595147973) (lf 1112497969947000858) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777095) (lf 7231817312605183361044) (lf 131407277777095) (lf 131407277777095)) (lf 3162395))) (node (node (node (lf 1409359877) (lf 3178845) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966160048162) (lf 1008889885857513496) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14698602707) (lf 1112518864292118608) (lf 14698602707) (lf 14698602707)) (node (lf 1908945) (lf 8191291202118238208026) (lf 1908945) (lf 1908945))) (node (node (lf 1712265) (lf 1026927927625547800) (lf 1712265) (lf 1712265)) (node (lf 4362543157) (lf 126457259802668) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 8117306057544056471560) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284664) (lf 8560181066288524214332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165338640520) (lf 139651063988264) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592315) (lf 806229005224329230) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 7231862345302922264590) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590881) (lf 122059750096976) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 999903581552459926) (lf 123158389325888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 876611) (lf 1112492473059868708) (lf 876611) (lf 876611)) (node (lf 15638257893) (lf 7305757411287486660628) (lf 15638257893) (lf 15638257893)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 1008892084880785436) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 999920069864292403) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007219) (lf 8781713113267584204826) (lf 2007219) (lf 2007219))) (node (node (lf 46730922074131) (lf 109964250284060) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094124059) (lf 126457259802688) (lf 4094124059) (lf 4094124059)) (node (lf 139103053717661) (lf 8117450172732132589576) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 7674737355146901635140) (lf 16846250171) (lf 16846250171))) (node (node (lf 6862900449933387776138) (lf 125357412614188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 565315) (lf 1112518859862933518) (lf 565315) (lf 565315)) (node (lf 59930162274341) (lf 107761669537806) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195139) (lf 9445804936808404729936) (lf 3195139) (lf 3195139))) (node (node (lf 1297089473536049176) (lf 136352865214584) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1925259) (lf 1071946878650048548) (lf 1925259) (lf 1925259)) (node (lf 16846266603) (lf 8707754996888236507156) (lf 16846266603) (lf 16846266603)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 8265105201110486532124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 6051171642093026263048) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 114360215797796) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 86870747086878) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738222026797) (lf 135805658841139) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424395685918) (lf 120955406614536) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719069) (lf 129755526299716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6241361941) (lf 125357412614190) (lf 6241361941) (lf 6241361941)) (node (lf 7822338331541218279556) (lf 999897533499818004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705543946405) (lf 130851414065166) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326221) (lf 8707863122861712195676) (lf 3326221) (lf 3326221))) (node (node (lf 55528894341157) (lf 1117015862219309152) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 16577495108) (lf 7449862223) (lf 7449862223)) (node (lf 15906676941) (lf 8781641052375011262484) (lf 15906676941) (lf 15906676941)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 1144037463741677664) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040730831) (lf 1112516664463523908) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324271) (lf 8781695095570539806740) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1188972292462395396) (lf 3539321) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101716973625493) (lf 9371954881531346681884) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 8707502788712033533960) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 9445669804630327558180) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230218758660702340) (lf 86870747250718) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860085) (lf 693629112828510216) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 140746616209416) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 8781641078763290329156) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6241361941) (lf 107214463828020) (lf 6241361941) (lf 6241361941)) (node (lf 12027736550504854511682) (lf 1062930883906732052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9003074083391570215076) (lf 8781641049076476379150) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293455) (lf 9445777921807710224476) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 1144052856904466556) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206729) (lf 13960110160) (lf 15101206729) (lf 15101206729)) (node (lf 1958121) (lf 7305793443383040573466) (lf 1958121) (lf 1958121))) (node (node (lf 25840603750407) (lf 702645114081869848) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564851) (lf 837768490630152236) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 7674539163777948139528) (lf 16846151899) (lf 16846151899)) (node (lf 974935) (lf 8781713118765142343716) (lf 974935) (lf 974935))) (node (node (lf 14429642887) (lf 9328656424) (lf 14429642887) (lf 14429642887)) (node (lf 95509714830349899516968988) (lf 1112510063367127048) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838161) (lf 81373390077966) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106302) (lf 129755660517446) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375596047) (lf 1026922978950807610) (lf 6375596047) (lf 6375596047)) (node (lf 114912455598217) (lf 990876586591281178) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266394310) (lf 8559982885914686996500) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211553))) (node (node (node (lf 565253) (lf 3162463) (lf 565253) (lf 565253)) (node (lf 368677) (lf 963856087935942684) (lf 368677) (lf 368677)) (node (lf 51132995624981) (lf 1153057308252569680) (lf 51132995624981) (lf 51132995624981)) (node (lf 958515) (lf 120956614574106) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 711654512359882780) (lf 1812127763) (lf 1812127763)) (node (lf 4362543129) (lf 837768491032854580) (lf 4362543129) (lf 4362543129)) (node (lf 123709890978005) (lf 7231970428395444469768) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615707) (lf 127555966140476) (lf 8389615707) (lf 8389615707))) (node (node (lf 50031738724379) (lf 107214866432044) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 891811142040076302) (lf 4228341791) (lf 4228341791)) (node (lf 15772442787) (lf 8560027918612425900046) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002361) (lf 8560280156475442823248) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6509813789) (lf 136352529055808) (lf 6509813789) (lf 6509813789)) (node (lf 1794253) (lf 936838887815667748) (lf 1794253) (lf 1794253)) (node (lf 15638241481) (lf 8781496937186935144468) (lf 15638241481) (lf 15638241481)) (lf 3375413))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 483379) (lf 9371783744745506291740) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 1112516666208354398) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056403) (lf 8707709969688055742500) (lf 2056403) (lf 2056403))) (node (node (lf 83417800140907063963435012) (lf 1008892087766876188) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 1117018065336205412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 108860778528776) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727732019293) (lf 9445624786226239815748) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1286173) (lf 138547794247724) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 806234503185203220) (lf 1728707) (lf 1728707)) (node (lf 128108474425509) (lf 9445615749340171108366) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 140752253354076) (lf 3547567) (lf 3547567))) (node (node (lf 811043) (lf 1026937276360065108) (lf 811043) (lf 811043)) (node (lf 14832738501) (lf 990895278289027123) (lf 14832738501) (lf 14832738501)) (node (lf 68726792478821) (lf 8707800032884510294036) (lf 68726792478821) (lf 68726792478821)) (lf 3277117)))) (node (node (node (node (lf 548871) (lf 3195211) (lf 548871) (lf 548871)) (node (lf 1026919682161262724) (lf 1135032459752079460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040845519) (lf 936857579513495603) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 7231862351899992031258) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13490004103) (lf 3391869) (lf 13490004103) (lf 13490004103)) (node (lf 134702322458773) (lf 109961766338590) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241869851) (lf 6936642379230459625480) (lf 6241869851) (lf 6241869851)) (node (lf 16712114357) (lf 129753378816036) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080579607) (lf 954870333990141982) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977645) (lf 882780298319126536) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 8781641045777941495816) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131196) (lf 8781695121958818873412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730843) (lf 1008913530995081268) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023044231) (lf 1112519959777230868) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731273482279) (lf 8781650056275731136526) (lf 57731273482279) (lf 57731273482279)) (node (lf 3522835) (lf 8781713150650979549278) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378440712) (lf 9371648634557661675544) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6107603027) (lf 999913472794427443) (lf 6107603027) (lf 6107603027)) (node (lf 17248919785) (lf 8560172040397571784730) (lf 17248919785) (lf 17248919785))) (node (node (lf 1216014783430647814) (lf 878300893584719896) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564823) (lf 1116991671687872556) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 8707556831907562078216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023639) (lf 107764756545596) (lf 2023639) (lf 2023639))) (node (node (lf 3825410057) (lf 117660831105064) (lf 3825410057) (lf 3825410057)) (node (lf 139100905971869) (lf 1112516660436992008) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474257) (lf 8781316789903305113614) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105473) (lf 8560280150977884684358) (lf 2105473) (lf 2105473))) (node (node (lf 105014032031887) (lf 1144021520219095098) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560226109437932765320) (lf 1044919782925033498) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870067985174806694) (lf 7231862348601457147924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 892973) (lf 810733698323677212) (lf 892973) (lf 892973)) (node (lf 64327672045589) (lf 16577822828) (lf 64327672045589) (lf 64327672045589)) (node (lf 811091) (lf 130852219371546) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 85771235475484) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 1144013269854847028) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 8191201120230085984264) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114833147) (lf 8191345264005464424508) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404368998033204142098) (lf 13423370284) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341855) (lf 12013649934) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520133) (lf 7231970431693979353102) (lf 59930162520133) (lf 59930162520133)) (node (lf 17249067233) (lf 8560289163674697580624) (lf 17249067233) (lf 17249067233))) (node (node (lf 4362313753) (lf 139651063988288) (lf 4362313753) (lf 4362313753)) (node (lf 1794255) (lf 12013830180) (lf 1794255) (lf 1794255)) (node (lf 7449976939) (lf 8560172037099036901396) (lf 7449976939) (lf 7449976939)) (lf 3506485))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 1532083) (lf 1026906483658850332) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 1062977067421630568) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 8117450188125295378468) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237060) (lf 1026927927893983260) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 855787295844221082) (lf 135799618560020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034719) (lf 114358336749576) (lf 53332690034719) (lf 53332690034719)) (node (lf 68726792364093) (lf 8560226106682844512324) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6241361947) (lf 107214866432046) (lf 6241361947) (lf 6241361947)) (node (lf 1459212463387459588) (lf 891811142442729492) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 130307766132933) (lf 8707754993589701623822) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 140752387571806) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 1026938375871692886) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 1071960072789655603) (lf 5436465223) (lf 5436465223)) (node (lf 1639370194860933164) (lf 122055723565076) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3408193)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 1117019164512288870) (lf 3154452519) (lf 3154452519)) (node (lf 184724396580942) (lf 13289021510) (lf 184724396580942) (lf 184724396580942)) (node (lf 17114718439) (lf 8117306067439661121562) (lf 17114718439) (lf 17114718439))) (node (node (lf 900803497552822404) (lf 3359103) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857884217955877012) (lf 126450682658856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586587) (lf 8191020976244990836744) (lf 6107586587) (lf 6107586587)) (node (lf 16443547861) (lf 8560280132286187012132) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838725143) (lf 1026927928028200990) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311917) (lf 1112497968739041288) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329693) (lf 8707908112678497615880) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023726687) (lf 8191291226307494019142) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 120958896808090) (lf 1135014320561684532) (lf 120958896808090) (lf 120958896808090)) (node (lf 8486466154191170060422) (lf 846761396367941658) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 8781713106670514438158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375385) (lf 9445804952201567518828) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181033517) (lf 1026904284635398168) (lf 7181033517) (lf 7181033517)) (node (lf 14430150867) (lf 1062963868517138483) (lf 14430150867) (lf 14430150867)) (node (lf 1941713) (lf 8560181047596826542106) (lf 1941713) (lf 1941713))) (node (node (lf 927828394254614662) (lf 954870333587488792) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 2023575) (lf 123151745286188) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 7305649318299359805448) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872496543863466164280) (lf 8781532987974186729532) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 828746454143238280) (lf 136352529055784) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138551150198940) (lf 1071955126732570632) (lf 138551150198940) (lf 138551150198940)) (node (lf 140752589652176) (lf 84671925010446) (lf 140752589652176) (lf 140752589652176)) (node (lf 70927023808609) (lf 9445732873716808532038) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122608365592719) (lf 117657073008704) (lf 122608365592719) (lf 122608365592719)) (node (lf 745551) (lf 1153006175592538138) (lf 745551) (lf 745551)) (node (lf 66527500754985) (lf 8117306064141126238228) (lf 66527500754985) (lf 66527500754985)) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 3154436111) (lf 1008892084880769052) (lf 3154436111) (lf 3154436111)) (node (lf 121510330785941) (lf 16577839214) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056437) (lf 8707863086577828479002) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 85771235622940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858458776) (lf 1117002671233892410) (lf 136351858458776) (lf 136351858458776)) (node (lf 139103322218701) (lf 7305793433487435923464) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816747) (lf 8560289152679581302844) (lf 17114816747) (lf 17114816747))) (node (node (lf 102815008792731) (lf 123151745310764) (lf 102815008792731) (lf 102815008792731)) (node (lf 8657575997) (lf 1044933529370951694) (lf 8657575997) (lf 8657575997)) (node (lf 59930430971941) (lf 8560136005003482988558) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249018081) (lf 9445777915210640457808) (lf 17249018081) (lf 17249018081))) (node (node (lf 1297071879068287000) (lf 125357748478052) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1925315) (lf 999897534573559844) (lf 1925315) (lf 1925315)) (node (lf 1007723) (lf 7674737328758622568468) (lf 1007723) (lf 1007723)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3506547) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286629) (lf 1008916278163537948) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631495) (lf 1153052355081388083) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 108862657576996) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516339658901) (lf 1135014318951071772) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004372998078618) (lf 114361222750288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451359) (lf 8707800026287440527368) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180253) (lf 120959433146436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569883) (lf 123154631229486) (lf 51131384569883) (lf 51131384569883)) (node (lf 125908377215173) (lf 12013699092) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474179749) (lf 122055320911886) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 130857722298476) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 1026943869671735392) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989319) (lf 936856486645727300) (lf 6375989319) (lf 6375989319)) (node (lf 16980484331) (lf 8191345242015231868948) (lf 16980484331) (lf 16980484331)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 1135043458626453624) (lf 15503515811) (lf 15503515811)) (node (lf 22549364817) (lf 1062958375723958342) (lf 22549364817) (lf 22549364817)) (node (lf 16040960209) (lf 103364428267546) (lf 16040960209) (lf 16040960209))) (node (node (lf 17985536004) (lf 3473791) (lf 17985536004) (lf 17985536004)) (node (lf 1564857) (lf 123158724870184) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 6051225685288554807304) (lf 14832853203) (lf 14832853203)) (node (lf 2023543) (lf 8707863092075386617892) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 1135014319085289502) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810909) (lf 9127223304) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838175) (lf 5682263785514463297550) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887647) (lf 9445669823322025230406) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2080595983) (lf 109964250529850) (lf 2080595983) (lf 2080595983)) (node (lf 110514274869385) (lf 936833390257528858) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407277777063) (lf 7305604288900155785236) (lf 131407277777063) (lf 131407277777063)) (lf 3195163))) (node (node (node (lf 2483101701) (lf 3195229) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966965370924) (lf 1008916277895102488) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14430134419) (lf 1071971067906097203) (lf 14430134419) (lf 14430134419)) (node (lf 2105553) (lf 8560226083593100328986) (lf 2105553) (lf 2105553))) (node (node (lf 13959807112) (lf 1116976279800709144) (lf 13959807112) (lf 13959807112)) (node (lf 3825639465) (lf 136352864600108) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 8191093033839028895752) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1121531563521933496) (lf 114361826410556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101165338624136) (lf 13086605356) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362592303) (lf 806234502782550030) (lf 4362592303) (lf 4362592303)) (node (lf 15772459235) (lf 7305649321597894688782) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590849) (lf 127557308317776) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 999903581552459918) (lf 125353654517824) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 876635) (lf 882803944261713956) (lf 876635) (lf 876635)) (node (lf 128108608659657) (lf 103364025614356) (lf 128108608659657) (lf 128108608659657)) (lf 3309867))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 810733699129049116) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206549) (lf 999920075568562268) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023651) (lf 7231970443788607258660) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 954848892238331932) (lf 29139004497941) (lf 29139004497941)) (node (lf 8254890043) (lf 136352864600128) (lf 8254890043) (lf 8254890043)) (node (lf 9298167940976811344076) (lf 8191237149027105013768) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846119099) (lf 108864805060676) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043492070650799079562) (lf 126453166161964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 581699) (lf 1071955127135223822) (lf 581699) (lf 581699)) (node (lf 64328208785445) (lf 8117450176030667472910) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227907) (lf 122060555403356) (lf 3227907) (lf 3227907))) (node (node (lf 1297089473536032792) (lf 138551888470140) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8634058124478226382986) (lf 1112519960850972708) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040943843) (lf 114359142055956) (lf 16040943843) (lf 16040943843)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 8412724189696705167388) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 6936615357632695353352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 8117504231320823922724) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136348821) (lf 107212987269150) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026781) (lf 806222407751811080) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 122054918258696) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653533) (lf 130855037943876) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 499741) (lf 136348770959406) (lf 499741) (lf 499741)) (node (lf 8412634141899923931268) (lf 1044933529773604884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 140747018862606) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162383) (lf 8781650099156684619868) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 1117015865977405536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6375989263) (lf 990899682174271556) (lf 6375989263) (lf 6375989263)) (node (lf 16980484301) (lf 9445723839029763080212) (lf 16980484301) (lf 16980484301)) (lf 3293509))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 98967120789636) (lf 1035953271707844708) (lf 98967120789636) (lf 98967120789636)) (node (lf 14966972615) (lf 1112519962998456388) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 8781713109969049321492) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9740061028098481635332) (lf 3187075) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915996881045) (lf 8486529180390187106332) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376104027) (lf 8781289765007005958152) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 120957285662756) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957683957892) (lf 107212987432990) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33539064438813) (lf 806234502379896840) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579551) (lf 8191345235418162102280) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664395965) (lf 9445723865418042146884) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6241624093) (lf 109964250480692) (lf 6241624093) (lf 6241624093)) (node (lf 12027664488512300269574) (lf 1112518860265586708) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074085041038983332) (lf 9445723835731228196878) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326223) (lf 8781713149551467921500) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 702645107706527768) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1712329) (lf 16577593424) (lf 1712329) (lf 1712329)) (node (lf 17248936145) (lf 7674728324857902694426) (lf 17248936145) (lf 17248936145))) (node (node (lf 43433863536647) (lf 878287699444989976) (lf 43433863536647) (lf 43433863536647)) (node (lf 1466535) (lf 98960341893164) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 84671522357256) (lf 14967070875) (lf 14967070875)) (node (lf 2040055) (lf 9445795905419894161444) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 13086752808) (lf 1253401) (lf 1253401)) (node (lf 103916399665309) (lf 999873890375589896) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025212113) (lf 8117234003248553295886) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881521099733975230) (lf 130855172161606) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52228882915343) (lf 1116994971498381370) (lf 52228882915343) (lf 52228882915343)) (node (lf 128106595131529) (lf 990890334647713818) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394278) (lf 8707556838504631844884) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277089))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (node (lf 7315234853) (lf 1026906483658653724) (lf 7315234853) (lf 7315234853)) (node (lf 46734814781461) (lf 14765416540) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 122056126218266) (lf 974931) (lf 974931))) (node (node (lf 5570256915) (lf 878288799225069596) (lf 5570256915) (lf 5570256915)) (node (lf 8120705081) (lf 109963242897460) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 7305757404690416893960) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 129754989428796) (lf 8389615675) (lf 8389615675))) (node (node (lf 32437673615379) (lf 9328656428) (lf 32437673615379) (lf 32437673615379)) (node (lf 8523341883) (lf 1112497969141694478) (lf 8523341883) (lf 8523341883)) (node (lf 8634112179769926238370) (lf 8707601871202370748430) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249067261) (lf 8707854109065387671632) (lf 17249067261) (lf 17249067261))) (node (node (lf 4362330137) (lf 138547794247744) (lf 4362330137) (lf 4362330137)) (node (lf 1925325) (lf 936847139790258212) (lf 1925325) (lf 1925325)) (node (lf 16712016073) (lf 107762072190996) (lf 16712016073) (lf 16712016073)) (lf 3391797))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 109961632284700) (lf 417827) (lf 417827)) (node (lf 1098995421161226388) (lf 1062971569863491678) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056371) (lf 7305793448880598712356) (lf 2056371) (lf 2056371))) (node (node (lf 83418980732527781374738436) (lf 1008892084880957468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559963) (lf 1117019164847833190) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976408625308) (lf 8117459179931387346952) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889492573) (lf 114362363281476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1946378261) (lf 138551552344108) (lf 1946378261) (lf 1946378261)) (node (lf 1859779) (lf 846775146168942612) (lf 1859779) (lf 1859779)) (node (lf 130307497681093) (lf 108861181181966) (lf 130307497681093) (lf 130307497681093)) (node (lf 3383707) (lf 127558247841886) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 1117009268907638868) (lf 11208532131) (lf 11208532131)) (node (lf 15906480325) (lf 1044938474622779443) (lf 15906480325) (lf 15906480325)) (node (lf 68726792478765) (lf 8781587009179482718228) (lf 68726792478765) (lf 68726792478765)) (lf 3309885)))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 1026919682161262724) (lf 1135032463510175844) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966972559) (lf 936857586157355078) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538449985582) (lf 7305649328194964455450) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 9002857885867424759972) (lf 810734798640676894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087635) (lf 7674512142180183867400) (lf 6376087635) (lf 6376087635)) (node (lf 16980549861) (lf 130852890460196) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 963857191004717086) (lf 1677910023) (lf 1677910023)) (node (lf 35738221977629) (lf 882803942382665736) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371950412022486253726) (lf 9445723832432693313544) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513899808129212) (lf 9445795923012080205892) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730837) (lf 1026919680415924276) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489772093634) (lf 1153057304226037780) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 61029942616135) (lf 8707908115977032499214) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227925) (lf 9445804944504986124382) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 10920940896786378424328) (lf 83565836828696) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5704933395) (lf 1044949469739221043) (lf 5704933395) (lf 5704933395)) (node (lf 1941737) (lf 9445615755937240875034) (lf 1941737) (lf 1941737))) (node (node (lf 1216014783430770703) (lf 83572212367384) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2023615) (lf 102258876825644) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 8781343808202534502408) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 8117450201319434911804) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 123158389325864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916332548252) (lf 1062947927477813256) (lf 103916332548252) (lf 103916332548252)) (node (lf 123709958095056) (lf 9445399576558056931342) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023841401) (lf 8560289158177139441734) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606218076303) (lf 13423370304) (lf 122606218076303) (lf 122606218076303)) (node (lf 1044949476249747592) (lf 1112516661644951578) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 7305649324896429572116) (lf 1908841) (lf 1908841)) (lf 3375401))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 4094009381) (lf 837755296490553372) (lf 4094009381) (lf 4094009381)) (node (lf 12544308438262509879364) (lf 15972810803) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 679987) (lf 140747824168986) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 878300893853155356) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 1008916279774150708) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928845) (lf 8560136001704948105224) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980599019) (lf 8560280145480326545468) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404369013426501156891) (lf 116557561364524) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325087) (lf 9530433550) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 7305757407988951777294) (lf 59930162520101) (lf 59930162520101)) (node (lf 17249050873) (lf 8781650092559614853200) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509797401) (lf 116561655914580) (lf 6509797401) (lf 6509797401)) (node (lf 1925327) (lf 16577232932) (lf 1925327) (lf 1925327)) (node (lf 893035) (lf 8707745989688981749780) (lf 893035) (lf 893035)) (lf 3522869))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 1035913683047809052) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 1071984262045827123) (lf 52232641470535) (lf 52232641470535)) (node (lf 9224480056518695862450) (lf 8707745998485074772004) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190675) (lf 1116978478823964700) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004373065261234) (lf 135800692301860) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701911) (lf 8117504215927661133832) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419772) (lf 8707800059272789360708) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378261) (lf 9328656430) (lf 1946378261) (lf 1946378261)) (node (lf 1459221259480481796) (lf 936830091722645524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 130307766132901) (lf 114358739402766) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326217) (lf 129757942218856) (lf 3326217) (lf 3326217))) (node (node (lf 29139809902627) (lf 1117010368419266646) (lf 29139809902627) (lf 29139809902627)) (node (lf 6376005711) (lf 1112519962461585468) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441399517228) (lf 127553281785876) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 2751782919) (lf 1135033563021803622) (lf 2751782919) (lf 2751782919)) (node (lf 184724396580942) (lf 16577511494) (lf 184724396580942) (lf 184724396580942)) (node (lf 17114718415) (lf 8707601877799440515098) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171595) (lf 3383707) (lf 1171595) (lf 1171595)) (node (lf 466983) (lf 139646432804904) (lf 466983) (lf 466983)) (node (lf 8255135771) (lf 8559955857719852957704) (lf 8255135771) (lf 8255135771)) (node (lf 16443547829) (lf 8707854084876131860516) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893331) (lf 1116979578335592478) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 936823494652878856) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338141) (lf 8781713103371979554824) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634616894) (lf 8560226107782356140102) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120958896808084) (lf 1144021519816441908) (lf 120958896808084) (lf 120958896808084)) (node (lf 8486466157489704943750) (lf 882803943590625306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777123) (lf 9445795893325266255886) (lf 131407277777123) (lf 131407277777123)) (lf 3408153))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 7181131821) (lf 109961363685400) (lf 7181131821) (lf 7181131821)) (node (lf 14698586323) (lf 1062963873282097232) (lf 14698586323) (lf 14698586323)) (node (lf 17248886993) (lf 114359544709146) (lf 17248886993) (lf 17248886993))) (node (node (lf 1171593) (lf 1008889888743620632) (lf 1171593) (lf 1171593)) (node (lf 9076653869361316282518) (lf 139646432968748) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 7674584199774221926408) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284712) (lf 9445615774628938547260) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84122707067016) (lf 138547794247720) (lf 84122707067016) (lf 84122707067016)) (node (lf 1135011022429913244) (lf 806225706689396750) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6913040483) (lf 8559982882616152113166) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808577) (lf 8781695123058330501190) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 855771350710796430) (lf 117660831105088) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 876623) (lf 846766893926080548) (lf 876623) (lf 876623)) (node (lf 66527500738601) (lf 8707601874500905631764) (lf 66527500738601) (lf 66527500738601)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 1116978477548273692) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 17181335680) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007267) (lf 8781650062872800903194) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 107212853215260) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 123158724870208) (lf 1531963) (lf 1531963)) (node (lf 123709890863261) (lf 7674728314962298044424) (lf 123709890863261) (lf 123709890863261)) (node (lf 17114816731) (lf 8707863105269526151228) (lf 17114816731) (lf 17114816731))) (node (node (lf 120407194837147) (lf 123158389325868) (lf 120407194837147) (lf 120407194837147)) (node (lf 11806492703664705601592) (lf 1112516660839645198) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731139018789) (lf 8707709957593427836942) (lf 57731139018789) (lf 57731139018789)) (node (lf 1157564759124410592) (lf 8781713142954398154832) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1297089471254331416) (lf 125357748936804) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1925339) (lf 1044933530847346724) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 108861583835156) (lf 16040960235) (lf 16040960235)) (lf 3473719))) (node (node (node (lf 13355835527) (lf 3539315) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286613) (lf 1035937875927810076) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 5460875831733246869512) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 8707755005684329529380) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108525703317) (lf 1144000076588236828) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 135804450734131) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 8781587002582412951560) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180221) (lf 122058944790596) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 237589) (lf 123158389325870) (lf 237589) (lf 237589)) (node (lf 125907571875973) (lf 990873288056397844) (lf 125907571875973) (lf 125907571875973)) (node (lf 134706081079493) (lf 127552879132686) (lf 134706081079493) (lf 134706081079493)) (node (lf 3260685) (lf 140753327095916) (lf 3260685) (lf 3260685))) (node (node (lf 55528357437477) (lf 1026943873429831776) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731143) (lf 13154803780) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 8560280123490093989908) (lf 139104127639781) (lf 139104127639781)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 126455045701766) (lf 1144050654123114616) (lf 126455045701766) (lf 126455045701766)) (node (lf 123709085573321) (lf 1071965570347876403) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958125) (lf 8117414153830718210074) (lf 1958125) (lf 1958125))) (node (node (lf 17985536028) (lf 3539327) (lf 17985536028) (lf 17985536028)) (node (lf 1515687) (lf 125357748158504) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 6936669400828223897608) (lf 16846135515) (lf 16846135515)) (node (lf 991351) (lf 8781650068370359042084) (lf 991351) (lf 991351))) (node (node (lf 10671546515) (lf 9328492584) (lf 10671546515) (lf 10671546515)) (node (lf 68723570745373) (lf 12013600776) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313297) (lf 6936642382528994508814) (lf 70925010313297) (lf 70925010313297)) (node (lf 140204578824415) (lf 120959567364166) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6375596059) (lf 954870335869190202) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035271) (lf 936833392875012122) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608413863) (lf 7674539170375017906196) (lf 128108608413863) (lf 128108608413863)) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965354530) (lf 1135017067461705752) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8043744303020015894674) (lf 1071971072536854608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153052362330144976) (lf 8707800036183045177370) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 1144037459110920236) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 8560027915313891016712) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315186360) (lf 8707800054874742849596) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269787) (lf 98965375057964) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 1112479277443743758) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 90169483231246) (lf 15369789603) (lf 15369789603)) (node (lf 70926889394241) (lf 129756331606096) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 999903581552427150) (lf 125357412614208) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1486246157188972610) (lf 1112496871106445348) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16712016103) (lf 8117414150532183326740) (lf 16712016103) (lf 16712016103)) (lf 3326251))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 8264952078723155656732) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704470204565) (lf 1112518865097424988) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023635) (lf 7305757420083579682852) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232283) (lf 1026943873765376096) (lf 67624059232283) (lf 67624059232283)) (node (lf 8265136760400524181660) (lf 8560172030501967134728) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9372081034554964132026) (lf 8117459212916736180292) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618172539944263818) (lf 126456924258348) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 811075) (lf 1153019920428040206) (lf 811075) (lf 811075)) (node (lf 107598678076773038304280612) (lf 8560172033800502018062) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3252619) (lf 127558113624156) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 139651400097918) (lf 1335331) (lf 1335331)) (node (lf 14027432133) (lf 12616958003) (lf 14027432133) (lf 14027432133)) (node (lf 16846282987) (lf 8117504222524730900500) (lf 16846282987) (lf 16846282987)) (lf 3391803))) (node (node (node (lf 22541666164743) (lf 3449251) (lf 22541666164743) (lf 22541666164743)) (node (lf 93091568007182266614972436) (lf 8486511165991677591580) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108003719927611542) (lf 78074452492296) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 8191291207615796346916) (lf 8389566517) (lf 8389566517))) (node (node (lf 6641530511650192507012) (lf 86870747103262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723839311931) (lf 1112467182413004808) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 127552476479496) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224653501) (lf 140750642741316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 761885) (lf 136352529055790) (lf 761885) (lf 761885)) (node (lf 8412670170696942895236) (lf 1112516661242298388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229092) (lf 8191345238716696985614) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211535) (lf 9445732885811436437596) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 1135030260728823904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731087) (lf 1112510067393658948) (lf 7449731087) (lf 7449731087)) (node (lf 1135037413930598604) (lf 8560289130689348747284) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p29495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a61b083a720ad429e2a485eca14b01142a98fd6a14712f4850c83d102d427620e885f90be222440b408b87ca4272044c08b0002022284ec361213a137284fc45908a6425284ec45908a6425a84dc0eb0f1f21e43c75099910e1fd2417c87f105d0bbe13682ee8f531fa43d45097a12a0f7281ac6ad206942562ef85dd0cdd424e14282b6a1233ccc78d83fb1e293cce1f883ef1e65423e01883dca11b049c08047218e421432845c6d305dd42261b3866e8fc722243f150878a2a12fa842c45b020140f61da903ca1070d841d290568fcb21a43f2477b8fd21dea840c171013d1e9e43487a6907b222441e507f87e23c9a23fc6ad08fd41f624d871d0a52143283dc099019a1c4283ac03920e941e606684a702b941de01c809ca0eb0edc83450738d5a1aa428750718d5a1aa4284506f85b63b22836c2a70cd6169a42ec85d0a4241b41f285251ec941b6292885d1dfd41ae01c8084a07305a482a80c320711e7e434879ea0b7014404a503b80e20e741c9485d8c522172432c5551cd521761f8852120b60f947b1479b90ba219444388490f361de481d5069a0c20272832c6ed20c9419e02a8100a0cb094c0c385ef1f56027a831c27104de00d2830cfab0bdd417e2908f5ca0bb166c1cd8392a0b70fc477e5059903e210c20b83b5097940ce0229032a0af01541f2845b06f5415602081770135410610c8f96a00f148420e5001808202847eacfab0bd9185e42488648c27185c30983dc9437048423e49fb8d520d4480347278d521c9a4e5c26b01ea0b3c14842ed813209b417649c7943627ec4e3872f139527ee39b873d1445246e2ab8fd4922f07847d441bda08206f480089fa920b241448d873d122d204e40983bea0a71fdc40b5051808a413e04e901f882e240e3bd87e9103d0bb61a782ec8d771a9c35d476d90f21db235fc6a70d7d0c7e18f88d10612232a18fc30b063e250a466c8cd119608cc46848ff91fe23ec11989029f8f222442f49118d4e3f1a45bc2d31f8d22a645489b9122222da454d01f115222ba80fc1d3203d413607b8138a09700b4015801900420f4408e8feea09315e42ff42e584ca0504172504784ca0b92822c099012e0a8414e81b6912b225c44a5043885214ca820c1bd138540fe24981a7029940f6061814ca077026c001814c8fef22243fb5039829a40de7d88770a06740cc04d5035886a11fa819c36d20631dec3f487fea057201443c87808f9321fc3e4502581c209f23eec8970fb922a60e588a89223071c0e98910a03b05cc6cd501781320ca47f950118d1e17e43854fbf8d3e0b0480849378d1e405a235c93708d520ae34f86771f461ad4815882a940708a414c8fbf0f5d24de80e8a02924b24dc39e89248f9f0d4481247658eca1f3a13ec26304f940be35486cd0e45208e4478822a05b23cc39e88d48fa30a6435a87d12057225c43d5029838e409c48d47b590da1ed2813c099012e140c0dc5025813209b436c82f4921f0444086890ea0473f0413e4a0393961d045015021861a404a80fc1c912090a561358294a03b1cd439b89b8a0371b3438650198f6a21b444050178bf21c3280ac9470e82254a809c2cb0d3e098c33c81f520231ad413d900f8f8e21f20dec1bd13fe1cf44dc41bd8e761d044e341b983720ab40de500d83ae1dcc44487a4a017198c3854d999b3205cc6df47f18eca1fc2418c83110b321b442c486f8d4e1a3416886b88ecf1d9c4378650a01314ec2d447c7911e1f1a803c6d90e4d088615e8263044a08847e0827ea00b1d9c3e882988f6721fc3d94855912e21523ccc2991f7e1e523b1c7630f313e861368fa0a00709b435486d90cdd287e50f81f703ea263a50fc95903f224fa147c26b051d0a4e13582929437286c50f873313853e8636c8fa0a0031cfc50d4fff90aa225c3d74ffd849a173c2f74ffb912e20aa7fcc6cd0e493fde0f3821e8f2321a43c84ff5886a119a388c4a102b91c3e38886550e1d3fce13686d305e53fa6356811d086a11f244ec26d05d921863538fe88b0f1aac10e85430b4d160632a866508c904f62c086570b0d04de09e82a1026d216e34a857c8ec31d8442d47f990c21f0643c87f884bf097c14c87c110fe1f521c9c363072511ae50f89fb0e72270a231c4630cb211aa3e1c6550cca118238cc6a106961c6412f889d10da1f0a7f8c11d02753fbe08c81170a160f6401a4fed81f6119a7f5c2d30d7d3fa616986bc9fcf221c3db4fe586b6154c01f836e9fc71ddc7f0c869107d3f7e1ad855b06dd3f761ad855b00960dba7edc03d0aaa08940ff4fd9807a089404247bd8ec21ef27ebc36f0ebf1d7c3fc4fd580960d6c1b782011fa71ff43d6c8490f593f46251866e9f9f1c0c33747b991121ee27e6c0ad1f5b3eb43dc4fcb894e0f727d4c0431f5202727e4c06301093f1e34386ba9f8b11c4328882d1f87223c438475f8ebe1dd404e4801910e20027e0c2990f8a3efe44b87d09f7b04ac0eb4fbb8f6e221c3b84fb980d202b27dbc58f15751d261a986cd0e913ed605683b704753ece3b8877d910e1df27d8c8870f353ebe3ce8fad91121dfa7d5c86510921de27d4c1ff1f4f1dd43d5c8790f553e96259867d0de13e8e21584708e931aa428187490e4d3e861a882f49f3f0d4436c82f09f3b104405a4f9b823a11f27ccc2bb05f20d5a7cbc5370b29) (ReplayFast.packedGroup 6 0x17b28c5c3e90e0611742724fcb81323f2a8c4c85309c902a60ce80a8a30f0d3c42951858af243a28c1c2251f914606126887ea2ff0e7402a845b22fb0404083811922f70b3c09d517980ba020a8bbd165013545d60958082a2e713942a4910ea2e30e2481580aa9f3310247cc50dd8bae43728b7d03121e945b604d87910eed45463469150a2d70f9c2b690dea2d303fc34c8100a2cf0fdc2c78384a2cb40c41b751638bb61764337503f818605bc81f5161848a440e2e981e12205457e3bd88129f9f0fa41ee84e30bb63f3a8aed0c30cde176c1ee515b8ba61f528acc5d30fb1455e2a4836ea2ab0d841f383dca2a719a423e410987ce04228a8c2d10d75453e067843ea29b00bc10541098af24262081c1090036040a2fbc3e70ace15dc1ba90c309ca17dc1ee514b895219ba8a4d0bb0139451e29b82190b2a1a048a2c8571072157a85cd0c3217219ba8a1d1390135450685d809aa27f42ec83b513d830a112c819513b8fee1db488cd11920ed44e63ba876d01053cce3bc87710f7a1df4799513787ce0e742bc90dea26b112c1b651338efe44c63b9809ea25f1d64895512d9fce44ae3b880a0a253015c2bc8380a24f14ec2d3509187fe097484851259f7608ea891c43508f944862468150a23f121c25e511d8ef6026a88dc55706dd44660228fc303ee0dba864d0c91005445e4008768a22b10e406a51138e3a1422178c6dd05e144463be80aa8f071e7c3c180aaa21f1b842f845e58bca1302886c59b071d3f2e2068fcaa2171a542bf510980e200d2883cfe9072144163df88128b2f07a42cb510384ba08ea880c487102543fe0f38034a1fb115c33750fb830a010405050f980aa0e0287bc56b0af619ba87ac44b06e143c67d8848d21e20532879cfb1091a0544878c0110fa943be2c78388a1db03340ae50eb8072026a874c3e500aa116c1c050e78736415a872c05d0155429620483908b2f15942cb8546a1230174056508b881601dc05a507d819a040282ec09d208300040564fef8a1a3fb636c835105dd3f5e0d3903f1f7f00240554fa3805e03fa7ccc59b07253e5e03b87f29e6702b4005823a94070f9486f48a18072280a44bc1190275223e08d8fee911b01147eb488987da434a443c3ed083121fe1ad90a490f319e47df406f86b601ba390c40d0e4121de351904090eb1a647f648738d463e5a2cac6a30b290db61ad836c86e30d6c1b8436b86b60daa1b7c35b06dd11ce352847288e31a9423848718d4a3e8a359c69f0d651ac634f86b08d6b1a7c35a47178d421c5a38dc6a10e350e161ae838487130d741c4427b84c609ea13fc26304fd0e1e1ae838690db0cec7cc485384da422a426d09107da3cca3f9c40920b91fa6206907c8f131fcc3c4478d90fe1e323dfc7e90f7d1e8e3f487a28f271fa43c947878fd21e1a3ecc8890fb1005644480149017213440540c9909a0322419c84d1065209e426882690a321b44294849911e21c23adc88f0eb52116447888c9073223c42847df911e1f7a24cc897093120de42488a08fcf21243f3475d90f21d72402c87910091f5644387d48eb3221c3ac4811910e2112328c8770ca1203e43a8650901b21cc3284499906e1262405c83909310efe40783be8fb320341df47d790220efa3eac80b077d0a663ec82988fa71f5c14c478d8faa0a623c5c7d3053103263c580c88f131e34064475b8f12032200ac75b00291d763ae80148eb31d6400a50e38132025c0dc47f986b6154c01f87f89f730fe47dc50df80a20df245bc6a7116d286e21e8a1a9ff31aa47fc50098d564022388c0990e213fae3538fea82bf02640af415b8132056a0b0c09902c1058e04c8162872f0d8c1cb438f86c60e3a7cec0971f3902d604b80b48e471aa439142f584da0bd2179c26d05e51cae354872a8e4b1aa4392415d8132057221fc365087d1af635386bc8d731a9c35c46b78d4e1ada1bdc36106f51ca6354872881ab09c406a429184d60a422d4c6ab0b5116b635585ac8b4b1aac2d245a78d56169a2d5c6ab0b550e561b1839487230d8c1c8454786ce151a1bcc36106f10e061b0838086ff0d841bf437d86c20df20f5c26f03d53e6e3568f9a88f71ab423d44838d5a120a23ec6ad08f912063568480a0db0d8486f46618cc241b282bc36120ad438622084dea1bf015c1f284590af60e0286ec40907b9430e24f90c2a1b70f041e684de90d7212443550d98ac615c433750d787ca43561b083af06f940062e7824d2001183e38a860e83df07bc072406f808a09442ad8fd680db01b403782b6940741ac04182c914053ffe7ff82288ff30dbc3fc85eca19f011486750d38072433a868c81f01061dbe3f4876ea19f432c20c50cd8082010c6d550cb902e43263b9809aa18f1bb425f4fc380c641aa108c2990ca23f0c3e942098422007410450c583520ada861c49d0cdd424684883f507ee3d3a860c7bd0f411f6e14c87f30fb51e76444879ca17f0d841ef837aa17b05a40bf8e1ea1771dac3b9c8890ee542e61b283dca1330d8402b837c9d6f3abc3738eb6a0f3026483c4f9f84da3e7a434c9bb139a1cd44e2483f907e21a43fd47b7a1321eda178c26d069e0bc285bc523097d42d613682f09b0f1ba43768d86a16719bc84a836707b942c60a8800f047d42be21a866e90e321c432850ad819a041a855c0250415)) (q (ReplayFast.packedGroup 6 0x487423e4a51a1ee293e02b8380860f0c4c18c8307158929365278aa7149a0be45284aa7949e0bf41818aa6954b01749318084949f293c552830f155d4b1e56e8ad90b6e2a6a08dc0fb258d045e08d811700694b5e01f8082a5ab011404e52d387e602b27ebcfb10efa0ff47eb52d18ee6205c20c52cf8aa60dba8bbc04522ed4b360908034a59716841cb52c987ae0f3435586a90c314b1e34c8292a58b0fcc05752c387e61062541d0530831298e52f8a63060a2a0a8fcc67923f1224e3b28892a58301143af836ca57f017404252bd80f20e4a95dc05301fd4ae643f8f3ca56f17341f887d4a2230174888877089f7066423684fa8a17066428552b582e612340a652b3830a4a6c958cfe309794abe24684bea55b121c1f787d889cf01a41c444e189c20f1427352ab8a22075a94fc7730efa4a7c04d52a9808a49a2953cfe10985418683080a0a54b01a41c3483f907e1302951c133050603fa950c7790f0a027494fc00101554a762e7823ea53701040c2809aa533018c1c35297a0a60db294ac045013517961ad80450896061404d87710eea1ddc3ea87c11fc217941b8480d8f6a2032949c2070416170c43746d1894e057a367c6cf0da20f72948c5b110e54a3e00b8025041d4a361d080711f314a2e1b083e507b948ce0218555246522361ad888ca51319e435a4ae78d92411a572c67d09721bc2309c6130e492b8e1ef90de95470cb44e54a9f95c62a8c55085b1153d2b8e57285b70b6a2b8a572cae70b662b92843c6cd0e4d3ffe24390869fbf1dd43b987c11fbe3ffc1b75287893610341ee50d780ae435a942c04304a20272941d0ef2503000404d527f87e21062924c35d249149f60318761a3e643ba2dcc5b90ec2201a8f9d23b110d22468f98890a4f705fc865924aa4f33ecc8fb52578ee6149492b52778dc2137293ac269002908ee2ca864d08e1078e0f1821b047507960f281e310713ffe031876b1006020c042838905923ffa905c063090e482a939c7b50f9547ae8f590ec907308a441c855ea4e3018c920803f06b61dac401881701060e1c20b81290a36073c04d90330eea46ac3e0868106dd20e641c87b0a4cb499466451138a52444a8bac03b22e943f622f90fca4cb49941d552679206492a932cebd075e499475c83ed24ce49be760926da496205c3b9926b807249a60bf809aa4cf0fb4874845b0a9215c42b6856317c62f8476390c30072173c126809d0ef21dcc30b88170be2105c370851109b9499675c914180c600e48a08dbca22710348895263a2221da28ffc7b90ee6173c12687d9013a121400291ff02c1498624684bc828b1ee43b985cf049a1f6404f809d028a001411f525f8ada43a2897c24503c244ba92ec75d0ee9496e33485e0a4b3015c2ba8380a4af205c20b52558bb6176422c84530cdd494e7d99090a4a31e1c40f524f8faa2052926c19d0155492e2908416a49343bc2e683bea48f1dbc40f475b8eb61e2a912d225071149161228daa922f091448b4fa9844a09147d4524380c6490601c9140a47f1bf426e523d8af2082286bc57921ad07fe0f081fea477201440c5239a142130a91bc40f0a15453e8a79094a46b00e4919c5ed1f560272918c039245f221c916c903013948ae24687d8a45320d4238522780820272912c5b31f91488e1b1853f0a7600d41ca8393080e286a910c52909c5487e2038fe8a4070d8c901521d880e0e4a90dc4a7037d486627286cf0bc141e60d79078a42f1b842ff52158da642d2909c12702093f4e7e981fe81e300d4078820ea2b30fdc8ac5211894a128c8f4520f8b9e1f52906c06907f202aa1dfc805077d423601f836d211a020a905c48b091200fc1c380830222482a846c4412119482e1b6836f070e0e2422485371f8948262e787d8a2d70e9c8b55207875e415a902c4f708da0e42901c409212d48062e7823aa3ff0b5c11f51fd82c2461c0ae51fb8dce148c26151f985821ac28fbc25d1f7147ce3d9822c8f231fec3ff87910ede039e8f980e6a3eb138c26f86910d9e19ba8f9c009010547c6220836ca3df030c8db51ed8db20d4439251eb869e058289ac049226912a625584a923d3159c2bb866ea3cf018c01d90ef222e45d28f2d11f23261e1c421519780ba465a8f1c19d21c9478610e854303d5477e1ce9056a3bb013422d90e90202041c34b8133051d476e0918480a3b3200c8ebc77320a94756347857ea3a70fec3ea51d1859e0a428b2d1650141473e13980e4a39b11548b151cb816a47260d981b5056d447e28b911ea38f066428751c5831603340b0517b820e06a48bd51c387ba058436d82eea3831dac8dfc77321d546f60cc80b4a377033c23a843ea373080c01a51b7833e124c0a641ef83de1d628a0c177228245d28dac5d3047546ce0398075056d43be1fb90eea18b06b48625189819a46248764497892a125c8d8c451104f209c40751afa2c60f728c4c161035a46228d6c55f10a220927ffc2191ffe21da8d5c42b08e21144411882ca353115c87b4783891a06743c1814ca34f42547e551a58b9e093411f8fbb013d468e38e8534a3431f6c41a519f9f5a02ba86ec36321b946760cc80aaa0fb062c83e519b809e02528ccc07b056d464e1fe9192a32f067481e80aaa32b030c0735193834a02aa8c8c06907f206740b4918f81563ecc04d518d8b9a) (ReplayFast.packedGroup 6 0x43860128587072542d601e9182a1330fdc547508f80e20e4a7e4c53b0b49212e42587870155021e88b80868f43491c04243bb80c63f2488b90ee87730ee400883bb20460b6c3d090878f7a08fa811c2db02ea054280cc287040d3c2e03b8f989daf062483c4ebf83ce081a759cfe3013d05e62e981789cdf407c94d4e658816205440891bd09f1373e28983ef0835355e1f6927097d701441bf4add8dda173483047db84ca0d143ed41a38346439256bc03f102e205440c87f710021db4912836e95a70fc420d4ad1813212ac175908e8a170fe42854acd87be4262541ca83259d2b2e0b6814c9593060428b8487218d2b160be80a0956f217c2f64ab5807e0db2557c04506d92ab61d390de9557121c408877d0a2e464c0d2805b2409142e400877d00d24a94055846d0a15078e0f1887295230fa41eb85f509c92a3e031838895031b842f54a7d82ca438253dc7fd0c2e17aa53cc12308f929ce1ef839906f529c60bf8a6f897e44744214a6d81a610fa535c69108c929a681b809a94c3126c294923e94af4ac404f4a4f822a21c2522c2c10d65207e03c91988fc7010404d87a99206221a3d2cfd70ee1066e0d7816282f31c54305408f811e4b7c38186910d1e1c1c3708179033600ec77d83e5149e3b1c746818304f2093c04d87790fce13561aa83248337066c68080bb25e63bba0cdcd01016e4bcc6b083f301ae066c0209257013505e604792df0e061c1c0bc84d51a023b1c2098049016e2b1440f8d7889ab135479f417982f2023c3818f3f01721bec6bc41798f4a023c96f835502f204ac29281dd0f4e206c20e47a5811e4b7c38187070f4a3afc024852502ee432c20e47a58172355c37dc05d2481135605d8d008643126c203850884eb05c47eb408f8d1e1c0c0478df121d23bea047c70325be023c562832104ea1c1c38192df1d8e02e40938165252a1ddc3d3835503aa37c46bc818b033a392a190c2750e0e1a3c34887030d264b7c76386e106424bdc6f8432182ca4a543bc87e71d1a0d5412783211be2062c18cc2db1c950c4e1fb8386811f1c0c3838ec725be023c1aa824915690c1e017801d02090bc6114827fa0321ad213ac08f25be1a4c38186910d1e1bec38384af0fc60c1c26f849b0942135487487a504ea3b5c710851d02d21ea213ac69304ea09fc1788ac906262aaa178c655061e0c0c56890b515ae0ab414e8093027509fe349868704fe0bc4565831315590bc6187830315a60bc40e28a9084ff1a4c3a0873504fe0c0c18c8ab713f62aba13fcacd210e0d4c0e28a8e84eb1a4c34387a904ea29843a08a5c84eb1a44347868704ea09fc3a0830d14ad09fe343868f148a19c453882c10e6a09fc97d85b114e629bc30a902e84eb09d4522ca890e8229b213ac2750ce219640fc855703f6295c7cd87410d6a21f44118a4514d2290e21584508f531a4c348868f0d0e19c432c8a8114fa29e452f82c11f3629ec21584511052208c3b2887d04fe155c94447a59d663c2c0be83550a3a29aa183c7070e064b7c04783e107ca0c1c7598eef02fa0d542928a6a860f1c1c34887030d264b7c04787e3060e0f841e286550f52290c0be8add0f4a1dcc94a4add86aa049c0ee8ac58a4a3cfa533c2ef02c1293640d8416948702f475e8a4d02d2290c710801b21da05840d682ee949b149494a8a298ee620de40b841c8f533b1c049835502fa299a26acdc306aa126c2508e011b4e14740b58a6a860f370c1aa83e11bca14940be8a6a811f4b7c34987030d221a3c38384d909aa023c18392f10f521f8e0818df08f531ea42888177016e02ec976804906aa1f8a40fc3f3203e4b923f1cebd1aae026c1f9901e8f53040c759819b06aa4bb2183c6910d26023c96f87030e0e0c1a3a1d01f01350c1e26c8306898f144420e430782060c1c6f884c71d8e0d5451444c782563402183c10303b705dc6f8419b9d6605e46e7408f89aa136496f86930e061a4434787070dc2023c7378efb0e0e1bec34787030d264b7c26c84d5098e19c43708691011e39bc09385110caa1f8c2128137215a14cc1d580d715ba399408e84ff027643b415c90b51e7e107440e8819103e20dc3b687a90e86076c0ee86a1069a0c1c5f58cd11c424b5c0a0819b00c2408c562430789b21a4c1838a4c9ccb3cfc20386e1083a207440f88370f521d0c0ed8713238d2b761aa8ec695b305a494a4ac780ee102c1c84a9b881244323f1c7070d1e1c0c34992df09b213543708691011e049c28887e31536299c7638ac706322aca54dc35519a200fc20e8209102e206473287f70eda0dbc04481f903ee2aa23f1c70725be2a6c1aa87e295371c1c33886e10d0e1a3c34887030d264b7c26c84d5011e04dc06b8ad915ba4b1c5638a9b059607e413f92fb8f8e21f494450ad855a0a7409d4e6fa1d204da3f1c4291d79023e04787e302fa290e0bb81691b8642b471047e38126437c09385111d8e0d540ee87a50ee61f8c5218a6d25f6082494a8e6ea5f707dc0fc8324a11f423c0b052f987ca0e0297bc053020a4bd6017820ca5e70f94978c05107014bbe1fc92a4a5db28a452e80e114d14bae0318758a5d30fcc20b52e7834e4392972c18301354b8e12780a0a5c30f941bc52df8e061bec7bb52dd9d8e156c75652db8e121c1c2be52d989a21a44385521d8a060d4c3944aa788fe))) (q (q (ReplayFast.packedGroup 6 0x254a032c26505ee085c04c8ba3208e384c3f082871b4201943ae80c10f1a09547da406580ca019c3c640a9919603d445580a1042e026404b8191032a03f44a78239015238740ec8355038e074c72788fb12a614a40dc41d981321dcc40b87770f4e1de43f3821704e60f641e483250dc2137428881d9034a391c29392e91c6d02a60508771018a02a211cc2c9123d03167d8877d018902a605087790f7a08e404c88cb032a12bc0c880d71146025c054812f033a01f447d80bd0372149c12cc95303a6251a11cc25905c208e2054c79710461e5405087711f621df43ba84470c821914802825500ce02a2223c4510c9a191c325864f018e111c033875c8d7b0b6c46882ed25bd0c6604c86af0632480412e8ec905b63932357d29d047e174c7ba410f85a21af2062c10f01890c6604c83191d8d186e05087790f7a085c8b0827301421de43d681fd0402186c465930112ca03d4455894725fa0cec36382170d5e1c6c4b046af8b6e1aba38dc27301421de43d681fd0402186c465930112ca03d445582c91152251c97e833b11460bdc2a481ed0ee23ec43be87bd0eea085c1e4801905a21aec149872d01ae03f41c0871b0fda0d5a38dc6c704ca19ec3ef8845208e1bbc2ad92010a9e2fe412a84468d5f19ec16487710d5e1ad43c5887b033a074c7eb889511f6254c38d902712d122a64a392fd0d8e19ec17b80990d1a0a2c4b085b70d6a1cf443e8845032612bc378461b81421de43d68273040215240fe81ed042e03d41ed83c90132006445588cb05921e644b085b70f1622a430d86550d321a4c17983810bfe250c16d92dc8c3715240f683c9013200641478295053a03f444e838112860b6c96e8ec50c363b22454c21701421f963bc87bd22c11e2e3bc87bd22061e2a3ccc2d10d1a0a3a3c5c0991c9a15241e4801912c219d42db86b51c9221ec30d88551c9621dc2ad895d1c5217041be4447888e01740328799025d111e3ae80c5018e084210bc27307b60f2404c80971a6a4bcc4548d3f03c2010c10b8d5102e20b6c3f280a10dc21de43d687bd04024a742a485ff1af1085e04b92f3013234d407a80190052085c0b2816f02e634946b9810108b611049608d5a842f025c4548d3f00860784979827301424c043bc87750f5a07f410082171a4a111c07e88ca888f15241ed83c90032025c1c08d5b0bfe156c6bc42178a921e3c04b81e1169e026469a8b4b04e60f2400c80c301d60394220868105924bfc1c082e105c6356c1ad84470aa21d74424810f042e1e2a454d2f3012e026469a83db079222a46a882871a4a05bc98092ed1af24bc42ff52ed812e026469a88a91aa20a1c692816f04e6030c97692f301421dd43c780eb088203943b988170ee23ec41e48019260635cc2258d5b07024c162a49000a6074c0404b80991a6a0f641e484dd0a22251c8f781c71aea40f4293841b1add4c0619688caa5ff232c97ec327128522a69798097013234d407a827302e20b6c97e8d79210246943b88005001e3ec43f2815102961bb43748493033235cc6be8d750a5222a297ec097013234d416d817125e609cc1e4801925e24bf437090170fca234402280411ab6349407e8380a5fb025c04c8d3502e24bc41ed83c90bfd4bc604b92f08fcb05c416d80a106461f943bb52fb82560392979c097013234d4124824d048a35446bc8d3f050e34940b7802b0032025c10592f18a9215e48bb8d5aa5db01040218d25050e34fa48dc2451235031608680c525cf0ed405552e582d205fc722501582d205dc6d0488f848a092470982871c39109602e9139013903d604c809725ca03d40b48d3481eb4b94212888f01ea0b3c04c816902fa05fc71b8e1d1c8a0fcc14390151c2614440218245209d4b96212888f01ea025c05e809311b110961678425023202ec09d4425884a4b9444780f5012e05a496f88c52556149c2958d731afa4bb447986eb25cd4bb644780f5012e405c46882db25cf354414392e71a7d4b9644780f525c94b9e12288caa5cb05a49724425911e03d407d83d90792026421284df1c8a05fc972c8e5118a072c46a44258132223c07a84251c3a09240be88ca884b026444780f525ca39140bf842511b14b9604c888f050e384c12280971a6a149c72381a511f5412e1228e86911f412c44752df82d2067446252ab833a067c6ba504b817604da447c273024e4b7c1678099111e368471b804107e605dc04d87710eea1dcc3be878f102e039400481392326391c825916d8a22106a80ac09907b20f2427186930e121c047258e4f0d76093480a8960911f05a4139812722da00ac00c888f252a026c04f8dc7008609346d98df10af2082a447c273024e4b7c8b682cf0ee23f5c6f687770f4e049c016802b00320f4409c811d111e067495552df8132025c6928d3522db0104061816f22da0392963c24d014121863458860a56340ac877484b909613da952c17f013d49c60278281040d498e2cf8ff68e0f1c1c33740c5818a04340a6525789c6137c1ee87070df21154844524f87fa4b9a91fc1ad019a470a912c17b1f791e8603187a1110d399603b881d1cca21ac1de860aa40b01a487750f385b6174c87951c7a14212fa8ccc3d50069460e9278414a23b1f4c3da8226834301940d080aa93971a344e55117a4c6020a886c8090f0e47da855c0172155) (ReplayFast.packedGroup 6 0x14ba30dc2451d4911c607a89a505ee08b64de87cf14220d04396898f05760d5c3f787c91262287c322827b141219fc3a78a0c81eb26f40328471045a22e44c782bb12b20bec19d872d038e244c30d80f4845b00ac00c8065041e263c4ac86330e5a08b44898099012e09141268e17033a351a238c9f500ca263c4ac872d0396074c48988b9045b0aec17d833b0132025c871904509d211c408c897900fa04e40db893101ae0d4c4368215045a284207ad02721c603d45084647842a08a2322c2cb131e287c320c67904f51426399873d1422282435b86bf0caa0a7439244958d260a3a238d045112d08b63f787eb0f921ecc44a827d045a190433c85af0e5a1afc504439f8cf2291218cc02b0032082a12cc733042f1b0c38b40a7a2a20832014c0991c9a05a401480a70c6a3d0429286331ef1029e7ba80991c9a085c1cf800101421dc42e780971af61de43de800b2402029405390f11ec61abc16b831904b2340c014806501763d042928f790e020cc21cfc39f00863a3c032802b0032081a1cfc2591a06085c04c8e4d012e35ec05087710efa067405583f301763d0212cc21700ca24fc04c8e4d012e35ec01c80a10ee23f5c7b587750eda0174014851107b200ac00c83d11296142c0428f27040e3a3c0fc822522ee3dc41cd8efc842f01940158019042d00a6032802b003200a410bc245049a3a3c7ba820f0af215248bb8efc8053025c6bd82591a06017401c80991c9a067403280190052085c0508f630ee21ddc3be8fb10f4e465c05581d71be60ed409380ff029e063c83742598176025c6bd8f4107e6096480f809e863f0fcc162d11121d5085e04c8e4d091a4a9452b877708821e9c10b425980ca00ac00c8245040e3a3a10bc0991c9a025c6bd8065003200a40ce903903ae484c6f940f589d21902062c3ff233e440a032c09900ca40540628169111d0316014806502ca006407a8099202a040422092e508b605a404c80c483b33e9c10040c5a58238a2033c245049a3a32032c0f504b2229403281c711a9019604c81d9058a393c032824d0c66392a032c1d9042e0314032809f0ee21df47d8806685db026404b81b90a5223940e988d4858b096418f839f058a11c40cc82ed11a2019424a82db1d8112562468acb206e027a032c00f00060192238c25925be085a162c39f04b2085c96f81d904b20bb446880f5114a235417d82c4873f03d412c88a503b2085c17b839f202e234446a92df058b026404b81b909d20b1419d835703a61fac4728895204e190447b439f84b2085c96f831f04b203d41ec809900320f440148097033206e4465839f050e0404220904b091a0cd416b87cf069e053c0db8fb1107612f409185110a110e7e12c831f03b2235404c8097037213a447983350f9e0d3c47b81b705ea0d0436187170216048c2c0889b11c223744178870863f03d412c88a503b2085c1ed83d90792026404b88cb092a0c7c0ce88c50372191c77f824d008a4a547bb87750e1217fc3e084e50a9211041b8431f91960f641e48099012e19141cf84e311e64a540ce8771118a3f5c0dc82ed09fe409c468831f08e2235224ac2591196076410b80f507b20f2424a864b0c8a13940ce8699118a4114148464b91960f6c1e48099012e067446281b90c8e09141268e911eee1c24824464787b20f243809220892b00640149084873f1af47564067813202ac03383f307fe393c71b86271c9909660ec83db07920964124839f1d960cb4122824d1d223ddc2ff85490af245dc77f439f873e18cc10b863d048a09347468f3f050e4b0c6f88447a3ae205a1cfc24d0c663b1a12cc1d9042e03d41398099012e22ac12c82f7032a0e7c24a8943128e111c17f81b912ca14a43258952892b03d41768446873f0bdc04c8e4f0c8e06744a182ed11f5096610b839f04b202641938e1d05da067447d4259892a09621cfc39f04b1192e04c81950c8a1b8404f87790fce074c192464781320b6c727464584923b2c37e8643849a3b1a12cc0f504b222aa238c33b058a0d5c3f588950c8227cc511811108e11906364871688e31fb442287eb112a1fbc41786c70e2e09344f986ef0c8611c224ac1d901ea026404b88ab12ca251c4a182c506761b1c24a88fb0372409c27489690e2e186e44f87f106ad12564a380f5038e22aa239c1a51c8d111e45588fb038e251a1cfc099065a0e7a0ecc72d22a207640de901708e6111c4b0897d0466269a239c947133208cc4b744478e82254c4ba82331341076607a872d22a210a429a81d9202e136446641d98e5a10a429a89c7204e241422384d303b2270c0e388bc83b31cb4214853309fa409c3e784e90d3e24940ec873d205223020ecc1d9115e26644b789b51362243c1328345042a46845274447a05a23ba1cfc4d903290b8601c805d2382021211cc6991fe9076616482c3115d051e2a49176818b002c000806481830e7c7cc40a98d1a043a033d2e70299019605087750ee23ec43be87790f7a085c07a8099012e186c45588a3119602a498092fd12ca251c132833b0d8e0b140328fd7018a051c004806900ce067447d81b9058a06640a684950182409c27f896912a21a848d08472828f251c97e88a301ea22ac10b8099012e1d74061814711f602ac0dc83f307fe07641438e8f0c5639ea0ecc0991bba064c29380c183a6)) (q (ReplayFast.packedGroup 6 0x1eac5c88ba3016a0f342078b770e120cac2988ae514be29740e58a40974725a43d58b0915952e46194832716ee02d40d781590a122be61f48af895e709843dd8209050e0ca41938b4f16ee2c1415b8af315da2e26223927e960b01cc56e80b5035204640d98bb5160a2ea45b087290e2a04ac0bb8a2c96ef0f041e785fe969f31d461e8b890a4a2cce223841c8f77098402289690f760adc599816501361de43de8ae716412cce0398add0f5606a406880b5079a05723d5cbad0f562e42147c697051d288e511896895f745dc0be8bed127e3af257cc53309c52bbe5778b1695e305fc0bb8b7695d709848938b27056e0e5c5758af915f62bcc93e8af092bb25745d94b278d5a048c15b4a2394462c9c58b8c2f044a2f12593c04514462c5c61783bb18191426022850901361de43b987bd102e2c745904b0992d2011438486ff0a12026c3bc87730f7a205c93f8b2095970cc40aa833892d32ccc637888b17b5246e02d891e86470994131804512362b2c04d87790f7a1f9c4b4832317d925861328267008a2fb45db85d3048a258255fc19904d20994022891b1596026c3bc87710ee61ef47d8881702962afc4b4c3f1161249b44b48be4961325a45844ac5983e018c5994abf987a31845d981af1b9e31aa284c165158a05fc0d78c6118522f446318c5b0a1214c412285250e2a2afa572cae515892c865e28245131d2c761f88aef082e49b42928c6295df2c9c6e78b2095cf0fc48674ae582ca05fc0bb90ed16ed2b8e2ab893e95bb09a4132804502d2026c3b887731f62205c0a591b7033202d42078c6b24fe30b2565c17d02fe2f92562c17f02d22e923d5c26704c6011412285570f56263a307c3fb0c1d246e0228ebd187a30a4124896902fe44b23ddcaef15f2099c131891a8f571eec3d5820095472f9c53ec17d219d259602289651d79293e0228975149b01144ac88868fdf1fbc40a4a45816e1f5c5a54a23808a24fa191c2490645287e1438208943749fc5ce478d80961e320bac17521e528461298adc941b19749114a09808644ba3c1c16d0f0527d68bf90568a1340bc284410f8cf6043a4f9c3f320b9031612e80c482f30fec0bc49e387da492a4eac251246523be01d88ee8d630b0435843b9891a408a009c0130771271e01c8ac49387094c84049bd809a4a8a4dac04b223526c61ad913c819309a4064478984d21e224d3c04921e921e613188788c830b0432049a5809e3afa12cc34104b1139e1fc84e69343102496548b785824a221a3c34715cd21de2d988768ea31d4445b411b859e046a4ccc6931545254608e90348b2f17742cb49258d5a286a3ebc9250fae175c62783d70b96254438483e9008a0994133825d04821eec3de87c10ef24a540b291f109c91f5e4a8870907d201141ad826504ce17fc2a486350c3e313c1ff825d0ba609043dd87bd0f821de43c287d706e24a540578143088223344ae4925924a266431a8c2893330994133861f2586313c40b825d0ba61ee4120498f84ca099c4bec5d3047d25e628884e292eb30344b7c959083125a62e9894e92cb099413382490ba6258604e8fbb047d257649f8b9c92b3414c1b749538ef2174c843495197be0114124809d0ef21ef44a785d30c3e313a4a7c26504ce092411f494b849241da4a3c119037d250e38488cc927f0dbc498d05324fd24960bf835b123e017449280bb163924969548773102e1c5c611491f84d2099c022925d2529244e027820a91f7011413482632536112c47d490f80a64062482c04522de4a6a47dc18521361dd247bcaaf14fa4a52479c35b206523be134826325f523ae0c5907a91cb0e7486f48e1874a2b8a46ec49f23d1235603192d691a30fb454748cd8942063427248cb8a2e121c95948c5a06243ea460c2d30d7522f69258903254922e68b1921682cf059c81e48af880e0f72455c3e909bd03be07780348f170fbc3c548a98c9e424a452c487097d222e0f085571f511bc63b3888b0de1228e1ee889f86ca422244dc16723dd225e02d908c912b0ed420b47938a4200fc225812b02f641643b7879301cd223e0b3919490971a2c35b44c586c2114c262909690770e8c2ba8acc8fdf0d7424383f50fa91fb628187268fd70e6c93247df80aa43523e7c3e7074615b41be47b3897a0fbc7f08a4c8f2f0f9c894479580a20e741bd478d9fa60dba3c5c51b082d1c6e0d283fd0a2e121c425471787e6492a364c3fd01551af624391d28d63190480791f88d5f03340ad464f86c601ec87f464b8b060f9c2bf4645823a04e2284c9fb066911c636386f0845b05f485e42278d3203ec8e8410f862a17a437740f58cea16dc16586b080cb24c407a8065143d03d608780190056082c4ac80f5012e08b46a5861f1d5209744bc410f844e28244ac89bd12f21cdc50887cf021d08b61268ea6844f03d48a8898f12b2025c49889bd12f20b0c50f830d067a08541168a0d0cfe09ec3e587c70f6a1fb4114822706ae16bc03e85090c5602f2116c0f50d0e1adc2e389d4821f08cc4d240f581ea269408789bd12b202647f98a0d062a08b407a89a50132043c1798655113a0a74015801904160a3a087c47101ea269419388eb05ee1cb43e78a11202e283436189bd068224c416183570fda211457289e30d321fac44a825909d218e431e810f14121d5c33986f1095e) (ReplayFast.packedGroup 6 0x4a347a04fc587820f3420790db1f8a13927fcc8eb1c61229628b88a49feb0b5c5784ff1831641e27e9cf6f0aae3a327e2c7010a6530b61398208892f123424b480f9bc20b7c6cf40cb819630b2064c0c9101d3ed60c286e720c1036e06d80829f5312443b34fa7a18a422a534c16914d23aa27ccc36703d200d27bfc17702d237840d78d9e9d9b174424887d49d7f12840b14ea982d246da752c68f0b090b563708ffc85030a0416a4e4f87e22a8a541c0451505291640b881922762912724c80111a1391e1f68fde9b43051440b496987de3e323ebc52508390b7e1fd8968818f05ac8db87d705be031c8d84d4b8256377267bd1751bb931d61ad880124161f52637c287121e00bc95d4c6b8b9a0fdc3ea4c638b9a0fdc3ec47918892110c7e2417b807e04ac89a844b02f61e42630c107005e243a62dc083024e4bda454c0531151202e405880e9063205c80341e390e220c40f14c43a54e1fea61ec16b185f0b6c3eb4a4580c60fb401f8817102a206452287f710021db455a836f151e451c0424c2d819a06ea614c925020e04041678ff0984707a42a348278856209c5214c1f8b9a17ba5fcd2f5020d036e06d87588b2b14dc8a2859490ef212442b887697db215443d86b4976b48ec3c5413382662ed25f3c48d256d1ac618886b097cb1ee49004bdf80064ad25edd24b1ec12f460268131019604025e2c2ab03752ede0c48160976b0a1495d4bb38a36417a5d6c44106d52c260278b08975306648454ba5805e081a5d1c1b5211522a604b818b11d6033408381a9035a22a256ac40b15a92e764928034897b123425e4b95850e0cc25c8c00f01d512f60b684bc96c304640688710969f06d47ce4b4ba49643c440a4b1d894213922cec59d1fed2c26142820689ef067c24984f6960b03340c492ba95f712840af4af9894e1eea57bd1f507b92bce16b8336956f2adc3c5415989420562578c4a123892bbe0bb816902fe368a102c20523712bb600d914c95d709ac137820e95d30a141044ae59cfa297c7a44add8046058a56bc24919a52b5635586ad00ee0e5a548c3e9152217fa565c16502fa05dc85e8ecd20f236fa4a9c04502e20b6c4a980a0958b12342438caa957f0fc41f78f7c9563311c2258b74918b231489a4aa3808a2a66916841894cb1aac1cb4a5f83c246d252ec3e922b929660bf911e949f0fdc94c4a4587da29060318ad694470924665495992b21e2a4bac2451d0125a624987d492cb33c467b8961890e174c8e9495d825645d400480e49237018c87747d78926067c0a744bf912a12fa3d5c26b04da0cda3aec27104da0582309c3f11be5182628d85251efd16ae06681890b5517f606685ab80a60a1c08344cd8956452a191c36d20a61072130c3c507ae17fa101c8171b9d056604b88eb031648fa059c7d716962914317861f0c6a0564304863304ca080c1308549041202cc43782ab064625941f884cd21160d3c0d68353036a2e545da8ba904921c5455844cd8b561eaa191c35b17da2ecc0be81ad123e422c5624261808a2bea059c62f0c66291430f863502b21824104886f215609941b482030c26257437085fd0bea0c8c37a875d12ca0fc4059908b15460eb45278ad50b6e2a62059c3f104121a4c43790ab012e098405984cd12360acc85c44cd812e0d9c0f483dd0416128424d84cd00a62c140dd475d976612843ae495d948a187c31a81590c5e18248558613040618cc104886f008a2ddc05a8abf07d217fc1eb85d90eba25941f8891b053e079c105805305221a6454884dd02ca14443a1491b86d2169c3d588fb87620e4a3d5c36915460eb454f475d969e47145d9461390a60bbc5bb86db016a17fc1f48abe8c1301144b08969049225942fdc09d0a130fc4968421f803e00cc10341598c6618d430f862f148a01141ad86090a9217cc2fc85fb0a1215a43ae820312ba056419a81650312063448f8aef14ba016c20780b482b301142a4820312ba0b9c0ac420386b62b740b4891a82b315243ae8097008a0da40ac908b075a16941018add016a25741f583cb079a103c1758a4f12ea184c6178c43185a163c38a8ae8840709841ad8017004a016c0398075121e081c48f828102ee2bb415b41598a92025c02280b301622b744ae81a915960564140820307ba2bac10f83631f911d765a7828722ee059419c4509812e25a4511875d06c6102c8458add07ba1eac0ac85088c13182447d8209050e2d3c57990ab15ba02d457781b5069e297438483348c13182447d8a1b8502082247dc9690eba2b745208ae48f7703340b1475d84d2099c022835b0046016c058875d123e1dd440c816502d205fc04e8a1b0e2209145e84609812e0994022835b14be1eec1048287169e2bcc47d807503ce2b7405a820b15de007c19a85fd0bea1c247fc83dd15e22994242809b14b21824302915e95e7103c5bb870914b923ee1ad88fb02ca247c02d8add15de02d247dc261066a2c1438482b715ee23ec5764aef808a059404d8773102e286c0d7818d14b91eee4b487bb00ea2b74572c7ab0a1202d41e6840f16ee057c384818914b914264b487ab161206bc19a818d0a11297e579807515ba2904104828706520c9c5a78b77016a297c5ce8b8916c1297e0d7815915f229760228af101361dd43b9878f102e2c7457788ef16dd290656e826312d2)))) (q (q (q (ReplayFast.packedGroup 6 0x78c44680bb257122361268b9f20f6078e34e824d16fa02ec5d78045013a1dc4400877d0ef21ef4960888d0b5e173c0f18af3200e3c425d7c24d173f011484b4b7d8d3a02ec6b7824d008a02743b988170fae18e46be4b6f8c7234ba57ac18921d901be34e80bb21360934022806f212e34fa579c04520bd2b26135826f040d263e15b82e715e1257638b88ef92064aa234ed1810d3921fe1b7836d0a92110443f4897850e2bca34ec0610d3a33fa0f1c3f900d2139c97791f70342464c0f1487f80a60a1c0c78bf890b705fc0bb8c92901f05f40bf8cca80c3460403041ff844a07fa406c9110d761a2c27244d591d62bc48c38b1c80c3018405c84d48f7706bc3dd44d58d3a13546bb805d248237ba26ac24d101a1a740308045013a1dd43b692c1088222342a48a1f0ef21f9c30b862b0c7a203c02e8c5b04e63b1426a8f72901f36446aa8c1f1b2513560be84d4901b01bc34e8e8a8f6305fc0bb8db48d3b18ec030459d808a287c143890f0a9200bc1b792bb0ffe049c3b7917880c346042ce80611e791676030859d049a21fc67f459d80c2093405e859d008a02743b988170f16438c3b88fb10ef21ef4727887f1c8e22342a490ab092e3e740cc87b10d3a37046ff914d035e369234ec19900a62ba4575869d1daa3cbc632914d0ab24314729469d833206bc406914d175e1a7471a480d9d762fa434e47b19436287c5be8b7f1bb237fc34ec55923911676022809d0ee6205c3c590e30eea1f043b88fb10ef21ef4727887f1c8e22342a48f37201e422c0d781991cb2453476c8a1f092e38122acc0770b463fda25fc6ed097d109604e8773102e1dc43be83f3084a43940e492e88a9b014c1438a1f121e00bc0f4885b020d125e022817720aa45dc3ba85490eda1e3c616895c84ef44ac96141d5831a2bb43884179943e2bc422a845d0aca0bac3374061a07a33b481e80bd049a3f7c0bc81d52116018413b924100b6018c7ce8f1a84ef16bc022809d02f222342a487750eda1ddc7f087c10ee23ec413b87b11e7509de8458f1b1baa3c547ce8053143e225c75e8165159230bc2ce4061808a02f4126888d013a1dd43b68fdf207a05e42d781d521161e3c3bc87bd0ee215342ac92c100de0d6c30085cd109a1f54216827702ee04ac92088ef12ba0224005806300c20af411f8c1104521b2c4064277a5820d6c022809d0ee21734300884d0faa10b43ba87c10f1e1db43bc87bd111a15342ac854900de263c24b86bd1d9a09dc5b891b084ef0b7c35e8801143e3af42ce90990d4609da2cecff91e25125e0228f1500c6455c094808283ab02f481e824d1fbe05e44468549081e42ac05a4179808a027444685490b5e125c0bc8ebd0c4a0664022809d0eee3f843d387750f1e1db43bc87bd0ee24b04220888d0a9a1564037835b0b3a173c4a781d50d3a310461f8f4f1bce2b243d88f4911523c6a34ec801088201bc022835b1e762b2413b8c2b0d3a1a8c57a8b711152426460841798eea1e3c3b6877910d61dc4022835b143e286c31c90ab041209ac139913d1bd205e43128de682f32dcc6f085cf101e43140bc85891fed16760be809d0eea1e3c3b687711f621de43de85cf129e44bc7208b9f04ee38ea24bc199008a02743ba878f0eda1dc47d887790f7a22342a481af092e16748bf4497808a22342a492c1013a1dc47d887750eda1e3c0d781990ef21ef42a6855906b645bc0d784e9143e457485582091efe498c139895d16de2dc46cf8de7092e37528bfd15d22df3af40be916ea2af200484c86a322ad45be8978e36a2bb13a450f8a1b04123dfc1358273239225745b95157900217341fb8a4f18ea46aa7efc06f207a39ea3d8c0451fbd125e0318c6b2482125a13bc17d07f61af43ea8ecd091e21243b387b110421144095924112ba02240308277045145164008770a2771524526503da2761894022824d2079421e02d92411bad07560bb812b12ba421c0ea513b849a44ec3128045013a16bc2fd8e471e4d167603a859ca277093405e913b0c4a422c022809d0ee6205c3c587711f621de43de888d0a9217ec8a281991d92451c8a6c17d225d451e7b581af1c994516022809d0eea1e3c3b68a1f041209cc6f9913d82ee257289dc045049a17ec03786251d1d44be16d929d001e052a86acfb121aa02d2896ca1f0fee455a895c3f3102e205440c87730efa1db487590e5038245e226ac6e909a944a64009298a23f12b41ee5117890a058a888c961030e44aa3dbc7b714bd307e3748c1e85e30b2c1784fd5a0ee17347ea51038dce307a87fc1990da13f562ad8fd4a1f71a5c8e84b2d80e20e52595cb2d16560ada87ac6e70bd543ce02e9116a1c7223486dc55b0aa63a2a86ac19902950076017801d020d231664788c519dd42f65088f38a173126c28550b78b9a1ba40c19060a13701bc73d509787e62a62849d25320ed42363be9090a113093483b50878306038417c80830016469283dc04520f61ffc842c77b2103093404e507b808a4b3c6bb506f9e72112c6ee505f87fe417612e904b9e660272824c4cd02c5411e94b8418a07b17ec6814a11830e2842723c0451c8d3f7e1fa8fdea05b1dcc3fb88f6a05301dc1c8502782fe408e37390b6a03310a451e501789420634271500f9a263f947c54b05850e2c1258ec18b1639225e0118896a00f) (ReplayFast.packedGroup 6 0x10be77387fd0706180405b8cf5048a18bc1d68cf30aae163c55c8fc91575032677380c9085e490c6ee442f816e091446242dd894e06bc0ae40c99dce1ff48dc806323820324384806315221dac67b40c99d7a090c0f0806306ba2df40598a09138e254c8bb9033248610bc3bc87710aba15445b887bd1002439452782dd022603228e0d2411bc946e605b8cf5191e091491387750f8226d43178cf2877700f41dd51b5816e32e28d8c0cd176d1ff605c87fca3430b6c8725099891a05b481147fd8ffa42628cfc06307ee49221ddc2250775426605c8ee68b73163c11285550b724262043c063044a021c8774fdd859608a23fece7b0ab63f743fe82470c2e46328cbd1631bb146562a490e8a30f03348ff518186c20144831517f82e245728bcc169013645be3b988170f15457602192e2911b116c44651538b0e07ac8a98396a2af14f42f086550afd4536292841aa27b0fc454c80010ec144be4a081f912b543960f0897ca1c71e2c77b50c18492091472e50b9808601046d641d9830609e40ec80a0a137217c8c6507b849644ba82fd0c102952e0e5c38b83056d414e0278ac8908f1e7442384f88cbb19740f54e1f82de387a626c17f1899368e1248e609b3336640b881871b4540f60b481771b4d403e1228bd8952301143b987f701360dbc1b681651521401e0b4817f1c7123be47789e2a00305fc565460b90d6182a7fcc11903753f7e0fc8e8a8f6f1edc4da4fc58e12405a7dfc4ff08f91c1e0bb90008df31be43834b59849a2d62723c24d1c8d182629086089b3b05dc0b48d9c9eff05fc0be8d5297b70a1c5ed4e4182fe39027a4c17f02d232a2710c16502ee05fc6478cef173f0a1c384833890a7063c5cf4501819a02641f484a111d62bc41a788532386138c31985010a6537fe022824f15c6334a697ccef1362323a5edc05317b52e7e1ad8d2e937b37fc05d81b0829f052c0a7800f077a08fa0d8c1b1173e26f26ffc9bd036202f40f18af30c563dd26a2c16902fa38822a6c05d22e906c62a68dff137a35140d881e301763cfa0d8c0450361370e0bb817d1b853aee1f08ebb0a4e1dc43fa88f69bff15340f189bd1bfe34022a6c06702f216bc0f1854d22ee152450f8f488a9b0da40b2854d1db1393e0ce8fbf256937060be817f1da12fe60be8cd097b70dbc1b6854908822fe2223c17f1a1506ae0c7854c82f306ac72781791bde26c47af41ab9efe06ac72781790c6a2f6c2238f3c97b7011431a8de3212e4b0c40b8773013605945ed8dc0888f111c9614dc1849237027c0c36f06da2a462a4844115213dfe7278d768357393c0d54f7387da105a3d8c2450f613d4e12492449c9f18bc727407f83fa002403f80e49c6b092471a4f2f8492354a68fc2491a3d393e72780bb03c63cbc79f4f4f84923af27a4c1e31db13cbe0bc89bd03c601146a2809b0ee6205c97485250c723dda6a2c1771a893b661248ec69c9f078c6808179137a37fe02e92411a8935c61248cd09a8b078c6f8417982f235147278dff1ae202ec022861f212e2bcc7a94d719bfe05e46a28e4f0c6a3cf46b88cfe9dab14947944ebb8806149c85c4ea382e2329a73bcd050a3e33ea72cc3b5076e42c2729c1e112a5393e6bb8dff8c5e35126cfcb45168e19ba6c7c3f11b1935160bc8d45137a02ec5cfc1e3173e3cfa579c5d315e535160f18d451edd35c602284249a8b18ec4de817903c634040f18045084a3cfa2cec1e31a01130e37584c282f309242ce863502f116762fe8179017605e431a8d4503c634546c781e30b3a0b848bb81f70a92287c751459d83c605942ce8dfe9a8b18ec0bc4c4d82d239424dec1e31af106ae0f18f6e82f302f40bc81ab1d8a26f46268f3c9a5f40cc8bb84410a923192626c95d189a063c7af4c4d97b625747af4bdb808a38142a4836f0f82206496149bd83c63d440f1895d1f02063c1b4854d1bfd06ae0f181ab131f18bc76341ab8c5e06aa270c329020d06ae0f18045035605940c7809b0ee6205c79f83f317b506ae02681e3035630dc61d82451d060a1c50f890f134a15240179177137a03fc0b4817f026238fc4c78f468357078c02283f3035613848bb809b0a921dcc50f88170e2e2d5e1228e9689c3078c022817f048a3a5c50f854906de414c5ed41ab808a06ac0b481b1987e026a0d5c3f3009a078c270878b00ce0a1c564890f134a00bc7258f69189a26f447581ab0361138602681e3008a205c40a87f70efa0dbc1b685490882287c5e88b57019a23ac578810703320b9c19480ab241a06fc270850109fe2d6402d83a107212d661228e7696af091470b45fd83c63b1a0bcc0bd008a05e46b88d5516aa2d5c1228d45050e287c48789a50a9200bc4ac91771b1205940b4817f137a4aec69b8d81026223ac0d8c1b1056d05e66a881e302f2367c2b7c56f143d05e60f1817922ee152450f8d2e82f32d6c5ac816502d205fc69c8d831a5e05e42fe4e47848a3a0a720c245197538ee0e281cf839e43ca71ac2451961381638483e91bb231941eb844112f20c8a6ffc2451d45376638483e90bfd36d61228e7c9b4b197c2304d9f8c5e34be1228d4698cb1c245484c41834a483261fc773185f205c9614baf8c7228447a5469da2a21aec344820c80df01bc05b869c96fb05f475e41e38d3a02dc0f1488d831e3f120f1c24d0d3a)) (q (ReplayFast.packedGroup 6 0x178c216801503e618bc74a4015807e018c1ae924b010a205c40a881903c21fdc00a88010eda09a446886a318e910b601f818f07d21c247c087f50f821f5440c848512f2105a108c1f1016e084447781f300c23a5a108c5d303e249f401f80d707ee0d7405b84af03e601846ab87730fee1f6404d8ab506de05a421686811c2e11447f888251d3a21443c5855f102a14dc72441f1807e49fc8968816822724c443f40c783ca174c1b4808707ee0d7405b811304220184063859124d602cc0f887710eea2f2488c4211810e0794089803f031e08443848a911006246c7c087ff0ef602743178974842300fc0318087016e01844628e82822702dc108811300c6126493590310911126603184890fea200448d856f1e891226143803f06de0db45ed85490882059462d90bb2529044e2e9803f00c6035c1fb835d0932243c50f81df0a920dbc3fa88010faa25843ac8a4f091212340898789245116461ae8c35187244e4935449980c23d1a108c2110c5e00fc43f87f51002246c79e421183c63cfa063c0c71cf9079624c81e5042223bc0f98c6b0492398a108c5d300c60fdc1ae8ebd1e9e05f44e3891f0ee21dd440087d50eda1f0454786a32416084473e41e5893202dc2c8927d11de018463582491da218bc7674085807e018c1ae924b102e205440c87f710021db455a836f11a2235404284490d4604b463a81e524e916460f685d300c6021c06b83f706ba02dc75e806102fa247c819929522ee1dc43ba868110021db43e0891b151e293c351859118ea323a24cc087095e290c24c81f31b4631aa24cd27d095e174c01f80d707ee0d7405b81ed00c2355c3b987f70fb2026c55a836f02d21a04216845110422094428855f0c9214dc24c8bb511a132de207805315d2082c85581e72395290e25785d3007e018c04380d707ee0d7475e817d123e40cc94a91770ee21dd434088010faa1db45478a4f085a020c3518591148604a44108fa92355323e8d68a4298d700fc04e87731aad30ae66d8be719412ace0638e6890a702dc0638cb6828f42ac6ec85c11fed021e4298087070602dc7298cf7191e05dc6358cd7075a078c67a8d2f028e18cc05b8cf30c0233e46158ebd06aa09245594c6b816e323c0bb838318d633bc86b91c1260a33d2635c0b719e646e467a80b720aa17341ae877118d61af42078cf098d717341ae8771100231ac35e90ef091a33c402d8ca523a706bc05a51b9816e174267bc0631ca6214c8dc8de3123620243b78cf6a3a315248e2c24d0bd947061d78fc4a28b246c8a2926aa373479c79e51a18c5e078c67a51398ee21dd488cc8010faa1db43e0920a9ca7214c729842e9f8b015c1f2837c9ca700e40318853248618bc6f2824d013a1dd43b68cf69bb3286c86281d49b6b129c0d79236985737642ec82090b4a21bc54f4b7d8e122a425b8c62f1be12b9640b88190ee61fdc3b690eb156a037c46a4add87ca41b402b92f90a9215ac2f590c324ed214e4298a809573148473745d187061742540c0b712cb2e24648480b8cf6202a46ec81724fd214e921927d1bde00e4921862f1be2211e12685fa8ba30ebc084455d80960fdc2e841f391de012c1ae80632486355c3b987f7013a446455a836f0ed21db42ae81f3100220643ac8a4f0f16044c8d5460387d23f12043c087016e180c65c47bb8a922a02301d2431b65021e30187bb010d1ff624e88dc8f77091401e86cb87ee2a6212bc19f1136124c42341ef8dc22332043c60303de00f46a580870d960d7479c8f3f24d6173412887790ee231ac3de86bd090a123479d8e37081e06bc12b41ef8c0600f46a5808703de1b2e3178f3c83df1b2c6a5803d00c60d7479f8ddd04a202740bb87710eea31ac3b6878f090a02040f780bf001e030c71b818d02c20b5c8d246cb9a9600f40318ebd16fa093c89c80a08ca318cc29a4603885e0fdc02185d1848a2a622a8d24b19f513e62b68378885f02dc676425783c24a7416b8add0169032612191a0818f3b9c3fe80c9018e10bc06b84f903e302cc03180d700960fdc1ae825724d605fc3b8877522ee40cc40088110eda1f042ae855108862a3c5278083010a1a8c0f8425781660846615806300960fdc1ae86011b6a174c0f092c1013a1de43b887750f7a20043ea87590eda1f0457290e5151e293c216811301060dbc12d82570d961644096855d042113e6031804b07ee0d7461a8c391e8e49ac0bf917720661dc43ba855d0aa2110c40088110eda1f045478a4f010602140f8cc752416180c09481f10ba21e443ac86510a2e1e240cf84f8885f012c05b8cef02fe10bc1fb835d0ba6091405087790ee21ef43ea90e5090a123416b91b1194910be05b8cef02fe3af48ae87790ee21ef412783f706ba18044b285d31ca643943ea8ca505ae12143dd40c781923b9c3fe8383016e10bc0638ab90c5e0eb438480630096214c1dd8a910ed625d404181cd15652ae6031804b118b0fdc1ae8e47013a174c0f087790ee21ef43ac87d521ca052416b8af11c7d031e25780d7118a3af425780d700c6012c1fb835d016605f4819929522ee1dc43ba855d0aa23ec4400876d151e293c04180850d46031a462cebd00c6012c1ae8c3518722df48ae87710eea40cc8bb8fb110021db42ae8551149e020c04280c78856290c09481f1105246ac3ac80c70f11) (ReplayFast.packedGroup 6 0x13922c8c12b02ee41543bb87a70b22164a2dec5410b4d1646288908b00c214042c8849b0c02178c095817720aa1dd43c7876d07ca00ec0d780e70882137426f81910e0218fa2c8c601025605dc82a87770f4e1dd43c7876d0ef2185c03b840b15aa00ec07384410b220e5c33085930b9a144479e89d515ba39ea2c9cba903ad1646205908b0bc6180404b812308fa1994334843b0bc24a2a280c0b719da14046ee45638cca17822aec6970cdd140600a85011e21059e0cc81af02ce38c2284c199035e43c4718450180c20e6c09580b7026e093451b44898aea3f1211ec5171e71018605b823d00c2111e01c8846847b078c66c41f19cfa1af473f4061816e0184676414780ee102c81483970b7a051a043c4631471018677380b700c101be06688eb031645ec83e406b807217ea00ac06b002a021c1fb8383016e01bc11e848903e21404284927f102e20543b9880121de000404d844707ce1f7c2bc8e408a13342468a817f24960f9c40b87df0ee615e404d8043197d14061fb913d117a3422244c35d070649fc40b87731f8e318c242824b049a44f49528d088497173482b845b21d20f942a4918d0bd6094c370811324c908f61fb80b7047a0b8c3178d0b088e492c40b87730496026c0218cc103e635c2171d27f04b7205c3b9824d04970274952809f0086203c0f98cba847b415c2e290e88227063c272406f802a10ba035c11300de005404380b700d608f466f8cdb24fe05fc40b88150ee62004941423d87ee23bc0228d0915c649fc65d90cf102e059411e880e80d70e0c05b8113075a01bc00a808707ee0d743008b1b162e33bc4298cd719e605fc02980450b1e05242e98abb14ee092475e8189194a12348ac87d51026200c3fa87a321de459c557836f001201ac2a58ea902a20b8c3c8411380de005404383f7016e10bc089824b1966336c021927a84970054037842f016e23bc0f1862f1a15044e1fb80b70226336c0bf924b102e1dcc04f824d19c215bc1248cc482270fdc05b88ef03c6342c2b78a2320a218e473b40858a922eb2037c015016e0214037824b04b632cc122811284b70fdc300811303c6011412d8a4d219e15240b2817d1c0a333c6ff8cb084b7345466085571499092e043805303da0e0c05b806f075a021400a86010292092c5888b0d19be163c443881510022a8456d8ac321de0854161833d00d64472125c6010706021c0298149002a02dc0f1824b04b6122424cc18f173d12261fb8ccf0b1e2764867816502d2140464f425b87ee29f2125c04507ee1064867881702ca2fe411ec7f717b5044e1fb8aa3227a337a037c087002a0214317806f016e3384089855d1981044e05b8ce1008a08f4124811319a108f605b8ce1008a1b2a037c3f7047a02dc125806f04a232ca125c06f1532010c659423d870602dc0f6823d05ee0a1c50f83ab049a16bc55485c310f22af211ec0b7047a078c662423d849605f4284809e810b005404383830c0202dc4298cd700a602141d68cf303c6163c67a81491576092475e818f1c4229da0a4cfc90b0e082a042c0b72341005604383f7010a0054936927d047a05247af423d8c5e0fdc042803924da0054043823d04b607cc7b08e8705b309442fd425b80723d8416c8ec0847b021401c8087002a0154031845b21d215d412d823d24fe205c40c87730eda43ac04e808302d20944093907d1c9508f687485750c022f345e7823c84b700e412d927f102e1dcc875809d02fa0944763425b9d1a0b647304015810a005412d927d1df11146122922e84b7021400a862f04b510ce0b48e2a85b3094c2fd425b8072211c77d422380a60a1c63042118c16201a0f8c383240d05261c180b7240d021600a8063010e0fdc1ae80b7012e174c0a48085156600e40f8862f0422088c12d824507763d1404e817f0ef21dc450487bd0faa02fc8728485091a0b5c5db8e3c84b73a048a28e7c8447063c38487ab03c908465e583bb186507c606b8ebd1e9e07c20f2c3e706c2063c384905708b643a42fb83cd09c902161c181ed010a3af42b781e50af20f9c3ef41e59dda246c40188090ee61dbc9358211031e3ba20a4c5d3002a018c04383f706ba18040f282231566391c0a48e83186e30ec1dd8f51047a3d1c935817f0ef21dc450487bd0faa02fc8728485091a0b5c5db8e3e829300e42e9806307ee0d7484087790ee2185c3de87d5090a096c0a4817f091a018c1ae8e7b21ca282416b80bf176e38da0a4c4851cfa0784872875905ae02fc0a48bb71c71096e0c7845b21d20f948b9423d812e063c22d90e907ca158c2b8888d218648649454223816e088c11e8eef1e8e07cc9358f510ee2200448d423d8072174c1fb835d21021dc440087d5123608f40f98f3c847b3ba44b0848d1dd63b5c713422380720e0c1119081018e3bba111c18f0eea1db4108c039050e014c0318083024e3e8c48741f38aea287a0f2c0871d7a079406b824903e3271c3bc87bd164209244e387750eda1dc440087790f7a00e403183f706ba021452783891f86020c0f08a5f21ca1a942c9822302521d6412d82db08661d6a0f2cebd03da0212063d05721d215d41d740858ba6018c1fb80390492271c3bc87710eea1ef4400876d129e246c54780830d46164c09488a104b60b6411e401583ca174c04383f706ba031c93e81f10422))) (q (q (ReplayFast.packedGroup 6 0x2dc12d816d0496339c0bf90652496331c40b88151dae1dcc65185930135092e1f880b70936106442f824a82db096c1f880b724da05b478f42d984a24a147d5918c84b702dc12d83f124da078c76f8ff11c4a05a48694147802207c400680150b9a02dc0a38b13162a33a43c588170ee63f1c9428cb505b20b7c673817f0b224ab216fd0e920da15ac861824a85b302dc0a3825b83c633520a3c3f1016e49b401c814702da1404795416d80720fc42e6845b21d20f942a4841905b2205c3b98fc721d617ac0b486e1163a031c707414783c600e42808ee0802300440a3807706c607c40068601016e025c0b6805520c6096c16f8551102e20543b9928507663d2404d809f000e094c1718be719960dcc65d43b380aa01dc1b180b7012e033476b81af15f200d4407859e85c70d8c04b807700aa418c05b8c9d06e6327a16fc25b06c6025c03b805520c613a41f8860124da00e420c82d9102e1dcc875816502d22b2c83c83731c29096e1f890e90a92106440b8fc70f1105b605b844704b60d7c0f18ca102da336a12dc0b71fe2078c93f8ca1102e05a43b985628023051c006801103e101be03b840b06c6025c171406b844a0222008c0b704b601ac28488170ee600440378f490ac501be30080b70a12205c3b9805500ee102c1b18097019a00d42c383970766158a008c6010a12205c7e3881500aa173422d90e905be01bc2a4918d04a6333464f8169002101ae12d80b7007201ac5d984448767059402a80b70b7501ae300805507e2116c16f806f083201ac40b82530ee643ac0b48e1c84b7180405b844724fe205c3b9928504b6014c03b840b06c6025c1d882e3a05243845ce425b83c632ca0a3c1f1001a096c0a3416d87e217345d4816d1695096e1cd9057016e096c1d982e309d20fc493687d5102e1dcc875928502d22b2c0f98e148fab0fc4936914d0f2318e47b2425b8736415c05b879104b61f523c8c40b073640a482b8055016e2ecc56988170ee643ac0b285bb9852422c22b8a78828f07c40a3800c86bf06bc8454147816e051c1af85bb0aa2205c40a87730f223b5c8408807000e30aa3c8c80f0fe915461f885508b770d7c05b8ff124fe205c3b992850f22201c58785bb1965201e94a87ff82d2329a3c8c7f502fa05a464f435f87e249b40f18ef506be3b5c0f1927f102e1dcc875928502d22e5c2dd8e0c86bf078c1f8926d1dea3fc493f88170ee643ac0be81691c31051e05b87910faa205c40a87730ffe051c4039080828f1f5440b8773250a205403b8363016e025c1af8007006e011495b906319ba32cc249814719410d7e1af87d4900f001c02292b719ba121c66d47ff8f221f5440b8773016e1fd40be8cc88feb4a5404f825319891f5605b85088f23078c3b7c03906be438a217c549221e13720f8c1f1002a3c420f8c1f1085d1b963b892a886e701dc205890f21c2161c1cb840b15aa0d8c04b8475196e43dc25283730d9e0f7436d8b948d97116c87483e5031e126c8dd928b09ca14f437c42df80aa01dc2058363012e116c874818f18520e5c2c386ca80233ec416f8011236d1af606682eb176d16ee0c78ad5143e0a1c111856508aa13de37c8338828f2b5458285ab1fd2051a0f8c00d0b9a00e437280550f2207c427b85bb0ffe3af435e8f3d13aa39ea35ec039200e026c3bc8617104916ee03b8363012e03340d7907915f200d40b2859f85ae077c8d244f780721e4401c83b3200e026c3bb8fe10ef2185c03b840b07360e4c02a84f703e618e42dd859f06fe11043b786bd04a2440c79c476f9e96498472146bd9c2239f424690228b3f3d0c2918f3889ef1af475e43b380ee102c1cd83930b32167c1b1809700aa418c56a80cd006a07ac2ba8cb683e3003401c86e50f22015403b840b06c6173430080970a5e08f43fa8807200e1dbc04d89d50ef21dc430b8fb10faa07c41cb8587006a02fc4878e11236e39fa0f8c811047a173423688471c2207c473f83b309ed211e2e68825850e47441044807807202dc8408077081618041b18097019a00d42c383970b9a1dc479e89d5100e05fc79c4807847a14bc2e687ff1d7a062461488e71fd22c140f847ff807242f23fac00d00721b943c8840b073640a4492836300ee015404b803508160e6c1c985990b3e1fd475e817d013601dc205839b0726167c2cc836300aa025c01a87f51d7a1de430b86bd8d7a2eba3fac1f303d51f5675e819504a629523c8c791210a219a3c8d0e90a921e262e691c48edf38f47a68169092629a41fd809b0022457a372c1e31dcd1b2e89380350556032c84546bd84a6307a31fc3af06f514061af878a801b00342808a808b27001c5f340e581ca4a2a2c8c0070135158e126809e8a131e2c67e4501888e0032226c8170ee64222222cad306bf205c0eec7732101059e2b180d481cb11f4332925a80c329e4845400d9bba10bc28080610b9a005401d85911822303478b817720aa27543b88e730b263c4c508800d1e2a103c07280b500b64902072cfb102ce1422006d0550eee3f843d387750f1e1db43b88177007604ac2e68a590a2e1af44528445089a07741af800d00221b943b3808101ca1f14161827a8b2705dc05b9305238116462c8812b02ee164c84580b7026e06bc0c9824d144d164e82a87770f4e05dc0958593047b08f479d460ba246) (ReplayFast.packedGroup 6 0x47da0d8cbd722c231c20adc5d707d24a1a0a5c3e70ada0e6c1be407f801601fa09ac817102a1dcc3be89f2811b015c2dd4037826a023401b8b4c80cb00e454c4037806e0194829813f049a2f6209fc251201d029640b929f102900de15282a9006e04fc0db8169033a104c04f87710efa483403281b117ee052c60a4065806e06740b4831f163d00de01b806500d22e841f9815b02ca027c3b887730efa205c055919303320b7c92583b280cb11141268b2f20a6403a01bcba1006e056c0b280650ee21df4052824d163e00e421240a5965e017418f919303320292032c16520aa43ac04f8b01165e06241298b0a806f01943b8824b0132056c0b2809b006e010c17190531781092e5d8928520a62e4a032c3f30efa0194125825b015606641dc425b84b60ee65d082df84da09c475f425b80e20a94154826d036e02640ad8af105c646040c6804f17ee2f8462582530002002c5ba8be1179a156c0ec424b80ca1df41f9826d04e22e6404c84a102c60664055805b230226f45f840658efa0fcc136827100ca02ac8c981990496066405283b307e62e84038819904da09c404c816323020b7c24284a7077217945bd40a584da09c45d8809118cd019612d8c4b0002016c0058fe7054a0aa41368065230202640db824d2402029447f406587e601945cb8bfd01320b7c55c8b6880cb09bc13585fb00ca156c3048019013208345c9460985c6013c5e6406580ca0b7c304815b02ca026c3ba87c115620dc2304cba7120a2d8a2fdc66b0cb6414c2c2425b80b62e6460e80992302078c5f8424b9732024460d4157902a2b4a046c13502ae02345a6414b80e246041ce8908811b096c15282a9027e06dc2cf9053033a0fcc0b4826d04961dc43be8fb1015e02ac00488ff029608cc47e808d1519092e82a809b013e010c1248b651772063c125459f882602f212dcb4d07e6096c0008003006e0114021878317fa16ec5e9425b87e605a404d87710efa3ec47278c4682af04d412d85fb02ae2e8482a8773102e0664136827102c6129c2cf8b511b9e2d4a2cfc3f3034a2ae462e415784b6055c5d0815b854a0aa4136827102b6486c3ae4157a0aa1dcc40b80d704da09c40c9819702ae058c253861f0dfe0fcc31986090835055e04c90550ee6205c3b8877d054a0aa40df81570b3e175c2069155188e26c45fb459f8b3e1bfe136826b16ba0fc48a68b5f0dfe0cc22fdc13504b609b41388ba10942058c0cc861f20aa1dc43be8b4d0b3f0fcc057825d18a113e61248af284b709b427c825b15e22e8212dc3e904da09c459b8b6307e6026412d84a102ca06340b18b670332092404f87710efa48340578b6d04ba43745c544f9888a13e42cf8afd166e2cec5a8809905be2d141f6924b102e1dcc952824520a62cf22cfcc4707e61c5c0bf8817102a1dcc3be809b000200dc0219193015606641dc85bb0b3e2d922ddc26f04d615e4107459f84da2e4c57c8bd489f313e4022895d1646414c5e98245212d13e633586670cb619b457e8b3716762d44026809911de0b8c6cf4445882610b603e80bc877309b41388199033a06945cb809118010ece1368271174e024462e4135816e0ecc09a8b1e86ef0f9c1cd84f8826b02dc154829b06c2025c1378271077201dc01a8055026a015c2cf8bcd085a09ac112844506ee28ca222c2250889167e0958b74888b28c451a81fb145d10b61dc8077082631243f98c51002218bc62543b9816e2c7c1b0809707720154831805b182a0fb402a826b04e200e4936842d020a041c0938165228510b622d8c46877330541dc924316e90ece1d980b7085a167c2dd85fb0f12078c2228b2e8bf709b41388b6d183626c460c849b033617ea3c4c2a7054a0a6c15481e3248623bc5bd8b8316f20fa424d87888b772c3c5b4924317e1167e5fb80b706c6025c137827100ee00d402c80b7163e125c5ba442d87662fdc136859f15e210b425780b70bf62ca460d85bb175517ee05b84af03c617ec1f4835b093611143c48b9902d243ac81987730882205c20e83e90a22149426e86fd18411e262578413002a0fb46ab87730fee29148b688f6888b104c30f84448bf730745978bb10b7705a48df8d56885b09b42cf8af1012e0a9413782a904e20d8c03b803500a6078c1dc842d211606ec24d85bb17b2222c3128c6c8b770fa486e442d98a20ee41368af1054a0aa421681bb211510b61b1809704de09c403b803500a600dc2058c4b09360fc41ad809707d20f742e585fb085a09141248bb88b3f2fdc6238593a55216463b9883087670ecc15282a909d206ec04b841304de09c45d085510b2211148bc836300ee00dc01a45918a360fbc05b908b16260d7430f841b1b422cba2a8c16922de43aa238c24520a1111605b8b35002a2c4a1d9c3b3188e373c40b883d0ee60fbc05b844508e22cbc95492a514b22c3c12284410f2e2c1a238c773090e48240039080888b0ecc62383ef24d90ee605b8b1e876702dc136827115e2128412d816303322dd40b2851b0082026c3bb87a703ae04ac58f437380821d0a171c26f04e20d8c88442df86c609bc138804d221102462538162811b02340489062859f19fc238425b89421d72125c7090f5507c602282490142254c3b8800f1f620ee20b6c101059e041a0a3c2492221004600a800d03e200440a383f10b9a)) (q (ReplayFast.packedGroup 6 0x42443bf87810fee1db45a8836e83632bac5a681b1016e2c3c01b8ac9146618bc3308c31054a023447d83ad1f6e2c7a47dcb0f159228cc0d880b7054a0234575862f0cc2199e03b840b11f50a965648b0f006e28cc319862f054a199c5758725186219840d880b7165e2d345e38225152a2a5c3038a92963f2c3c01b8c0f0c6a307258cc03920d12c3e56481b100222d32564c0b903611fe62d98fde83630a9c05d81b0854f00dc61241b1806e2d340d88b4916320a9c5e385b9a2c23eb484842a7969a00dc0d88b4915e616e45fa41b183620a9c2dcc05715910a9e31a82a7055326f477d42a78c7631245a685cd054e1fe48498b40854f18d44de8b0e836318ec14d8aeb0cc2196c31e86b90c6a19ac2bf8b4d03620a9c2138a9e854f0a9c152829b055231b46018b2b1faa3a2a0d8c2a70c760a6c31a865b0cd615fc31e86b9054a2bac3308b4d055216e454f8b55165641dc3bc87bd036116e61cc8c4918962f3458f85b918292cbe58c8635165d2d462d992be969b2bac6284b4b8b1e27625a2c5cf20c92cf67d692d295d72cf43158aea967b18ac30f8a330c4a00dc61885cf13aa414c5e34aeb806e187c5198625167a30c40f180390b9e2fd404e89d50ef22f1c30b80570bda15245754b3d8c562c62555c50706a6048c393866509051d7e2bb8aaa86e301143af83709677093481e4b3782fe349a59ac6d71fa12a260bf81771b91208e43e86b48c9b220443e885110461584326844e950f46c435e914a9493067405243db87b64662523c1771b99236e1e483d909c913c62148534869b0f0c1ea85fe868b0f9c1c042e5868a0b9210bc4f1069a085a46cc8d911b600d225bca47096e2a22523ca87148e16c45244a878b6a16dc5434b2987ce43e2591c1e90cdd2c86654817119952c6e1e083c50a19054e7658ec30a323af208fc153023d2c5e05b87bf1abd2c560f3820a9497292c6cc81851c3d0bc610a82f084ff08547ee82cb0cee09fa484c3ff0b9a2422545cb2d072210242c346eb8dd63adc76346eb8dd61ba47814a4b8306366225bca8b0b66292a07cc4b9096e2782077c0f901dd2c4e443923b25dd2c463738ffe961b426c93f478d8aae08943c64b0b819627d237ec5330dfa2a42583c3fd0e35299e0348a6721dd2c067d9919295fb126c75d4ae39d5a0e9c6644adb849a48c2565c4d108c51b5636a872295870fa424d86fd0a86138c220816511e52af61ad896095770fc49254ab5a1ee29443378699041d21962909239249511ce95584731a6914fe4328ef883d714fc0f5466389fe476a256c6690cc612b20ffc03d03fd151601981eb0cd2198c2a2911e956719a432b846095630464240c50303750e364928035071a04942404aab86c248448d7471787e6211c38b48a3a41a49447b945f58dea17d438188a289cf00e486484e695530f9c3ca4aa380aa47a41be4aa180aa052a53ec16914f92a368568ff8950301148bc4157a56e055a53ecfd70ee22b6253bc0691489299e91d92c294c340fc7d7924e94bf110444747a58bf605cc3d246b18b6e07e43584a59853e0ac409d488d80a222320e2c1c5082d295640b8886948b464c928878a948701441ce8071012928e60bf81771b7d1e261f28788859f0c141674a35819a47aa251c4a3237523f609188fc946700dc61b4a31831e495a262c4cf0989289e04c91c28bef0d842fb40e787f6399201dc03b01cd288e4778d5681e3014c07843bf8ba60efc48d4a11819a47ac036422780a215d41bf8209044e416a38dcaab0e361dc49404a0982e60ffc0ce90f10ee249a400080030f0527ce05b8d30938f011491749b1873a01c42ba905b12f323945f583c1220d211e40b8847102925d612885cd0d91253e22d893180aa29ca48fc3a320ad2426126905c81a317e48ea407980f203441c881230e2123fe95e912291fb13fc89148f7a2a203fa468d02b25dd2316347900b0b0922be86d8fd2914b093477d466d855219b423e48a18942062c26f484394b205fc8f2884300021dec93446bd89561af2446c8e5073a01c450687f490f303344fa487782ee403482a478980a203340c5845b23ba138627088cc81b700ec06d43cf8bb60f3c03887950f1210d41c8485f894e02641b188ae90a73eb412048478f3a1df47274831a4aa4a2a412c01700f6449c1be4445888a204a407c1af0a19201e84f86ba8feb239488587948fab05cc875454387d2298210ec21d0a8616a23e1c19d241913860c780cd09c22bc23dfc0b702f11ac639e86b08f571a8c29b887680db118c066813301321efc3d587c3009e01b43ea80fb02620adc0f3820d006a1a5444f47d588c603343e19169160a118421b8a668f7f194c6d247ab8cda196c230451580a60a1c107415382a63d942898f4282a7145428c8f38823f3db479d851f1eb903ce08f815301e644523d1cbe50efd1e268f488e48dff093457946c98dce41a235dc36107ca4a1a304c57900ae082a2fdc1730135073e01c83f3063e44ac0e792e882430fb493640d5887a048406a45e580ba1b222ddc68b0d7511163d187bf216110960219096877347cc46840ab87e605143bf85cf049a420404f80050002001c05581410286441494e43b38ee60fcc1269081013e001c0b291fe828b1dcc840800702890b7e021825113aa0edc54c425b80ee102c1c9424ba4a2) (q (ReplayFast.packedGroup 6 0xc48fe4a2389ba03f4271416f82de40746e44a0d82fa28e24c7c44b1886269a4c0d06f1dcd222667188891dc925fe0bb8dee91fb2c0482a488187362a6a3a2c1e31981192636686870e8a1c32087c1f70bd219ec2db80f5110221f442888450abe192408748ed849a3792464c9810e7a25fa099cb09005e04ca456c0b90029203e253840f101d22566bc80b71a01133e09f83750d2a1f5423084cf240510de21b8460901319cc39d86b2900b19fc0fa827b24e6191a0aac15505e91ff60918fbe865705541a7832a8ff74b4404f47eba36602d206fc0e301be22b23f2c8c9119e07e447647d588461ece2e283a88f270f9c55144c38a46130a3c2c45508ba42ca38dc5cf13a91bfe02890be8dfb05f400646f7a1d22cac87b449f893e1b3c2724643850e007428a43d98dee1c143cb857908ae2c8c28a43cd87e6413a171c3e50f2a114c22c88e500e20e7402883cd07b2127c1c982e3141a19ba108c58f0422246a2a3c453093b430c57b43938d5a1aac1c743798ffa0982012c3e5093a127c86c837908b20f341eb90c30b32151c01283928c3b430c2299095251505be0b781851c8909f6071827c89c301541f2845b09c115c62e782470bd914168fe8ff2869b0d34244c6f70e0a227a062c245018910b62828a7887d71fec3e08fe11032225425d42ed894e057204ec513090e1eca006c3eb1d7a003466480b71aa22f8c5f0809d1d8a10b47568ae306c201448b58ec70c3a3b249468eb905da3b041f28a0320ae12241bd8571219a39842299285212a1dc43be9191188238747e58ec28c3b0fac75e800d199202dc04e8ec5085a3ab48b58ec71aa218362e683f3049a0974825800500022cf4900442d87d63af40068cc9016e02743df43eb885a3ab41f580b913790fae1f5861d1d910fae05c8d51085a0fac756442d885a18ac76480b91aa216e43068e6087d71bfc1f58ec68c1b20ec76280bb199218341cc8eb9123620243c390908c1b02ec6648acd0212152476385cd049a48d22b1c251159111ae2e689d487d70fac216c0bb19910fae05185b91cc210b4762883b07d510b68488781100a16e4730891b1d720a945878eac854b42443c2886b0ba609741ff82a50c190fae0bc8eac85db3af40068cc907d6354404e8ec511de0bb475643eb9d7a003405b8cc885db45ac7638ebd07f2056e0bf92670ac502766a8809d1d7201a43b08ec902b6187c763415b910e2d0440b819d0ee6387482a815a813b354404e8ead07e62a0c763804512ba3b0496188170ee62a4482a809b15b236f40b28e1d039f128406691fc813b35440068cc9073a027476481cf1d8e44dc730804305da3b0418fcabb120649a2176d0571b7a1f9482a41cf801a332404e8ec9073a35440e78ec120ae280c6de81d78a921c1a0e7c5cd07e62aec5048ab9102e38740adcdbd019a0eca04ec00d19920e74204908f0b4201c41c885af1aa22f8c5f0809d1d820f9482b8a030f2a36f434a8441086a010482a8177212a430c3b8877525163ec43c780991c3a064481f888f25be3b0c176850711fa3b2c35b846a813b0034664839d00e210241c8846d07e605fc38d8ec324962ae440b80a51b7a1dcc0cc819d24d2387400280cd094e058c30f82d7234a3b1a006c1cf1d5a01f420981d7001a027475c83af20ae450204ec09d0ee6205c93f8ec908121de430b81d7039e3ab41b08be317c2106420e92c307de14446a88ec3012e126c0ad808b05aa3b1a04ec09d07d6102420584191d9235448468814813b075c01c809d0136073c756831f1aa209de01c8276863f0c7c82a8dbc863f025c0b28be317c243a482b85f70c8500360e78ead03ae0c7c873839b082610b47858ec9001a263a18fc1cf1d5a075c1f2807d08263ae49218dbd0fd6415a0ebd26f07da3ae41f98d5107de3b0c1da8ec1039e3ab4845926b02fe14840cc81af0ee21ddc3bd8e1d032a3ec43d39059029a40e40eb8441017e36f40939066839f17f40e78d51012e01f4511831f1b7a04dc3c99055025605dc4538ec10ee61bf440b87d49447073c6a8809702ca43ac3b9881714461e2c75c8ec306c61f542c88ec08fab056c93f8ec8863f073c6a8809717c62f8418f8ec107d21bf42079079093638740b488f3088217d427246fd87d2104c76185510f16387440b84a10dfa40b218fc1cf1aa21f549368e1d07de41e476141cf80ba49040e78e1d033a05a418f41cf9b7a257476088eb0332073a3eac5910fa92d069069251110d2cae0678b2a965f11d41cb4b2b80a6063c1438455020d2c7e1eb918b23992b0e2948ac2961f0e640844af380f6168c1c94415a1461052265c4110995045e08b813895d70e9c24444cb89a6132c26d808a9593010c8a490b4954f094483b44c588b213121a2c3e700aa0d14251875e953f0ec45634a9784c60cfc7e08a92952b19dc2158848952719fc188827a94671a2c460468d8d1a0b441494125824a4b32097c111025d23ee21a8aa686570cac90a466b8b5e05e2330c4d108c117961228af28aff09740218245209509c605d82a6833709b413884a7033509be7d985e483630174122913f1fb104fe0d882a70c6a09bc0f6813e84df0a9c31a863b0afe09bc745457f854e18ec14d865b0c7a1ae431586610c6a19ac213826f0afe2a7a137c66b0cb609bc13582070412015c2be42a5807e) (ReplayFast.packedGroup 6 0x13c4121811306c23bec37388e906c239b412185ef124245445bd44f182261cf4121836112c63bec37382471cd90d1e1b0811304861bac3708033003e082c5bc8b8284f713c43f282430e1e00cc19682f7068e0d8400f8207118a22944b189411242256c163867916f616dc13d87cb127a1ed432344f1868e13c2431c9670226287439b8a2506ce00cc00f83650416081c34b900313561f7611982fa89e3044c5b384f114011a0e34584608bdf0d9c1b086890b090d1e1a38967048623a21a3c7e504860d8438786870e161b4c19688c1172e25ac1a388a512b50d1e1968361068e22944a04347865a00cc00f8687172e083c17b836105761a0c5c588e9128a24845bd8e6d04f6173c3e285ef0fba218c1a38fe1255d2e5e1b38361043e16124b5c68704861c2c36688f592d623a61b088a491831a1c121870b0d9a044c1b08739114a25aa3f2c2430226235c5cb8b9d11e21f9439f873911ea23e434386cd0e151f965ce88f10fca454446747e591d22e744788b970486007c01882730fca229c07f88c111ea1c3c3438b9f8e161b4c19748c184e62e744788b9711ae090c089836706c20d9437087330dd623e41998efb20061b9c3458dc901c2237a3f2cb9d11e22e5c121811306c200cc00f8751118223d43448efb0dce08343f28e6c973b2e5c46b81130e8213c44744b9791ae044c1e9836706c20d9401383cb00622e545cb88f10e821cdc47488f90d521d24366813f016a057446386f9113e3e7c34988d3119e0be470c819d1a992e5e46b8b950486044c1b383650d4e2e5c474873911f22e6609f86f90c912e5e46b8b950ea2229c26888df0062007c080836122a2233c0708dc6972b044c1e983c306c2007c1b2803111ea139439e88f1146645443458a4697271a442334b6996d21be25c7c50313f52d2e1b3836316952e2e1b08efa97070d9c1b08033003e04f42be8289040d291e07f8466919b0d846018c05148e05a40bf8e2d1e021af4466845d113d0a5e3488468845f050470c422b845e0a5c1154b7ba25e07d40fb899096f317142e1888896eb010c8274b6d96da289439c8a0096db1cfc3998a0496cf1cfc3a08a1c96bb2d7450e874114011986348866096cb28843998a1c96c7044c4e489c50e5e1cec4e6921d13752d7e39d89ba96bb1cf439f89fc96a722fc39e88b0969718542d24a9392721ccc49d447b89fa11ea4e0c6a912e31b3444f46b9938a16c44df458385762a4a18dc42707510bee46489708487160c12185f906c618bc1b3861f0b4a27040898361084a2d2435c8eb105f62d2c18d89490e7a259a18dc36706ca0c6c4d589c9061a1cdc4ca8b5314490c6e1b3836506360c543978985133627345a9c69720052d2e5a589628d732d4c35c85b516952d265a489389697287418a89c48d730d841b18eab0b1e3ad22c1c2430bf20d8c31783670c3e16940898b0f084b0d9c1b08033003e4a4c3448582848718bc4e0836306ce187c2d28243084a0d84019801f041643044af424386c200cc00f83631d623c3477188ad0d72082c49e82431d15109631786350c3e270421280331613007c105442586c21094860895a884b0d841b185b3084a02dc1d689288d733c3412e8d5e8cb70a6c32d86b8938318bc0898361161230144e0861f180d27061b0836317e61aa435386ab0b1e285450c873713812c263178b09169510961b0836316ba163c7338edb084a35625aec3611de2358c2128e70961f2c3c50b4b55848a0f325a5c3d5078604fc24485ff06c20d9c2c186890d2e0d8c30f85a50c6a0ea45a54b5392c6257c2da892096a30d847768e8b162e109612284249697253449489db130e27642da81f51d152c26317813f091218d4019801f25262c225a4c9270e7a24d2587ca150e7a2702584c36306c22c241d489dc96130d8c1b08b090752276a584c11306c20d8c39e83a9135d22264d789db0e7a2772282c98d0e72265a089c361161e044c5848f0f06c61414765817d111114161b08b09161e3c3c08983630a0a222644486351de52c3e5848f770c5e2d2c5878b0916922d447c881790c3e00547c94b5186c6044c5848b4906ce2d4430f85a513b2163c7ad8a411a352d467ac8d1914830fb4520841896972c3c1b18b0916920d9c31586350b4a3e545a58f90961f0d841b18113084e0eb2584c36103c63bfa568c1a5231d044e1b18f290176044a53cc2db029d044e1b08eff02263b2c0be8f4314630fb486741139e8600dc1ea83d3078600b41e58ad1161201144778b0f18b2044c51884410a2229e41b64b0f9e862c244778f6495a30d8477f8f4311de01141f6803707a60f0c1b38365208e433c220816502ee37f45c78b50919b0f0c1b383650df22332089c3d307860d9c1b28f6518b2315c37c81128a0b0d846058c09078605fc0b481770a0a3c1c7178dd3113e2c3c22e88cc8a0b0d841ea83c3079605940b48ad11c5d0c761e9803111ae0c7428289c88a9b134c07b846286131db42a642fb86120bec17f89668613252418489c886032d4c4a4830113092d4e17d82f912812d4637c84e4969b0fe48674b4986c63ca259ec69908cd2c8e1b1836107512c3e1b3836106ca302460586f896130d8477f430b91ae266c18589c88ebf0f9c3af423d976608f257bc81515c71df4551c25d25892a6e0c1915c94f31f0440c8f729473)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c181428b822609ec4e289cd0e5e153c4e4427b8226029c107822f06c219e41988737135a0bf409f827b1d5a0d9c1b083650df24b6c3558c05142616c450c427b8a9e0c741aa420f814e0594121811306c2007c018828b089e09ec33c86d305124b64083835513ce264c071830f041e0cb46dc427b82260a2c22780a702ca090c1b0801f006227144e6872f13921b4c14492d9130a041c4d9830301c6404432689bf04f62522227c44f10d10a2e089836706ca400c14584df16ba27145af89c889bf029c0b2824307a60f0c1b0801f00620a24348810709be2a22145c0a702ca1a347d0422f814e05940898561045e27144e4872f0e7627344dd868d1f42029c0b28561045e272408989c50e5e273412183611df61ba4373873b13761a340a0890716c6140c31185328283266c0b283d307860d841b281411c3238ac19984e5038221d4458422f814e0594089856116ba19e43468fa1051615840538165066608ba145c0a702ca044c2b08b5d0cf21a34324828b066a08be0538165022615845ae86790d1a08bc312921c845f0d8434d873d135208bc48c469b86c226ac117891c85170d9c1b28f9f0516400a346c3d3006205845c7815c8cf32d9439e8737144919260b283d307860d841b2816f0bdf2cf427245618b5e0cc414b854f8486044c1b0854f114a1cdc4a4454f84d61a4c4e088f4852f029c0b28113003e00c414b81070d220c74268854f089e1aa4366813f113d153e1b089bb0e6a2fdc5fd897113990c760538165003e00c4083869106c20d942304297814e090c1b0836506aa2614160867906061c3c17b88b710fa1f1c13e829713650c0e08980a7027e05941b0854f139a1cd44dd84d11366038c1968db906060c744cd454f8d9a1aa40b283d307860d9c1b0836500621be444f86911366137c07187491b7205741818f9f13350d56089836106ca1cdc5c9835506c22a24053453986c205ba1aac0a702ca044c1e983c306c2137c29c854f06aa36e22a7c16507a60d8401885050e9205747cf854f045e260c071899e845f0bf4117454f9202038c486453986ce0d9419685050d5204fc37c450593d6038c4cb432d86ce0d841b28b6b16d10a2634986d306521c32107c9e70486029c0b283610066007c018870b20221a4c5058993020e038c107896304f707ec6d640c381c63722053c0c3043e030c019801f014e1a5c10540a78486044c05387e504f60a2419680c306ce0d94431873d16ca258c80187dd1351029e06182430066007c053834786ce0d8434485c30af9030e13d87e501860d1c3cc818f0d190d1e061828904f61f94121811306c20cc439e832d114a259a196c11309b20cb41a3433184860cc21a3c6932036113a198c361114a258a061c24306c20d1c06185051df60cc450e85e912c50cc606183470a9214143f2827b02260a245ae84d30d360d9c1b2873d0e6e2654512900313560be419883611cba07e449c450582260a2406187e504f6136422786a9068e0d9c1b2813f0df214143a089930a7207e41ac453986c20d5472e4505827e044c22786a90d9a227c338898d13fa25dc49781f90b6e0bc2227c44f140a1cdc4fe444f8e821ce45104359925e1d0449a40c3851209ec3f282430226030c26c8359089e192449787391275113e353827b06ce0d9437c829b12210d6606187e504f613641a385490512090c089836106b22dec5de43598d0e1a9c1b3836106ca1be444f86490da614140fc8e5d05f2268c39c89ac81870d1c061899513ba24e413d81f906b2171c745435987a60f0c2d7884b11821372061c347051209ec3f2824302260f4c1e183610e7e113c77d85e90dd20d6426e898d018616bc425435984860d8477d83470bd208ae460894c818719ec1b0835906c607e47338e5d0b06063c0c687cb1b5a383485c88510f6a030c050856104561dc429c92ea889f0d1c33d828902261cfc13d84af0fca090c1b08efb0dc6248c4978a9304c6134c23d892b125a1a94215844f104220a43b387650a9e160a1a3c28904f61f941218113118a0d1c5a485ef141e1cfc4fb88c113ad23161b3836109b2231475289f70e82282a462c36706ca1a9c2f789f70e722e645094347851209ec25787e502260d1c50789910e7e1ccc33f89f71426134c23d89e513da10ac227882916f61d942c148c186c20d8c2e3864788460ea21a3c2890586090c0898361027a17bc2d78efb068e28744c986e9119220144b1434782260d84121813d051216bc39e89952042259a144c24302260d9c1b08289068e161409e868f16f10d1e49389bf1182272412183611df604fc144827b0fca0d9c1b28647068e1be45bd8bbe8c8f1f9413d88c11392136c4d9868109b226ec14484af118a26140fc893d138a16dc323493d86c20a2446089c90fca09ec26c89bb118a26140fc8e5d04861a1c38686d30602266a462c24302261a4c3cc870d138a1b3439a89cc9183090c1b088c0851300cc1448b08868f0cb41a389c891830d1c77d464d8066007c10646478c9a22da144c27b0fca090c089836706c20a2432384d90d1e1c344dd857d0d9a273439a85c31389191e121811313920d8477d86e91d590a263f2824302260d9c1b08647043e0a245bc857c8c8f0cb410f427b84f613c612188e912910d1e2f4894884f70d1c13d447b86ca0d8c23d4347868e) (ReplayFast.packedGroup 6 0x26ec06e88d706c613f45558f9b120e070445840f9818645444e2867302261cec4dd80dd07a60f0c34c84e5045d0376061811303ee27341b0836302de26cc444842308f626dc07c86550d2e03744df8907022a0ea406189c5022607dc4e685af16920b2c35a882b10f613a442a822b0e4503e64e2888908f626dc34f826b0d520d9c1b2889f20061b044cd826501f216bc5bc85c1137e2d24587853705962a54411416f86c20d9407e84d302dd0a5e16989af0b8e1afa145c985003e00c4458828b1366041425980e11bd50a2e0a089ae83ef07dc061811305161cbc4e2428b8186272213dc36106ca21d2121c0e11b6508ce4e981c3139d07de38980c302260a5c0e6c8c1135d030e08980c30e261ccc14b867911822772061c113018628940e68a1d03ee283c11985af0b622d2c58742338186289408981cd143a0b1c0fb8a0f0cea08cc5f6822a8467030c5128113039a2d7450e82c703ee283c23d89f10cea1a7c90e91ed123a26ac19f8265022a084c3e8422b8c02185417d8b0f043621ca0fbc1cd022622240e6811316ba0d841b187d4839b07d40e641c386c2007c1b2803114661a2c2dd81c305a2291a0e6c0c3039a171c4ee41cd818628940e68a1710de26545078033003e24e410687f8839b16fc5a541418b8e212a061c0c3028207340fb8233045623044ef422b88f62e3c90e80dd0d8223040fa86011252273c4eb89d1133a185433e842b04ca1eac4ec41f782261cfc0fb41cd81860504089873f039a07de5b6822b03ee07d44fb422b8b8e274a0fbc549125e00cc00f886f169608344c687f913f107360618141039a07d418a88c1045616bc2df81f712f624cc161880522a226420fbc67b0bd207da119c36106ca1a2c0e18b9508c107de494897313b20b0c10a81f70a6e20e2115c0c3039a05040fa88c11fd621bc115831513be24a44b9898716960b0c40285b313b108ae48a81c7117507d62e18424839b030c115814083870d841b284d30d050506089873d11e22d7433c81c3123207340a089a90db227ec1a884fd0e4a0bec4f78615022a2c3c10d89630cf21cf47f6832713260aec54b81f516910506089873d0282044a109c21302260d9c1b185ad161e086c17d41cd82260d9c1b186a30d4a2c3c4f786150b5a13f415587288387044c33c8b5d0e7a2e3c4d4814185f608cc4b140c382261cf406181410386073445f41c382ca044c0a08b5d0cf21a3439e80e3038624620a0c165003e00c40a08a3322a2041a0a0c165003e00c447b40e386a62ac206ec3530fd9030e06e824302261cf4061814101c6264a0a0c16502262d7433c868d0e7a0d841b28363039a0502121c16502262d7433c868d07a60f0c2728aee81f30d841b1864681bb03748a881650516030c18b81130e7e0d841b182430cb603e46df8df7066609ec32386a7014e044c1b3836516da400c34489f70aa60d346fc427b9fd6073445940f981f212e446089ce848703740b2828b0186090c25c85c7139d090e0b2828b1bd5037606e915102262d74071822f9112083e211853482df1a6423440e382ca0f4c1e1836106ca17ba06ec16502261cf41e983c306c20d941b180e309c61394145867913261a3406e814196a625444f784670d2a282c17d8b49067a1a9415d826303f208542c187c5200a042c08a891906a61202071c1130e7e0504061816f131a038c4f0416f9182273c071898682831cf41b0899301c6118c4f340df81be262406e88b481870d8423140a782260d8412180a702ca0504061816f045e09ec1458efb041e28943738dc908c61412107c11304f613c40538733041e090c0a08113018609ec2788347141e05bc4ca822f014e0d84019801f05a628cc4f4869d01c62a4c0fc8dac852f2db44e689c90e6226ea13dc22f02821a9c053816507a60d9c1b0836500621a1c13d813f113e1be4369816102ee36e40b88d9a84f70504343816f014e05941218b9f0e1d08be0b78141014e059400f8031045d030e0b78141014e059400f8031018608be0838a3301fd030e13d822f130a27240a080a702ca090c089836706c20d9414586eb0666400c34589b30972030a13dc141014e059412183d307861a1c36689c10e160a6c406422f8282029c0b2824307a60f0c1b0822f1466139413d80a702ca007c0b78031028208bc519810707860f4c2728361132a27a40718dc9096a28043468538845f08bc0538165028205bc00f803101fe0a2c121836104f709ec77d428b87a60f0c1b0836509ca1a2c233427b814e0c5c0b7816506c20ce475b422f814e083e0e688c282df45440a0c331028205bc107827b06aa09ac34989c0841f0504089873d02de08bc1b0836316ba2d2c587820f0b62283c3ea8888841f0504053820f13560bf41178361119a3ac20a0c16f0062029c0b283d3041e0584117824302260d9c1b08363138a266c34f8265051627241858efb169619cc37186e70e762c3c4dd8141120e2d8c1a98aab0a0618044db872705f6195410d857d137e1ae429b88731dc63c2442b846f10910a2e4e2816f027e27043478693137e0a5c2db892684f705bc053816506c2007c018854f020e1a445fb89c082df00c4053816507a6083c0b0811306c209ec4e289cd0e5e27241458303063a05ba181c27b051626144e28113139a1cbc4e4844f014e059400f803109a2)) (q (ReplayFast.packedGroup 6 0x12c21383a9004e18e406140319a0200b60958df0804f009c213804a804f1b841e983c306c200cc00f802d079600c41b1804b01ea009c06f8113089e0bf42e381f50282038c09f83ad10de083404980dd02de04140aa85f50912398c75e81c31b55038e13686d303b1038616085b70b66285206fc04b06c20d8c31c83a8804f012c07a802701be00c4071801f05ca0404349826b07a60d9c01983650ea623040708113021e082c14a829306520a8c0b086f915dd03861b383610615009e01380df89b21d4c29a40278096038c1b0801f00620d8c01380ff01be1b4c56588df119e235c453868503a60aec13d80e10f9a1d8c0e8807d038e04bc463866311c5037e1b08031003e03fc56580df004e1b4c32a832f043e0bfc1194027827e012c1b08363075603d40ec87530226043c013821700960f4c1e1801f005a0f2c018809301fe090c2fc816f065e087c06e8a4b177617d2121c031003e012c04980ff01ea07643a98113021e009c96c80df065e24dc119c033003e08340b780dd1b55009e1368217004e0f2c17a82f3055e0d3c24480b51379085e3a983d3006205740cc8511042e194c35580f507aa0f2c1b18619043e0bfc06e8bdd17862f2c4518015167d085e1e9875d06ce0d9411983d3147107663538687113d05be180899b0606260a07ac16f0b5e1aa436680f5009604fc3a385c50b8e227c08980dd0ce2085c12c8fed03b209f412141d983b20c044b682f1135109f62928ebc84b3085c35486cd01ea012c0b785c501ba1d1c089821f0b8e16bc17b82430a4a39ea121c957131a24bc80989fc842f0f2c0138749016a19ac0b741d986b2249a0e9c30f05f2234a0e8c36306c20eaa071c36106c6038a0e1c44b226a147c1f5416f9646012a0aac0b71379046633f858311261bba087c8f911e21cdc46b40f586ce0d94182404b8096274c4d7810f13b61d0408980f50e8e27744d789db058e1d04019801f004e00c40e881cb11b2242c1a98809110a1fc40ec899d0db2055207ac9af13a6043c4ed874102260b1c019801f004e00c43ab81d10396074c46c890b11662664195898705a203d44ce410f935e05bc4ef87390232044c17b874f13ba0c44087416f827e1d2c17d80c282331ce4089874f13ba05bc44c88450d8600cc00f802700623e944e781d10396074c46c890b11660b4c08c904c82df096410b84e909de242c13e89d0821f261c019801f004e00c40e881d311b2272c45940f5910a1fc4436404b9252070c4ed82cb01ea043c4ee804b0ce61cb43a689af13be0d0435988850fe20d5c18a894c821f04fc3a9868f022627044ef8737135d03d60e189db13ae043c07a82e513b903d61658033003e009c018804b0e5a1d3407a89af13be221435883410fe2261c1ab816f062e2362087c1c313b6275c12189dd00961cb44d7810f1299090e0e189db139e275c2db813f0ea6044c4d7873713be27044b98693058609fa119c6f90a69070e2888033003e00c43aa81c303ea4544119804b13ae261c10689dd03f21d44082824311650c2e2fc85c50af90c1613586930cdd0c0e186894485a30b441cf86b30cee262217fc36706c217e42c242fd8d4e1aa422742fb8d0e2702172c36106ca1982168c0f70d220d841b284db08d10b367fd8870858707e44c342c1941616d450342bf86ce0d841b185c10b4a189c1d4429b9d163a3c2c78e7485330d841b1862d0c620ea214bc9350b6224ca145c04522c909f61b283630246120a061c0c3009627220ecc33b05fe0d5a023c04703b109ee15f9024845f1aa459a422b80e22a2a08ac0410229089e022836e842f1cc410b421b80ea3fda03dc07b24c5084e1d286fe841f10ec21641fb88122bca025c6e1009501fe000807e83ef101c36541f1878e0f3a0ecc24f03b107360208fb483830e9c11341b982e207c208ac253216d042e1fd8ecc81f309244a940e381260eaa06ecb7b1266248c0fd89208097030c02580e313760a5c06e83d3078626bc0a084dd0515038e02580c30399012e061804b0226271439d90431375012e0618113138a1cec4dd80dd130a0b0433f826303ee273427484fd0a0626dc483811501f2266c36383050096038c4588889021621c44d984d3041d042e06189c505821a7c0fb89cd0d52029c1e98365005a20b441a88330f8e1f6c4418641204a084c45b85571366133c4df40f9822a030c4e2869f022607dc4e6836706ca400c8f686010c2a0bec587834904361f4c14c885910664a4443889bf0d2a26ca071c0c303ee273408989c50e7626ec27e89b70a06241c08a84e901ba2614160869f04c60d84025854d136621c4415882d106a16bc54a87db16961634587404b85ae030c4838113138a1cec4dd80dd130a0b0433f80a711ae0ccc17287e10f9210a4320827d1d7a012c19140dd83ee030c4e686a902260d9c1b2826b22a22714339873b1376037446b80f9113e400c360899b061608ac4db80e309d2140c48382e5022a07043f088b1105e09ec43889b281c7030c1b2836703ee273407c9003133609948a889c50ce6044c39d89bb01ba1a3434f822f120e2d8c1a980e30372180430a81bb1162028c17d8b0f02160b341a1821b04bd08be0619151138a19cc089873b1376037446b83d307860704458842904f61394298422b86ca07dc06189cd22a2271433981130e76) (ReplayFast.packedGroup 6 0x8bc72a8c69084908be3be920d03320c6c11782f083271e745ad82491d8e287c2b58425085634e20a4c0b7006e02a40a487e300d2291401b80a907da104c6fc8e010232492c6d383c7102905261f68d831a5614841b940fd816e00dc15480a98222104c1c1843b0c3e45ac05480fd230a0e940bb8b8c81fb02a4088843b0c3e48f407e828707d503f6054861f089d02a6088843b22d6187c2098383015231541d240a9822210ec91e916b0152013c30f838302921e5c34c84410af20f9c1f6819308ae03f425b8f8318e6086645c82188327044421d860903d2013c30f838322d6052491e87970d3215e457680b708ca197c05483ed1ee212dc0cb8193064e221c3f190491a5a0664052443b822210ec0b2861f08c2118c0be816908ce126475a4467852a09fc0e78e2288c7118421d861f08c605dc6e84463852a108e0be842288c310ec30f846102fe3c12230c44f07d61146088913b143d113e0bf81771bf510ee05b861f087628c46b1443b969a3bf2216c249014d10ae91582372241109635e90fd0b55108e0bb8dc485ef061c17b42d38f2e117c22b916307ce15e416943eb82fe05f476943dd82d21fea1ecc24922610f561f4894282bf11748e6402f89420f9402b818d03aa1c440af856b005e034c1758ab48533126c1f280990532201c53643d388b6138426a401d921e063c143801c879f116c861914f25150d1e04b83e500ae0d1a1e5c45b003e1bda1e3c4a705e10f0e50f85ab0d7a46a2133c3c70bba43f41bd426584ce0992180c49106010bce17992e9102a1df4400920d09e64bba179c4ed09d60bca1d6c097068d0eae2298796874b0be486b438d893620c219ec5db06790d962ec8c228637103428783d70c310bce468920c82230c6c088927d05e60d941c2c61f1d1d0d9618d806724610c6e1c2861f02220d94533831a85e32004977846d0efa48340cc840d05e10e161c2836505e60fb47448e8d00ce221c54c87fb102e00140b281450616384a1c2ca7706cb0bcc18b4363998602dc6a4431b85e63a3a149c3631ae508a668180b71af508660bf886482d718cc687412d86363612088c11103c601140968243025a04448da8178825b04443d4829282230bcc7458e6b06ca04849218111070a36cc92f8e8c82230d9401c806305e60fb484487710eea1dcc1c688010eda205c2748a8f2532020c835927f022204b410c822902d61eba1c6c773102e1e2c744436585e63a2c7358365071a3a1c29083a50753093495243a587da1dcc40b914d15a63a443108e8e873f1dc4952438f9a8202dc65d438d87da32e48548db320aa1dcc40b8639229a3a421c2c62f1d2d0dae645916b1b6d0d9e3068e8e86cb32e48b58e8c86c702dc67d436184f2060c0744203a55a080a1acc19f025d0d5e4818dce86ab0b5c05f9116868f10441368347075d0d462f686c50862202a1a6c4870a26471c6e74347a0da165c2ba861d07010d0e31790d68477187c686416b90aa3fec11d414f833a0b6c0b5814e868344d4692433f8fde373a196c40d06590cf625282968677103c8e943318a9230b2197c0a301790cb625285df052d092e12589e2865718bc7b04329807e256210fc03f07da1e8410c821e863b174c915431b816e3432157c2b5055e06dc8394317a36a34fa18ac79d0f72053a10bc03f042e1e82188c49b081e0a5a187c5250a363e3a186c5250a363a82178c2f10a1d0c2e40b88150f721df494e920d05ae43fa182c6a30d4a0e12181c0cd146a0afa132c265047d0c062ea87d885ff18bc7af42fda3ee343217dc1810985070685581c085f3014417a42f78492027a17ac3e50f2e15e422992550bfe1bd40fa42f380861142178c71d0a6a142a172c51f0e850b4e1ec85fe85a31aac35385c8803f007c24f42cd803e1272092c01f0249045e00f811681df007c07742cb803e0e32102c01f0409056600f8158858f007c52e42c3803e1b3a160c01f250d0afe00f8a2681e3007c07842bb803e3f3a14cc01f234d0a5e00f83dc806b007c01a42958e1209fa149c24525a909fe5488a5484fb20fc1b5427b8c4a0eba042ca1f010a088a136c01f20da0f94208809706fa0dec2b584cb098a151a135d1a30a1d09a62898e6e84b347243f5424387da25bc823888714820ee43d085370d02206410c876d10720b2446a42338936444a085c10b104d087e4b790470d02165210bc3ed110e25bc82383b9102a20643408537043220043b6855f0b2a293c46a884f02220b32106c187218d07d6105820903d21a6433741d9803e033402a803483a7099c134875883a3037c66c41c78f1e2e420e1c1a707fa05cc8c7416f8bb2455455941418d2a42ba097c48d207103b620d90a1097503a6076800301d1046603483f90f06000c8c8411387d213543848b1c821f432c93f4101894222aa049c3ed0126221a070c169014f44cc3e1404b88020f7c1cc8391104a0e3a013c3110231007e1b183610096007c2e3831a803f04040258027014e0afc00f811312bd00ce0219178803f012c1b08363003e109c3d9401f8096109c070802706c200cc00f8363021e0eb41058b508227009c474410f804e18e405340e18b12038414b41018096009c14c80a681ff05f4129809e81eb00e4071c17f15a1037e05b8d5a81bb3da40d28d78818702dc6bc4093a4760e22013c36106c6))) (q (q (ReplayFast.packedGroup 6 0x1dcc0a180b3009e0fb41ae8c9301fa09342e790811912027c19f800502ca0c2c64a41438c3e050a086c0fd021a02646564151808242020a1c04f1a0102ce02783ed06ba02cc0a88143190e49fc0ae8816828705440a1927f0451050e0a18151102e1dcc049804f0222104c1c1801520aa031c64d4151809e054463f415d849a1dcc0a2809f244e31e40b2918718ed054652a81110286024c02783830ee604fc82a8413018e104c58183468287050c1f6924b0525042e04c810a8287205c3b980b3009e050c1d48c808287205c3b980b3009e050c0a880ff199505463b983a88287025c08888170166024c02783ed02861dcc592824d028a489c654810b1925050e40b8773075202ce049804f0222104c1c180b3025b0d0c68040c38f163442059c0b3102e22541f68417009e278c06140b38126044402783ed06ba1dcc0598c851a16025c086c7732536326459880fd195a042c17b8ec68217033409f8057050e10947cc856b251d03f63ce877302e6123491585fb013e08dc00181508167013c209861f016604b400a8c808167044404983e70c3e15e4084804f08264a6c059862f0126013c209838324ca1f7c0c38c9b01fa325a059c61f027e02cc2e8856f115a326a074cca702e62c82059caff190a0b4c63b40938f52024c84480b281b3036471d841681b341dc875803900c60fb41ae8817102a20643be880103a61db47dc920d060a4a648358083042a04341a482c9046a08c43ec87590862050c06c875a816703a40598efa81d318bc30f809301663be493e8efc8167078c08580928153152428a4093815202cc05189bd01662d340b280a30126013c14a827f02f2299c30f8cd3030605c464d81cf194d02ce059804f0b3902ce04989c7009e0a5430f8ad7049222b463e409381d205740e88ef5014626f42f180b301250746090815d81d201a4051804f02ba336c4de81790ec208ea0aec04f11de3362074c0e91dea04840e880e983c603a4085c045022207b412140e991de013c08880e9102e1dcc3fb929525aa2abc1138165049211042a48ccb0c86216a074c04f03c6342c7b980c38a4a05aa054c04f19b1024e0318045022207b41f6835d0832411c52683b91482205457286810d46087c29b8801042e042c189404f822202a4049804f018607cc07480ff001903a604980c30222013c0f98aeb01520fb43b98817229a00341178790818702a40f180c304ca05f475640c3809e024c13880a903c6044450f82870aca15cc4d2826502ca05fc1118c6f026604c40618b2b17f6037e37c866f056e0ba419b40c382ca10cc5ff8a8705ce01b2053c60d1df9013e04981110152013c0b2824b04322bac2ba8aad15da0f14577815d018606643bf920c809f04440498265074e15d4855905b024e0824139804f0416077c18c8aed1f322fac34c844105a2037c13880a907da09348d2809f014e0b5c3b887750ee61df43c78817241a03a48a681990c7241246d44265812602a40f183ed049a027c3b98817229a076e31c8efe81bf044404980b701520fb406f83a70aea2fac85582090882416c1398127049a027c3ba87730f1e205c074914d16dd037e05481e301bd024e04986fd03b5024e0ed80930222059414380a9110e205c7e382d50671024e049897f03b5024e125806903b602a41f6835d110e2c4c04988170d4a162c7e387b902fe05a4522824d0b9e09947fe83512411092e08881db02ca02dc05483ed06ba221c40b87731f8e09342e78145244e17b468e854915da47fa117d26701fd08660ed82190152078c0888a89202a05dc0be8db9110e2d0440b8199049a173c7e390a703a9086605481e3016e0fb46908149808205220edc0a9049a1ea404f41c1840a041a0a4c24d1531030e0b283ed06ba47fc57740a9822200dc0a480c303b602a418d82f08153076c0618111015207cc2ba81c0815302a407e81491edd030e08881db04322bac0a480a901863d846f892792535086605b814901523dbc5338d7883b708bc0a4c14903b60864088862f230a02dc054824b02ca05f40b4828d0f7e3ac2146c111230a49fc53388171a9a27cc0e78a90849705240ed8219022218bc8c280a901fa1efc1934219893204420edc62f022202dc0a480a903b648f42bc879707ce0a1c146844108ae08647bf817d02fe299c7674219806e0fb407e821904921fea10ccecf17d208620edc1490152076c1254327815203f458b8eb107b230ba125c0b70496299c07e817f1ab9092e58b824b1e01076e05b87bf14ce03f42288f7e829305240bb87e282930e0c08880a90c5e02dc0a480370826076c19383a51672299c5bf43279a42299c6e641db816e0a543df8a671a3e271a0a4c0a9029218bc0bb80b71bde299c59b4149815203f431787e31bdd03f63b0927f0002432a054c037022202dc05489bd01fa076c0a48efb0637116c00e817d1d8d052605b89bd006e0524178c17f1b82313462f83c283b700dc05481db01f9064e0bf81771bf105260bf8f0281fb00dc0548f75006e02a4088807d0292064c07e83e508b6225400e8ec709aa10b4725422f816e0aa20c9c03701521f8c6f84149829200dc0548f608293052407e8111006e02a405b83ed06ba49ec92580010006205c40a87731002027c1c483870b1211b40c98a4502323b6401b80a90222104c50f857b0ad6) (ReplayFast.packedGroup 6 0x34a00dc13f087610c42cf801b06be167c681819708260044680419787e20d4c0e884af10b5006e681826906be127c00d8d110462326200dc4af093e065c5068521095e104c297908b035a296c177801a893f0d7c209801107e2079c763847b849222f20f3c07703b203342058aa10b0e0e5c222908b035206b4593847d03ce115c0f544459542102c03b847b0af22ba2009c4af1d8e32b407485d304920b6c0098444893b187c6804145828a329a237c08d050e15e42374365834a0d92248c5d30afd122e20d80070913456c40a43378836205c3b985fb194d074667e8513013a39bc3a1844100861e5c645415787e2055c003874282c31b6c19b40d381a6422a06cc055081601dc56a809707ce18bc0468353211603640dd82ab03a200d44928161072d0d4e84581890352102c03b907903b2120c56383970736161a134c413002105862d385bd095a4552055c3e70aee02aa091c12b10ed034e2058077012e18042098bb30a5e296c06c81bb05560d4c542860701a629fa06cc2b102460e5c069c5a70b7a036200dc40b15aa025c25783e7043e05848aa801b01a6176c8b191e90702110434c8a6b14c609a2177c8e7035a06bc1f88601090a12ac3958a850c0a460a10fc2ef0db6087a0b7c3e7067a0d140b790fc89070154614848188ae11f2147c417237e205a0f5c055165207ac1478a59020911ee150829f22a511be947823688d3115c251444f809e0fc42278e0e88cf18346b340aba2c602aa172cb59209d0836129820c85ab147c37382d505c9119630f8f2485db09742e984a705da05840cc82d710a62a8a231d27f248e01aa111c2ed0da2034c1118aed05d61572230c24f00c911461f8844f848a019221dc43119b110e687080b28863164493543a1849a019219bc6dd052d08be30f8efc80db0a1c2d58189045e01b455984cd05ce1c1419b422f850e08ba0e7c4070742423c03881ce885f483c3b892c6864f0e74038903b165a23ec193442d8f7a3ec472c442b87de3daa1d6c3ef075910966c38d52882b013c73a43f794f6269a049c55301250fb60278d6687d7013c76e43d9809e35a2121c39121c2090a1e3c2ab224d0f0e1f2842f25f10efe0278f1e8773013c793433387ce01448b5839d0f2a2394038857708ca10d419983d107210eb61f98d8e8693062c1a4434d831e2c2a101c17f0a360fbc45e8743069a179c10143958d560e521d4c3d10a7640ea0e0c05121d21e2422d818b019a07021d2c12b1b8d0e2656a8bf286a30634250835084eb09d43b889c286cb067c63c435191d60d3e51a894716090d268768a3517a206fa0f9c3fd007207ca1a1ce870aaa3d7a101c00704050cfe2208414867321e4475433380e210e421a822b00690c9e1e08794841b061c759820c8637121c0bf851714ad0c6601c8a708307352c67640478306011a04ac11b01290c4e1cd859b081223fc44042cba1c20b2a185c02506ee102c41843058bee0dd446d428f8af20a3a17ec04314dd0be60be8ae685ef092453c42f387fe478a178cabd0dc90ba636a87230dae0a5a073c40b00ee1c541f78519102a039c4088589211613ec1cb42d5876a29ba169c61f1af509be137907685a309749694147808a051a10fc21f113a026414b42c995aa3e9a14ad05305f108461fb821084ff0fdc13f408d811a0b4a0a0c6ad0281076604c81d8851b15a41b2427f86ba0efa13ecad5115100961cd802484e7436c29f41f1873a07c2134cec3013a3af211cc4dd144608e2013c027137109961a7908a849711b4583422380362e920fdc1fb0445090e06a8034804f262c01389fe847706b47ce42378d5a299211ac47d153d08c61f78268845f03340298a11020d088e593881f2149087e36e82ee8433205c3b98ad8842f010c5aa41f380ba038a0f6c5211ae5074e02292690eea34fc6bb87c12235013602680b2839f01340e741d1805615120e7d1e10165071e1f380ab11c905ce292851b1e6905763de8fb1029d054612282491cbd050e2ab896e81fb03f440b404784f22a6c02381c70ee904b617583328223122c3d54109a06e30f206cc4ad052d02ce04c80cd006902ae04c84a9052d024e225827c809f02ac56d83ed0156013c3d490eb00720362027c093009e044420983830212031c0a181090166024c08891850c3e04b2084c0ab248604220a1c0b31ec104260a181091c0e22b469541438222024c084804f08260e0c1a180b3025b3d8c4568d7282430eac8cb4109816602ac049804f0222187c921803700ae104c1c18df91a562e1c1f283ac81670484055c093009e044420983830212031c055804f021a04b405580b3009e205c3b9860d02a2326a096c383082604440278093025a04261ae83ed009e02cc084815d102e1dcc0b9814282bb02ac027810da4fe340a084c0b3185e024c027811107da104c1ae8383021204346854109821218bc1d74143815602cc0278817102a1dcc3be814325360bf20a1c0b30156013c8fb8c9a8157221c049811102ba050c02784130706205c3b98151018e02cc40a880125de11b440b8773012604440ae906d028600dc02783ed06ba2c0c055920919120bcc14c8c9482e70934055809f02ca461c653415d910e050c059804f07da0d7440b88150ee61df4906819902a205743b9824d0156482404f848502ca43b4653415d902e)) (q (ReplayFast.packedGroup 6 0x1e60be8ec7051e064a037c165189a351481e8ad500ee015422d834d13ea30a413280cf13421be419a406b83322b547cb80970c3e3dbc7b083e5100e0cb40358e8d14a211a423a802d0466059c2928f7680d701ac1128917232a00b202cc01f0b3e422c56a8f9700ee04fc0018411012e016403c83a107de3d9c16f83ef1d1241b4037820f1342430a03ccbb3089a107202cd08b15aa104404b861f035e016424d86bb0b960194037c039049a420483a87730dc2205c263808a80cb019420c88170ee63f1c875816503a22cea02cd08b035e06647cb83a1076a0edc7af82df25ca391474390eb0f3640e412687790ee217b46f587bd1f62152483d8a1f1d8100d601a8205037642b4183402f88b60f94250818b09c2462200fc003027e007c0178ef501ca0fac77e840b009e0e2420983b1158e438406c83e901e6016438481010942063403c860a80b3104c1d8806f08160fa4563825b012e04042508159052e01642de82b1053e11f432c85f305220822080c0391dee45e471440f387d2102c03b8097093611d419e82970bb2458c845870309fe064411c82bb01e6057c0a083db04120162072cefd0c5e03661348efa805f007c001813f0072013c77e82771aba2d0c6ac927f102e1dcc875905502ca05f40b48d211a9a34cc25088eb210211446b08d3b07d20f541a78b1f10bd00967dd80c8803f000c2cf801f077e0094209804f0c5e0ebc82b8f271712013c6eb40258772013c20980111e49007e2cf8003027e0364012810f0366007c56a8203036a00bc21580e50c660c3a017c09700ee102c56a8203005e0fc407285110c66054c1f2870902e90396209809700ee102c56a802f01ca18cc299819f0201039656a840b012e086c12d92e1224e422c1588bc4805f0f9422c845324aa0b1c94585670992065200fc03903d60f9456a840b00ee025c0b78417209e205c3b990eb02ca032c0f38dc300ae01bc59d84a1005e4a2c0d480e5072e161c2a0820b0bc20dd400f41e783d605bc20b88170ee643ac0b280cb005a41540f38e068197102c03b908b00aa116c61489f501960e5a0f5c3f112d106d656a840b00ee025c02a845b21d207942bb8567058e033c01a844503d506ce08783e515aa102c04b84e909364a2c0d9833d0bb2495484583450a8606640da81910e4a2b1c190851104360ed41f88df32072451a10dc7970072413c20b88170ee643ac0b281770bee31947a941b39eea0fc40d98b891be1079e7b784631d1906ce205809709364a2c56a8ff108d2116c87481f722ae351403090eb0a22407a0c8c49b08ea13fc163870309b9059e43b8df0821f025c56a830b21ce3dd401c8df102ee043a012c0d9027e009401c8167088e14047b541238a36048a0b3c5e315aa102c03b809709364a2c0f38057088e422c0d981af0462090c06a83970b0e15040b3803481ab06bc836805709360f9456a840b00ee025c23a84ff07160354030821b1f320dd48e482cd14360642118c49b07ca11a422d8a5100c2007c294816521d61dcc40b87d71ef1079e1348f7105be3a3a065d0e9078e032a072c20f01c901861f28a5105861372012c13f03ce0e6c12d85990816025c56a802525162b1c2f185e10cca01820f3c13f0bc6102c04b8ad5004a4a2c1cd825b0b322b1c87383e509d21784161803904d2093483b87750f1e37cc095908b09fe451c52f84dc81b32b5409f8231046e2afc1778bb303ce105c02b8579102e1dcc87580d915de28348458a1b162a43120f3cabf00722ecc8278417102e1dcc87587b101b303640f3822c85df2afc01c8f7b025e1544728904f16661d0c6fc8dc1051f042c5ab423795aa102c03b8097051e0cac7b0805707ce0cf411b428f84c23d8a035c245227e01aa130c4511d0d08de3cb85790c1207d42c38b2e846309a47b1414b8e12415c874818f060900661f2814b06ee006492a82968407015c17a41d187ca116c87487bb09c906b63568394833f05941474197848a35020a9c413061a11840a941958bfe2ddc11b916282eb0de426e416f8a363da2097c51b1ef503f622d88a081cf039c93f40038862000c06940ed82ea32aa069c04f19c9006e12e860e800710c42cf80030036148403b8f9d0332329c41b87730f3a2f7c934401b8b3e01dc7ce861f035e34041018cfc802747842418396800710ec218859f0036000c8458199002632bc0978c9a802714841f880ed194d000e09f859f0026102c56a8097095e000c6578f49091a148406980fd1a2e09340abca29254903f623484af02de02343af826119861b8417e40d38b3e12bc06c8d130406345a001c40b15aa025c257841307e2000c29080d31e92055c24680fc82af004465640fd812e2b5420583f101a6055c65680ed866e106c00380fc81a711a4257816f068a1d7c242826108821b840764003802612bc06c84af1e922b1429081571a2232b40cf917900064ad43cf881b1575004e0098d030a420fc46538e6f191a09240ba839e8027034c29084af045a102c56a8097002632bc669848d041a345c1a2844115ae295a009c521095e08b42058ad5012e104c1f88195002232b42468012832b0fc4257816f068a121419f40d381a606546578d1306b2326a0cacac504d20fc400984af045a0742069cd03095e08b40ca841301a600441f88ac50025034e25783e71542) (ReplayFast.packedGroup 6 0xd668184f918fd00962cf80d5000600fc209813f004a187c1f48035009e017c426863302e6105c40b87730fee0db41b784410a924a5456c905502ca05f46328dbb09aa386a02fc0350c3e00fc20586330c5e017c187807b07de3e2c445908b1d3e0c8c59981990882184c04281131cad01ee1f4861f082e205c54887730e124a5456c842302fa0564711405f80be039c17c927f1d862df440b405f807e23743b987f7252a0db41b7816502fa11042a48c651d9500d601a8ac30c5e01ec027861f1daa017c20b88170ee62a4494a90550e1205f46dd407b8c3e2b0c0278ff11daa01ec24c8a29252a2b640be8e1a80f7013c03d8f37111639e203dc3f1089e086420b405f809e41fa01ac4130c3e0da4016cad50c5e00d2012c003007e0094027802d03c63cc41f7878b0a36205c82887730fee4a5482a816502fa376c7638bdb16b100b609f800301aa167c01281e300f602242a883290f16152440b8773252a41540be8ec7021a369c70185571b6e286c0168e070ab20b22016c35b07de1e2c40b83010652380c2a58b8517023b1c01f87f706da1a0425783690826039c02f8e09091e1c04378802d076204dc51f410d807e1fdc43f88ae8113167c06a8003027e3e244458e9d0112125c70040899f12222c74e803f06d2104c8458199010a395413e81a908aa08d2042cad902d21de43b887750f7a3ec43e082f710fe3b0a03dcad51ed20fbc194878b0a36152440b90510ee64a5482a817d1d8e021481e82451b6e286c0ea807b218902167b4878b102e1dcc94a817d1d8e05943fb83ef0a36414431280850112039c30d4089848a18e4753405f86b6122493f40258006013c08680250006017c04484971be1022602f8025000603542cf8ff1007e422c0cc8e4b15b205a43bc87710eea1ef47d887c105ee21fc76340258006009402f802d1be23a34920905502ee09143bc877522ee1eb43b6878f00fe07e40444025809e000c012810d83c63c92012c0d50b3e103c0018369082604fc56a8077004a063c02f810d1eea18945a786670b42168c12c8283153e11d427b410d87e200fc0338a98804b3fc40f18ec71a8a092496a91770ef21dc43de8025021a1894457410d9f62396c5d482f6804b3a340128e4a820318a47b240d5800603542c981e3005d03ce243827e81ab167c02f80030b26035206cc2db0492396206acf611ec60efc01f80d901aa49fc40b87730fee4a5482a816501e62f6c3198df501ce37f2079c17d2002039c3198eca81cb05941168bdb15dd03561f8927f102e1dcc96a82451d2618cc07380d481b318bc1b484130cce161c06c82610416014c1af8aef15cd036601f8549127d0356209811f08e23a6a065c24503c2449496a406f82ca190c797405f83c6000a010c3e50795007e1f287f311020e6c00b80210d5a0dec40383128007000c00f8cd8806b199c1d8858701e62b1a019c5492381000e00f800301a50096012917e8007007c001813f19f600cc30f805f014601bc44a908b00ae00d456a826d0ab2032c28d852519fa341406a823281972ccc20e88170b9e09343b98fc701fe027c2f68c8d02d215246448a1b059100d602b906d15aa01dc04b840907ca116c874827d0ad6430c1e7920308ee10f4234803480df028c30f88950146189467f82df062d017e67d8c7f0c3e0fcc68081490c3e32440328d0107e6017a035c7bd1f620bda019c13f003e000c67d803312ca340a030d06d0af2048200dc5d3003500ce035806100ca01bc0659185036a00ca065cd17195a07ac688816f22f2124c245403398f2320c0198c7a80df116c203806f18fe025c56a834480df019468b8b31195a32141f8809702d207dc76c87fa80c301ac03090e90a92439c63f80cb02ca093458687fb07de344a030c4690936101c2f190e90a92439c22d806f012e2b5494585cb22ae093403085ed0a224272037cc87049a2c32035c0a307e601ac03280d9230a03943ff806e81cb4614032840709360abc0a58ca71c6a0f7206cc3f31a2e32b493f807982d22922037c10d102e1dcc05180a501360d940218cbc80d70fcc02f806583160ce202fd2c3028a205a02cc7a3015900be30f8f60803f00bc0278edd005e007c30f8efb005e1dbc001801f0b3e00bc77a908b012e104c31283b10cce2b1c23a87fd0742017c02c8137074a28f202fc85d0c220b0202cd08b0c4a2e8c0278389027e07ec15c8ac708ea1ff428384e9014600e43008ae115821a841a58059050a2a74567821504c6097c38c805f025243443eb40598c3e04f41398ade805f007c2cf804f0c3e000c09f80591e4a0194035804f077e00bc03781991e42048c6eb406f805e013c8438f9c80d7013c79085511c6501960278065035e01ac78f406580ca0ed404b804f08260efc1f2832d00d601e40b281691b3a2e6c02a905708b643a48be806f075d01e60cc804f21d61de43b88c171c661ef47d88807207241ec0a68dd71d7202fc02a818f22f901ae24d83e5012e10442098f9d20e6005c403837b070217141d74065809e00e403281af00d63c7a032c3bf012e1aec2e5849b0c3e0192037c0cf21b101ae24d8411009e104c30f90730fd20d1c76a82e480b304fc001801f0b3e187c845805900d601bc1f78f6880df187c845806b02de2b5401c904f082e205c3b990eb00de415403c802f1be1)))) (q (q (q (ReplayFast.packedGroup 6 0x1040238e8e81db009c0278003000e16bc0768f27014b0f948ef879511ca290c2b580a481db16bc0138003000e027479340e7804e0ee206ac09d1e6d009e027802701a6000c00380b701ce461407680d507e205448278417008634f412e813481db001c22d80d3006e0f94384818f09ca305c1bc40e78006009c069800701ce305c14a40e7804e034c06a8003016e2ccc6d782171a4503563198ed481a7000c00380d187ca477c47285670f2a45ac52180a5873a014406880a50c8a047414f85a7064d02960388b2d0722449c1e880e6804f009c7928027000602dc23340278006001c1f2879511ca0e7403891df00a2009c04e919b01a2029487d820681a3438490f822a814b02941e884071fd208ac9388116814b01c41c890e124e2191204ec3e511ca22341d487f480f71bcc0c6812c804f001c0018aeb016e0fc40138d7909223a32013c00307ca23942a491df05b21c1c6d94007810a001c1df802700f500d62488e74804f001c1f88035004e013c23d8d4e806b001c1f88035004e013c5a38ab924f6348c021808d1a7900d601a807b800e0ee2026cf33254900d6003804f004e03646b6402787e20132003c007000602dc01383ad00f644dc01a809d1efa3a6428d8216806b000c05b83ad00fa00d41c7819716e90276001913701de1244749407b800e000c05b8027075a03541ce8071035a3dec7c3812f1b06069403d841b014a3704626819302160264076407b800602dc6c18f7b034a26c40628e96800f009c06a8007000602dc03e807b155244dc220809d06c63634122831a813b148442182171d3d01ee0bf8071073a36547c6884308821e541e0824b0721001e00180b7004e0eb40038aa9226e1104026817f24f602740218d42800f000c05b8027075a035403d8d8b249649ec40a800712c101ee00180b7075a0136925927b102a00043be82d0804f009c001839d00e2101c1c88475006e06b402683e706661e4c014833c809b03547ba802781a6009c1f88003073a01c4203839108ea11e481d80b701aa00dc0d680d1009a07c41f383330f26071c86f833d224e416c155807b036e35cc96f84911c2901361f8804c81a30fc400180b722d6013674b84911b05009e06983f10a42000c1ce8071080e0e4423a8479207602dc06a8037035a104c20d8ab924f6205c021883d01ee14ec82d80fb21c2449c14f813901a2013407c8aa90f261d7c328811b10c21b040de802681f7000c03e856d06d6073c07ccd470e2e385a07bc407073a01c402890df17d60f9c2208db7097a385c0e7843881cf0a7c08b40d581aa021406c80e71efa36143c58a45102e00040ee40e781b2000c06a8085073a01c4073919b01d215242e680f7049a2ada07bc60d1afd039e06c80d5010a000c1ce807120b603a42a482d901cd03be0d28af70f1503b6038839d00a222341e0903b05960e42074c071073a25e206ac0d51ec60366126852102ad035604280d501b22b4c40b8773250a034c073c60d1a81036630681ec81ab0fc40ad40d380060e740388407072211e481d803700a2466c061853b0aea43842d38207053e04e407d80ef07921e52061c39d00e2101c1c88475035a01445f581f5041203ec2c04085816e000a03dc05501ee0dea02fc4a7052d00d6290851b1afd00b620c88170fee0d046b94025894202640c580cd00a628d4327816d20fa2d8415b4003800600940694003805a0094001803500be01ec02281e3010a344440b83ef0a361dcc3fb904f252a41540b28c9917b609143a240899522237203dc7090c3e2a4440b878b24fe344a02fc003004a00d402f8cfb000600d401280892551017e20980bd0c3e01ec6838d0d01ce05aa01ac02d004a000c01a859d0e12187c5488ac3102e49fc3eb8d1a806b0094001859d0c3e011468183f124f633ea016c04f004a000c01a861f00be00d4016802500060034061861f1379030e03b833b0c3e05f494a80898ee6205c042c1e3018500d6027802519ca00340018025006a05f494a8773102e142201ac02d004a000c664835f006901ae250818b060500fe16d819d062a1dfc926800b0012417c11f402d807e00b40128003001a3a8c653849d252a094c3bc877102ba31fa01fc003004a00b401f8c9f18fa334c56c819d15c61dc201fcea3252a1dc47d887790f7a329c5738249029e321a016c025000600b430f804f007e017e0f18cea807f187c84581990bfa3a8c94a81e30ef21dc40358cac805b0094001802d19fa2a04653402d809e00fc0128003027e33941b48413005a167201fc02519f6017c0128003010a187c4de804f007e331c954807706ae0cec761403f8302148430f92a90eee1dcc7f08817007e187c02781af211612fc6754085804a000c03dc07b1a05017e01280e90006017c0428ccb1952341c0849294810b021430f80e9007d0216042835b193e32ac0a38cae810b4aa43b88fb1010a334c61e8d12810b0fc454080ed1d85017e20980bd004a000c02f861f010a078c68540858006009402f861f01d202140f18cac810b011494a81e324f61de43b88ec70f7a3ec406c405f881e03a4027805f199632a46738d0d252a01dc16d80f90ee2003c86a405f80be32bc03dc045063d017e290805f19a6011494a82db049249ec3bc842d0ee1017e1ad83f1082e0c7440b403f83c64a5468583571a21) (ReplayFast.packedGroup 6 0xc7aa409180063c6a044c0031ba902160018e7280fb000c78b407980063c4a038c0031e2101be0018c1280a3000c78e404f800639ea01fc00319d900d60018e84805b000c6d84025800635ba00dd10d2409001e79c8003800602dc012866b010a001c00d82d3007d001e1f8801b000e000c05b804f03da00d458b8ad3102e1fdc4da8051008a164c1138aaf15321d0c0168549088201ba028c01b03a63502027c003007e02dc00d803501122b9c384817d1aa100de0f482c6806b000c05b802580e2006e00d803f0c3e013c4ae8f6300a2013c03e8045003600d41f9803f006e187c961881700f21dcc3fb9295155e21fc0be844117de0094711407da586205c00d803f0c3e1dcc54892950e12108a028c03f0c3e006c1dc404f807e013c00dc07d00a2011401f8035000649fc49f895d15ce205c40e854902ca05dc0be87f710d6244c57680e503be18cc00d8a1f0019006e6fe801b05da37d203ec051007e2b9c044817d0e120032028c03500a202741f9809104ba01f204ec03f006e001c001817f02fa10cc5448bff00da3aba048c00715763bd203ec817102a1dcc3be90410135014602892c3007e00d41f98007102e20543dc877d00f2174c12e8aa3026a02b40cc8249001623ac70c82410e12063c44b4051806a00fc0288569258600d401b8007102e20543b9877d20aa2dac12e8aa3026a06640ce81a50492366c6e5807d1b71014601f80350006001c489863315da077c9618817103a20543b987b910d61df482a8dd30ba60974551801b048206640ce8dcb05ae02446cd404f8c3e014201ac035013a029c1c2803e806b0fcc248803507e60274022927b1d0d00d61f98491013a01141f9803f082600d402780a50e8605f40b480c30a6600343018e12818705a40be8177080e00fc1f480890e1236cc0358e0a814b1494748404f8c6600fa01ac04f07e600d204ec09d0149029e02283f30146050c0bc40a5800e08bc01f409d87e61244053407d831a088a01fc03f02aa000a023c2871656063c06f403f807e001c77d403f83c600fc00180b700e100fe0f18003008e001c052807d07e6001c2e7824d117a3bd484b80050082371c0d5800d02fa00fc8d28ff51c5101f604e80cb000601f41f98a830ab6030a065c003008e0274065928d06cd032e1f98a83000601f486d8e8b01874a143b98817229a4a143bc87bd0f5a185c3b8825106e201141ad85cf0196095490785f1096203a2053c0071cd50276003809d014e39ac02183cd0a4a076a053c0071cd60b7c77c40a5a51a029a04ec0071149011e0f1804680e3001c6ad4051800e3bf2023c04f000e3b72010c18f004100be20881af04d636d2003c003000e187c01780b7008e35e2017c00300a20e74038809d000e00bc05281ad0c5205fc29083f3008e187c1b98df10216392c7bb884722990296003861f008e3b1c01783f308f50276003802f008e187c29082171d1900be028802f000602745218271000e00ac073409d800e187c0018051251a0274017c047005e001a03dc18d15f50146027800708ca011e06c8051014a000c023807b04e202dc00380c3251a290c0158d808187000c03d8047014a02dc1ec8aeb009e35aa052c04700f6000c05b80070c3e0294946809d1d163604021817f05aa18a46c940a5800602dc1f6804781b201440018271000e011c0528a430056030c2a485cf049a034c2f640a5808e013c03d8007014a189479640a58006013c03d8aeb1e45011e1f9807b0006001c30f8047251a0352023c0070c3e013c5ac807b008e0292074c1e1122e4a7410082bd11220b3a052c5cf009e000c06985ed0a92280c78f407b81b203a4001800700f60e74038805104e201f4052919b00560a4a074c24d0b9e000c03d8071073a001c076919b00a209c401580d30bda1524061c0c301d100ae038839d214a0474204903b0b4206b41f291df20da1e5409c861d005649c2076c0d900f6000c003861f0b5e02742e789d51d0d01ee03d8003016e0fb2069c3f310ce185c3bd881d2542071404f407b80a201ec02783f32586205c7e385cf049a17b43fd8549143e2bb41d98d9c80f70b7c20a405180a22d14006405180a2039c0018007251a02dc069807b1b01039e0038003251a01c41ce82710c3e027404a919a81ab027474592850ee6205c8a686291f09034e001800700a201c41ce8271016e01ec052919b012a034c6a98fab01fd034e05b8ffd0c521092052c003000e4a3405b861f013a1c6c6a0407b801a000c0288071073a001c03d919b07e609c404a80ff0ee6205c8a68100812b01c41ce90a5023a102481d85a1035a0f948ef82e3140641b43ca8139028218747f4829d208a177c38f821f0a1a134436f407b8006001c946861f013a03fc3bc8617068615c47434051809e000c05b8d67187e013c07f8eb8808f013c00183a71e45009e946809c800f001c06980e6800f009c0038003009e03b40528003004e01f41148007000601441f28027008e013c07680d5074e0dec229844121522ab413883f301de01c452181ad012a049c86c8f751d1e37cc94280430eea1dcc3c78817111e4534726807b1ef103be0138f26808f013c0138007000603b402380a595d6029479b404781da009c0278003000e0f9406a83a7155a42a42a4800d0006014400383e506f611040138df3004e)) (q (ReplayFast.packedGroup 6 0x246f9812f00be3dc40258f2700f639340818f6303623a3c3cb808d08ae3b248b18187052e139c09284cc80f700246f980c300be3dc41fe8039034e1e945528f63044a4614747403b8062340a004c07b00761bec00440878b723a22004cd0300c218d4004407b8c560022030c0011a01014e7b180e31ed500ee05d8008803f028c31a89bc801709143db400980a6039c82a87710efa007c06183ff02ee002c003825d028202b402780090075002e02980e720aa1dc43be87790f7a007c06183ff09f209742e9800d015a02bc0058199033a090408782d700f5014e00f80d700a6018401f808700e20344199408780a6018401f801b009e007c061806900fd006e8b580a5003e030c89b801b00e101fe1ff825d1f9a4582030c06106121e02030c01f2122030a029c0ef003e00040614047800203ba021c0c3003f007c0ac40418b72013a01ec0011df500ee94a87750f1e01042258905066203aa01bc117002a03ea00cc025018602f4001c003016e025c15380ff0186005403880770816006401b80610006030c00c8097016e00540388077081600dc3178709007e00e407383b1152243843b5890f019604740bb917520aa45dc00487750a921e3c8e78208806f0a9c07f800d049205f4317803b00ae15e41d5906d006d00ee07383b10516294c870854901e204dc08e8a368033013c00c80ff016e00fc04b82a7048a011c07381e50c5e04dc08e80a5044a28ba00cc04f002a01c400680b7007e00f420582a701fe093c0be80a10ef21eb43de803b01ce0784064810f0942031c00c80cb014a09e411281fc8077093c01f803d02fa02843ba878f0eda1de43de87ad0ee20fa415380ff06b60784064810f0206032c08e827906c201fc06d4037806e082a001c0c3017a021c02780c3002a01c42058007016e00fc0bf926b0eea1db43c780030076039c31783b102f645dc87080a9019500ee01f879708de1104065811d0075000e05b803f000e49ac3bb8fe1010e013c061801500e201dc00680030f2e110417d8633014d000e124803f000e49ac3bc87bd01ce010c00181b900a6043c0d78af901660b5c0ef897c810f030c04380bd802203ba043c007016e00fc061801524d601c43b88077048a422c0cc8087021e0cec074852f047a25544b04087a4d61dd43b687711f6205fc246814d001218bc7ec80a4808f02dc01f824503c21e3431780a4800704dc08e8003010d010e07480e705e2001a013c0271d0d00c6018801f02b202ec30f801f1ed23404746805d23261e043b680431fb23dba021c01f02b500c600f81590176187c0ae801f02b204ec05d861f1a0201747b4805723261dfc3ce80311c9630f45308ea9001a37c405f828708b6063c0834031803e028c30f815901ba3da41fe80bb1a0204fc0238031025900ae74481c31c25009e74481f31971007e315801f000e00ac027824d254a05fc3bc87770c2e3f8431280a50aaa05540b3401f827e009c315802b0bc6019c09d804f007e2a9c3bc87ad0292029400f8042804f04ec01585e30176009c126804f008701c403483f906ba010c94280e10ef21dc408787bd0efa46740a5402b8c56028c05e824d0056001c0b5824d254a1ddc7f087790c2e173c0a990650019054e50f854902a6059a0b5c0070196010409881678c52029a015c2a701fe04ec836802b00e20fe403480e1021e059c206829900d611b406591d9070d059e250813b014603a447e80cb08b60d220afc089159204320a5c1e1241e1d641aa929c80f30144044814b00f1054e0a99026827704ec31580e682bb34047b481f31ec1056e31181598c3e03ba0a7c787029d04ee30f813a82af18940524081a4d61ddc7f087750eda1dc43be87790fce05fc01c805d04a61bb483283b7077a0b140d181a1041a13040e581c9064a0204342822082ab408c0a9c3bd21e905461fc806922e1053e1ad91008297173c12681cc8277028c4de41258b120a32025c05507321004498804b21c20492099c5cf049a41a2098c5cf049a1b22089c09909420a5a055c05500be0f9c200839912620e4c025837d08ae19b405541038942026414b815f0225031e1f2805508b601940c580cd09c22c74063810702da1252023c3e1080a0264250818b019a23ac5788a35057e06fc1758947056a1e1409d8103163a14b4144401d831e00741438c6f08ba04cc4d28131008d01ae1f2806a8293155412381fe8277128404c87851141027e806809e812b0f7c1e9402b948600ac04a406b89c201aa02fc0550f9d0166201805e800b05f412986e920c100061ff825d12120934002800100b1042e0858b05056a0a8c09d4147894e3fbc57c4145884e4062036c08d00d9050e021897482830ffc248413d82e20bda09cc099038103f61f280fc826b116430e4125824a1202097c57708be2ca2096c03921e504a612980a082470ffc2e9825d03c2214c057412188020e645668057009629cc2b5843508fa0ac42d392bc8007000c4c0411d8006060a08dc00311d9045e0018f56821f000c71b410d8006378a080c003188903fe0018c2681f7000c78c40f980063d6207bc0031bc903be0018f3e81db000c7a340e980063cea073c0031dcd03960018de081bf000c6f340d98006377a06ac0031bd1034e0018b728197000c6ee40c380063d02053c0031e8502960018f3c813b) (ReplayFast.packedGroup 6 0x9447085490426110400586e723f6210430b85cf0bd5010e0578041004a188c048404180860104026801d00be112c46540458dce012a020c0410039010e01480088083010402f802900121104465404180be009410980310052002409b851702560512014c0290c560092014c041004a02cc021805d005216bc090863500ce11ac00d4029804a18d4012863b004a02cc31e8061085200a2021c0af00620174051806923ce017a020c05f009a02cc057813700820174018812b009200941f0801d02ee490c034809b08021dc43ba8fb10f82226c0008099015a006c7f280430c6e002c17481150e2a01640c68a2c808302bc02680b3003a01042398001092640e2020c025080a00c4095804907c2044c2eb801b02ee4b1c3ba876d008900a60bb802507c201047b78047007a14740148715022a01ac029818d202e40bc54240b3804a18ac01280bb012102be05d80248157010c2a9801a808b0114041805b11aa009482a80690eea03043e080431fca187c00d409181560242056c635004902ae01280ab0c6a006a055c0250806149c24d907101460174018846b015204fc03380ab00d2253c1cc805f03ae3f12055c5cd1236490c401805f1f8e116c56e40a983c60132051c0250c76010a048c009007f006401f81e3009a017401880a3012200e493487711002246c3bb8fe10ef2185c0bf803f00d20e6431e806700162b342a4815481230064048803f049a017401f86e70b9a2c6401840a380ba00fc0a1803f00ba11ac00c80918c7a18ec01e403f8122006a018c03f017200c2050c0b90031024631a8018811b496431f4089814e1b9c0ac4087826a0f942ee811281030acc32e407f800e0c6c07440038c3e000a037cad500dd01ee04b83108003000469a406d80023582035c0011a6d01a60008d6680cf000469f4061800234a202fc0011a4901760008d7a80b300046a8405380023552026c0011ab5012e0008d64808f00046c44043800235da020c0011b2100f60008d92807700046cb4031800231fa015d1bd02790066000801880531c541fd851d04ad00960008024802b03dc044861f002a037a013c0110121007e000861f003100760008d74803700046bc400b800235f2004cd730003002c197863501460074154801d0016340402e8001003e03bc29380091be2006c4a780fd123e3c947258f6f25620bca000c00b0036018400d802700023d82013c01b24a649aa00ec0010037010c315801b1e4e00246f980270086028c31a863d1eea26f47bc802b129e24c47b1844124d605fc7f191fa803700742f180a3003626f477e401b8016007c0138039003a464472684a7001237cc1fc805d0086100c014844108b63d8c935817f0eee463c7f0819923f62bd400d81468053010c0048df300aa009c01c801d2322393485f83a31ee200a42b18e8e8053010c005801f18a600246f980270806042c006808100d63d8a00ec3f9004e002c00f8043080600240188c511be63154014802b1eea01541ef87cf1ee200743cb90f91d1e1d7c90890b5019e10fc3b4846d225100760048df3006200ac7ba812f00860f7c62a8c51004e00e422d845722c60072018c02700724644021800b003e2bf41fc835d189e00a47ba8f631c9a0f8c954817f00b21dec8bb88f309ce0b842e588130886112408840278016340a00ecf6300d20fe4014804300a60464013401b8a563de2005c00b0176010a005c00b0176039c00480cb07fe09742e9800101de006c027824500fe0314026805b033a001c09c810e8017002c00480bb019600042f284f901de013c2b7800c801702ec2e9825d04e2002406580ff014a002c027800109f203bc0068a1f0ad20074003806d1412043a015c13b1df9009e02c8e4c803f007c01f8031000218d4680401f803e424c018401f804e00c401d8031003e009c023804b005600f448f894f00023dbc792858f00f500ae0138031003e00f40188027008e1804033883b024200047b08f6f01e63c92013c62f004e007c31a80e6804f00c402f8041010e1804013839900560a6c73a807b834a0542015c5b90061009e018801f0096415c02f80410c0200ac0558031004e07cc7af83bb1e3d00ae01885b9007201740158e8680bf00c400f804b007201741ff91850c6a03a40718006809700246e380091bda032c300804b1be2173402f8db3107604846f78dd7233e163c10884f502a1017e02e8b01154d012e00486350195007e018804b003e0a943178f66803f012c00f803100be0ffc2e9814f2121017e15282fe809700c400f800102b900ee0008f68803f028c4de801f0c6a03a200fc1a50062007c00482a500022dc46f7401f8062028c01d800d003e29f40878af106a20b5c091804e807713e4018c009007600c46f98f6b07fa017c0258ec900f605f4162407b8332069c4758e4c809700c40258efd1ed601ec53e8e4c80f700ec018805f1ed600246f980a311d60664137824506a23a3a02fcf6b07fa00e402e8052809700ec018803900ba00240618df31ed60ff4025805f1c9a014c82b841f01f9017e061804b1ed600246f980390f4a3d8c2109056809700a46288c551ed600246f9803900963dd402f8e4d249e09d43d2877f1d923d8c3b98021154e3a3a02fc0c3001237cc02f80951ec5017e02e8f6b07fa03d2025cf6b01860f7c0148c5118aa))) (q (q (ReplayFast.packedGroup 5 0xbe00080b700620094005804300f9005e00080130036002c30f80b70062009c00b802f007e00da021c0632482043201fc0392486036409880f6806f01e407d402f80a2490c06a40178002004c00d800b004a009c09f80b7005e005c03a8073016200040c48ed7019a104457a86af078a0f5c96489fb05ce186415b85a9201205b432b87df086d00be00080271dae1af400d823b0e4e002c08f85310312004c30f8411004a04fc05b83af14ea00bc073810b03b20154040821d04ce1862017c00b03c600fa009c0010036002c30f8025004e02dc018807721160cec0cc80470a62047c01780430026039c1d881e3007e29d2009c001027e104456a803700ee0cec05b810b00260762021c0010016009c29880b7008500be08f803902ca062404d87770f4e3f84024802f01d9012608f8fbd01aa039458880d8808f006c0c6800100ee0cec005861f004e02dc2998023008704dc013800b014e000405b800b023a010c022c51d01d1010e5158177023628ea011c001001602dc063803c8023000400580b70062004492180228083005400580e90002002c013811f016e00c400c80070112121c18c403f82fe03b2013c00b0c520062011c001004e008a01ec0e703c6007201dc1e301ed00de00082a1055a06a43f5402fa44a03da011c037000100760ac8018803702840004015800202dc00d80770016006413d8001002a006c03980770016129c00c802f08fe19a432c9035081e06bc30f802305ba05940b1805b002e41cc0cd80250c5214d440787210fd6000400c86290d6e02dc0188039013600743ba80e70eda0dec1bf80830c96049c1408fec804b002c3128018803b078c0774015800202e40008009004a3fc405b840f094e06bc839819b016a422c011801700b600741d7816300f600540b0837d06f614f4403838d0bc100a6124800c8023000407b801101bd0096000833b0002002c7f884a7035e008c00b805b00ee01cc16e8163003a005431280090002103c0b0807b031a129c0d78fed101e143c269847f070219a42b685e0802b000405b803101ce078c9208014803b000401182dd031a06bc25381631fda135c58d401b86760002005c0b90001002604b8001815a002c012803d00520024841801b0076002c0129083006200e44a7806906ba00741fa8095000205a4249842e807b02a400d4029815e0094315803e801700a40048041004a002c01dc62b0121002e0128635004a18f4005805f008600f4022890500761b9c00d4045808a01b201ec0470156013201dc03d0076154c0254047830a011c291803d0076012c1fb83bd0125011e0c2898f0099002e02f801b030a) (ReplayFast.packedGroup 4 0xc401c800303c63e740738a8d1f2e02940b48a690136003c3bc87ad0012013c128800480130004004800b002a124c03b8f9d0332004c81c80cb00aa02dc018803914d202fc56a840b09d204fc1268011001a0a1c0108105088201fa00ac00b0006043a009c00101720072008c001016e00c4084894a800b000405b8fdb0061000e005803d0002009c005813f016e01040028003018e004c0088017002a040200bc34700010056000800b000602dc02080c7000a004c1f28057011a000405b8005004a002c0208003018e004c8e0802706ea00542998137023a011451e40138002002c009800d0492009405b8031002e057c01640178002002c01280b7006600ba001c0010016000a002c00b003e0024000804107ca102c08985cb00ca2b5403b84a10016004c0068025004e04fc05b80310036021c7ce8199000a02740be80f901aa00e4014812902561de404f86170f5a14440a483c300ae00d2002c001016e00c401c8001001201dc00d833b001604fc56a840b00820f9408985df0b961284009800d004e14cc045870d000a023a009c0170046000400480170026006c005861f082202dc0188039004a04fc017803701a603dc01d80e702660f9404381ee806f187c019c03120aa490c3bc877501f61eb43e08fe502921c1c07380330109)) (q (ReplayFast.packedGroup 2 0xc08780010016004c0f180e7070604fc05b80310072006407f816901361ddc7f08009009e0d1c003909902cd0026000800b016e00c401c816901361dd43b68019216a055a002c001002602dc0188039002a124c002835d07ea05a42174005800a002c0384005801600640008077002a13a40058013016e) (q (ReplayFast.packedGroup 1 0x1dc47d887790f7a1eb430b800b000601bc002813f0822078c073807101d201dc7cb908b005602942e7824d001a052402785592392429c50d40038016) (ReplayFast.packedGroup 0 0xb0032000400980b7006200e400a81690136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29495 : (runProg 6 (evenMask 217) (s29495,get4 s29495 0) p29495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u80 := (R u16 Z777 16)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s29495 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,Z4668,Z908,Z908⟩,⟨(R u101 Z1985 101),Z6550,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2806,Z7284,Z2806,Z2806⟩⟩,⟨⟨(R Z162 u8 8),Z3862,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1344,Z5175,Z1344,Z1344⟩,⟨(R Z2221 u108 108),Z6742,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2954 57),Z7542,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z507,Z4204,Z507,Z507⟩,⟨Z1505,Z5962,Z1505,Z1505⟩,⟨Z2417,(R (R Z6866 u44 44) u108 108),Z2417,Z2417⟩,⟨Z3200,Z7755,Z3200,Z3200⟩⟩,⟨⟨(R u16 Z687 16),(R Z4416 u87 87),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1763,Z6221,Z1763,Z1763⟩,⟨Z2590,Z7159,Z2590,Z2590⟩,⟨Z3385,Z7837,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,Z4728,Z999,Z999⟩,⟨(R u72 Z2044 72),Z6598,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u120 Z2890 120),Z7350,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3891,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u91 Z1381 91),(R (R Z5377 u36 36) u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z6769,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7560,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4256 u84 84) u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1524,Z6005,Z1524,Z1524⟩,⟨(R u16 Z2450 16),Z7043,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3257,(R (R Z7777 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z729 16),Z4486,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1854,(R (R Z6266 u44 44) u108 108),Z1854,Z1854⟩,⟨Z2632,(R (R Z7181 u44 44) u108 108),Z2632,Z2632⟩,Z3447⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3747,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5060,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2117,Z6624,Z2117,Z2117⟩,⟨(R u57 Z2914 57),Z7375,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1398 27),(R (R Z5544 u36 36) u87 87),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),Z6803,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3105,(R (R Z7712 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z621,(R Z4320 u86 86),Z621,Z621⟩,⟨(R u27 Z1560 27),Z6130,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z7089,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3283,(R (R Z7801 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨(R u16 Z778 16),(R Z4536 u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 Z1889 101),Z6366,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2679 120),Z7244,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,Z5124,Z1254,Z1254⟩,⟨(R Z2164 u108 108),Z6665,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7515 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z475,Z4158,Z475,Z475⟩,⟨(R u21 Z1461 21),(R Z5773 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2378,Z6845,Z2378,Z2378⟩,⟨Z3158,Z7736,Z3158,Z3158⟩⟩,⟨⟨Z669,(R Z4358 u86 86),Z669,Z669⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6169,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2565,Z7134,Z2565,Z2565⟩,⟨Z3326,(R (R Z7820 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4596,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1933 101),(R (R Z6506 u44 44) u108 108),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2748 u85 85),Z7267,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z4682,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u101 Z1996 101),Z6566,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2826,Z7291,Z2826,Z2826⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3868,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1351,Z5180,Z1351,Z1351⟩,⟨(R u37 Z2281 37),Z6748,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2974 121),(R (R Z7547 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z511,(R Z4214 u36 36),Z511,Z511⟩,⟨Z1509,Z5985,Z1509,Z1509⟩,⟨Z2429,Z6870,Z2429,Z2429⟩,⟨Z3204,Z7759,Z3204,Z3204⟩⟩,⟨⟨Z703,Z4436,Z703,Z703⟩,⟨(R Z1788 u36 36),Z6225,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2594,Z7163,Z2594,Z2594⟩,⟨Z3403,Z7843,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1011 u24 24),(R Z4910 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u120 (R u72 Z2057 72) 120),Z6605,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u120 (R u88 Z2894 88) 120),(R (R Z7355 u44 44) u108 108),(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4054,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),(R (R Z5433 u36 36) u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z6773,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7566,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4276 u36 36) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1533,Z6010,Z1533,Z1533⟩,⟨Z2464,Z7049,Z2464,Z2464⟩,⟨Z3262,(R (R Z7781 u44 44) u108 108),Z3262,Z3262⟩⟩,⟨⟨Z761,Z4504,Z761,Z761⟩,⟨(R Z1865 u108 108),Z6273,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2644,Z7187,Z2644,Z2644⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R Z5083 u84 84),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z2134,(R (R Z6638 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u57 Z2923 57),(R (R Z7379 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z429,(R Z4128 u84 84),Z429,Z429⟩,⟨(R u27 Z1402 27),(R Z5601 u96 96),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2361,(R (R Z6832 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u57 Z3118 57),(R (R Z7716 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z637,(R (R Z4328 u86 86) u96 96),Z637,Z637⟩,⟨(R u27 Z1570 27),Z6138,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2541,Z7093,Z2541,Z2541⟩,⟨Z3293,Z7806,Z3293,Z3293⟩⟩,⟨⟨(R u16 Z784 16),(R Z4548 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 Z1893 101),Z6371,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2697 u84 84),Z7251,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5139 u96 96),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2168,Z6680,Z2168,Z2168⟩,⟨(R u121 Z2942 121),Z7523,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z482,Z4164,Z482,Z482⟩,⟨Z1477,(R Z5782 u36 36),Z1477,Z1477⟩,⟨Z2382,Z6851,Z2382,Z2382⟩,⟨Z3173,Z7742,Z3173,Z3173⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),(R Z4366 u86 86),(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨Z1712,Z6194,Z1712,Z1712⟩,⟨Z2574,Z7139,Z2574,Z2574⟩,⟨Z3351,(R (R Z7824 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z866 65),Z4616,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1939 101),Z6520,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2771,Z7271,Z2771,Z2771⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3668,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z935 u84 84) u86 86),Z4690,(R (R Z935 u84 84) u86 86),(R (R Z935 u84 84) u86 86)⟩,⟨(R u101 Z2000 101),Z6571,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2833 120),Z7312,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3876,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1356,(R Z5265 u96 96),Z1356,Z1356⟩,⟨(R u37 Z2290 37),(R (R Z6757 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2978 121),(R (R Z7551 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4226,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1513,Z5991,Z1513,Z1513⟩,⟨Z2435,Z6875,Z2435,Z2435⟩,⟨Z3210,(R (R Z7769 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4448,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1813,Z6237,Z1813,Z1813⟩,⟨Z2606,Z7168,Z2606,Z2606⟩,⟨Z3417,Z7850,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1043 21),(R Z4939 u84 84),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u57 Z2076 57),Z6614,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2899 120),Z7362,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4080 u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1390 91),(R Z5453 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2335,Z6795,Z2335,Z2335⟩,⟨Z3074,Z7693,Z3074,Z3074⟩⟩,⟨⟨Z593,(R Z4290 u84 84),Z593,Z593⟩,⟨(R (R Z1548 u86 86) u96 96),Z6020,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2485 u80 80),Z7057,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3267,Z7788,Z3267,Z3267⟩⟩,⟨⟨Z766,(R Z4518 u96 96),Z766,Z766⟩,⟨(R Z1870 u108 108),Z6282,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2649,Z7207,Z2649,Z2649⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u6 Z1114 6),(R (R Z5091 u86 86) u96 96),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R Z2140 u44 44),(R (R Z6646 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2929 57),Z7385,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),(R Z5656 u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z6836,Z2367,Z2367⟩,⟨(R u121 Z3137 121),Z7720,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4338 u86 86),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1592 91),Z6146,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2551,(R (R Z7121 u44 44) u108 108),Z2551,Z2551⟩,⟨Z3302,Z7812,Z3302,Z3302⟩⟩,⟨⟨(R u16 Z793 16),(R Z4560 u36 36),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 Z1897 101),Z6377,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2714 37),Z7255,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5145 u96 96),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z6694,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2946,Z7529,Z2946,Z2946⟩⟩,⟨⟨Z491,Z4180,Z491,Z491⟩,⟨Z1496,Z5918,Z1496,Z1496⟩,⟨Z2392,Z6858,Z2392,Z2392⟩,⟨Z3181,Z7746,Z3181,Z3181⟩⟩,⟨⟨(R u6 Z679 6),(R (R Z4380 u87 87) u96 96),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R Z1737 u38 38),Z6203,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2581,Z7148,Z2581,Z2581⟩,⟨Z3372,(R (R Z7828 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z887,Z4644,Z887,Z887⟩,⟨(R u37 Z1961 37),Z6534,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2778 u38 38),(R (R Z7275 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),Z4708,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6578,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2858 u87 87),Z7343,(R Z2858 u87 87),(R Z2858 u87 87)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3882,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1377 27),(R (R Z5353 u36 36) u84 84),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2299,Z6761,Z2299,Z2299⟩,⟨(R u121 Z2982 121),Z7555,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4244,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1517,Z5998,Z1517,Z1517⟩,⟨Z2443,Z6882,Z2443,Z2443⟩,⟨Z3236,Z7773,Z3236,Z3236⟩⟩,⟨⟨Z724,(R Z4470 u96 96),Z724,Z724⟩,⟨Z1845,Z6258,Z1845,Z1845⟩,⟨Z2623,Z7177,Z2623,Z2623⟩,Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3739,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4957 u86 86),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z6619,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 (R u88 Z2903 88) 120),Z7371,(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4098,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1394,(R (R Z5467 u36 36) u86 86),Z1394,Z1394⟩,⟨Z2348,(R (R Z6799 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3100,(R (R Z7698 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4308 u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6104,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u57 Z2497 57),Z7065,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3274,(R (R Z7797 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨(R Z772 u80 80),(R Z4526 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 Z1882 37),Z6358,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7238,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3519⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3789,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u21 Z1162 21),(R Z5103 u87 87),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2160,(R (R Z6652 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u121 Z2933 121),Z7393,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z460,(R Z4150 u36 36),Z460,Z460⟩,⟨(R u21 Z1449 21),(R (R Z5711 u36 36) u96 96),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2371,(R (R Z6841 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u121 Z3144 121),Z7728,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z660,(R Z4346 u86 86),Z660,Z660⟩,⟨Z1659,Z6158,Z1659,Z1659⟩,⟨Z2558,Z7128,Z2558,Z2558⟩,⟨Z3317,Z7816,Z3317,Z3317⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4572 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1902 101),Z6390,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2732 101),Z7261,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1324,Z5158,Z1324,Z1324⟩,⟨Z2214,Z6732,Z2214,Z2214⟩,⟨(R u57 Z2950 57),Z7537,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z499,Z4188,Z499,Z499⟩,⟨Z1501,Z5938,Z1501,Z1501⟩,⟨Z2406,Z6862,Z2406,Z2406⟩,⟨Z3194,(R (R Z7750 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u16 Z683 16),(R Z4398 u87 87),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1759,Z6210,Z1759,Z1759⟩,⟨Z2586,(R (R Z7155 u44 44) u108 108),Z2586,Z2586⟩,⟨Z3378,(R (R Z7832 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z898,Z4656,Z898,Z898⟩,⟨(R u37 Z1971 37),(R (R Z6543 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2790 120),Z7280,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z918,Z4670,Z918,Z918⟩,⟨(R u101 Z1986 101),Z6554,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2817,Z7287,Z2817,Z2817⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3863,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1345,Z5176,Z1345,Z1345⟩,⟨Z2222,Z6743,Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7543,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z508,Z4206,Z508,Z508⟩,⟨Z1506,Z5964,Z1506,Z1506⟩,⟨Z2418,(R (R Z6867 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3201,Z7756,Z3201,Z3201⟩⟩,⟨⟨(R u6 Z688 6),Z4424,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1765,Z6222,Z1765,Z1765⟩,⟨Z2591,Z7160,Z2591,Z2591⟩,⟨Z3386,Z7838,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z4730,Z1003,Z1003⟩,⟨(R u120 Z2054 120),(R (R Z6601 u44 44) u108 108),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2891 120),Z7351,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z300,(R Z3915 u86 86),Z300,Z300⟩,⟨(R u91 Z1382 91),(R (R Z5379 u36 36) u84 84),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z6770,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7561,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4264 u84 84),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1525,Z6006,Z1525,Z1525⟩,⟨(R u16 Z2451 16),Z7044,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3258,(R (R Z7778 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z732 16),Z4488,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1856,(R (R Z6267 u44 44) u108 108),Z1856,Z1856⟩,⟨Z2639,Z7182,Z2639,Z2639⟩,Z3449⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3749,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u21 Z1100 21),(R (R Z5078 u36 36) u84 84),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2122,Z6625,Z2122,Z2122⟩,⟨(R u57 Z2917 57),Z7376,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1399 27),(R (R Z5546 u36 36) u87 87),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),Z6804,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3106 57),(R (R Z7713 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z622,(R Z4322 u86 86),Z622,Z622⟩,⟨(R u27 Z1564 27),Z6132,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z7090,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3288 u56 56),(R (R Z7802 u44 44) u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4542 u96 96),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1890 101),Z6368,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2684 120),Z7245,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5131,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2165 u108 108),Z6669,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2939 121),Z7516,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,⟨(R u21 Z1467 21),(R Z5774 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2379,Z6847,Z2379,Z2379⟩,⟨Z3160,Z7737,Z3160,Z3160⟩⟩,⟨⟨Z670,(R Z4360 u86 86),Z670,Z670⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6170,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2570,Z7135,Z2570,Z2570⟩,⟨Z3337,(R (R Z7821 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4598,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1934 101),(R (R Z6508 u44 44) u108 108),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2753,Z7268,Z2753,Z2753⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z4684,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u101 Z1997 101),Z6568,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2827 u56 56),Z7309,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3873,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1352,Z5184,Z1352,Z1352⟩,⟨(R u37 Z2284 37),Z6750,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2975 121),(R (R Z7548 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z512,(R Z4216 u36 36),Z512,Z512⟩,⟨Z1510,Z5986,Z1510,Z1510⟩,⟨Z2430,Z6871,Z2430,Z2430⟩,⟨Z3205,Z7760,Z3205,Z3205⟩⟩,⟨⟨Z704,Z4442,Z704,Z704⟩,⟨Z1799,Z6226,Z1799,Z1799⟩,⟨Z2597,Z7164,Z2597,Z2597⟩,⟨Z3408,Z7844,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1012 u24 24),Z4914,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u57 Z2067 57),Z6607,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7356,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4062 u86 86),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),(R Z5436 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z6774,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7688,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4280 u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1536,Z6014,Z1536,Z1536⟩,⟨Z2469,Z7050,Z2469,Z2469⟩,⟨Z3263,Z7782,Z3263,Z3263⟩⟩,⟨⟨Z763,Z4508,Z763,Z763⟩,⟨(R Z1866 u108 108),Z6274,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2645,Z7204,Z2645,Z2645⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1104 21),(R Z5085 u84 84),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2135,(R (R Z6642 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u57 Z2924 57),(R (R Z7380 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4130 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1403 27),(R Z5605 u96 96),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2362,Z6833,Z2362,Z2362⟩,⟨(R u57 Z3124 57),(R (R Z7717 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4330 u36 36) u86 86),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1571 27),(R (R Z6141 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2544,Z7094,Z2544,Z2544⟩,⟨(R u120 Z3295 120),Z7807,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4550 u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1894 101),Z6372,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2700,Z7252,Z2700,Z2700⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3824,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5141 u96 96),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2169 u108 108),Z6681,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2943 121),(R (R Z7524 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z484,Z4166,Z484,Z484⟩,⟨Z1483,Z5874,Z1483,Z1483⟩,⟨Z2383,Z6853,Z2383,Z2383⟩,⟨Z3174,Z7743,Z3174,Z3174⟩⟩,⟨⟨(R u16 Z674 16),(R Z4368 u86 86),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6196,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2577,Z7141,Z2577,Z2577⟩,⟨Z3352,(R (R Z7825 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z878 u85 85),Z4620,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1958,Z6521,Z1958,Z1958⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7272 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z936,Z4692,Z936,Z936⟩,⟨Z2011,Z6572,Z2011,Z2011⟩,⟨(R u120 Z2834 120),(R (R Z7313 u44 44) u108 108),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u72 Z185 72),Z3879,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1357,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1357,Z1357⟩,⟨(R u37 Z2291 37),Z6758,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z7552,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4230,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1514,Z5994,Z1514,Z1514⟩,⟨Z2437,Z6876,Z2437,Z2437⟩,⟨Z3211,Z7770,Z3211,Z3211⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4460,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1814,Z6238,Z1814,Z1814⟩,⟨Z2613,Z7169,Z2613,Z2613⟩,⟨Z3420,Z7851,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1044 21),(R (R Z4942 u36 36) u84 84),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2080 57),Z6616,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u120 (R u88 Z2900 88) 120),(R (R Z7363 u44 44) u108 108),(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4084 u36 36),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1391 91),(R (R (R Z5454 u36 36) u86 86) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,Z6796,Z2341,Z2341⟩,⟨(R Z3075 u44 44),Z7694,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z605,(R Z4292 u84 84),Z605,Z605⟩,⟨(R Z1549 u96 96),Z6021,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7058,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3268,Z7789,Z3268,Z3268⟩⟩,⟨⟨Z768,(R Z4520 u96 96),Z768,Z768⟩,⟨(R u37 Z1878 37),Z6285,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2651,(R (R Z7208 u44 44) u108 108),Z2651,Z2651⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u6 Z1115 6),(R (R Z5092 u36 36) u86 86),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z2148,(R (R Z6647 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u121 Z2930 121),Z7388,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4144,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1430 91),(R Z5660 u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z6837,Z2368,Z2368⟩,⟨(R u121 Z3138 121),Z7721,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z645,(R Z4342 u86 86),Z645,Z645⟩,⟨(R u91 Z1598 91),Z6150,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2553,Z7122,Z2553,Z2553⟩,⟨(R u120 Z3304 120),Z7813,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4564 u36 36),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1898 101),Z6378,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7256,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3839,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R Z5147 u96 96),Z1307,Z1307⟩,⟨Z2196,Z6696,Z2196,Z2196⟩,⟨(R u57 Z2947 57),Z7531,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z492,Z4182,Z492,Z492⟩,⟨(R Z1498 u85 85),Z5922,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2395,Z6859,Z2395,Z2395⟩,⟨Z3187,Z7747,Z3187,Z3187⟩⟩,⟨⟨(R u6 Z680 6),(R (R Z4384 u36 36) u87 87),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1750,Z6204,Z1750,Z1750⟩,⟨Z2582,(R (R Z7152 u44 44) u108 108),Z2582,Z2582⟩,⟨Z3373,(R (R Z7829 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z890,Z4646,Z890,Z890⟩,⟨(R u37 Z1962 37),Z6536,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2780 120),(R (R Z7276 u44 44) u108 108),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4722,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6582,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2886 120),Z7344,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3883,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),(R (R (R Z5363 u36 36) u84 84) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z6762,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2998,Z7556,Z2998,Z2998⟩⟩,⟨⟨(R u91 Z546 91),Z4246,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1518,Z5999,Z1518,Z1518⟩,⟨(R u16 Z2444 16),Z6883,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3237,Z7774,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z725 16),(R Z4472 u96 96),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1847,Z6260,Z1847,Z1847⟩,⟨Z2626,Z7178,Z2626,Z2626⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4959 u86 86),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2102 121),Z6620,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7372,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4100,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u27 Z1395 27),(R (R Z5468 u36 36) u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),Z6800,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3101 u108 108),Z7701,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4312 u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1554 27),Z6106,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),Z7085,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3276,(R (R Z7798 u44 44) u108 108),Z3276,Z3276⟩⟩,⟨⟨(R Z773 u80 80),(R Z4528 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1883 37),Z6360,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2674 120),Z7239,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u21 Z1163 21),(R Z5108 u87 87),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2161,Z6653,Z2161,Z2161⟩,⟨(R u121 Z2934 121),Z7395,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z463,(R Z4152 u36 36),Z463,Z463⟩,⟨(R u21 Z1455 21),(R (R Z5712 u36 36) u96 96),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2374,Z6842,Z2374,Z2374⟩,⟨(R u121 Z3149 121),Z7733,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z665,(R Z4348 u86 86),Z665,Z665⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6160,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2560,(R (R Z7130 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3319,Z7817,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4580 u36 36),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 Z1903 101),Z6393,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2734 101),Z7262,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,Z5165,Z1329,Z1329⟩,⟨(R Z2217 u108 108),Z6734,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7539 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z501,(R Z4194 u86 86),Z501,Z501⟩,⟨Z1502,Z5946,Z1502,Z1502⟩,⟨Z2407,(R (R Z6863 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3196,(R (R Z7751 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z684 16),(R Z4400 u87 87),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1760,Z6214,Z1760,Z1760⟩,⟨Z2587,(R (R Z7156 u44 44) u108 108),Z2587,Z2587⟩,⟨Z3380,Z7834,Z3380,Z3380⟩⟩,⟨⟨Z901,Z4662,Z901,Z901⟩,⟨(R u37 Z1972 37),(R (R Z6544 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2791 120),Z7281,(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,Z4672,Z929,Z929⟩,⟨(R u101 Z1987 101),Z6556,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2821,Z7288,Z2821,Z2821⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3864,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1347,Z5177,Z1347,Z1347⟩,⟨Z2276,Z6745,Z2276,Z2276⟩,⟨(R u57 Z2956 57),Z7545,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z509,(R Z4210 u96 96),Z509,Z509⟩,⟨Z1507,Z5965,Z1507,Z1507⟩,⟨Z2421,(R (R Z6868 u44 44) u108 108),Z2421,Z2421⟩,⟨Z3202,Z7757,Z3202,Z3202⟩⟩,⟨⟨(R u6 Z689 6),(R Z4428 u96 96),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R Z1786 u36 36),Z6223,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2592,Z7161,Z2592,Z2592⟩,⟨Z3388,Z7839,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z4732,Z1005,Z1005⟩,⟨(R u72 Z2055 72),(R (R Z6602 u44 44) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7353,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨Z317,Z4050,Z317,Z317⟩,⟨(R u91 Z1383 91),(R Z5431 u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z6771,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7564,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4270 u84 84) u96 96),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1526,Z6008,Z1526,Z1526⟩,⟨(R u16 Z2455 16),(R (R Z7046 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3259,(R (R Z7779 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z733 16),Z4490,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1857,Z6269,Z1857,Z1857⟩,⟨Z2641,Z7184,Z2641,Z2641⟩,Z3470⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3750,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 (R u6 Z1101 6) 21),(R Z5080 u84 84),(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z2124,Z6628,Z2124,Z2124⟩,⟨(R u57 Z2918 57),(R (R Z7377 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1400 27),(R Z5587 u96 96),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2356,Z6829,Z2356,Z2356⟩,⟨(R u57 Z3111 57),(R (R Z7714 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z628,(R Z4324 u86 86),Z628,Z628⟩,⟨(R u27 Z1565 27),Z6134,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2532 121),Z7091,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3291,Z7804,Z3291,Z3291⟩⟩,⟨⟨(R u16 Z781 16),(R Z4544 u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 Z1891 101),Z6369,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2685 120),Z7246,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5137,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2166 u108 108),Z6676,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2940 121),Z7519,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z480,Z4162,Z480,Z480⟩,⟨Z1470,(R Z5776 u36 36),Z1470,Z1470⟩,⟨Z2380,(R (R Z6849 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3166,Z7740,Z3166,Z3166⟩⟩,⟨⟨Z671,(R Z4362 u86 86),Z671,Z671⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6178,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2571,Z7136,Z2571,Z2571⟩,⟨Z3339,(R (R Z7822 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4600,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1936 101),Z6509,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2758,Z7269,Z2758,Z2758⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z933 u84 84),Z4686,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u101 Z1998 101),Z6569,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2829 u56 56),Z7310,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z174 72),Z3874,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1353,(R (R Z5212 u36 36) u86 86),Z1353,Z1353⟩,⟨(R u37 Z2285 37),Z6753,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2976 121),(R (R Z7549 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4220,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1511,Z5989,Z1511,Z1511⟩,⟨Z2432,Z6872,Z2432,Z2432⟩,⟨Z3206,Z7764,Z3206,Z3206⟩⟩,⟨⟨Z707,Z4444,Z707,Z707⟩,⟨Z1811,Z6228,Z1811,Z1811⟩,⟨Z2598,Z7165,Z2598,Z2598⟩,⟨Z3410,Z7846,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1014 u24 24),Z4920,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u57 Z2070 57),Z6609,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2896 120),Z7358,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4072,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),(R Z5440 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6776,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7690 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4284 u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1545,Z6016,Z1545,Z1545⟩,⟨Z2475,Z7051,Z2475,Z2475⟩,⟨Z3264,Z7783,Z3264,Z3264⟩⟩,⟨⟨Z764,Z4512,Z764,Z764⟩,⟨Z1867,Z6277,Z1867,Z1867⟩,⟨Z2646,Z7205,Z2646,Z2646⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R Z5089 u86 86),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z2136,(R (R Z6644 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u57 Z2926 57),(R (R Z7381 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4134 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1404 27),(R Z5607 u96 96),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,Z6834,Z2365,Z2365⟩,⟨(R u121 Z3132 121),Z7718,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4332 u36 36) u86 86),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1572 27),(R (R Z6142 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2547,Z7118,Z2547,Z2547⟩,⟨(R u120 Z3298 120),Z7808,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4552 u96 96),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1895 101),(R (R Z6374 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2703 37),Z7253,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5142 u96 96),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,Z6690,Z2170,Z2170⟩,⟨(R u121 Z2944 121),Z7525,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z485,Z4168,Z485,Z485⟩,⟨(R Z1494 u85 85),Z5886,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2386,(R (R Z6856 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3178,Z7744,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z675 16),(R Z4376 u87 87),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6198,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2579,Z7142,Z2579,Z2579⟩,⟨Z3353,(R (R Z7826 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z883,Z4628,Z883,Z883⟩,⟨(R u37 Z1959 37),Z6525,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7273 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z941 27),Z4700,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6574 u44 44) u108 108),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2837 120),Z7314,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z191 u84 84),Z3880,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1358,(R (R Z5322 u84 84) u86 86),Z1358,Z1358⟩,⟨(R u37 Z2294 37),Z6759,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2980 121),Z7553,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4232,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1515,Z5996,Z1515,Z1515⟩,⟨Z2438,Z6878,Z2438,Z2438⟩,⟨Z3219,Z7771,Z3219,Z3219⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4464,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1815,Z6249,Z1815,Z1815⟩,⟨Z2616,Z7170,Z2616,Z2616⟩,⟨Z3432,Z7852,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1046 21),(R Z4946 u84 84),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z2093 121),Z6617,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7366,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨(R Z352 u87 87),Z4088,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u91 Z1392 91),(R (R Z5457 u86 86) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,Z6797,Z2342,Z2342⟩,⟨(R Z3076 u44 44),Z7695,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4304 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6022,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7061 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3270,Z7790,Z3270,Z3270⟩⟩,⟨⟨Z770,(R Z4522 u96 96),Z770,Z770⟩,⟨(R u37 Z1879 37),Z6289,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2656,Z7209,Z2656,Z2656⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1160 21),(R Z5095 u86 86),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2150,(R (R Z6648 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u121 Z2931 121),Z7389,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z455,(R Z4146 u96 96),Z455,Z455⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5669 u36 36),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2369,Z6839,Z2369,Z2369⟩,⟨(R u121 Z3142 121),Z7723,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z647,(R Z4343 u86 86),Z647,Z647⟩,⟨(R u16 Z1622 16),Z6154,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2554,Z7124,Z2554,Z2554⟩,⟨(R u120 Z3307 120),Z7814,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4566 u36 36),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z1899 101),Z6382,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7257,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3840,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,(R Z5150 u36 36),Z1318,Z1318⟩,⟨Z2207,Z6709,Z2207,Z2207⟩,⟨(R u57 Z2948 57),(R (R Z7532 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z497,Z4184,Z497,Z497⟩,⟨(R Z1499 u85 85),Z5923,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2398,Z6860,Z2398,Z2398⟩,⟨Z3192,(R (R Z7748 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z681,(R Z4394 u87 87),Z681,Z681⟩,⟨Z1752,(R (R Z6206 u44 44) u108 108),Z1752,Z1752⟩,⟨Z2583,(R (R Z7153 u44 44) u108 108),Z2583,Z2583⟩,⟨Z3375,(R (R Z7830 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z894,Z4650,Z894,Z894⟩,⟨(R u37 Z1969 37),Z6538,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2781 120),Z7278,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z4724,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6590,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2888 120),(R (R Z7346 u44 44) u108 108),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3884,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),(R (R Z5375 u36 36) u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),Z6765,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2999,Z7558,Z2999,Z2999⟩⟩,⟨⟨(R u91 Z548 91),Z4248,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1519,(R (R Z6001 u44 44) u108 108),Z1519,Z1519⟩,⟨(R u16 Z2445 16),Z7037,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3245,Z7775,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z726 16),(R Z4476 u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1848,Z6261,Z1848,Z1848⟩,⟨Z2627,Z7179,Z2627,Z2627⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3743,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5014 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2106 121),Z6621,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 (R u88 Z2905 88) 120),Z7373,(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u80 80),Z4110,(R (R u72 (R Z401 u70 70) 72) u80 80),(R (R u72 (R Z401 u70 70) 72) u80 80)⟩,⟨(R u27 Z1396 27),(R (R Z5470 u36 36) u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),Z6801,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3102 u108 108),(R (R Z7705 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4316 u86 86) u87 87),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1558 27),Z6114,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2519 121),Z7086,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3277,(R (R Z7799 u44 44) u108 108),Z3277,Z3277⟩⟩,⟨⟨(R Z774 u80 80),(R Z4530 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1885 37),Z6362,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2676,(R (R Z7241 u44 44) u108 108),Z2676,Z2676⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),(R Z5116 u96 96),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2162,Z6654,Z2162,Z2162⟩,⟨(R u121 Z2936 121),Z7512,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,⟨(R u21 Z1456 21),(R (R Z5714 u36 36) u96 96),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2376,Z6843,Z2376,Z2376⟩,⟨(R u121 Z3150 121),(R (R Z7734 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z666,(R Z4350 u86 86),Z666,Z666⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6162,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2561,Z7131,Z2561,Z2561⟩,⟨Z3321,(R (R Z7818 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4584 u36 36),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 Z1904 101),Z6396,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2738 101),(R (R Z7265 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z1330,Z5172,Z1330,Z1330⟩,⟨(R Z2219 u108 108),Z6737,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),Z7540,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z504,(R Z4196 u86 86),Z504,Z504⟩,⟨Z1503,Z5958,Z1503,Z1503⟩,⟨Z2414,(R (R Z6864 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3198,(R (R Z7752 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u6 Z685 6) 16),(R Z4410 u87 87),(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨Z1761,Z6218,Z1761,Z1761⟩,⟨Z2588,(R (R Z7157 u44 44) u108 108),Z2588,Z2588⟩,⟨Z3382,Z7835,Z3382,Z3382⟩⟩,⟨⟨Z904,Z4664,Z904,Z904⟩,⟨(R u37 Z1973 37),Z6546,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2793 120),Z7282,(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4676,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u101 Z1995 101),Z6564,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2824,Z7290,Z2824,Z2824⟩⟩,⟨⟨(R Z165 u36 36),Z3866,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1350,Z5178,Z1350,Z1350⟩,⟨(R u37 Z2278 37),Z6746,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),(R (R Z7546 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z510,(R Z4212 u96 96),Z510,Z510⟩,⟨Z1508,Z5974,Z1508,Z1508⟩,⟨Z2427,Z6869,Z2427,Z2427⟩,⟨Z3203,Z7758,Z3203,Z3203⟩⟩,⟨⟨(R u6 Z691 6),(R Z4432 u36 36),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1787 u36 36),Z6224,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2593,Z7162,Z2593,Z2593⟩,⟨Z3390,Z7840,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1010 u24 24),(R Z4906 u86 86),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u120 (R u72 Z2056 72) 120),(R (R Z6604 u44 44) u108 108),(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u120 Z2893 120),Z7354,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z319,Z4052,Z319,Z319⟩,⟨(R u91 Z1384 91),(R (R Z5432 u86 86) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),(R (R Z6772 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7565,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z565,(R (R Z4272 u84 84) u96 96),Z565,Z565⟩,⟨Z1532,Z6009,Z1532,Z1532⟩,⟨Z2463,Z7047,Z2463,Z2463⟩,⟨Z3260,(R (R Z7780 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z739,Z4502,Z739,Z739⟩,⟨Z1860,Z6270,Z1860,Z1860⟩,⟨Z2642,Z7185,Z2642,Z2642⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1102 21),(R Z5082 u84 84),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2126,(R (R Z6630 u44 44) u108 108),Z2126,Z2126⟩,⟨(R u57 Z2921 57),(R (R Z7378 u44 44) u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4124,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1401 27),(R (R Z5598 u36 36) u96 96),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,Z6830,Z2358,Z2358⟩,⟨(R u57 Z3112 57),(R (R Z7715 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z630,(R (R Z4326 u86 86) u96 96),Z630,Z630⟩,⟨(R u27 Z1566 27),Z6136,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2537,Z7092,Z2537,Z2537⟩,⟨(R u120 Z3292 120),Z7805,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4546 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1892 101),Z6370,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2690 120),(R (R Z7250 u44 44) u108 108),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5138 u36 36) u96 96),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2167 u108 108),Z6678,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2941 121),Z7522,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z481,Z4163,Z481,Z481⟩,⟨Z1476,(R Z5780 u36 36),Z1476,Z1476⟩,⟨Z2381,Z6850,Z2381,Z2381⟩,⟨Z3172,(R (R Z7741 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z672 16),(R Z4364 u86 86),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6190,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2573,(R (R Z7138 u44 44) u108 108),Z2573,Z2573⟩,⟨Z3341,(R (R Z7823 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z859 65),Z4612,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1937 101),Z6517,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2762,Z7270,Z2762,Z2762⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z934 u86 86),Z4688,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1999 101),Z6570,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2830 u56 56),Z7311,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u72 Z178 72),Z3875,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1355,(R Z5236 u96 96),Z1355,Z1355⟩,⟨(R u37 Z2287 37),Z6756,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2977 121),(R (R Z7550 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z520 27),Z4222,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1512,Z5990,Z1512,Z1512⟩,⟨Z2434,Z6873,Z2434,Z2434⟩,⟨Z3208,Z7767,Z3208,Z3208⟩⟩,⟨⟨Z716,Z4446,Z716,Z716⟩,⟨Z1812,Z6232,Z1812,Z1812⟩,⟨Z2600,Z7167,Z2600,Z2600⟩,⟨Z3415,Z7848,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1015 u24 24),(R (R Z4937 u84 84) u86 86),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u57 Z2074 57),Z6613,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7361,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4078 u96 96),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1389 91),(R (R Z5443 u86 86) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z6777,Z2329,Z2329⟩,⟨Z3052,Z7691,Z3052,Z3052⟩⟩,⟨⟨(R Z589 u44 44),(R Z4288 u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1547 u86 86) u96 96),Z6018,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7052,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3265,Z7787,Z3265,Z3265⟩⟩,⟨⟨Z765,(R (R Z4516 u36 36) u96 96),Z765,Z765⟩,⟨(R Z1869 u108 108),Z6280,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2647,Z7206,Z2647,Z2647⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u6 Z1112 6),(R Z5090 u86 86),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R Z2138 u44 44),(R (R Z6645 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2928 57),(R (R Z7382 u44 44) u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1423 91),(R Z5610 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2366,Z6835,Z2366,Z2366⟩,⟨(R u121 Z3136 121),Z7719,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4334 u86 86),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1591 91),(R (R Z6143 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,Z7119,Z2548,Z2548⟩,⟨(R u120 Z3301 120),Z7810,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4556 u36 36),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 Z1896 101),(R (R Z6376 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7254,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5143 u96 96),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,Z6693,Z2181,Z2181⟩,⟨(R u121 Z2945 121),Z7528,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z488,Z4178,Z488,Z488⟩,⟨(R Z1495 u85 85),Z5898,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2388,Z6857,Z2388,Z2388⟩,⟨Z3180,Z7745,Z3180,Z3180⟩⟩,⟨⟨(R u6 Z676 6),(R (R Z4378 u87 87) u96 96),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6201,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2580,(R (R Z7145 u44 44) u108 108),Z2580,Z2580⟩,⟨Z3359,(R (R Z7827 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z885,Z4640,Z885,Z885⟩,⟨(R u37 Z1960 37),Z6528,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7274 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z944 27),Z4704,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6576 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2840 120),Z7317,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3881,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1364 27),(R (R Z5326 u84 84) u86 86),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2296 37),Z6760,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2981 121),Z7554,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4242,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1516,Z5997,Z1516,Z1516⟩,⟨(R u16 Z2439 16),Z6881,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3234,Z7772,Z3234,Z3234⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4468,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1817,Z6254,Z1817,Z1817⟩,⟨Z2621,Z7171,Z2621,Z2621⟩,Z3433⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u21 Z1051 21),(R (R Z4956 u36 36) u86 86),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2096 121),Z6618,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2902 120),(R (R Z7370 u44 44) u108 108),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4094,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u91 Z1393 91),(R (R Z5463 u86 86) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z6798,Z2345,Z2345⟩,⟨(R Z3099 u108 108),Z7696,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4306 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1551 u86 86),Z6102,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u57 Z2490 57),Z7064,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3271,Z7792,Z3271,Z3271⟩⟩,⟨⟨(R Z771 u80 80),(R Z4524 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1880 37),Z6357,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2662,Z7212,Z2662,Z2662⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1161 21),(R Z5099 u86 86),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2152,(R (R Z6650 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u121 Z2932 121),Z7390,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z459,(R Z4148 u96 96),Z459,Z459⟩,⟨Z1447,(R (R Z5710 u36 36) u96 96),Z1447,Z1447⟩,⟨Z2370,Z6840,Z2370,Z2370⟩,⟨(R u121 Z3143 121),Z7724,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z648,(R Z4344 u86 86),Z648,Z648⟩,⟨(R Z1628 u24 24),Z6156,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2557,Z7125,Z2557,Z2557⟩,⟨(R Z3313 u96 96),Z7815,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4568 u36 36),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1901 101),Z6386,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),(R (R Z7258 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3841,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1319,(R Z5152 u36 36),Z1319,Z1319⟩,⟨Z2211,Z6731,Z2211,Z2211⟩,⟨(R u57 Z2949 57),Z7536,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z498,Z4186,Z498,Z498⟩,⟨Z1500,Z5930,Z1500,Z1500⟩,⟨Z2404,Z6861,Z2404,Z2404⟩,⟨Z3193,(R (R Z7749 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R u16 (R u6 Z682 6) 16),(R Z4396 u87 87),(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨Z1754,Z6209,Z1754,Z1754⟩,⟨Z2584,(R (R Z7154 u44 44) u108 108),Z2584,Z2584⟩,⟨Z3376,(R (R Z7831 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z896,Z4652,Z896,Z896⟩,⟨(R u37 Z1970 37),(R (R Z6542 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,Z7279,Z2784,Z2784⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z4726,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2042,Z6593,Z2042,Z2042⟩,⟨(R u120 (R u88 Z2889 88) 120),Z7347,(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3886,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1380 91),(R (R Z5376 u36 36) u84 84),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z6768,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7559,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4254 u84 84) u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1520,(R (R Z6002 u44 44) u108 108),Z1520,Z1520⟩,⟨Z2449,Z7042,Z2449,Z2449⟩,⟨Z3251,(R (R Z7776 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z728 16),Z4480,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1850,Z6263,Z1850,Z1850⟩,⟨Z2630,Z7180,Z2630,Z2630⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5019 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2112,Z6622,Z2112,Z2112⟩,⟨(R u120 Z2906 120),Z7374,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,⟨(R u27 Z1397 27),(R Z5493 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2353 u38 38),Z6802,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3103 u108 108),Z7709,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z618,(R Z4318 u86 86),Z618,Z618⟩,⟨(R u27 Z1559 27),Z6116,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),(R (R Z7088 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3280,(R (R Z7800 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨(R Z775 u80 80),(R Z4532 u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6364,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2678 120),Z7242,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1173 u24 24),Z5120,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2163,Z6664,Z2163,Z2163⟩,⟨(R u121 Z2937 121),Z7513,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,⟨Z1457,(R Z5768 u36 36),Z1457,Z1457⟩,⟨Z2377,Z6844,Z2377,Z2377⟩,⟨Z3155,Z7735,Z3155,Z3155⟩⟩,⟨⟨Z668,(R Z4352 u86 86),Z668,Z668⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6166,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2563,Z7133,Z2563,Z2563⟩,⟨Z3322,(R (R Z7819 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z830,(R Z4588 u36 36),Z830,Z830⟩,⟨(R u101 Z1932 101),(R (R Z6505 u44 44) u108 108),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u101 Z2740 101),Z7266,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3591⟩⟩,⟨⟨⟨Z149,Z3861,Z149,Z149⟩,⟨Z1331,Z5173,Z1331,Z1331⟩,⟨(R Z2220 u108 108),(R (R Z6741 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),Z7541,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z506,(R Z4198 u87 87),Z506,Z506⟩,⟨Z1504,Z5960,Z1504,Z1504⟩,⟨Z2415,(R (R Z6865 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3199,(R (R Z7753 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u6 Z686 6) 16),(R Z4412 u87 87),(R u16 (R u6 Z686 6) 16),(R u16 (R u6 Z686 6) 16)⟩,⟨Z1762,Z6220,Z1762,Z1762⟩,⟨Z2589,Z7158,Z2589,Z2589⟩,⟨Z3384,Z7836,Z3384,Z3384⟩⟩,⟨⟨Z906,Z4666,Z906,Z906⟩,⟨(R u37 Z1974 37),Z6548,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2804 u86 86),Z7283,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29495 ok29495)
