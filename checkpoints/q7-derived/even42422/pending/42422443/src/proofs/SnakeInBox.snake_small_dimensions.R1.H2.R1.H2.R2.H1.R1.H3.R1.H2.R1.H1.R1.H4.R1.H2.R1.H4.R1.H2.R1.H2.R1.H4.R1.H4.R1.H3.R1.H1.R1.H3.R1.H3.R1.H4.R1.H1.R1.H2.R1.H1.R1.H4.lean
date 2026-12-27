import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s24188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561655914580) (lf 57349) (lf 57349)) (node (lf 132504104607919) (lf 135805256138832) (lf 132504104607919) (lf 132504104607919)) (node (lf 8265145767599913156766) (lf 8191345269503022563398) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590881)) (node (node (lf 14429659287) (lf 1080990364607496216) (lf 14429659287) (lf 14429659287)) (node (lf 8389091381) (lf 8191246158425383026700) (lf 8389091381) (lf 8389091381)) (lf 131407277777063) (lf 3408183)) (node (node (lf 2214830105) (lf 1080969475765305396) (lf 2214830105) (lf 2214830105)) (node (lf 1035941177416278210) (lf 7305703374689027883040) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1957999) (lf 3309935)) (node (node (lf 11879653541) (lf 1153057303689166860) (lf 11879653541) (lf 11879653541)) (node (lf 1108007568553853078) (lf 8560289139485441769508) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16443416757) (lf 963877533915988008))) (node (node (node (lf 1376408) (lf 1135023667417153620) (lf 1376408) (lf 1376408)) (node (lf 11363716797751741530148) (lf 693631312992616460) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 70925010313297) (lf 8707863122861712195676) (lf 70925010313297) (lf 70925010313297)) (lf 141304224751841)) (node (node (lf 102815008792731) (lf 1080989265364287516) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523358271) (lf 9445732841830971326476) (lf 8523358271) (lf 8523358271)) (lf 128108608659657) (lf 3162439)) (node (node (lf 1008894837821505688) (lf 136355549610104) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1794255) (lf 891800692518862880) (lf 1794255) (lf 1794255)) (lf 9372022478413690945710) (lf 3359103)) (node (node (lf 1417261) (lf 1112511164489383968) (lf 1417261) (lf 1417261)) (node (lf 6376087635) (lf 8191246178216592326704) (lf 6376087635) (lf 6376087635)) (lf 1121531563521933496) (lf 1026927928967725100))) (node (node (node (lf 1687726) (lf 1117015865977405536) (lf 1687726) (lf 1687726)) (node (lf 2023591) (lf 8707583855704349605900) (lf 2023591) (lf 2023591)) (lf 15369789603) (lf 3383707)) (node (node (lf 6241361933) (lf 8265006128515753967656) (lf 6241361933) (lf 6241361933)) (node (lf 1581121) (lf 8191093043734633545754) (lf 1581121) (lf 1581121)) (lf 136904835670185) (lf 3227993)) (node (node (lf 88255274414894044227608580) (lf 1080990369439334496) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7315496973) (lf 8707863089876363362336) (lf 7315496973) (lf 7315496973)) (lf 2056437) (lf 1035935126880305176)) (node (node (lf 15906218125) (lf 1112519960850972708) (lf 15906218125) (lf 15906218125)) (node (lf 123709890978005) (lf 8781650074967428808752) (lf 123709890978005) (lf 123709890978005)) (lf 8658067549) (lf 878307492533633076))) (node (node (node (lf 12147990675) (lf 139654083887171) (lf 12147990675) (lf 12147990675)) (node (lf 12953526425) (lf 8117360102938608271372) (lf 12953526425) (lf 12953526425)) (lf 130307497681061) (lf 3375401)) (node (node (lf 10805829787) (lf 9371810775139363586092) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933327044768) (lf 1044919782925271066) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13429720636300764741676) (lf 3408231)) (node (node (lf 11745435815) (lf 806241099718197260) (lf 11745435815) (lf 11745435815)) (node (lf 5839167571) (lf 90165322743844) (lf 5839167571) (lf 5839167571)) (lf 8121131093) (lf 1144021518205829148)) (node (node (lf 1958063) (lf 1153057306105086000) (lf 1958063) (lf 1958063)) (node (lf 53332690034719) (lf 140746078945348) (lf 53332690034719) (lf 53332690034719)) (lf 70927023726687) (lf 1026927929907249210)))) (node (node (node (node (lf 155655) (lf 126457260564582) (lf 155655) (lf 155655)) (node (lf 132504104607913) (lf 135805658841168) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332690051153) (lf 1062970465587003472) (lf 53332690051153) (lf 53332690051153)) (lf 14167680482238421467232)) (node (node (lf 963857191877664914) (lf 7084306414808068325404) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362510381) (lf 999876089399083020) (lf 4362510381) (lf 4362510381)) (lf 9076870068535266394278) (lf 3277117)) (node (node (lf 6510092321) (lf 1144046259230720058) (lf 6510092321) (lf 6510092321)) (node (lf 647245) (lf 8560081971703559094304) (lf 647245) (lf 647245)) (lf 13503516619794991923246) (lf 3424627)) (node (node (lf 12416589993) (lf 1112479278651703328) (lf 12416589993) (lf 12416589993)) (node (lf 5839167513) (lf 8781695104366632828964) (lf 5839167513) (lf 5839167513)) (lf 974951) (lf 131954482937896))) (node (node (node (lf 13423149208) (lf 1026938375871692886) (lf 13423149208) (lf 13423149208)) (node (lf 466983) (lf 8559982881516640485388) (lf 466983) (lf 466983)) (node (lf 6510223393) (lf 8781713150650979549278) (lf 6510223393) (lf 6510223393)) (lf 141304224555201)) (node (node (lf 981871590655615122) (lf 1080987066475216926) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 8781713105571002810380) (lf 8523341871) (lf 8523341871)) (lf 132506789404841) (lf 3162443)) (node (node (lf 1335331) (lf 9150548947436481200212) (lf 1335331) (lf 1335331)) (node (lf 1925339) (lf 8781541979780278698016) (lf 1925339) (lf 1925339)) (lf 141303419347177) (lf 3211649)) (node (node (lf 3288702989) (lf 1071955128343183392) (lf 3288702989) (lf 3288702989)) (node (lf 16846135515) (lf 990888681219424304) (lf 16846135515) (lf 16846135515)) (lf 8523833403) (lf 1116999921515298860))) (node (node (node (lf 5436088333) (lf 131956696973323) (lf 5436088333) (lf 5436088333)) (node (lf 3825639449) (lf 738667309266403340) (lf 3825639449) (lf 3825639449)) (lf 59930162520133) (lf 3260685)) (node (node (lf 10537361549) (lf 8412724196293774934056) (lf 10537361549) (lf 10537361549)) (node (lf 70922862469153) (lf 7305703371390492999706) (lf 70922862469153) (lf 70922862469153)) (lf 16040960235) (lf 3277149)) (node (node (lf 99517413531813) (lf 1080990369707769956) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 8781695102167609573408) (lf 1695823) (lf 1695823)) (lf 2056439) (lf 1144021517937393688)) (node (node (lf 1433647) (lf 1112497971423395888) (lf 1433647) (lf 1433647)) (node (lf 123709890928797) (lf 9445777897618454413360) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768221) (lf 1008913530995081268))) (node (node (node (lf 14295670941) (lf 1144052856904466556) (lf 14295670941) (lf 14295670941)) (node (lf 16711622809) (lf 8781442889593360089100) (lf 16711622809) (lf 16711622809)) (lf 134706081079461) (lf 3522857)) (node (node (lf 12819112095) (lf 1117002670294368300) (lf 12819112095) (lf 12819112095)) (node (lf 581699) (lf 8191345245313766752282) (lf 581699) (lf 581699)) (lf 139104396091621) (lf 3211625)) (node (node (lf 15503581351) (lf 1112497969007476748) (lf 15503581351) (lf 15503581351)) (node (lf 8043744303020015894674) (lf 1071946878650187812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566517) (lf 1026927928028200990)) (node (node (lf 26941189365801) (lf 135804584968260) (lf 26941189365801) (lf 26941189365801)) (node (lf 69825364418591) (lf 1071977664975962180) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106334) (lf 1135014320964337722)))) (node (node (node (node (lf 1335443) (lf 139651400097918) (lf 1335443) (lf 1335443)) (node (lf 1080969475564880040) (lf 1062970470351863900) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8657838175) (lf 1062971565098647632) (lf 8657838175) (lf 8657838175)) (lf 141304359002337)) (node (node (lf 1319065) (lf 7084324429206577840156) (lf 1319065) (lf 1319065)) (node (lf 8389140525) (lf 1152998479011381260) (lf 8389140525) (lf 8389140525)) (lf 1908841) (lf 3522881)) (node (node (lf 106113677910169) (lf 1080989267780206656) (lf 106113677910169) (lf 106113677910169)) (node (lf 876623) (lf 891800691847757856) (lf 876623) (lf 876623)) (lf 132507192058031) (lf 3408249)) (node (node (lf 11745468579) (lf 135800424005664) (lf 11745468579) (lf 11745468579)) (node (lf 8120967253) (lf 990888681219326000) (lf 8120967253) (lf 8120967253)) (lf 2023655) (lf 878297596391964716))) (node (node (node (lf 3020136461) (lf 1117010368419266646) (lf 3020136461) (lf 3020136461)) (node (lf 1515687) (lf 6051252709085342334988) (lf 1515687) (lf 1515687)) (lf 141302345474209) (lf 141303419248833)) (node (node (lf 18143888236557) (lf 8264952085320225423400) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575583) (lf 720660607338283034) (lf 12953575583) (lf 12953575583)) (lf 132506789388489) (lf 3342667)) (node (node (lf 1859747) (lf 1080987070233313366) (lf 1859747) (lf 1859747)) (node (lf 6241787981) (lf 1044923081460154400) (lf 6241787981) (lf 6241787981)) (lf 1153054011731837160) (lf 878287699444989976)) (node (node (lf 7315234853) (lf 1112485875990003748) (lf 7315234853) (lf 7315234853)) (node (lf 16846119067) (lf 1071953475720052784) (lf 16846119067) (lf 16846119067)) (lf 17114816731) (lf 109964250431534))) (node (node (node (lf 1204243) (lf 1135032463510175844) (lf 1204243) (lf 1204243)) (node (lf 3825541145) (lf 8191093036038052151308) (lf 3825541145) (lf 3825541145)) (lf 64328745918533) (lf 3162395)) (node (node (lf 14832378013) (lf 9372080988917983051816) (lf 14832378013) (lf 14832378013)) (node (lf 141300197744801) (lf 8781442897289941483546) (lf 141300197744801) (lf 141300197744801)) (lf 16846282987) (lf 3244383)) (node (node (lf 810742502202319010) (lf 1144050660901109880) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6375989319) (lf 7305703376888051138596) (lf 6375989319) (lf 6375989319)) (lf 2056403) (lf 878307490923020316)) (node (node (lf 1450159) (lf 1112510066051481648) (lf 1450159) (lf 1450159)) (node (lf 9298167940976811344076) (lf 990900775847247940) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224653533) (lf 1116999922052169780))) (node (node (node (lf 116560313417874) (lf 8265096191712208519192) (lf 116560313417874) (lf 116560313417874)) (node (lf 16845856923) (lf 990868890010025996) (lf 16845856923) (lf 16845856923)) (lf 1099008066820260004) (lf 3244337)) (node (node (lf 14966579355) (lf 9371981911925203976236) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565911115702338) (lf 738678305187987488) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 132507057627309) (lf 3195245)) (node (node (lf 89464347826477860678582308) (lf 999897532962947084) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16443482325) (lf 1044925280483409956) (lf 16443482325) (lf 16443482325)) (lf 16712114405) (lf 1135014319085289502)) (node (node (lf 3288703017) (lf 135805524607044) (lf 3288703017) (lf 3288703017)) (node (lf 105785658228184424395685918) (lf 1071984262045827140) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9408965512754617893054) (lf 963877535526600768)))) (node (node (node (node (lf 2483134469) (lf 1026937276360065108) (lf 2483134469) (lf 2483134469)) (node (lf 1532083) (lf 1153057310265835630) (lf 1532083) (lf 1532083)) (node (lf 70925010329633) (lf 1071984262045827152) (lf 70925010329633) (lf 70925010329633)) (lf 141304358969537)) (node (node (lf 85232590831888008332066826) (lf 8265006121918684200988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8389042205) (lf 9445723834631716569100) (lf 8389042205) (lf 8389042205)) (lf 66527500738601) (lf 3227973)) (node (node (lf 123705863938201) (lf 1144046259633373248) (lf 123705863938201) (lf 123705863938201)) (node (lf 1679555) (lf 1044923081460056096) (lf 1679555) (lf 1679555)) (lf 9372026984762366017710) (lf 3539321)) (node (node (lf 128654538801314) (lf 98417028759584) (lf 128654538801314) (lf 128654538801314)) (node (lf 1549291054145634328) (lf 1071953475719954480) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 113643749955258445950943288) (lf 109964250415148))) (node (node (node (lf 13691617421) (lf 1035951072684589152) (lf 13691617421) (lf 13691617421)) (node (lf 1466535) (lf 720652911562194956) (lf 1466535) (lf 1466535)) (lf 140752589668512) (lf 9482770504547611443392)) (node (node (lf 51129237069837) (lf 8264979106917989695528) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 8781370839695903424538) (lf 17114325179) (lf 17114325179)) (lf 128108474212521) (lf 3260753)) (node (node (lf 55528894308389) (lf 1080990368768245846) (lf 55528894308389) (lf 55528894308389)) (node (lf 7315497029) (lf 8191345248612301635616) (lf 7315497029) (lf 7315497029)) (lf 1153054011597586608) (lf 109964250251288)) (node (node (lf 11879686285) (lf 135800692539428) (lf 11879686285) (lf 11879686285)) (node (lf 105181121531399715726983244) (lf 8707854091473201627184) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2072701) (lf 1116999921649516590))) (node (node (node (lf 10403111059) (lf 1135033563021803622) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 9445471633052583362572) (lf 12416622761) (lf 12416622761)) (lf 107598382910851810972958756) (lf 3473695)) (node (node (lf 1302559) (lf 7084387488397454164012) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 999883785980379162) (lf 869299194036617376) (lf 869299194036617376)) (lf 68726792478821) (lf 3391845)) (node (node (lf 1368103) (lf 720652914179440652) (lf 1368103) (lf 1368103)) (node (lf 1695943) (lf 8560081973902582349860) (lf 1695943) (lf 1695943)) (lf 1728691) (lf 1008913529384468508)) (node (node (lf 12819243183) (lf 1112518862144634928) (lf 12819243183) (lf 12819243183)) (node (lf 9298154428528259072156) (lf 122052099571780) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1153060609606910172) (lf 109964250529850))) (node (node (node (lf 5838675991) (lf 9150548914451132366872) (lf 5838675991) (lf 5838675991)) (node (lf 4362559517) (lf 1071933684510654476) (lf 4362559517) (lf 4362559517)) (lf 61029808365639) (lf 3424565)) (node (node (lf 1318945) (lf 9372080991117006307372) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511682) (lf 8707601881097975398432) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8855504637150434525356) (lf 3211631)) (node (node (lf 10920940896786848227364) (lf 1112518859728715788) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6376054855) (lf 8191345250811324891172) (lf 6376054855) (lf 6376054855)) (lf 16980549845) (lf 878304193193394216)) (node (node (lf 106114751783085) (lf 135802974240838) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862815) (lf 999907975236288582) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841345) (lf 131954483134528))))) (node (node (node (node (node (lf 90117) (lf 117661167542358) (lf 90117) (lf 90117)) (node (lf 106114751766697) (lf 129754385449040) (lf 106114751766697) (lf 106114751766697)) (node (lf 9371954918371161129118) (lf 8707863110767084290118) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889590849)) (node (node (lf 10671546515) (lf 8264852999531353325596) (lf 10671546515) (lf 10671546515)) (node (lf 3959791645) (lf 8707754992490189996044) (lf 3959791645) (lf 3959791645)) (lf 128108608413863) (lf 3473719)) (node (node (lf 4362346525) (lf 1144046258828066868) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 792721500716531744) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 69826438324327) (lf 3482023)) (node (node (lf 128104984289445) (lf 98416626106394) (lf 128104984289445) (lf 128104984289445)) (node (lf 9076798001593970114710) (lf 8707863092075386617892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298276040562678857908) (lf 1008913530189774888))) (node (node (node (lf 1638552) (lf 1144030866671910996) (lf 1638552) (lf 1638552)) (node (lf 12416622757) (lf 693631313797922828) (lf 12416622757) (lf 12416622757)) (node (lf 53332555735073) (lf 8781650099156684619868) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751809)) (node (node (lf 102815008776339) (lf 1135039057962696732) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 8707908114877520871436) (lf 4228341791) (lf 4228341791)) (lf 128108608659625) (lf 3227975)) (node (node (lf 1008911880453079196) (lf 139654084493438) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1925327) (lf 8117459193125526880288) (lf 1925327) (lf 1925327)) (lf 132507192107241) (lf 3383707)) (node (node (lf 3288703013) (lf 1112516662047604768) (lf 3288703013) (lf 3288703013)) (node (lf 6376087579) (lf 8707755012281399296048) (lf 6376087579) (lf 6376087579)) (lf 1153058410315186360) (lf 1035935128222482476))) (node (node (node (lf 13825851550) (lf 1135030264486920288) (lf 13825851550) (lf 13825851550)) (node (lf 9076653869361316282518) (lf 8781370831999322030092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15504007331) (lf 3178765)) (node (node (lf 10805813403) (lf 9150449844055423057960) (lf 10805813403) (lf 10805813403)) (node (lf 4362477601) (lf 8560027925209495666714) (lf 4362477601) (lf 4362477601)) (lf 9150666052579048063144) (lf 3178845)) (node (node (lf 95119098552483) (lf 1117024664016584800) (lf 95119098552483) (lf 95119098552483)) (node (lf 15906611405) (lf 8781650066171335786528) (lf 15906611405) (lf 15906611405)) (lf 2007267) (lf 131954482806808)) (node (node (lf 130304007577741) (lf 1153057305299779620) (lf 130304007577741) (lf 130304007577741)) (node (lf 139103322218715) (lf 9445732861622180626480) (lf 139103322218715) (lf 139103322218715)) (lf 8389566573) (lf 109964250480692))) (node (node (node (lf 12147990681) (lf 139654084452478) (lf 12147990681) (lf 12147990681)) (node (lf 16711688377) (lf 8191147079233580695564) (lf 16711688377) (lf 16711688377)) (lf 134706081112293) (lf 3408169)) (node (node (lf 105014166282395) (lf 1026930677746794540) (lf 105014166282395) (lf 105014166282395)) (node (lf 1153027619828400288) (lf 1062934181703188506) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 13429788191944845393964) (lf 3424615)) (node (node (lf 15503532199) (lf 1112485874379390988) (lf 15503532199) (lf 15503532199)) (node (lf 14430150867) (lf 990882084149559332) (lf 14430150867) (lf 14430150867)) (lf 8121131061) (lf 878294296917508126)) (node (node (lf 16040452263) (lf 135802974158916) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701911) (lf 999920069864292420) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634747966) (lf 1035935129162006586)))) (node (node (node (node (lf 286727) (lf 16107765955) (lf 286727) (lf 286727)) (node (lf 864788446912544936) (lf 140749501890640) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 70925010329693) (lf 1071977664975962192) (lf 70925010329693) (lf 70925010329693)) (lf 14167680482238421270592)) (node (node (lf 1253401) (lf 9297915703657241051164) (lf 1253401) (lf 1253401)) (node (lf 4362510365) (lf 1044912086343876620) (lf 4362510365) (lf 4362510365)) (lf 9076843046387410583718) (lf 3350935)) (node (node (lf 88521357631641) (lf 8265105220901695832128) (lf 88521357631641) (lf 88521357631641)) (node (lf 745549) (lf 8707655924293503942688) (lf 745549) (lf 745549)) (lf 13503584176538449985582) (lf 3539315)) (node (node (lf 15637815465) (lf 806241101060374560) (lf 15637815465) (lf 15637815465)) (node (lf 8120967255) (lf 9445777891021384646692) (lf 8120967255) (lf 8120967255)) (lf 974935) (lf 1116999921246863400))) (node (node (node (lf 106507) (lf 1035945575126450262) (lf 106507) (lf 106507)) (node (lf 93696104730989123072213014) (lf 8707556834106585333772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010214945) (lf 141303956250849)) (node (node (lf 981886983818403986) (lf 1080990365010149406) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341855) (lf 9445804899425009385484) (lf 8523341855) (lf 8523341855)) (lf 136904835915977) (lf 3195211)) (node (node (lf 11208532131) (lf 9150593983432754987092) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173398220994) (lf 9445624766435030515744) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 132507057856689) (lf 3309953)) (node (node (lf 7315267629) (lf 1112519960582537248) (lf 7315267629) (lf 7315267629)) (node (lf 14832853147) (lf 999895880608383024) (lf 14832853147) (lf 14832853147)) (lf 17114833147) (lf 1135014320024813612))) (node (node (node (lf 5436219405) (lf 131956696973379) (lf 5436219405) (lf 5436219405)) (node (lf 8120639541) (lf 7305649320498383061004) (lf 8120639541) (lf 8120639541)) (lf 59930430971973) (lf 3293453)) (node (node (lf 14832345243) (lf 9298167911833444024360) (lf 14832345243) (lf 14832345243)) (node (lf 96718788228421268019740704) (lf 792718202181648410) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15906726115) (lf 3293533)) (node (node (lf 125905692598437) (lf 1117024664285020260) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436465223) (lf 8781713116566119088160) (lf 5436465223) (lf 5436465223)) (lf 2023651) (lf 878294296783290396)) (node (node (lf 61026184060967) (lf 98418102501424) (lf 61026184060967) (lf 61026184060967)) (node (lf 139103322218701) (lf 8781713125362212110384) (lf 139103322218701) (lf 139103322218701)) (lf 139105067180253) (lf 1026927929504596020))) (node (node (node (lf 98966516727954) (lf 6641584554839210524696) (lf 98966516727954) (lf 98966516727954)) (node (lf 1531963) (lf 9445525676248111906828) (lf 1531963) (lf 1531963)) (lf 1099008067021611234) (lf 3457327)) (node (node (lf 14966595743) (lf 1144024268058640428) (lf 14966595743) (lf 14966595743)) (node (lf 1630403) (lf 6493992592248802672672) (lf 1630403) (lf 1630403)) (lf 132507057823949) (lf 3228009)) (node (node (lf 1035923583082487970) (lf 98415686582284) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1744981) (lf 891802891542118436) (lf 1744981) (lf 1744981)) (lf 7852564533) (lf 1035935127282958366)) (node (node (lf 35737416622121) (lf 127555362160708) (lf 35737416622121) (lf 35737416622121)) (node (lf 105785658228184424664186958) (lf 1044957166320730180) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881521099734106302) (lf 1144021520219095098)))) (node (node (node (node (lf 1597587) (lf 963886881576763476) (lf 1597587) (lf 1597587)) (node (lf 434227) (lf 1112518865097424988) (lf 434227) (lf 434227)) (node (lf 6510338081) (lf 1071978764487606352) (lf 6510338081) (lf 6510338081)) (lf 141304359002305)) (node (node (lf 1515673) (lf 6862999529118679597084) (lf 1515673) (lf 1515673)) (node (lf 8389140509) (lf 8191345237617185357836) (lf 8389140509) (lf 8389140509)) (lf 66527500755045) (lf 3547567)) (node (node (lf 123705863954585) (lf 1080990367291850816) (lf 123705863954585) (lf 123705863954585)) (node (lf 876635) (lf 87966299488288) (lf 876635) (lf 876635)) (lf 140203907735727) (lf 3424633)) (node (node (lf 12550791341) (lf 891811143248035872) (lf 12550791341) (lf 12550791341)) (node (lf 6510256153) (lf 999895880608284720) (lf 6510256153) (lf 6510256153)) (lf 2023639) (lf 878300894926897196))) (node (node (node (lf 81000834017453136196747268) (lf 1135024766928781398) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1515671) (lf 6493974566855176880140) (lf 1515671) (lf 1515671)) (lf 140752589668572) (lf 9482770506747171700960)) (node (node (lf 2214830107) (lf 9150395800859894513704) (lf 2214830107) (lf 2214830107)) (node (lf 17114341567) (lf 720660608143589402) (lf 17114341567) (lf 17114341567)) (lf 132506789388457) (lf 3178833)) (node (node (lf 1351717) (lf 9150593984532266614870) (lf 1351717) (lf 1351717)) (node (lf 7315529805) (lf 1062937480238071840) (lf 7315529805) (lf 7315529805)) (lf 1085498367919587504) (lf 878294296514854936)) (node (node (lf 59926403915789) (lf 98417297096740) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029675162) (lf 1153018270220681264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816699) (lf 1008913530592428078))) (node (node (node (lf 1237139) (lf 1144039662764933220) (lf 1237139) (lf 1237139)) (node (lf 8120639529) (lf 8560027917512914272268) (lf 8120639529) (lf 8120639529)) (lf 59930162274341) (lf 3195163)) (node (node (lf 121506840682637) (lf 900815594528817196) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288670369) (lf 9445525683944693301274) (lf 106115288670369) (lf 106115288670369)) (lf 1958123) (lf 3277151)) (node (node (lf 1026915284316102818) (lf 1144052859924365436) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7449731143) (lf 792723699739787300) (lf 7449731143) (lf 7449731143)) (lf 2056371) (lf 109964250284060)) (node (node (lf 16040468655) (lf 1112511165563125808) (lf 16040468655) (lf 16040468655)) (node (lf 8265136760400524181660) (lf 999907975236206660) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104664527069) (lf 1135014320561684532))) (node (node (node (lf 116560313417880) (lf 9150539907251877609496) (lf 116560313417880) (lf 116560313417880)) (node (lf 1126004372998078618) (lf 999876089398984716) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1099008067021611172) (lf 3309873)) (node (node (lf 14966579351) (lf 1144046258291195948) (lf 14966579351) (lf 14966579351)) (node (lf 11953868503918561476612) (lf 8117306070738196004896) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 139104127590573) (lf 3244397)) (node (node (lf 10920940892388331929636) (lf 1112511163147206668) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 134155184283858) (lf 1062939679261327396) (lf 134155184283858) (lf 134155184283858)) (lf 16712114389) (lf 878296496611885096)) (node (node (lf 4362477613) (lf 130853897093188) (lf 4362477613) (lf 4362477613)) (node (lf 123710025162959) (lf 1071986461069115460) (lf 123710025162959) (lf 123710025162959)) (lf 2105473) (lf 1008913531800387648)))) (node (node (node (node (lf 4630618117) (lf 1035944475614822484) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 5903651734897633214476) (lf 1466531) (lf 1466531)) (node (lf 6510321745) (lf 1153049056546455632) (lf 6510321745) (lf 6510321745)) (lf 141304358904033)) (node (node (lf 85232590957989897477251082) (lf 1080969474154692636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11658900736126495326236) (lf 8560289126291302236172) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 1621353597059760168) (lf 3260741)) (node (node (lf 123708011454621) (lf 1035953272043389028) (lf 123708011454621) (lf 123708011454621)) (node (lf 1794253) (lf 1062937480237973536) (lf 1794253) (lf 1794253)) (lf 8855513644349823500462) (lf 3187075)) (node (node (lf 128655344124076) (lf 87968916832288) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794139) (lf 1153018270220582960) (lf 1794139) (lf 1794139)) (lf 1153058410315284712) (lf 954870334929666092))) (node (node (node (lf 112161730035853) (lf 131956428505099) (lf 112161730035853) (lf 112161730035853)) (node (lf 1564839) (lf 8117288045344570212364) (lf 1564839) (lf 1564839)) (lf 140752589652128) (lf 9482761497348356702400)) (node (node (lf 6241361947) (lf 9150422822457658785832) (lf 6241361947) (lf 6241361947)) (node (lf 12819226783) (lf 6493992588950267789338) (lf 12819226783) (lf 12819226783)) (lf 136905372803273) (lf 3293521)) (node (node (lf 55528894341157) (lf 1117024663345496150) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167947789) (lf 8707854082677108604960) (lf 5167947789) (lf 5167947789)) (lf 958563) (lf 954870333587488792)) (node (node (lf 15906250925) (lf 1044933530847346724) (lf 15906250925) (lf 15906250925)) (node (lf 105180088500219139439820828) (lf 8781641067768174051376) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 8389615725) (lf 1135014320159031342))) (node (node (node (lf 14161240211) (lf 1144040762276560998) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 792710504794947596) (lf 12416622745) (lf 12416622745)) (lf 107598678076773038304034852) (lf 3195173)) (node (node (lf 52229017165851) (lf 7896071249239915102252) (lf 52229017165851) (lf 52229017165851)) (node (lf 1153027620231119024) (lf 1071941381092048922) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 68726792429613) (lf 3457381)) (node (node (lf 3154452519) (lf 1112477078286237708) (lf 3154452519) (lf 3154452519)) (node (lf 1827023) (lf 8707655926492527198244) (lf 1827023) (lf 1827023)) (lf 9224480056518695862450) (lf 131954482839580)) (node (node (lf 16040468655) (lf 1071955129416925232) (lf 16040468655) (lf 16040468655)) (node (lf 9298167940976408625308) (lf 127550328799300) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1139548161054703836) (lf 954870335869190202))) (node (node (node (lf 5838725143) (lf 8412724187497681911832) (lf 5838725143) (lf 5838725143)) (node (lf 8389140539) (lf 1152998479011282956) (lf 8389140539) (lf 8389140539)) (lf 61029808136231) (lf 3473717)) (node (node (lf 18144022470681) (lf 1080989266572247086) (lf 18144022470681) (lf 18144022470681)) (node (lf 12027664488512300269574) (lf 8781388857392947822624) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9298240007368015970476) (lf 3244399)) (node (node (lf 11342766245) (lf 1071955127001006092) (lf 11342766245) (lf 11342766245)) (node (lf 1108007568553951430) (lf 8560280132286187012132) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980549813) (lf 878307491728326696)) (node (node (lf 132503030849709) (lf 120958292295760) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245099679) (lf 1062958370958999622) (lf 122610245099679) (lf 122610245099679)) (lf 70927023808609) (lf 1116999922857476160))))) (node (node (node (node (node (lf 155653) (lf 123158725681248) (lf 155653) (lf 155653)) (node (lf 132503030833321) (lf 135805524607056) (lf 132503030833321) (lf 132503030833321)) (node (lf 1843297) (lf 8781650087062056714310) (lf 1843297) (lf 1843297)) (lf 70926889394241)) (node (node (lf 14429642899) (lf 6641584557038233780252) (lf 14429642899) (lf 14429642899)) (node (lf 8389091373) (lf 9445624755439914237964) (lf 8389091373) (lf 8389091373)) (lf 131407143297191) (lf 3391803)) (node (node (lf 4362346521) (lf 1080969476167958586) (lf 4362346521) (lf 4362346521)) (node (lf 15638012103) (lf 8117360113933724549152) (lf 15638012103) (lf 15638012103)) (lf 69826438291503) (lf 3359091)) (node (node (lf 12416524453) (lf 135800021450778) (lf 12416524453) (lf 12416524453)) (node (lf 6510272597) (lf 8781650068370359042084) (lf 6510272597) (lf 6510272597)) (lf 991351) (lf 1026927928699289640))) (node (node (node (lf 1638568) (lf 1008923970718318603) (lf 1638568) (lf 1638568)) (node (lf 16443154597) (lf 8117261023746805940236) (lf 16443154597) (lf 16443154597)) (node (lf 70925010313249) (lf 9445732885811436437596) (lf 70925010313249) (lf 70925010313249)) (lf 141304224686305)) (node (node (lf 120409073901723) (lf 1144046257217454108) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 8781695091172493295628) (lf 8523341883) (lf 8523341883)) (lf 136905372803303) (lf 3260743)) (node (node (lf 1008911880453079192) (lf 8265105231896812109908) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1794243) (lf 8191246169420499304480) (lf 1794243) (lf 1794243)) (lf 132507192074417) (lf 3408255)) (node (node (lf 26941055082509) (lf 1062947929088426016) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967087323) (lf 8781541988576371720240) (lf 14967087323) (lf 14967087323)) (lf 2056315) (lf 131952938606636))) (node (node (node (lf 13825851550) (lf 1144037463741677664) (lf 13825851550) (lf 13825851550)) (node (lf 1515577) (lf 9445453618654073847820) (lf 1515577) (lf 1515577)) (lf 8634112179769926238370) (lf 3195149)) (node (node (lf 88521223397517) (lf 9298023796645367906344) (lf 88521223397517) (lf 88521223397517)) (node (lf 8657575985) (lf 8707601877799440515098) (lf 8657575985) (lf 8657575985)) (lf 1925227) (lf 3195229)) (node (node (lf 99517145063587) (lf 1135039062526099552) (lf 99517145063587) (lf 99517145063587)) (node (lf 14832738445) (lf 9445732852826087604256) (lf 14832738445) (lf 14832738445)) (lf 2007251) (lf 1116999920173121560)) (node (node (lf 130303739076749) (lf 98418102403120) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510733455517) (lf 8707908134668730171440) (lf 121510733455517) (lf 121510733455517)) (lf 8389501021) (lf 954870335466537012))) (node (node (node (lf 14295474329) (lf 1135043458626453624) (lf 14295474329) (lf 14295474329)) (node (lf 12416524441) (lf 8560081960708442816524) (lf 12416524441) (lf 12416524441)) (lf 130307766132901) (lf 3424553)) (node (node (lf 122606352326811) (lf 1035937877001551916) (lf 122606352326811) (lf 122606352326811)) (node (lf 1597507) (lf 1071941381092147226) (lf 1597507) (lf 1597507)) (lf 110016824868412175078228012) (lf 3457383)) (node (node (lf 11745419427) (lf 98415686483980) (lf 11745419427) (lf 11745419427)) (node (lf 14698602707) (lf 999889283538518052) (lf 14698602707) (lf 14698602707)) (lf 8389566565) (lf 878307491057238046)) (node (node (lf 16040583343) (lf 12013142084) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701903) (lf 1044956066809086020) (lf 69825498701903) (lf 69825498701903)) (lf 115457138711704186634616894) (lf 131954483085370)))) (node (node (node (node (lf 548871) (lf 136352865214584) (lf 548871) (lf 548871)) (node (lf 1080961229026328744) (lf 140754065293392) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332690051105) (lf 1153042459476590672) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002361)) (node (node (lf 1253527) (lf 6641602571436743295004) (lf 1253527) (lf 1253527)) (node (lf 8389140533) (lf 1062926485121794060) (lf 8389140533) (lf 8389140533)) (lf 9076870068535266164902) (lf 3408193)) (node (node (lf 106113677910173) (lf 1080987068756918336) (lf 106113677910173) (lf 106113677910173)) (node (lf 876621) (lf 8781442900588476366880) (lf 876621) (lf 876621)) (lf 13503584176538181550126) (lf 3252619)) (node (node (lf 15637881001) (lf 1112485875721568288) (lf 15637881001) (lf 15637881001)) (node (lf 6510272537) (lf 891809487940780080) (lf 6510272537) (lf 6510272537)) (lf 2040055) (lf 1135014319756378152))) (node (node (node (lf 221195) (lf 131955757334539) (lf 221195) (lf 221195)) (node (lf 1515699) (lf 8781343810401557757964) (lf 1515699) (lf 1515699)) (lf 141302345490653) (lf 141303956250817)) (node (node (lf 981886983952621714) (lf 6862999535715749363752) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575611) (lf 6051252716781923729434) (lf 12953575611) (lf 12953575611)) (lf 128108608430249) (lf 3244363)) (node (node (lf 1351843) (lf 8412724221582542372950) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 990879885126402080) (lf 1679437) (lf 1679437)) (lf 141303419347121) (lf 107214463729675)) (node (node (lf 59926672416781) (lf 792723697793630244) (lf 59926672416781) (lf 59926672416781)) (node (lf 14967070875) (lf 1044931877553176624) (lf 14967070875) (lf 14967070875)) (lf 16980598971) (lf 1144021519279570988))) (node (node (node (lf 5436219425) (lf 131956697751652) (lf 5436219425) (lf 5436219425)) (node (lf 4362543145) (lf 738667310071709708) (lf 4362543145) (lf 4362543145)) (lf 59930430971941) (lf 3326221)) (node (node (lf 121506572230797) (lf 1080989266169593896) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691323553) (lf 8117360110635189665818) (lf 106115691323553) (lf 106115691323553)) (lf 16846266603) (lf 3162463)) (node (node (lf 125906229469349) (lf 1135039062794535012) (lf 125906229469349) (lf 125906229469349)) (node (lf 6376005711) (lf 9445795903220870905888) (lf 6376005711) (lf 6376005711)) (lf 2023635) (lf 878300893853155356)) (node (node (lf 61027123601455) (lf 135801497845808) (lf 61027123601455) (lf 61027123601455)) (node (lf 139103322218653) (lf 9445804919216218685488) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719085) (lf 1035935128759353396))) (node (node (node (lf 116558702772370) (lf 6862945483724127797272) (lf 116558702772370) (lf 116558702772370)) (node (lf 11585104751532957909018) (lf 891789696731480076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1062977070778040484) (lf 3178801)) (node (node (lf 10671579287) (lf 1080987067414741036) (lf 10671579287) (lf 10671579287)) (node (lf 1728707) (lf 738678304382681120) (lf 1728707) (lf 1728707)) (lf 132507057823917) (lf 3309929)) (node (node (lf 1384489) (lf 135799081926668) (lf 1384489) (lf 1384489)) (node (lf 6241820741) (lf 990882084149657636) (lf 6241820741) (lf 6241820741)) (lf 7852433461) (lf 131954482855966)) (node (node (lf 3288719401) (lf 135805256138820) (lf 3288719401) (lf 3288719401)) (node (lf 105784551419033653416149022) (lf 1062971565098647620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099733975230) (lf 109964250579008)))) (node (node (node (node (lf 1597603) (lf 1008922871206674443) (lf 1597603) (lf 1597603)) (node (lf 483379) (lf 1112519965414375528) (lf 483379) (lf 483379)) (node (lf 70925010329681) (lf 1153043558988234832) (lf 70925010329681) (lf 70925010329681)) (lf 141304358969585)) (node (node (lf 12416458905) (lf 7084360458003596869660) (lf 12416458905) (lf 12416458905)) (node (lf 3557138461) (lf 8707854071681992327180) (lf 3557138461) (lf 3557138461)) (lf 57731273498665) (lf 3178821)) (node (node (lf 123708011454623) (lf 1117024661869101120) (lf 123708011454623) (lf 123708011454623)) (node (lf 99740291233317385855844362) (lf 990879885126303776) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 140203773452463) (lf 3449251)) (node (node (lf 15772016813) (lf 1112497970349654048) (lf 15772016813) (lf 15772016813)) (node (lf 8120868889) (lf 1044931877553078320) (lf 8120868889) (lf 8120868889)) (lf 2039929) (lf 878304193461829676))) (node (node (node (lf 11544002701) (lf 1144031966183538774) (lf 11544002701) (lf 11544002701)) (node (lf 2023609) (lf 720652910756888588) (lf 2023609) (lf 2023609)) (lf 123709958095008) (lf 9482770506747171700928)) (node (node (lf 51129505521691) (lf 9297969753449839362088) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325103) (lf 8117288053041151606810) (lf 12819325103) (lf 12819325103)) (lf 136904835899593) (lf 3211601)) (node (node (lf 29140078370853) (lf 9371954913417183887446) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436448781) (lf 1071944679627030560) (lf 5436448781) (lf 5436448781)) (lf 1153054011731837104) (lf 878296495538143256)) (node (node (lf 7315234829) (lf 1112497970618089508) (lf 7315234829) (lf 7315234829)) (node (lf 1810525) (lf 8191345257408394657840) (lf 1810525) (lf 1810525)) (lf 16846119099) (lf 1035935128356700206))) (node (node (node (lf 1269907) (lf 131956831969382) (lf 1269907) (lf 1269907)) (node (lf 8120639513) (lf 8707601870102859120652) (lf 8120639513) (lf 8120639513)) (lf 107598678076773038304280644) (lf 3293467)) (node (node (lf 14832345229) (lf 6862999537914772619308) (lf 14832345229) (lf 14832345229)) (node (lf 141300197695649) (lf 84667764604954) (lf 141300197695649) (lf 141300197695649)) (lf 1925347) (lf 3318163)) (node (node (lf 1026919682362613922) (lf 720652909616037900) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7449862223) (lf 8117360116132747804708) (lf 7449862223) (lf 7449862223)) (lf 1859795) (lf 954870333855924252)) (node (node (lf 11879702695) (lf 1044933531652653104) (lf 11879702695) (lf 11879702695)) (node (lf 9298167940976811344028) (lf 1062958370958917700) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1153060609606975724) (lf 1144021519816441908))) (node (node (node (lf 1237015) (lf 8265105198911463276568) (lf 1237015) (lf 1237015)) (node (lf 4362559541) (lf 1044912086343778316) (lf 4362559541) (lf 4362559541)) (lf 1892455) (lf 3375413)) (node (node (lf 14966841503) (lf 9298276000423524368428) (lf 14966841503) (lf 14966841503)) (node (lf 11953940561512599404548) (lf 8191093047033168429088) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9298240007368016167116) (lf 3260781)) (node (node (lf 10920940896786378440740) (lf 1112516660705427468) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1761367) (lf 1071946878650286116) (lf 1761367) (lf 1761367)) (lf 16712114357) (lf 878297596123529256)) (node (node (lf 4362477609) (lf 135805658841156) (lf 4362477609) (lf 4362477609)) (node (lf 140202833862871) (lf 1153051255569743940) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841401) (lf 1026927930309902400)))) (node (node (node (node (lf 4630814725) (lf 131955624009812) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 6051225687487578062860) (lf 1466515) (lf 1466515)) (node (lf 8657838173) (lf 1071986461069115472) (lf 8657838173) (lf 8657838173)) (lf 141304358904001)) (node (node (lf 85232590957988797898440714) (lf 963880281889751068) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362592315) (lf 8707863078881247084556) (lf 4362592315) (lf 4362592315)) (lf 1621361843598295080) (lf 3293509)) (node (node (lf 123708011454617) (lf 131956697792612) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925325) (lf 1071944679626932256) (lf 1925325) (lf 1925325)) (lf 9372026984762365821102) (lf 3219847)) (node (node (lf 128655344107682) (lf 135800424103968) (lf 128655344107682) (lf 128655344107682)) (node (lf 6376104027) (lf 891809488611885104) (lf 6376104027) (lf 6376104027)) (lf 9445854497302812360888) (lf 963877534184423468))) (node (node (node (lf 1425566) (lf 131956428505155) (lf 1425566) (lf 1425566)) (node (lf 1564823) (lf 8191075021639542636556) (lf 1564823) (lf 1564823)) (lf 6913040483) (lf 3318163)) (node (node (lf 2214830093) (lf 9297996775047603634216) (lf 2214830093) (lf 2214830093)) (node (lf 17114325167) (lf 738675006653104154) (lf 17114325167) (lf 17114325167)) (lf 136905372803241) (lf 3178841)) (node (node (lf 88253503491431971867082756) (lf 1144046261109768278) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7315628109) (lf 8781641058972081029152) (lf 7315628109) (lf 7315628109)) (lf 111830139851395718072385586) (lf 963877532842246168)) (node (node (lf 11611185293) (lf 1112516662316040228) (lf 11611185293) (lf 11611185293)) (node (lf 105181121531399715726917660) (lf 9445723854422925869104) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70926889492573) (lf 1144021519413788718))) (node (node (node (lf 10537345171) (lf 136355549569144) (lf 10537345171) (lf 10537345171)) (node (lf 16711622837) (lf 7305703363693911605260) (lf 16711622837) (lf 16711622837)) (lf 130307766132963) (lf 3227941)) (node (node (lf 10551960982613844549654) (lf 9150449846254446313516) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1153027620231119008) (lf 990876586591518746) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13429788191944845590604) (lf 3539301)) (node (node (lf 6912548903) (lf 806234502648332300) (lf 6912548903) (lf 6912548903)) (node (lf 1958095) (lf 8781442902787499622436) (lf 1958095) (lf 1958095)) (lf 8389599349) (lf 1116999920441557020)) (node (node (lf 1433767) (lf 1112519961656279088) (lf 1433767) (lf 1433767)) (node (lf 1826911) (lf 129749620490308) (lf 1826911) (lf 1826911)) (lf 1153060609204256988) (lf 963877535123947578))) (node (node (node (lf 10268893331) (lf 9150593950447406153752) (lf 10268893331) (lf 10268893331)) (node (lf 3959857197) (lf 891789697402585100) (lf 3959857197) (lf 3959857197)) (lf 108203214782563847118798886) (lf 3522869)) (node (node (lf 2214846489) (lf 1080990366083891246) (lf 2214846489) (lf 2214846489)) (node (lf 12027736546106338197510) (lf 9445471644047699640352) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9298226494919463764140) (lf 3260783)) (node (node (lf 11879653543) (lf 1112519959240359948) (lf 11879653543) (lf 11879653543)) (node (lf 1108007568553951382) (lf 8707854084876131860516) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443547861) (lf 109964250382376)) (node (node (lf 106114751783081) (lf 135804450734160) (lf 106114751783081) (lf 106114751783081)) (node (lf 140202699579551) (lf 1071965570347958342) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808577) (lf 1135014321366990912))))) (node (node (node (node (node (lf 90119) (lf 125357748936804) (lf 90119) (lf 90119)) (node (lf 132504104607917) (lf 130853897093200) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338141) (lf 999920069864292432) (lf 6510338141) (lf 6510338141)) (lf 70926620958785)) (node (node (lf 14429708439) (lf 6862945485923151052828) (lf 14429708439) (lf 14429708439)) (node (lf 8389091357) (lf 990868890010124300) (lf 8389091357) (lf 8389091357)) (lf 9076870068535266394310) (lf 3440955)) (node (node (lf 6509830169) (lf 1080987068354265146) (lf 6509830169) (lf 6509830169)) (node (lf 15570903238) (lf 8191147090228696973344) (lf 15570903238) (lf 15570903238)) (lf 13503584176538450182222) (lf 3391859)) (node (node (lf 15637749925) (lf 806234503990509600) (lf 15637749925) (lf 15637749925)) (node (lf 8120885333) (lf 8707908128071660404772) (lf 8120885333) (lf 8120885333)) (lf 1040503) (lf 1035935127954047016))) (node (node (node (lf 13423149208) (lf 1008923977362178134) (lf 13423149208) (lf 13423149208)) (node (lf 1098979476296319140) (lf 8191048000041778364428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8657838161) (lf 8707908158857985982556) (lf 8657838161) (lf 8657838161)) (lf 141304224686273)) (node (node (lf 837756402579759250) (lf 9297915704756752678942) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228243487) (lf 9445777877827245113356) (lf 4228243487) (lf 4228243487)) (lf 132506789404873) (lf 3293511)) (node (node (lf 1008911880453062808) (lf 1080981572540874836) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1925315) (lf 8707755003485306273824) (lf 1925315) (lf 1925315)) (lf 141303419363505) (lf 3441023)) (node (node (lf 59926672416805) (lf 1112518861070893088) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832853203) (lf 9445624775231123537968) (lf 14832853203) (lf 14832853203)) (lf 8523849851) (lf 131954482970668))) (node (node (node (lf 3288604685) (lf 1035953271707844708) (lf 3288604685) (lf 3288604685)) (node (lf 3825639465) (lf 6493992581253686394892) (lf 3825639465) (lf 3825639465)) (lf 1876069) (lf 3244301)) (node (node (lf 121506840682651) (lf 8265105207707556298792) (lf 121506840682651) (lf 121506840682651)) (node (lf 8657575969) (lf 792718201376342042) (lf 8657575969) (lf 8657575969)) (lf 7449976939) (lf 3244381)) (node (node (lf 125906229436579) (lf 1144046261780856928) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906480269) (lf 8707908125872637149216) (lf 15906480269) (lf 15906480269)) (lf 2007219) (lf 1135014318682636312)) (node (node (lf 1062946280693858444) (lf 135801497747504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 139103322218709) (lf 8781695110963702595632) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768237) (lf 963877534721294388))) (node (node (node (lf 14295670937) (lf 1144050657881211000) (lf 14295670937) (lf 14295670937)) (node (lf 16711622825) (lf 8707655913298387664908) (lf 16711622825) (lf 16711622825)) (lf 134705812644005) (lf 3457321)) (node (node (lf 10805829783) (lf 131954818514988) (lf 10805829783) (lf 10805829783)) (node (lf 565315) (lf 1153006175592775706) (lf 565315) (lf 565315)) (lf 13429788191944442740780) (lf 3539303)) (node (node (lf 15503515811) (lf 135799081828364) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 1044925280483311652) (lf 14430134419) (lf 14430134419)) (lf 8389566549) (lf 109964250300446)) (node (node (lf 1450033) (lf 16576544836) (lf 1450033) (lf 1450033)) (node (lf 69825498701855) (lf 1062970465587003460) (lf 69825498701855) (lf 69825498701855)) (lf 141304358887647) (lf 1116999922454822970)))) (node (node (node (node (lf 286739) (lf 138551888470140) (lf 286739) (lf 286739)) (node (lf 1080969475564880044) (lf 1112511168515915868) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510338129) (lf 1044957166320730192) (lf 6510338129) (lf 6510338129)) (lf 141304359002353)) (node (node (lf 10805780631) (lf 6862963500321660567580) (lf 10805780631) (lf 10805780631)) (node (lf 4362444829) (lf 1071933684510752780) (lf 4362444829) (lf 4362444829)) (lf 9076870067985174806694) (lf 3440961)) (node (node (lf 123705863954589) (lf 9371954901322555981888) (lf 123705863954589) (lf 123705863954589)) (node (lf 745551) (lf 9445525687243228184608) (lf 745551) (lf 745551)) (lf 140203907735783) (lf 3375481)) (node (node (lf 8560118009301034123428) (lf 98417028661280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8120885273) (lf 96762392510512) (lf 8120885273) (lf 8120885273)) (lf 2089207) (lf 1144021519011135528))) (node (node (node (lf 1155085) (lf 131955758227542) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 9445426597056309575692) (lf 1564857) (lf 1564857)) (lf 123710025212065) (lf 141303956119745)) (node (node (lf 1286173) (lf 7084360464600666636328) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 6493974574551758274586) (lf 12953575599) (lf 12953575599)) (lf 136905372803301) (lf 3293515)) (node (node (lf 1368227) (lf 8486511197877514797142) (lf 1368227) (lf 1368227)) (node (lf 5436448837) (lf 999887084515360800) (lf 5436448837) (lf 5436448837)) (lf 141303419314353) (lf 117660831105035)) (node (node (lf 3020201997) (lf 806241101328810020) (lf 3020201997) (lf 3020201997)) (node (lf 14698569883) (lf 1062946276331094064) (lf 14698569883) (lf 14698569883)) (lf 17114816747) (lf 878307492130979886))) (node (node (node (lf 149538950479904) (lf 1117018065000661092) (lf 149538950479904) (lf 149538950479904)) (node (lf 8120705081) (lf 8117306059743079727116) (lf 8120705081) (lf 8120705081)) (lf 57731139018789) (lf 3440913)) (node (node (lf 10805813389) (lf 9298275998224501112872) (lf 10805813389) (lf 10805813389)) (node (lf 141300197744817) (lf 8191147086930162090010) (lf 141300197744817) (lf 141300197744817)) (lf 1941739) (lf 3211615)) (node (node (lf 125906229502117) (lf 1144046262183510118) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 792723698934480932) (lf 7449747535) (lf 7449747535)) (lf 2056419) (lf 878304192388087836)) (node (node (lf 1360147564766552102) (lf 990890336124108848) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 139103053717661) (lf 108857020432452) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719069) (lf 131954483036212))) (node (node (node (lf 116560313385106) (lf 7896161310237346398232) (lf 116560313385106) (lf 116560313385106)) (node (lf 12819325083) (lf 76971183210508) (lf 12819325083) (lf 12819325083)) (lf 1099005867797004452) (lf 3211569)) (node (node (lf 12819095707) (lf 1080989266438029356) (lf 12819095707) (lf 12819095707)) (node (lf 1859779) (lf 7305649331493499338784) (lf 1859779) (lf 1859779)) (lf 139104396091565) (lf 3178861)) (node (node (lf 57727649128485) (lf 990890333708189708) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832804051) (lf 999889283538616356) (lf 14832804051) (lf 14832804051)) (lf 16980582645) (lf 1116999920575774750)) (node (node (lf 4362477615) (lf 129754385449028) (lf 4362477615) (lf 4362477615)) (node (lf 105785658228184424664121374) (lf 1071978764487606340) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881518900173848766) (lf 954870336271843392)))) (node (node (node (node (lf 13020446866) (lf 1008922877850550356) (lf 13020446866) (lf 13020446866)) (node (lf 1482931) (lf 1153052358504087662) (lf 1482931) (lf 1482931)) (node (lf 53332689952801) (lf 1062977062656868432) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969569)) (node (node (lf 1269787) (lf 7084387479601361141788) (lf 1269787) (lf 1269787)) (node (lf 8389042221) (lf 8781641047976964751372) (lf 8389042221) (lf 8389042221)) (lf 66527500754985) (lf 3195205)) (node (node (lf 106113677893785) (lf 1135039060378615872) (lf 106113677893785) (lf 106113677893785)) (node (lf 1695949) (lf 999887084515262496) (lf 1695949) (lf 1695949)) (lf 9372026984762366017742) (lf 3473785)) (node (node (lf 12550774947) (lf 87966299349024) (lf 12550774947) (lf 12550774947)) (node (lf 8120967193) (lf 1062946276330995760) (lf 8120967193) (lf 8120967193)) (lf 8658034793) (lf 878307491996762156))) (node (node (node (lf 13691486349) (lf 1026943873429831776) (lf 13691486349) (lf 13691486349)) (node (lf 1564851) (lf 7305631306099873546252) (lf 1564851) (lf 1564851)) (lf 1153045214564941984) (lf 9482770506746634698944)) (node (node (lf 1946378253) (lf 7084387486198430908456) (lf 1946378253) (lf 1946378253)) (node (lf 12819325087) (lf 8707583863400931000346) (lf 12819325087) (lf 12819325087)) (lf 136904835899561) (lf 3244369)) (node (node (lf 55528357437477) (lf 1080989269256601686) (lf 55528357437477) (lf 55528357437477)) (node (lf 6241755205) (lf 1153009474127659040) (lf 6241755205) (lf 6241755205)) (lf 1153054011731804336) (lf 878307490654584856)) (node (node (lf 11879686309) (lf 98417297195044) (lf 11879686309) (lf 11879686309)) (node (lf 68725987057755) (lf 8560280138883256778800) (lf 68725987057755) (lf 68725987057755)) (lf 9372081034554964132026) (lf 131954482987054))) (node (node (node (lf 1728659) (lf 1117019164512288870) (lf 1728659) (lf 1728659)) (node (lf 12953526453) (lf 8781388846397831544844) (lf 12953526453) (lf 12953526453)) (lf 107598678076773038304280612) (lf 3326235)) (node (node (lf 990879889489084556) (lf 7084360466799689891884) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197630113) (lf 990876586591420442) (lf 141300197630113) (lf 141300197630113)) (lf 1941613) (lf 3375461)) (node (node (lf 1026919682631049378) (lf 806232303625043980) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14966972615) (lf 8191147092427720228900) (lf 14966972615) (lf 14966972615)) (lf 1859763) (lf 963877533110681628)) (node (node (lf 131403519221927) (lf 1062947930162167856) (lf 131403519221927) (lf 131403519221927)) (node (lf 9298167940976811278492) (lf 120952453726276) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1153060609606975708) (lf 878307492936286266))) (node (node (node (lf 2080579607) (lf 1080981568514342936) (lf 2080579607) (lf 2080579607)) (node (lf 4362559533) (lf 1062926485121695756) (lf 4362559533) (lf 4362559533)) (lf 61029942616135) (lf 3391797)) (node (node (lf 8191210140627843104918) (lf 9372062976718496792620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 8560027928508030550048) (lf 1630279) (lf 1630279)) (lf 9298240007368016167084) (lf 3309933)) (node (node (lf 10920940896786848227366) (lf 1062947927746248716) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5839151175) (lf 1153011673150914596) (lf 5839151175) (lf 5839151175)) (lf 16980549861) (lf 878300894658461736)) (node (node (lf 11215908654132681343016) (lf 108863664291910) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123710025162911) (lf 990900775847329862) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841377) (lf 1035935129564659776)))) (node (node (node (node (lf 13490266265) (lf 1117009268907638868) (lf 13490266265) (lf 13490266265)) (node (lf 1482805) (lf 6493947545257412608012) (lf 1482805) (lf 1482805)) (node (lf 6510321697) (lf 1153052355081388112) (lf 6510321697) (lf 6510321697)) (lf 141304224751857)) (node (node (lf 87421711769747) (lf 1080987066340999196) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592303) (lf 8781650055176219508748) (lf 4362592303) (lf 4362592303)) (lf 136904835916005) (lf 3342661)) (node (node (lf 864779649745649816) (lf 131956832010342) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1695939) (lf 1153009474127560736) (lf 1695939) (lf 1695939)) (lf 9372026984762097385646) (lf 3416479)) (node (node (lf 128655344124066) (lf 999897534305124384) (lf 128655344124066) (lf 128655344124066)) (node (lf 6241869851) (lf 8117459201921619902512) (lf 6241869851) (lf 6241869851)) (lf 1153058410315284664) (lf 1008913530458210348))) (node (node (node (lf 1687710) (lf 131956429316192) (lf 1687710) (lf 1687710)) (node (lf 2023615) (lf 8560009903114404757516) (lf 2023615) (lf 2023615)) (lf 15504023779) (lf 3547567)) (node (node (lf 6241394717) (lf 7822284270745919422504) (lf 6241394717) (lf 6241394717)) (node (lf 17114325151) (lf 8117306067439661121562) (lf 17114325151) (lf 17114325151)) (lf 132506789159081) (lf 3211609)) (node (node (lf 88255274378863047984037892) (lf 1080989269927690336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241755149) (lf 9445723845626832846880) (lf 6241755149) (lf 6241755149)) (lf 2023669) (lf 1008913529116033048)) (node (node (lf 15906218149) (lf 1112518861339328548) (lf 15906218149) (lf 15906218149)) (node (lf 105181121517887267174711324) (lf 8707863098672456384560) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 8658067565) (lf 878304193998700596))) (node (node (node (lf 12147957907) (lf 138554572824700) (lf 12147957907) (lf 12147957907)) (node (lf 12953526441) (lf 792710505600253964) (lf 12953526441) (lf 12953526441)) (lf 128108474425509) (lf 3309861)) (node (node (lf 88521357615255) (lf 9298023798844391161900) (lf 88521357615255) (lf 88521357615255)) (node (lf 1153027620231053472) (lf 999883785980477466) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 13429788191944845590572) (lf 3359079)) (node (node (lf 6912598055) (lf 1112479277309526028) (lf 6912598055) (lf 6912598055)) (node (lf 1513262256791076940) (lf 9445525689442251440164) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 8121131109) (lf 1135014318951071772)) (node (node (lf 1564847) (lf 1153019922709741616) (lf 1564847) (lf 1564847)) (node (lf 69825498701915) (lf 130849266335812) (lf 69825498701915) (lf 69825498701915)) (lf 2089087) (lf 1008913531397734458))) (node (node (node (lf 10671562903) (lf 1080989265095852056) (lf 10671562903) (lf 10671562903)) (node (lf 3959857181) (lf 8117459182130410602508) (lf 3959857181) (lf 3959857181)) (lf 108203214755541699262988326) (lf 3359031)) (node (node (lf 4362346527) (lf 7084387492795500675124) (lf 4362346527) (lf 4362346527)) (node (lf 963883583378350274) (lf 792721499911225376) (lf 963883583378350274) (lf 963883583378350274)) (lf 9298240007367613317292) (lf 3285391)) (node (node (lf 15637749927) (lf 1153019920293822476) (lf 15637749927) (lf 15637749927)) (node (lf 1108003719927611542) (lf 8781641061171104284708) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443547829) (lf 954870334661230632)) (node (node (lf 132503030849705) (lf 127555362160720) (lf 132503030849705) (lf 132503030849705)) (node (lf 9371954918371161194702) (lf 1153030364848586822) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023611969) (lf 1144021520621748288))))))
set_option maxRecDepth 524288 in
private def p24188 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33e631b8cf90c71194e38e865299ab078466a4d0b837a3362684c01100dd191638e86449a0f0bb41954d058342316261ac2191869340e3f987ff0bf61fea364c6c90dfe1a6a574cae9152602ec5134ae9816e03045744d0181c2335a619c5c509c52ad60ef824284e7086415b8272944b2ad405e80b3017e2892601c1e118652ad655a80c10176286a55aca3b016e2ad2184c311061e0c242e28c0298bf163462f4cff843209ca672c1bd164b04b40ce437f8b260dfa371c7150dc5035659280d506923384672412382460484677c26105b533961a9835106960d2467f8c1299bb09840104cd1830a33260498020980733742714bf7838e07842698cc88e0f1c1c29e4b2581aa0d441a58311061e0c245928bf7180e304459785c5017e06ac6684bf781aa0d2c6018bf699ab134c28e4c03964a03546018cd5069603c467280b3017e2b72672c34919c206ac1a9834b06220c3c1848c0b0b8a334627186f50dfe1b2420f83bc980703541a9834b0692338459a4c018166288a5fbc35319ca3072592cc6501aa33941a9834b16492cae0238a8e964b2a3c0238b349647107c1dd49f781e23342378c6f10e3a1ad2328c23d05b1179e328871b0d2910b6096815481ab27dc2dc834919de179c5fd8bf70b7e34045ff8345074a10b406a83d68bcf27dc1a4834d0bce2c9467f804d16452c9660085c518052c8e59385c51645179e6778c6b19de0d141a6834f13ee16e41a4804d164e2ca4592803f0b7e03cc59583a5085a179c1e883ff193f164c64f4bf797f617145fb4cef869233bc680cce117f133be677834919ff03ac01f4cef99de012c67ec04d146d33ee111824297f330145fe835517f130161a7834d180933e62b785da99eb0bbc2ad4ced837a31ba673c0c519da00da4fbccf513ed338e45e8275116927de66a8ce319ce33e416189f699d7098416c49f78692010415d81c906220c244fc8bfb13ee33ac27180f30de21c7433781f702da07746794cf999c62c8267bc40b077933d66718cd501d633aa679c02119e3024c1214cef9642011c53e4ced863602a2675c34917f20d546708bfc99d302440114cdb825a336a673c1ab17f51a2637f86888c9b1a2c3264ce399aa0d341a78ce301d63014672c34919c1338e1a78349009a2ca4670c1e100811b1638e86c499bf05b40104cdd8dea31541de4cdb837a054266cc1e109a631ba66bc0550bb933561a4803e99a7134c0cf4cd180aa0eb40544c6b868a31aa667c5930b1e0ffa666c31d03ba04bc0cc46ed8dda0bd20edc1db0081332e09681c6999304b40cf4cc7825a054a16ac4e30dee1b2a168c2d105aa090a662c3191987087410d80168ce71b543394cc19982330c207841b1849330e6608c0d080e3052660c411084e10746034cbf831a024c0134c518686314265ec0e701d2090a65dc15d08f91bde36a86f6997302141be4c7b8b1e0ae463d45ed8b1e17b265bc5ad0ba91ac63588314996b1a5c35a4cb385660b6a2cfc58d0b3d21f62c6887c9963163425d8c628b4716342d14caf84c232b612f802099571c743784c4b8b1a312a654c2691895329625e8ca48e470acc30e82e08e431c8c3904ca789760092652c58d04ce1672651c11b05bd1a5e38e8696994330ec321487d898221f264fc36306fd3276326868b0d3d326e366871b0d6519e638a8678895312a464cc1630915325e22e855a98f316341338c78992b163425b859c9927163463c4c918b1a099c2b784bd0b39323e12f82b304120b6a33ec06707a518fe31f867c991b163c2d585e88ccf1c0c3334c8b89de1762644c68f0e271c543894c878b561752642c6670e061c5a641c4ed02a932062bd85d698ff16ac2eb46918c7e1a42372c7030dc931f62c6857118fa08c42ce47058b1a15d412e859c8c831904382853c98fb10fc24546778e3e19da63dc5b30bd9199634787150cc91b7e39186de98f315bc2ce4c778b56156a63ac2190b1e16cc2ad4227842e089a639c5ab0bd531c62678c6e824f03440934c6f825a0662461c12b02d517761d580a88bb317742a085d891132224457827f116d23062c9808106c60df245fc5790bb521d646188bf07222302239c58d10e911b62c8816708861222171c46d0a8611ca16fc2e3045e0b7a636c055015131ae069803698d3033c01b46ed8d3a126c31ec63d0dd907160e2834700711bce37986998e1a1a62633c23b05b531961a280d5006d318e13185a28d7f1a5c38e86be86030bac1804c618b1a21f613385a290f315042a883728cd71c0c335448d82c61232439c2670b4121c6438887310f20e1443e4c5f84d2168a43ac2690b4121c64378875070e21c2437c38b072221ba62ec169087e122262dc5710b3530de01f8041004a008c04382bb04ca30da62cc3390896138262bc25705b919263248c558dfe1b22629c2e70672114c00e82f498a3133c1954c4f812201aa626c69d0cbf1b5432f4c4b8ade167a624c01d02de113c09f4c4783a20102622c18b0049310e132818e9883098417046a18e3e1c1a33fc71b0d4119d611586750e4619fa61fc181004930e615f85ab187130f6047824298771c6c328465d8e1a197261cc58f07f218442f64c378b22058c1214c35857216cc1394c3386ba011228ac58f0a2a30c60b4848e985f058c2444c2d927e124c4a0447d887a11f2615c143002d) (q (ReplayFast.packedGroup 6 0x380e0c880169c03033c01a41c3868e070a6ffc35d008137f60ae849502e937ee0a88153095e1c126fcc5ef0bd208bc27fc5410b3d13de27b831d09fd37de00b8cc302ca090a332c1770cca0b2a275c4eb096211aa154c2a90bc537d6249847c9be7079407480428c6f18e431b856f10e537c61568cfe9bdf046c16e4ded8c1e0af42898c729bd715ec2d68cff045e0ad46388226847b15042a283f506fa08f42f64273814209ca6f4c5ab0bd933de1ce8cf69bcf10241af46a788ee126c31e86a69bcb16b40ce4de388420d7a01dc3cd0075378634186ef09c536ce333867a98db36cc6364ddf818e0eac1e94ddd8db2198a6edc0c301ca31b26ecc58d0985375e2e8843107ae0ca427a4dd58d061aca6e9c6b306bd374635186b69b9f120c1214cb985ce32e2264c4c90a3936fe2bf8dbe9acb134c6b24c05830a05ec615805304851aa660286a89b9b358c1f64dcb8b5a33fa626c36d1a7504fe626813e9b932c8c36482f29b8f347c6e2c0f3007d370e37b86a89a2f34ec0028d169b83032401b4dbf829e089a6dec03f057601026ddc35b01ea00fa6dcc197002d34ee19b8d3b05e530de1ac8c36819b0d1406680369a771b2469d4db78496166265cc44b197136d62d982b90bd536ce15b80aa9b631abc1f64daf86b603c401f41c3838600e26d6c1b9007136ae049806c96470db45914da988a613826d3cd1f0e2a33226d2c34309f1368e07a80429b4303b4077871519e5367e04383808d7f0bcc35f83989a1b05fc6864d17873e363c2068c3b1a2d35460e88d509b3b0d543414d9b81620e8c06d83ed0d9e1b4432986a30132002417d4d1f807e347c0204d998896133626680329b2f0dbc2654ab583ba2ad26cac0f301ea090a68fc2bb1a3d34ee2068d3a9b27032c6c8c0550155051e0a380169b1f036c1d1809897f30d4c5fc4d1381de344a6c6c4cb0655362e097824289c3131c27045d38686174c1b883d8888b04c4222436986d2156a6c4c347038200ea6c3c1df007935862ba8d609b0b0de46b74d8384be063a6c0c06b0b0201b26bfc5ad04e535f60758d7b86b600fa6bcc35d03c635de65e803e9aeb1c341834d7388620f5a6b8c12f002d35be1a9847705f1133664e82f489971334265855a9adb01ac0368581044d35ae2e884fa9ad30de417d4d67837613e26b2c1e1033d358e35586ce85fb0d4c17e43b1876209c40554d6184ba167a1b4c05706d1357e00881529abb0ea41d58cfe9ab7133c0dd81989ab30d0c27a8d078ba6172c6888d070ab5355e0708cca9aab0d1c0e08038986f0c0461b82fe9aa70d640204d518376062c295820c9a9f074401e810b821603a40738d4d8e2a00826a5c3430ba213d26a4c44f05e9351e31d86390b5617c26a2c2b90b6617c264bc463192d350e21f84889a8318342eb4d3f862e0c8c27c4d3d83a231c269dc39d077530f604a8c3c9a5f0e7469742fd889e0bd423b86950cfe0bf269cc2b519fd1a9636986a49a6f15e42eb4d35830e0082670c35d19c116d62da82729a67020c00b4d31860a0092697c407077534b633f82fa9a570c5c01b4d178d860eea680c1bd006933562f2868b0e4d332e0618c6c997704ac00b471d81861c72007c00f027d3016380850897f311dc17e486f830200820ebc7150486075c108472b8646066238fc35900891c7602a806c890312040b5471b89a6334c665819a8e2b05f40c482428e1b0d6401f470b85d63492376c2e70dd91c262c48cba8e0f0e5c437447d8b1211f223fc58908fd0bce17382f285e30b9c17842f585ce0bd2136c21504d916662c285988bcb161c2f245e38b0e178a04ec02d0139026e016809a85f30ba417c42fd85d20bf204cc02d01310886109822085f70ba417d4033805600ca381c0c31a011a4e3498bf88d5b0d7466a469386963012334c6930cd11a2e38a86ac8caf1a2c32b46ab8e3a1aaa32dc71d0cb51b6e38186da8dd71c7c38346d98e3e1b62342c71f0d091b5636a872a8d9b1c3437546c18e1a1b02351c70d0d451a0e38d86828d5f1c6c366453d8e1614f2356c7090a790c5635683148d571aac18a46a98d5e0c52341c6a9062908ae341822a99730ce468b4ca98b1a32a2658c62d196132662c88c98895316442544c9586ce32e2639c58f18e531f61338c94893f127c63e4c8f8c3a323a62dc58d18b5318e2c68c6290e716344394c5d8b223172246c59109190c0e17583028bd3163c2f445f18b1e17c22f5c58f0bd50da617683688b4316342d0459d8b1a16722cdc58d0b3517be2c785ee891716442454c318b2230c2247c591091d121e2c88486985f164461744898b22122217fc2eb05fd1116177844486f7164c1bd43838b260e0a1bec59306f90e062c9838083c70d740f14c918c3e3242638c1bf18e11bfe1ac8c468dfb0fbc37e86d38dfe1b4a694c2050331065e0088197015531be0db8c6e9a4f088c0354d1187523442692c12d002d348e22080169a370244010818902fa32f468d811e9a430c5c19083d29a3f075412147018daa1c0268ec5e10a15076e1ae81da9a3732f40fe803c9a3302440104d1785ea345637984e083a7134c0e981988d4317141de4681845614f4350868083c7078c0204d1381da090a688c3a70ab52fe65fc835106a6304a687c26104ae01ba686c18d0485300668680bd1801343651c80b71565) (ReplayFast.packedGroup 6 0x26e1d180db01353ade26781d103353ad610e821901553ace041807f00d5309620b842b18493ac64fb80169d5f03642ef83ee9d5b06140104eab8d5e0faa69cc19d1a720662754c01502a102b602a80ac9d4f15fc1134ea58a82153c2374ea38b26021c1214dd98b223762750c6bb06bd3a7e61e802091e311dc2f088f09a3b0d5468e4e9d9a661c526cdc08d004104fe00e813e875f030c1d748d786a2366a141c28311ad353e1998d4e9baf0d0c6eb4de3869e378a17ec01d05f933ee19b8cfa9bdf095c6f74e9b803a35226d4c3391b513a260df8e888a3f0ac428f4e638542398a72ec2a51cb911fe24a847e9c67158c7194ca186763282384c4950e11345619c8d1505e92c962678b2489ab1884654444589aa111264fc081193d32562c98c9498fb15c463e4e99864613ea74bc18700513a561ce83ec9d270db47154e9180aa1c2a38ec0910e39128e21f84a3185d335e0658cd69b53069c6d44e8f865e0d3c6a48e8d996a0d7a745c41306f20d441f642fb8cfe002c17d4e89830e04b4743c46502a53a16134859e9d0703a46864e8188ee1bb273fc1a1068a00e2591c337164539f6190803e9b4b0d543544cfb86da34ba1e1c3c3065533d62678da4997732ec67d49f785da33d2338c0c913ed19762b9859a8a33197433844d18a36146415f84d11cf70fe42f64ddb875a376a2dac4cf0331029605285b4827f04fc17a4e7986c60dea6cec39d1b39147e08888908a33147c1918518814f01540534cbb85d632ea6b4c3511ad139de2af84991ceb094c2cc4e738a02178a72dc2a51cb539c625e8c609cdf095c736c57b044d39ae3118263189539a61e6843a9ccf06040a94e65857a17ba731c5f91cc3169c2f24e5f9ac231840aa4e5d8b52179272dc5a907ce17922d0c5750b41396615882dc8b4309742d04e5784ba15d41134e55868200ca18ac6990629394e17582ed111d394613186191965393e15d8023004a339c0498161048539160128ce71a1937ce132824297e721f44f7cc5f0041044e0898b9713de27c45ee8e45009a2c6c5f9835d03c637cc61e8e4d9c860c1c0114e4b858a17043054e4981c2300a723c1a914ed39165ee81130a66044c5cb804d16360244721c023097e008271fc3270a4138c60de80389c1b0d8c0374bf39aa6044c5f983051bbb07842994dd5809a2c6a5f9c9ef186d143635d850d0e020c4c28343db86620f6a5eac33108360d7a089c1130bba29da497c42906bd24b618e819c88f712c4171411397ba044c0248b1a822738fc23d8e0d0226008223dcbdd1afa2fb4207847a918f06bc019447b9baa11ec71f802088f7076c5f98d7d17da38fc0f389ef13e2023c04a8d1f06b22f54183838106f2124425884bb094e24b449988c7125e157c129847b08f205dc6ee84549bab38fc0124ccb9baa0d7a2eec1b91c610ebe02a8ccb075e17746c0837300d9390621f84869c7f38fc58d81ff13de27c471e4e3f97ba08140ff804914ee010418b80389c7b06240be8cbd007938ee02c80df015138e60bd812b02a138de029808d00dd118623484610ab514361ac86bb0d661c0435783ef07d603641ba80450606072423a850c821f043c3864e35869e0d345f74e338496088223fc15d087a11fa592c1bf164938c601c8317188d38be1cf80b5013138b605f840d073a0cf43504e2b8676006c17946c78d861b1c61d8699013200141794e29810e0df2713c3a518a1389621681c69c470b1c1628b0a8d0310f434048ff86b20bfa448c26105b9223e040837e852b0fe415f85ee85070a3c14a828311fd223644788d7111a09d444848d7911e09e413f88d699430ce41978a8c91b30cec19a89e491ab3284019488f911e235414588d89c1f385c53344e79c1e297226fc4df061a139a710c16f1199387e23581bf08dd384e2258e129c3b114c2268a749c370ce422582f49c333274019445d88ba3442383c5930b1a1c1a042c085002d385e0d481af16b538560d18a549c27294c2298aa29c233844545832f14e9384619d833517b536de2e7857d07a924ae15d82b719a524a61a6840f06bd249665a82f090e3158c6db470790e21c1c492838d071224aa492c929072624ca383c3950e0e0e3c4924e0f86f2298a6a7c4c7069e1a0a6a6c0d906ea0fc2355c0b9073e02621edc39d069a1aaa1eac3d506360f6a137c26f04e217aa673c07f00452e1e2d682729703008c012816118852dee3578694958707fc0cc49bb899e06721ddc6c9077d03ae6a78c6516f60eec57b80cf01d636242e28b8687770eec5c089bd13760d6c6dd803f01e6369c5ac804d16e103ae6a78c69019e35340758ac316cf01540708ce68777353c6328b7b073a101c5b8834d1a9e31945bd83311a9a2d9c1b683bb1c17315435c835e9a9f294c5b88e0b137a26ec025804916b2353c57b4e0d83a200f2705c9bd13762dc4025804916b2346c57b4e0985e61b241dd4d4d9c122bdc0578d4d14a600dc632831716f600fc07080bb158535367048af7015e26f44dd8b710096346c5ac42d381220b341698d6d00a63532704ce0914a601245b84e0998ca02fc5bd4e0781c200fa702c32f05e534ae011802500fe1c52332cd2b00810cb6126866481d70d145bd839f16e20c641968317007e010401a8e05077a10242118b8101d62bda702c0d9073e1b0c61d809900a2))) (q (ReplayFast.packedGroup 6 0x25645a5853308ee3afc24688551a4a020c0ca82b10576244c0f788fc918726941ad88c292b326941ae88c2925f24bc0268ba292ab0d6c6dd8dc5032924be4978533009a2f145e58477060e0094246891e925f0d7402689d711870c1c7694145828a052400b86f9863200e2021c0431dc90c3e046805300d906560c2817b0485010e051832f00862974519834b032a291c62986990d6e24ba0cac195061e061c02189611a6a366c285c0931569065618781870146010c52e834b1466258419782e71a6a010401e807f06b60d7453184e714d2105c263835f0d6619fc75c82f9143e11d40778093184d010e021804d1462007422981a71a2a131c6708a4280871be4187832f030e01344ab8043032a3b5c1ad8451807e0aec224c1dd17f107360d08d14832b078452184c70392255c0c3834b065e1ad435d8cab0e02142c28485df08ea04b40d584e109c6111c2dc85c5085a054c2228a3b044608940ca8193156a34442db80531d61010e026895712b2255418781870df20d2c19782e71bfe290c2638cfd0d6a1aec3598cab0e0219fc0d584e109c6111c22884490b7617142df842d1476088c0e68475118639fc6ca8a1b008600b475d835b1479073617c85090a0e0ddc1bc81cd19a936564ab8e7f143600b475d8d95147933f61978ed7197f0d6c0204bf981e6334465f492b898e3ae237dc00b1ad11be60518cfc861f0c3c53280a314ba0d2c5198bf90392377453484c708ee142437c86fb0d2e1a8c4954ddd92c20d7401f83071c9d2fe65328bf91bfe29a25fcc32f00820d6c5318cd30d6a1acc34b867f1257386c0008bf8861f028c197892b1dda112c187804d146e28c40f281e108ee290a187ceed08960cbc0268a371462079423b830e9a87005c0298ab49a0b02340298088985b247423b8e41123d309e46182429257028c197804d146e28fc1a5844b125607240f08a43098e11dc28486f90df632ac36684e103e2126a495c12d09bb010418f832306b6005c0cf803d01063b52187cdff1485028e19782eb06b2028c4958041198630dc182830f09ba2d6c5e28b0b003a113c21482f50d321adc75e81e1179513761ac8041007e0bac6618c37060a0c3c171832f009a2be45a3801d02de113c37682f508ea1a7434c83030c7a1adc24e892916820fdc26e841b1093319459d44dd968e377461643b786da3194613430f85c60cbc1738e91061e2c24575844b18a61a7434a86990dee1adc0f08533161a21242638d4f1d7a316426e83b71a850c3e1978eef08523414629869d0d361a6437b8c550d6e3af41af830f062231640d08035007202bc1a28b2303c22eea682c42908960cbc77a869d0d361a6437b8c550d6e0d7c1878ef70622341277bc035007202bc1a28b2316a93bd619782f106da31945aa4eef96b210a462986990d6e0cbc1af834f03c22f1a748c1c9009a3a442258eef18a600740d3816f0d3a1bdc339865f09be07dc14681409ddf0cbc748844b03c22bec1a78c6515e60db420d8e8d05e13a4657b801d08a6069c68a84c703c22d22495c92b1dc939fe6898cd69257028c73f8a33148e314c34c86b7065e10a475e892b14d139fe051804d1462007422981a71a2a131c4958a429b47131c68a41e5803a05bc37640a383ca028a6a1ce7f160932fe6cd80f6980b32d449441e586b201041758cc3007e36f40f281dd01e507961ac803f1b7a027e3858d010106027c07b40a385d6330c1ac832f180a28cc0518a69069e0794531842906be1ad4655870b00a6350c1828cbf1b46357a6a1ca6714d2131c5328d051a85373e1b582f09abf0c1465f8dcf060107966028a67014629a4263834f14660cbc1738cd30d663ae47488a1e8147028c0f282eb19861c340f180f299a70d3420b835e980b301466940f381e63bba668ccd11a2530161758cc31abe1aec6028305186d30161978ed705d6330c1ac892b0e1a354c6e280f51a862ad46028cc89abf357c779c30505d6330c61b4d5f92561bdc6af4d438e16014c09682eb19863b746a18ab50e3d3b760c28edc9de300440a84d5f865e3bb4225804d148606ac2704d4381ea03cc1218ab502f6230c6a18d5e9daf24a476b4eef99a2090a0f2c0f503ca1c7a051c3590e160784096871f0106028a65dc0cb19ae015403880ed01de32ea776c04d147d3bae1ac8ec89dd31bdc6d48ce1141130ce0d58c329dcf2dc46d48c189dcb29040268a669bc3131c6f04ee39a9e1aca770c3ab07b13b7e75c86b29dbb088c0a84edb81b60fb61d183ec9db32db455e802d01b6373216ace2d0b8a0b526e6c39d081a37326d1cab51b453ae60168eb8815b0eb40564ed7809a28f2669c04d148124ae0f08d52814707846698043014624ac07b4cd999b214cc6a18e39835623ba6a1c43f1a8611ac2bf8e389dab0adc05180f69da700fc72780409b270eac6c9420f8562083a768c0bd01822cb2767c0ad01ad3b3619d801b01723b2c324c64900653b2e1cf80b907792b8655e844f15c13b262c8859306053b1e0608b3c9d8b0d3c213835e993b00cc64e82f29d870764760c0e900793a8e1a7834d1845359e2678d6696530d3c1a58b28968b10242108b449d3b06240c58d5303b20754386835905d6076c6618ea3060616442368e9c9d7f0c1c0124e99862e3a6275ec34f06bd3aee1a68eb987461a0a6e3c35b1b8d) (q (ReplayFast.packedGroup 6 0x32bc1214145889600f447d81ef089623ec48882b105b207b412f88cc81e706f40968039199a0c5c18c8dbd007e010400b808301e5040660c899f16e103ee175830681e703cc0b289af004103d676985470aae330c4d289b6813f0164021809f149a314c34e86f71b523384547409f8086016419c82e719c22a3c263809f06b21c2c07a8c9515120c0c17f8355060a2a2c225805519b2288c0d08eb90dde316207ac96b0e1a1c2c02980f5032a11246a9409f80b2010c6708a8f098e25ac51c833905ce29f41a9809f01f62a242098379025a06ac16a8a8700be288c02a8d930196005c13889f7044a36041b88e53105e200c41384b10a6a12ec312858280bf00b402f40fd8126349a07dc04300b2338404f818712d60d6c2288cbe813f29f45478a8b060e14cc2258c2c80bf0e8c6b18eda800b001461d8e2e80b3010c5468b33140603ec61b8305182e01645b982e3003a05bc22788491822104c6328c09086a0db469d88c90202007c43d405981f60d646de870d1666016404f8a03186e0c1429983591b7a354c38682eb166636bc6e2895515c6008402f89af18ba37dc632830300ba30241fb841f016a227a02cca0303c603f4010818512aa06546898c1101062b8c0a2805881f72ccc5fd86bd16e600746708c1d06a62124608841306f23194604833706da0e7469d82f30d7e03ec6d88694909336bc5718c6518120cdc1b6839f016a372235ecbfb1666331404588491822104c1bc80a318120cdc35e484994060d6c6e28955008226bc55a40fd94060d7460181e31b7a01fc67840ef983a2dcc5fd82e3182e14cc0b7844f08ee252424688cc81470d14718405998ca38dc7598c0906d602bc19b8d1680870cbc051804301fa03bc02c8b0113262bac662808b1092061c4ed8b07081e24a41bc86b70d820e64632836d1609276e1ad8dbb1b8a276c0204aad873e353a4c9c01d08a6338458684c700fb06c468a405981de0cbc173807d19c22ca402c8993155a2cf45778af515f622041bc840f1252131c066808d0d6a10d45798381104a0f6a59ec32f18a6275434c84c70d6e24a45a14aad865e0b9c1ad8daf1b8a31940498aad13aa131c4d48ab4955b2bec5568af3005a106c1cf89cf9dc60d7a4c9cb29065e0b9c3328041015e0d6c63280c91102314c4ea869b098e31545a18cfb16790166077807d19c22ca419782e70042008c1838e4302fe12e4260818d139e2ee44c9805916b200fc04380ed19d92d6618b831f16b1016619782e7192a0164676c88108a621fc4a5838f126d267e26389d493272ad41c089931986267c668c379105d2ee601180210982390c1ad8dc517721564661837f0e8621741c7882e939f0cbc1738041007a0c7c1ad8cc3139e344c0e6845311032bd457d8aad0a17131c15dceb9028f1acc494407d998a142c6688881003e26bc0de812d057600e40a9815100fa0c640a34cd186b6334266ac69d0dee137a662c023184f34d41834bf988a604fa4e7c2b105b10aee0ef82ba9227114c2258af68e5f3a3462941cd91f607bc488416582c2061407940ef984e013419782e7109207344ac816501de33844e789130d6a1acc049869718a62d5c5a88bf916aa2d740648055073a02341bc86651bee353c1c0872e939f0d1406680390342273a0b2ccc500fe059401f4cc5830e142c0ef89db857626be12d8cda8a1701041918cec839b0134613835b1b8a010466a81e10a1633144d789db0072007422984c70399339e2298da299ab0d6c0208cd19b8a36ec04982bb83ba03ce12181bd0575017e1ad8041007e37146dd805f01e52126183884911020b8c5c0892f1bfe14cc48e4881804a220418b831f006e00e402e8c2a910300940bd8dbd007e339c44080f6909300941ad8041170231944244c27809a008c6138306990b0e8c7454c278046008425c8e431a6a2e845dc895901de3434613803f180600f418b831f007206840c889cf00b2005a613c959065e03b45fc8c5308a61a6443f86b7020e0d7a5fcc95916ae2d4455d841719a60de435986af1db503be6de831706ba00e40d089cf01de361a5dcc35b1b7637146864ba1998626bc229884c96b3380c01c4b3b990a16620b2c3171c61017e02f816502a9275600e8453034e345202fc09300c6017c01b83191bed273e19782e7139e314c00e84530d32345435b84c719a62f024e7cb5716ba2aec66984c71dbd26962388453100d25661a5834d174124be229844b16b1244e1af8cd31187108c5da484992aa151c2a98557198627544e7846b0bb6112c2e288508577331401c40fd8086028c19780fd10922c9c1a582bb1682103c461808b1a6a2be400e8c6516760db447ece8d05e5230e1bc8c6516761af61b686bf0732000435e867f1ad10aee4d2835b1b76371415d80409093028c02180fd065e21240268ba3177e0d2c20b88fd030e2d6c00e8379118604046328c4d1771230e46186be91fb0084045837918ca2ee41b683990d7e1af40008d2c91870db46328bb8910333440648cc5006d212607e835b1b763714020804d13ae0aee686850b004103f619780fd0d321adc4978b2706960d7c4618b410812212207ec32f057600fc18b803901fa2d1c74d81bd15f103f660185331d7e12340268ba3178a2f2c23b891f1156007c07e888085770cbc49789a516162d1c5938e9b15f2) (ReplayFast.packedGroup 6 0xc141818ee708ea0792216c4530086088c079842d11fa26dc4dc866d1af2063468c466d88a623f46be8b6f137226dc0d6833b00360b9c68c809102da06340bf8cbd075e00f44b881c90c8619b40fb8033058202bc08f4911919a35f41758eeb19862442216c969044703cc0218223008e2ccc670842c8447088c0798043008e142e599845315e1088e079804319c2142c1118047085b06b400d8da31669088e28580f3088e112c4b78999133a2cc40c3812d085a088c4d7cd9b134b2ad426e450b81e6142a4cfc8cd1af124ae6ce892b17521c0c565498588960cec00d8e8087ab03441ea498386a23ae24b8cb7512e22af24b7c0470085249610b806e91fb114c2258b708d8f304c6d48b6e8a17010c0238b328a1302c46c744838aee11c21dfc34f09050eee227813e85e7012458540f38096010a03ec02d07463692021c07d008603cc67088fd16ce2b8c565898513062b9426389d50dc22af2079c04311fa00b403e82e718d603cc19c82f30e1a0efc6018509073e142c06a80bb0b8a06ac6f08b7506da0eec62943bf91fa025c49242f381e60ce402188fd18d601f406c896f19c214241cf80bb0b8a0db436383be81e7010c47e8c6b00fa302419b836d01e62dcc00e82f30d36315405d8cfb1afa30424c9ca0514061b824b8c4c712570d5475c48fd80fa2a3452f8ce1151e131c4ea8a4d12da25ac3708042913f015c1b9450b86720b9c5a98bb1173a314c34186948a132db4605899f1751120e2638508876f0d3419782e7057503ce0678d0080fb010c03e8ce1076e0cbc1738d7d18d62d9c079848300062b3c5e0841b089223f2241cbb51d462b342858bba81e72d9c6be80f3124a000c44f848291fb0d3c6e940f396ce31ac6be832f05ce3a8c079892512521ad4359869718a62dfc4958abe81e731ac6be8c23141e131c4ea80f316f10ede6708b671afa0cbc49283b711fa0d3420489710d6a0d7a4b8cb670d8a1a5c1b68cfb1c0a007405d8ac491fb0cbc6148b83069e106c1b6801d11f9252e65a8e04876f31ac6be832f142628446108ea316fa103c00e835f0d6a1a5c7028e9b06d60edc6348d19019e0c3c18b8dbd1a1924de378835e8caf30f46868020813b195c04e489f913e131c4ea8ac0924b03cc0de812d0a9200e418e8d38913f0cbc1738483098e11243778c3289072e146298453034e171466a4301862e00fa120c14900e503a623b885480530d64180870d090603a40738d0d187a00a203ec2410086299c4b0896319c229a4263807d0dc2291a379c477093501f603e8a66828b171405d83bc80070db420d832f05ce24a435a8697028a381400183da8dd70d346f34241865e010c1738d7d0dd624dc4b7889f1a3233a40488241124a06340bf8d79197a1bcc1d789290d6a1acc34b8c53149e28742248a56924b090444f832f00860b8c70983071aa61c340b08cbd04ce338429986f3129621fc4948395124925be0218969812223ea4aac0071ad124de37580431afa034468c8ce9012223ec1208955043a085c03542418b2608d4120853f0a963bac4b4897312be063c238837908a612fc49b49558086024447d8ce91a3203443758d7d12aa06340bf8305197a00f408f82af1a1a341473c830e92ab384c17181c7035623bc0e6cce10a65025617180951af214cc48e81cd060e04443864949956a00f2488c2eb06b2354c38680e9197a37dc0b48c95060523ee4668cc500420bac1ac8eeb02f6330c6bb48cd812a3ab244fc32f12ba25c444f896e839b24440e681f5119a23260b0818e913f314c204834d1d1921ee37884de90930abc16d42fb85f61a52379ca51133e2a7a375c0431afa0cbc54e86eb14aa00743798a9506da301470246fb8d6e24a2379c6eb14aa00740218d7d153a0cbc0d186f30d6a1acc32d86970cfe3a6c7028aa306d6034468c8ce9012201cc0b68305043e04f437d8a828de735f44948a9c8dd7010c4bb89790dc33464048817b030a331465e870c89cb0ce417a86f309c91b2602980168d7b0b1459b4683898e0d4c34145578c620b7a26cc1ab0b8a3782269c2b30bdd11461d183ee889300b455643b98592178430542ff83561714112c4c709c505960de8cc6828b0c4c34b86c505e213641dc41018192364207ac3230081020e0168eba80b31bac37087088087010c02c896d140a273408089b918a63ba434e405980863bac2c78593065e020c07a89d9131a27241a5805913ba131c08089b118a6007422986991a2a1adc0d08cd306be00e44e98405062e0c6c1ff41018a92040207ac54901ea016402689ab098e27544c48101837a340401c8317063a00fc1398ce481eb01344d3409f8bb618d2041c04312b601344b1405986ba163c2c881e109a61482021c04300b2297c5d78ce1176203cc5a984c700fb114c00e807c80b3010c17380590672027c670808301e605940a2803f008203d406c81dd060a08943498101098e31944ea8b6d086a2dac5b7840d06f23b646e680ed07022092080c16516ea069c08042259b7a371411284c713aa26dc0c84225940e06461218d0d199105160b2831706b600e40d081018672319408084c713aa2db416a8b6e82032dd46058c1318a61b24716408399c214cc07982e30202112c0a2808302cb2cd44cf8af0810707740ef891d1c7235d44268cc30322005c16180831222)))) (q (q (ReplayFast.packedGroup 6 0x18dc2eb80490d151a760ed804f187e3114020800b0d3e01041918c3f0c6e1a742eb469f86b60c8c6a9801b0d3e012417181a1183a2dcc5fd8c170332113c23b846d1235002e0058d53188a076c012864f891a193a005c04106b6354c6228c3f009e0cec00d81db0d3e1c2c0b68049183a2dcc5fd8c1700162dcc1dd8c168d3f2d1c5998af916962d042078e8e8d3b06bc4dc468b835e2622327c04106b60c8c61f81db03763adc31b85d711a623946a2853f0a961634475846f11d21414471849314290bf65028049134d002e00582fc8c9b2d1c1dd8af88c932dcc74d8c168baf00f40dd8eb7056e34aa2e5c4231849170e2128c0680af0dbc02b806c8a9b02dc05e8ab6801300246b4450b9bca34e2272c5ab09bf15bc2eb43698686174c1ec85cb06d111e619d801b018219241ebc5c119ed0b4e048886f05a50e8602a80c300d50df62a68372811f015400b404f809e023c19d801b036a076c1be8873017a00cc323869905ea0e8447e437d8092076c0da808f0676006c23c844b06fa386c65c869d0d3e1a6418886f70c9a1adc0e884df00660d7c02085b9015e3b1c202831706420f5a23cc1db036a013c047801b1692368c48983a183021c2a112c2250de23b1216bcc3f03161b8425882d6809f03d40ed81b50316023c19d801b05ce0084049804f009202f401986430c8e1a6462989b9136e371c0938b6f16da25c473f812f135d013e01080930dfe076c04784d70676006c173802b03ce220459a8af10a1626644ce899b132e2c842638c531b8e0d4c272804f0d2a2cbc2dd85c30c9e19fc341837907420be423c868a910300840498d9b03b6023c19d801b1102314c229869f1b4619344d589a90066347c76380b7063e24ac55c4881811e1bfc0ed8b2906760b9c4c389891a3e371c093831f11022bcc495c055124b35c473f48fb843a2492439cb3106fa2cd2385c6ff1d7d19b610b821b02a10b5e0e882d68a63312c2cf857307b10b5e0db820c81eb074407a8c6e813f18846b0408f92d207446a9808f03023afa047c1d1007a039c02083231d86135c04782d70a62084416b86370e2a16341db8431013d14c629881d1007a039c02083231aa625a476181db067618dc336816d040a21cc0cc812917f119b66a98ebe811f14c40e8896903b6023c00d870b0cda285c71e8d188a63074401e80e700820c8c6a989691d86076c26b81a1036618dc439896f04160b5c298487382da1c544e089b5130a26f2385c9c319ce286204fc53f0a92163c04f46378432086c0cf42fb81820bea2f8cd470c6e21cc2a085f08cdb131c4978d14811f25a42f984d7011e076c29886ff060e30fc171892b1239023e4b4866d187e23ec183808f122108962df82248cdb25a42f984d70a0214c4263801b0cda368c65c870a8cdb135c17181b312de3a74183866d123925be0d081d1041925a60c58d1892b310541af492f88a6112c5c5492b88a6112c5c4487f8e0a0552385c45301d51b8609681b71ccd1b1e229866d889603aa31ec01100e112766b0815487db114c66a8c52876f16342c7863886fb112c6d142fb816e2b72111cddb157905061828ce8824f006c19d8e9301823862079c091024d025600d83d107ae0dac0578c9c80a7032c770404399c203cc029809502822d6c5d7804306762f2c6748d7d177e103c1118305178a0bce74d8cb51d79088e029809501e635f468c8ce90282275c4ec842d060d05064b480f3812a014c5d782f30085014e029809500860cec01582e701e6050411181b31afa33845ab8b5d098e24a400186b316aa3aec3818aba8447010c04a805301e6050419d801b1afa33a40488d1902da088c17583591dd61c346a98305198605844978cbd05ea368c12c869f0c9a00cc057806b192a0c0c23a8ce10dda2f1a111c043012a014c07981411a3205b40488ce90676006c18384b91c8606340bf8ce11afa25641118b5d17822e946298bf906f20bea111c0911afa131c6d18ba108a626c45ab8cbd075e0edc55d4141828206cc0248aea8283006c0248aeb08a6368c0a040f3808606d44b480530086012404a801b131603cc61b8305161232e4263814199c22c32079c095131626346628093011a04b44d2405380a602545a98043067600ac1738c530d2a33845d884c701e62c0c6be892b175503ce5a981b300360cec629869f0c9a02f40194053812a03cc4e689cb0dc2068409684dd1dba2ad404680530e163312079c043012a27344e586e1160602f419d801b193a02544e689cb0dc22c0c021833b00360dac1b68ba901e630dc65d830515962eb40588d9881e702541b68ba9139a272c3708b0300862e746628093011a03cc5d5838108260de446b8acb00aa032c73f812b017a1d5c00b40f3811a024c04a89cd13960d6c55a804081df3254706837c812b088c0798043067635f40a08a03140a30444c98b730cda0b8c60b844f02de3a6c670869d0d2a307407785330c7a1abc1aa870d093a025443f80d901c20e5c1c783ed15c519b60a080f30446264c6be8a05140633a468c8545860a10b60c6817f197a00f455a83639a0a07961bd854506c6089c71b41418446010c079842d19c225a40d6833b00360bd434f864d006602bc17a869d0dee13845ba8d7d0d8e1a5433f865f19d23464048816d17f20504005821f1ad201ac5fe8c9506b2) (q (ReplayFast.packedGroup 6 0x279a04dc00b03b6026c4f9810a83ab0d6c713410b8136002c0ed810b03aa076c0058b1d00922f7a0eac5dd14f1026e04d8cc303370c7c623418b86a61784208837907e1026e2ee809a827f0ccc1988be68137042c04d86ff001604fc536418983763ada09fc10b013604fa0bec0b7026104fe08586ff00162c4437f800b00922f3a085c13f0dfe3b0c68c8d1b0e2a06240858362827f0d6c6e28dc7045e369a098c019118d026e09f817d001628845378a3502620764020803d06b6036453982d7074629d4745818b0da6026c35c852b0732044a0bec0550262010401e831f1ae2368209fc00b03a200f426e812f1b4204fc19a849b162504fe0e8803d09ba04bc6d08c4706b60c8c37f800b03b607646cf82b7057e0ac40cd81a10376075409f817c83ab124423b8307061504fe00581d506a6114409f84c70316044c04d41d586a62f645ee84c703a9126e56a8335001604c4020835b17b20de420988d688a3002c0ea813f0316103c1bc800b0e16009404d852f0976012421c8933163e24d42fe890a83b304c4020835b007a1bfc69580f7060e062c6cd41d585d22c4c56a84130c9105f60be8bd882631bfc0ea81d90262062c38a83070d390eee1a0833314dd0e661998cd285af0b5c106430b804a123448f820511c908361068d8485af0c2c1bc8e8b0d4a35ba106c6a30df505f60248b16827f012458c40b18f2604e43d0408181020e0204cc439128d002e0058c3f0dfe0c1c16b800b8bba002c0ed809912f625f40e8803d027e076c005809914ae02c455481d100820d6c54f8a8f18a61a6435b833919a6290a09fc10b1a35026609f80b119421bfc00580990e1605b40be8a4d151a2a2c47e8a7d003a3a020bec0990e1606240b680b119421bfc005820d02fa257c4ae8a4b1462294c6e384770896294424d8cd30d9a1ada0bec3bb08a2068437f800b02fa311c0e884dd064600f410d819b056e0c1c695420d81321c2c0c480b11942002c52a897712f2371c28340998162328437f800b05ce062c0108d9b0116024c04c8a4d12da25ac5468a7d0d1628e400e8dc7098e314c18f8a890d2a104c1bc89830d7e288c1b68055124a2a1a04cc18b0042024c0458d9b0162328437f800b05ce0d3c04c8a5512be25745258a310c9e131c6e38429062e0c84528835f06f2000c35b805f149e1b0450e839900aa032c1b580711cda0f6204cc34f031602c4650800b003a026462984510d32068435b8c4706b6152c0e8852f041902660c580210126022c6cd80b119421bfc005897712f229045418dc71a3e10a454e831f06f21afc1b68a95001224ac515400986f2036c76d83a301661b3c36886530d46002404c45d786b63712179c42905e505f60be89748a0f290454e85d71545114600e8ce687770d6c62340b1816204fe37f813f19d10d260e88d5a841f178449e40b18162311a0bec01d12b60eec4b940b18c9a06840e1800b03b60d241ac835b1aa21c2c0be818114ae29345188a5101620cbc669852d03fe1aec359803d0e021abc06c869e82fb3544385817d031205b418f8cc303860d6c1ac83490c9a068400581db026602c429681ff007a0364283801d041e2a3c5458a7d0883113c740420f81b2152c35a86b30d2e1abc74d8a3f12ea2a9454d8aa7082e344c2f08451088102c6385817d03120c7c66180b103b2083c01e469f94a6292c5188a5114b211dc20b85e10d3d141e185830d065e384451c8a8f14fa2a2454884770bc2106437e85068d3f141c18983ee8d1701040ec896d12d6369a327c04103b2257c4ae8da68c9b07446a886ff03b61c2c183864e8c930de402f45e7865e0cdc54345d79d361a6435b8cd28a9b0d3c1a68a9e8a970d7c2a58cd308562a822a5ca4512b228f2220c01d1452286c5168a2714460eee20b8e8e8137076401e82b10421013e05c8e088017013c68c86ff0136002a17ec0e7122104fe04d8d188263366c67940b1863e34fc74c857708de152c22086c90485028644880208137062c183404f8016013c0ed8c4703a21bfc18b832306b600f463780b103421a7c0cd8011025e04c413582b7027e05b40c4818b003e153417e80a10bae012419d80bd15c6192460885e7013502860cd80a11ad90bf60e881a103360adc637804f0676006c32682fd0bae2be422783ba8c9b18dc3458d128baf372c27e43bb96963a0459342fd835e2bda09fc1a103360adc31b8c6f041a082c010826100fe090c28f852d035e26fa058cc4706460744637803d06b60c5c37f800b009e0cec0ed82fd02da06240be818b003e123426e81290262153405883bb027e175c0dd8eb71ace3514296804915f62bbc57a88f115f9175e19d80490c9904fe0e8863718de2dcc4dc81bb1d6e13f46898d7e8163074431b8c6f009e02c409f85d68a9b11bc2bf857d1a1104fe0dd8eb7056e074431b84fd0b5a01244d18d1319fd02c6027833b00362dc460b8b311402303c09f81bb1d6e344c570826b0162235404d42fd8042013c62383490dfe002c1838d5105fa074401e80d9064618dc1ad833b003601fc26e812f0126090c68982b1042214bc2a680330c86191435786b50dc20d7c024842716991b865998ae317f63214608469f988e0744395400b99d20744005469d811a008a2ebc049168d002e6228c3f009e076c020800b0d3e1a740208323187e) (ReplayFast.packedGroup 6 0x17d43fe427f877609fc24d85e710d621b44fd8237045a259468c85290dfa0b846618a0b0592109421d87f290db14cc4c189fe90d731944b580471a321bf227bc217043a313a13fc27f0777179c4e5427f8bce13dc13f886b10da086410b887504f20eea43ac219042e221413a888690db154c2a3898701a2176a435c27f05861bf2337c96b008e1bf213fc9850cde09fc316861f118909fe4c284f7093614cc33784910aa6151c10c821704fe222446286250bb60f3c43a427f8be608dc1168219042e1874313863105b2234445e88b5119e232c13f887111161c3c08687211cb6229a337c237045a19bc316863105b2086410b886d115a22c44598287110a0e5c08b886a90db0a0414c88b91176221c08b839710d919be10c8217115e0a0445b44f7930a086429489ff073213dc22e8b25039213bc4db898703ee19bc34b896b11b23a6c4f249878432085c6718219042e09ec14688ac930b126c29a85e71416272c11b822d0432085c22e82db09de0b1445788b7050223124c1c5e70436085c0b6816f136e320c0a845518aa2002c49a45518aa2012c4b2c54b13c924d62a589c48bdb382c1de45518a9625921fec3fd057e021c2f68551070524ce49a8932924b2c1c4928b0492f7002c4b482e092f316dc4fb4977863213ec2384975855e0804170497182ba05da4b7c0d9007924d649a898d009626724b4c2b1055e00f24b0c04b17b91b1e5ad86c7169d257e2268b9492af010c5cb4935808e01244e6493392b6258c026896c925f0c6419384fc92570f9c1558e608ea71d4c00b48e5863e38fa240c4810562239401e4925881a10245814557823a155a0ecc31703b1247e48f8b1501662b5a48fc0bf01762ac248dc0c10176287a472c00b04b60abc4724913856203da488c0bd016e2ac21f9cd2107e610e2319c58d0b1e18ca485c5c10b7e2f9a47ec3d9087523ae475885c91f70c9c478c015033d23ae24c878891d3096c472c09105b1121609784dc8903024412d800b05b10d0619e834114e105ae0b58481090a3afa471c1ab1c8d235e19989ce8e2b1124377871491ab0cec17a48d38b36316c2b784f483c70d740f18023004a36f403f8df2918f16b46f585d4912f0524439431d837a339418e80388b5f16bc2f44881879a17621a8c453089a2f92004c351001115564408b1887ef0fdc6cf43b38aaa153c1d94893922622045a3488d8a82153c23845438aaa150c1b9488191022be42278b1a9103112c2268aec884704e4075404f97662e6c440804f178619c40218ad311262ef4211888c91273194440ca6b009e2f0c5d980491afa2c3a027c8d311022ef44498ba7009e29ac4638b0f06b200fc44b80d9015e03245cd800515a5013e4498ba706b222045de8bb308120e74024803f161e03845cd8ad306da006c02748819736010c4498ba711022c3c4ef89e106860344048805705d634641ac8d53007e05846bb86cd04be01cc079837107823632440cbb318ca2202449cb9b11aa2ef45d9889314d6225c02180c9038a2b4c2118b5e91ab224c6328a6a91a72ecc1978b9a9193300c06c8e8a912f362444b48c7868e225e0218b9a91272ecc19a82f707ba277c4f0889319c2024468c8bcd041a2f24216cd3508592256682894891270124587488d838a2d7a440c04914d5108e4468b0f084602d45cd839f06620074440488d873e0cc45cd8043003a0d1c53580b91afa2f0c204888186da3822439c2591cd921be10b825904851e860a48e568d170d0c345472b85d2260a38ac33309c11bae19886ea8e17108c5a246ff80aa31b2124c56d049104fe197813e801b0cd400646fd86a6266237dc5e7140514361aa850c800b107c1b68337073e2c8c70480050d851a761a8869c8de30384370ce7d1aad1a0e17486828da3061c69846cf898e370c27046cd842e096465e46c98352049a360c513057a17aa35fc1b51c2d06ce0d981128d4b17f430189528d4707f412f8848836706cc0d68b4e8d3f044c52d81a7149107fe0ff88c88d3b0de42038e9316f63a52345c5d11ae5194e75384f48c5f131c2acc33d1865110e19f8eca82cf059c221848a8a7f04b46a141e583ca0e021bec2630ae218bc2cf42498492088202cc589087a0162095c1a9035e2d3a07ec05501fa0df42ac88790a7e019c0468243032a04ac0aa80170afa27da29fc05506fa156443c8d8113ee34921bec53f06f915662ac854706e50a0e44682830ca6224c13b88948ca70a2413e889680ff01fc01f464f8ae6167a326c2191649192618f80408bcf0d4c2a38559042e087404888fb00d603441b94347868e31a22a5c00b0085141e0d0845c89ef133c31b449b843608646b2445d843608644dd435388ba0d4c026804b12ad11761a981e7009a263c1cc804288a3086410b83f18f9e0f6e13a87e487770a2c4564399899e086c10c81c103390d4e005835286c7086c10c81bb137506060c0866c86a7262c0248961138a3554021400d867e0cec5eb4007800e00346a74323981a103460a430b86720eea16bc4471b9d0ade231845c83b30c841ec410b8676179a07ac33107b61ad437540f18662378a056c5d109ed026e07880ac801703d400581db013627d404d800b03b2026c005810b1afa27a44f38eeb13c60cd44b4820d13d9042e04d800b1322042c0ecc5dd12cd042e04d800b0092))) (q (ReplayFast.packedGroup 6 0x274c175849105de21d43a08a011406121c288848b02da00540b54a0385d6215c24c884708b62022500c74113a621d424880e91402165c42b4a0185de0bac24382ef05d63264287878b0f1a17d43c7474189220bbc1758741091608c42d149ff8f1a17e43c7481b858a0a345a7885102721e323a0c4910e0a274c43a87cd0e8213bc2b787a30a060a243fb4741892221d407488590e82216c2fc8c630fed1d0643a885909220d243a08e510fed1d0607482ed05d6181441c8c5f0cba1d0440d8389105627be1fa837a93a7124443a82ef05d6215424582310b3a274a4f1c11d0041277e0a5818e9397272c42e487590ea1244193831911a621d44e9c85d0b2e03a24c3c58f0b5627da468c7fb09261fd243ac87509220bac4688307130d273e3518c8f11c9261e4e7880691a339c443a849105d6234424a89d291a312443c2849313de1e2a43ac491069203a418f84ed09d221d44eb88d10f1a1e2c2fa878f13c614da468c49105d60c1c24b880c90eb23444ef8c7d09d213b41a4831f038a01040c0851310ea061452d89c7171e01246bc8afe90eb03a418f898710ca1ea443381f30bee00fc3fd8841022a21d24c3c0e9063e06144ff87ab10d207cc2fd803f0ffa210c08a898693ff03a418f85f50c06180442287ff0436261a468c34913be31f427484ed08ea03a41938319063e27cc29086a311a227d601c812b8256296c0d18a4893e70c7c4f1c51300812786406880f0bea20424efc49113b70d2429b498f931e1eba4ecc2ef05da276c3f487fd051217f43e989d910d1276e17782ed052e0a442fa87c10fae1ffc4ecc57f18e9270e4e1878c93af0bbc00a8dfb13ab15c42374349802a0d224e9c307100d273e249880c9397125c3c4459d864e0c64649859d0ae213d24e4c307101527064e0885893871dec301878a9383215c30187f6937f1fb44068603101d26f642f885d0c061fe24ddc31f03f201024dcc83f10be180442e49b790c617f442e49818f9217fc3ea4425884a1fca45cc8630bf2217a0dcc80d0716200a0b1c163091d03a60dc80e9130222e24d7c57b02a9229e18f88a69303002c027804d0096291245cc1b901d22a4459b8047135d06e618c8039037222e40218980936b070c16f49b18f820a043eb498197c226c44c04285850a09dc13d87aa850b1e5c14287fc84fb26cc3cb827d0f8126ce13b82750f2526c645c81e701d201340218b1e81d303a44d7c00b009d260602783191b5903a618c8c69130226bc07482ed05d602447218d7d15420dec66849af86320bac6348a849303012c5058a0d01d225fe18f803f1b7a039c6868d1881d303a418c897f18d229ea4bfc2eb1d7e0c644d989b102da0c7c175832f136a2604542897f007e36f40738195135e007422786ed08ee338455549b5863231a24d9c31918d22a9a4d8cc69152126be18c8c6914b103a6670804b03ce14dc17582ef090e2ffc60d80e9183d26ae40b881f13530bb4175839707161cec4478812812b0cec04a49a786da1d5244fc7510fae0a1c3fe442f885e03ca004c41300110876039889f00d5016e10e805b08c125661a689588a07188c28149a585de348a4d1ce5700dd266e277861f0bb126662d5856f0c1a17524cbc3cf1a6d1c8e12f82090e45265631382571327080442449918b5a176a4c7c7bb0c061ee24c5c60f18e5262659d8178916b094c12588b484a309440ba8db30491261e15781fd05c126160688ba88b3f098c2cf4983879e22fa46bc34f11ad25962af8598853f07bc14f82ca92bb097c10182da926b045c675492d84be080c16c48f99cee1c5c333817891ef095c16c48d9855e07e416c453b84ae0b6a22dc4b1060d05a628b81690a39059e0b3848b05de005a1a8cbe706a22d8a056c5290159116622c853b08b5234646c88d091eb250c4a28603121923863458529056e375a46fc0e71d0511060b7844091bb046473448d991b2237c2fa88dc91b317f42fc88f491a323e4470860311ed233e16c8ceb1959232e12b825f02a923161938015117b0ab445dc2af033d22e60e086f8916f15e41b948b38b8e17344fb48b1855a315a457c2c50ff916d609781dd0b690fee1fd8e28915b057c282847c83d7056c0f58170914f07ec020488b8a1613ea30cc0c91b1117ae30c85ea9113079c443c04316352216775899490eb097c4ba486d9b7a03da369c4471a951a6e2948d6a8cdb1a6c55b8ab300162abc6aa866c8d37135c2a58ab08cdb012c50d4507866a0db4715869b18aa141c0258b07018234ba283c33508360db41e5804b1b5e2aba1e5c01b01720e7c70443c387960f0a281c2630b39126e2b98e84862316bc64684fa8077133c0e0803b09f50c361bc8313061a0c44207849b0da60fac28189291ba20be224dc30d0d7224a222ec3c706e50efe00583ba86c7179c4f2427f88ea0efa10dc115007d06060c0821b06c624d210dc27f0342117410d818104fe1bec0d380431365086e13f81a10cda061c10d83638a0e09fa10dc181093614ca0c0c36304fe06040d0821b043221d20c0c27f030221b437d4875925a36b2436c1b5036225720c0c27f0342060213fc00b04fd108e24a842290d7103474a464d8bea1ffa1ccc6690e3239d213fc49b0bce09fc326896510d60e644b5486b9396011c67486fc8c9b08e411684bf0a6619340c7443b89de) (q (ReplayFast.packedGroup 6 0x9dc0bc888f03d1148e13b817903d2148c447c1ed0f5d148e0e5814f064e13e418c84f50a2209dc0e5814f0fea07a40b5813309ae11643fb86dd0cd235843fd82531bf9144617782eb0a2230c227cc277115d072e13b88af04ee1f040f4816d01d20c9c18c80150396055427c84ed11a626f20e5c2770ffa07a4123817902d6135c193831910361fd427a813901d6116429182810dba2da43eb8669032605d40e587ae903707a40b680e905de13b44de85711c3e08a674284b5004d05e613b81e902d60d241938319172a206c44784f50a4605e409982290fea04e43e08e5711f6286a114c34902d62e5416f89c7138a25fa0bcc349103607a40b68015063e2d3c0aa8179119614ec42482b1008905e640d816b04ee07a426b87f508b21b74334817382f208a40b9488f90360d2413b81e9111e22bc3fa816d002a054c3cb8137169d02c60588135026e1f2a447c349138a271c16f831f06320bbc1938d0701d21d041318257111d206e1a489c7138a05ac5ca8327002a0bb464b881b09e6379240dc34902d62e54231827701d20c9c177801505da167440d8995095e13b44ff89e0932b03a413b816b06922e542ce880b10370d240b58b9501d212d425889b903d205b41a489e305bd16763f6892f096a26f213bc16b069203a416082770b3a2e5440d892f137a12d4405492f896212bc4df481b83d205b400a881b02aa04cc2ce834904ee0c9c18c84f502d62e54291824d09ae05e43318d610db2286422c8850903703a413b83490b3a24bc193831909ea05ac5ca852303d205b440d8a15142e395c50c884310ca265414a8a1b863e00fa50cc0e90c0609ec4f58db50fcd285e07487d30bf209ec3ea8db50f7d285630289b71cae1f4a509ca1310d217fc4214a138c0a17e442249b78c0a181c43248c5918a219430388428b3b07d40f444df858a2e5213bc34901d2167426f82170af626dc4fb85ab0b5a280413b87e70bfa1faa500ca010f5213bc42e4a018bfa26543d649b7858a271a26fc34901d2137c2ce834901d20c9c18c82ef063e21d416289c71a0e223e5c882ed083a22dc176801305d601bc038888f023221044d58637870e209a2cec32706320bbc176831f002616342b78c4b1ac232a41168d0706e601ba27cc01508ca0552137c26f0f05137e16289c484df17fc3c48ded0f1d07a631b81e90b3a312c6b0822d04ce1ddc26f82750ef107a62ce863704de07a4074832706320bbc17682eb136e28046f68515057a13e42618de90326225c5028607107e0fd441783871423117440e4a058fce280e13a87d0940303a40f4859d136e2804501878b097e2032501c5fd0f1e12fc4084a01864e0c6427c899510b926de2ce863701d213a44db863709e607a4231832705de005417689ff98ea06722cec59d03d21dec3fc89f3897e1fb2457c4ef0ff111762bc845c8c6f16740f480e90c6e22bc4f6c9bd097e26fa4f5c8670bf2219231bc59d03d203a44e18789095b12ec3be426f8b3a07a4256877b064e00540cc819f04de13bc3c4426f81d227fc61a87890a4609ba26fc58d064e0c64177831f0b5a341c26f44ad83d20c9c1778015063e18dc0cf84ad0b1a12f425b88af1ab216b426f44ad864e00540cf81990b3a07a407484ad087630d413785230ff110ee3fd87ff08761fe2256c1e9064e00540cc80e9095a2654433885d0bf213bc43249958c0617f443484ef10c512b61938015033e0c7c61a826f0a46146c256880a91f703a43fe87fb0bea18043ff82950fe522be1938319097a12dc27a4875858a0b1c57f459d86920c9c00a859d04be26523c8c2ad11f516761a48cdd0e8107a62ce81e902d60d245ca80e9058a1e2412f87f88b3b05ac1a48b9501d216743c884ef09d227ac16287968f2316743c8892f10ea31f44eb487581d205ac1a48b9503d221d44e18259115e1f0414b8796939f0e1c3f748af8c0607cc3d448758ffa07cc3d547918b3a05ac1a48b9501d222bc0f4859d0f22099c0748875118a1fec30087f2918b180c302884090eb03a42ce81e909da1e44133825902d60d245ca82ef05da0b142e087fb0f822f942fa829905021ffc3a887d70792160c63a479182d60d245ca88c501d1167665781e983d205ac1a48b9501d21674162887509de13a44f587730f2e1e8c4e786a3191e2fc43c885050f5927ae0b589eb13da0c7c18c82ef064e341c1a48b95002a068c0758157164a276e2d68c8090eb03a40b58349172a0b1443a87f893a70e1c3f849959092122c16d459d81d226542ce8875137926564ed89f302d626544ed8bdb03d20d245ca89eb13da23940ff899f009a2c624cac16b06922e540748875118b0b143bd487586921d0646282da89170ab40cf41e988ea05ac1a48b9501d2122c1628a0282d70d24248887513a61d040b584ef09d22654177801505d6215c42787a9090e3264288878b02a61ee409b81e9169d26564e9816b09d213bc0c0887509220d24193831905de005418f82eb140212644ca858f0b56341c6408157140a283e2878486940b0c644fa87a2932b13a427780e9140a17f4501848b0f0e26544728536932b097c00a899502ae07fa245c2ef05d6122c118c23118cd281617782eb10b632643c74a0385de0bac3fb8c990ef5280627480e905de0bac42384870916143c118823b10a60b6c2fe87f482d7) (ReplayFast.packedGroup 6 0x31d413a87e891d7154c0fd8531018a03a41e688eb132b20fc4c5c60710b923ae07481fb0aa6031429883cd079e08a4075897f0c0e1f444c58139027623ac3d48205038e034c43a498b92c20c64163827515da1f9c6ef8c3492ff205c4208395070e1cfc729882692c3258442285fd1081258630385ff10cd23ae3c186070f15206e3c185ff0f1d175643185ff107d154e40d856f018a14c41e681fb01d603a447585530ba923ae2b7858d13ee26642d6898104ea1f7c469c5ff0fd5206e40d880f0b3a217a40dc1fb103622bc0b6859d004922be14687ce9037206c3c4887f90fa202a40dce710c7f16743be422983f614c406280a101d603a42418229096618fc32b884c896726f44e184b310a2180c42744b389660b8a241c2ef079a206c2418853906e181c427481b8c7e20dc2ff899910a508a60fd80e904522144301884d109e195e403859d85d611ee25d8306845305b405080eb01d218fc4de847b004907ee05080eb01d20bbc11481fb08e20b8c2bb859c83f714c406280a11036195c3fe83cd079e1fcc3f781fb0ef6324446541fb81421fd405080c50a62195c3fe83cf0fde0f343f988cb0452028432b87fd018a14c41e687f310fe1f0409c881b01d60c9c00a856f0baa16b43eb827d033e07ec0e38b4f01a62bb40268b6090ff028407580e90af6395c2ea87fb0b5617ec3ff465781d6195c40dc0a10ff108a605080eb01d221fc3fe8619014208a407489bd115e358440d48af802a397a43fc2290a62031405083cd079e1fcc3f787f90142005445783910ff631e443f48af814222bc465c3910ff522be25d87ec845314c406280a101d603a41778229079a15dc2ea87f308d616ac3ff85fb0ff212bc3fd4229814203ac07482ef115e08a44de48af81421ff4075865781d218662df81128a63195c05086190a621ff2447c7310fe1206e07480150b3a1fb426081548caf03a4075890b0cad1cc617682eb13dd195e29886570e61022e4db88430232022c3a347ab81d221942fe8869014226f419380150e9d054e07488650bfa21a405082ef002a0bb40a981510afe31d414287e88e9f1d3c0cc475f8afe11c23a7c327002a1b042d9819c8e6303a443285fd10d226dc42180a1137a1be618f803f0082144c14a408b8116008236ec9bd00c6008418c8205038e31a443a46578a62193432b82690b46203c25d885e8caf0bb432b869f8ae60dca32bc013134518fe177863e8c9b03ac177864d045331f42b8822908d5193600a8d6102aa21f4407463f8ae211c2298c0eb0bb1031629880c48c3303ac48580e88a6302843a880e9064a004c1ec85310eba181c2fe87590ec21d6c2c78c390b56060405489f7186a15ec3a782750e9914c6050875107b203ac07485310eb217fc4cc87608a6302843a883d909aa1cc41e38755064a0c6417682eb0a6208cc1bf83890ead0f6607483250632004c3af83d90c061d7424d8d6100d5031607580e90bb2242c3af40a1814205ac0624349871220ba122c85d10c617d442f40c586920314075824501d10d2605080d10142031407580e9002620fc1a4806b00e2186424d85790baa16ac31f43498692004c12b84811a6a35b231fc8630bf6217230cc0e9002601ac038811d093626e2050c327002a18640cc82df03fa0abc050461993760b7a2cfc0150aee26ba2b5c01503a5032606480cb05ba39641568ece8a470abc0cc40c5818a142e16f84fd863e080402044c9863200e422ac20705bd031622a80c504c6081c3a04455864e005422a80c5002a098c19388490331031606286f901d603a4324816b04020abc351884904ae3aa40d987a90f3e17ec26485130f5913262fd86010f5a262c3d540c581d603142ec82070a6a1924635819317ed0316103834901d603a41938319002a14d40b581790566323c289853b099200dc06284f9986a067a264c32705de005417681c71c4a067c2338c7488cb0fe463d4463864e00540ce41b383661a7a22cc20708ab08040cc443b85de0bac507434985d619243518ebe84ef258453b42458bb2242c42f4235909a136c42f41e991d62132075c0eb03d208860b6821b85d63afa0e5c117004105e60bc81cb108a17d442141cb8bf61804434417990ca219c2fb884082d70c7c10d40eb8c9205ac1a480eb04620b7c0c082af109208cc11a865682d703ac193831902d613d4231859f064e0c640b584f508c611940758349039603a44dc82df044e04740bc41cb81d60d24130825702f303a44dc8013194601aa0b5c1e902da0d2418c816b02f227d43d3416b81d639ac1a480eb046207a40b684f302d6135c177831f05d6130c0e5848f09920abc424853b048a1f3c42681390ad6116436e863f0441072e0f4816d09e637640758349064e0c64177831f00260acc2d5853b05b608b41308d071a6e01ba095c1f10f2d03ae18c81cb069209dc3cb81e902da03ac0bc812b0ff203a41938015033a10ec27e86190a1510ee17782ed095e13a423187fb0ffa31d43264179802a3a1a075c27703d205e40e587970ff205b40b580e9064e00540d180eb1bf6054c0ce87fb09d209ac4ec41cb839613e42918e57111e09dc07487fd0ff618043f9855d03d2094c2c2881b0fea10ec4de816b09ae064c28882bd0a261f5c3fb85ef11f608540ae843d07ea1d9422a87f105461b6c03d822a911f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c156845905b5060e03a80450ffa21940c181eb104212041ca874683d7060c0f580fb00ce008a100c327064a08fc156897883d703a42ef80750306019c7218244830701d407485df048a060c0f584bf13c107ae07480750bbe03ec4f0418384361e3403a88650fa6158c12580450ffa03a42ef82450922060c428813913c2129c42c843d1bfa198433186df0db222b438484570f76140426b82010a69060e03a80e90bbe091425889e080eb03a40a98075030603ac40e8d61048e1f4c2b68c6306fa12440f5880e848f03a403a818301d620742b3815318c60df4248880b03d721f425580e910be161c2d387cf109a1e2442a8213027210f40ae81eb1ca620bc1b086410dae16fc22b41eb8f9e09443a1418390be17dc41f407582a632c440784af0cae054c65880e90bee01d440280eb100101d607485f702a6098c2c382ed05d620146318491094a12f4404877d02ba35843e18213048e04e40c1880306fe394c1fb80750e721d9c12482ab0ce9060e09c824702ba03a42fb8805030619a41c481710e72079c2ab41838dce22b44c987b082a701143fc80798b3a1fb2022c0e9008a177c2fc8183117216744074045858203a4022886900f226f4432815310a207ac2488493087627020f5c04510d203a403c88c505822194127815310a226fc3988833137a0bac14a851304ba263c3738669071e0e1c1838747104212fc03389c30fa604e40f54295808a21a40748079118a219439888331b6a1fa41c783870e8e208403382750fa509764de85010a26143c4c789c102be11f20a9c2c100f2054c12e4293937a05740ad89c10a22263a12ec9bf01d1054e03c80e9058226f4175845a80f3011403c84af10bd01e6022807910bd03ae009849b0c9e0f2412e806a80f3011403c84bb101d01e6022886900f22164382880f10fa1f4c42880150f1a05542114079894a10ea02cc4bb0cb901160748605008a016450981530d8216cc13d87de80b3011414984b307b2016429c859d0a22204439886c10a8216942d98e85194a1df440088070e72200c3ec8809049a05742b380790b160d8410a829d0d01016607485711d0a12bc45c881d0e861cc41a44045852612cc074804509da0f642b98059117216744084059864e0c7c175873108ca0a5407585a509a2016424f84af0a35134618f8bf30b3a12ac26840598a02202c3be8801100e200c3ec850f0ace0d8410a8059101115ce43e881101d61504652880a89db03a43028a1302a639c42c18573106e12be27684ae8b0703a40a984bb100915ce2238783002a1c1421d81550f92108c41c43d985da15cc1e483d906e512be63e84af13ad14e66b088ae89db13b432643c985da0f2434f4045863e0112298c2ef05d62024254877c896703a430182c1063e26f40c184b304f61f9c2d986c1008912ce0748183118a180c232827b0fcd03ae15f8e7a814317543fc408b81d6028404580af002601c424d806a82a7217c302883e81d7358405040b392c2340a050c0a102a603a405987fd01d6160a0a9c08b015e03a405988c503060f1c61a808b01d202cc259860302a512ce13c87e8878f0c9400980ab08ca02a20c1c9eb0c0617f443440b3830612cc07580c50116028407485d9042e15ec4c38013015e0c9405585310ffe17ec3f983c700da02bc18c80370122244451a80b3144114c610b857b130e17f413c87ea8967022c05780a101d2004c175807100d615e464f84b3078e136c303896109bf20fc2c785ab030227da26dc7f107161fca259c08b015e004c03882298af20bb41b941fb83021fe20c1c08b01421fec0c181b785161f420c1c08b01421fec07580c502a709e43f340c58af632da045c0a101d20c9c18c8015018a14c40fd82290966022c0a981b7079a0f3c4b0858f0b56137c420898b030237b44fb859f0306136a26fc0e90142031429881fb045212cc0458153036e0f344b085ab0b1e181c41f818113ee167c25f8804836f00544de89ed125e05520a9c08b096607ec07582ef02a611ac2bb81b70fa20a3443241b781d603a425980a102a60bbc2358577137a07ec46286030bfa1be44344153811612cc11481fb0a62031405080eb01d200540aa8157036e054c30382ef05d632641e68853107e20e4102849309bd06de0458229002a055c0aa84b303f614c406280e9064e0c640db83cd079e258442085ab13161b0410284db90ea377c27c41b78452022c00a81550966055c05080eb01d2054e4de82050a71022e25981fb0a62031405080eb01d2154c4de81130b7e03a425980eb018a14c40fd855309b608a40a9808b036e21d22c1c6191379136e07580e909660284062853103f6154c4de8113045205340a487ab0c06213c26d87a8896708a407580150966160c24ec49d0c9b0bbc2b884af08d5160e0fd8531018a03ac0748583079a26642ea4583845207ec6b088af0c9912ce738887e845308a472b822903f614c406280a101d603a419380150966180c2fe8553137a1b743a788688aa7154c07444b3845207ec29880c501d603a42598553879a15ec6438960896703a407580a103f608a429880c500c600844de811310ca05b425980d109b621d410287a88453028407580e90aa623ac4de8113045216fc43242298aa608a422388eb018a14c407481fb118a0f242c182ef05da180c2fe87d310d2) (q (ReplayFast.packedGroup 6 0xa9c0a48262855316342c78634854f00540ab825905090a8e1938075063213d4324816100160a5612f8293808627c4142c6fb063e00fc0218cbd172e37545ee426990ba099642a84931099098e45787f883d712dc0f5416385de0bac0b140898b1e004c175830704c6343400f83f907ea0222131c07505d618ec260830684bb1edc0f787f88367217c03ac1b300ea203a12ac9ab04aa0e541c9884084ab1cfc0e7874482bf095439e815f0e75095612a815f071a205a12ac8270726204a0edc25503b6209c1cb883084ab1cfc3a2838b0e79094619282ed063e0bac1bd837f010e100a125c2ed05d6021c1c1423b90ce0f8c42041ff8ad215743e841db871e0e34420415f87120e1439f407580ea0bac183815e83730c64718893282bf008c0af80750fda0c7c020826503fe0a343e1814905221e620afc1b302be0abc12f824a82bf06cc00580750372177c12f802305de0bac254816d064e0c7c29085330476310c02c862d0b4e17cc0c08531101a1ec40af8505046a1c9c3718df5100e092c23481da847706cc12f823b0497002c123cce905b1091618c8935006d08d628282a8837301d417581b9060e20420dcc07505d60c1c02c861b0c2a008c175880d100a0e444008c9f037106ce03a80fa820f06cc08281070fe506ce39b81090e7d01d60d98075055a097c0c0800b063e010401f816105b235dc07085491be101d625f880f097e06cc23180750a52002c11a87d9050e0a0412281170045091618c80370e9a05240e342358366097c0058327002a22ec16c40758366016403a8c8f10d106ce25f800b063201142948187046a00e43cc8043036508d625f831f13e601040c98235101d08de432896510a108d613d87d8845709d43f1422599120b2a10dc2eb171a114c5d14205840a0c9c00a8ac2808b011402c87fc842b016403a8868840721443fa828d0f9507ae193831905de07ac2b8814b09f611aa0fec20303fa0662109c2350f4d08264338835070e208a100c28d04f61efa0fcc777051a1dea0f5c2ef13a9077627b82d283b70acc10041d38c361be20e7c3911351072e0ee8484830706042284179803623520b5c5f71255056e19c834082a718a444041238ade140a08cc36507f501662dc805882230cdc704410d8666089205ac33d05a9001605a800480ef149410d405980ee03a4086811102f2016408c807700b203a40868111137205e43918020822301dc02c811104c225ea08cc2b31121044608c811105d6390c1834119823201d44318731105e002c03b807510c60acc02c82e104c20e3c3a14119821a2172088c80b021a01dc02c80e9004a1c8c4f0410d80ee098c02c807505ba0acc1568d610faa0a043f540b181621e143bb813b0ee5037640e83930e8501ee0ad815d0f6901de0a980e9008a01643fd86010fe610e402280e90ff618043f980770f82092c10980750ffe0fd41fc87f10eca01ec3eb80dd03d501ee03d80450ff6161407489bd00ea1ffc17782ed0b6631d46da86c10a02143c4c789c1054e057c11586e51bea0e1c3fa857d0fdd037602280750ffe03a43fd86010fe60fd43f880dd00ca273a06ec26b022102a603389ce80ef0bb41778075008a1ffc0548c751ac21fec07486010fe601dc08840a9808a01646b087fb01d218043f98077064a0c642c088fc80ef011403a87ff00d21fbc3fd873113a501660228077015203743f987f900b2039613487ed0976168a02cc7f90e6e01641c987ee80b301643f640dd80ea011405487ff00ee1cc43f880e501d61fbc08c80dc81cb01dc07580131ac201c206ec3890e6d02a603b8075015208dc15982ad04021fac2ba82810fa902a6054807704c60b6a054c07509fa218c166807704c602a427f85ea81530c9c2b581f911e201d427e8863064a00540098c3518f636d407281d30152080c0e5407780ee03a406e89b9048a046c1e38c350eb60a1c3f240dd81ba13f403bc0dd008a01dc0ed88fa80ef01140c180e90c021fcc086873702461f5c4de80dd0eca01dc14981ce80ef0a8c03b821504aa26f40f385850456199c0b581cf8ef60814142416b84aa165c0bb412380ea01143ff8c7b07ea05aa086c0e90306180402287f300ea1ffc08c83c7186a044206ec0e90306180407c8075008a04344de87ff0fe6048c2d98c7b1b6a119436083dd07ea14042878765131e1fc44e082a700f6057c06e86590cd6073a0f5c38f0e6d048e022810d01d2060c30087f30222046439b80e90c0201143f9807502461ffa0b5c38f0fe1048e1c7888e8223011444f410d81d2060c300831f022205ac3ac810d007d044607481830c0202bc0f582ad041205e4088812284130474057801300d6081e156853a83d701d414387eb056614ec14c87be82230bac08883fd0e7e0e3c413418380ea01143fd88670566060c12b82db008a1fec07481eb0236045c4dc8209004107ae02287fb00ea219c074875d09fa26e41e38c35050e1f9a0c1c0450ff603a43e88183048e046c4dc8207052e1ea20c1c0e9008a1fec03a88670fa209444dc8183191e00820c1c0450ff601d443382b319dd01d602280e90bbe01d40bc8245030617d43fd81eb0fa2142c128c11b048f0a643ae41eb80ea011407481830bea1fec2ef824502f20c9c00a825703d625d4458819e83d7095c07485f5064e005408d875d050e) (ReplayFast.packedGroup 6 0x164175847b00b201d401282eb08b601ec03a80211ca620c43c5811303fe011402c8015109e125409b813302aa019c0b5881f02e60e1433088410dbe1c84318861b08fe1fec43383791cc504de089843d00ea01ec3c5849503fe15940ae80211ca620c42c48059004a01140ba800b0292073c09c821b026e1f441bc87a900ce06cc40f87fb070a093442081770c36198443387211cc5073e1758b5b02e62d444d6866906ee16ec29e414980ea01ec3c58059004a01140ba8021001607c40f681f50f521ee43fd8149038d05ae03a81f503f21fea089c07b00b201d40128045042605d400580150f0e215c316826509761fdc42385a103ea044c0aa86c680f7016403a8025008a084c0108e5303fe17cc2ae807b02d6073c101820084270bac25383068407094c0ae8497073205da100c839071620aa0e7c07b00ea008472981ce82d701ec03a80211ca605ac0e7c78107161e0a0bac2eb0a520c1a0b5c1f504a601ec0ff855d008a17cc03a8021004a01640058201052e124425384b11cea1c5c33381f103da05ac41c8837042637f409c82af11d21f220b5c0450be607fc2ae8297092239d438b866700ea009402c84b1094e008412981ed02d605740e7817482d707fc022816b0f69073e729838b039e20a403381390f8d080603d80750042394c26d40a987161fc203dc1ff0aba01d40108e53008a17cc012805905d618c430d845b060e1244253807b0402094c73a87170cce07d43f887f50fee37f409c80a90f8108060ff8075046a1dea03dc1ff0aba01142f9807500f61e1c3bd878f0f0a093c2cc870f0dbe22b4148821480f707fc2ae80450be6094c73a87170cce05dc0ae807b0fee09ec14887e303261e8a0ffc0450be601d4012805905d61e340ff862b0c6221943fe830708b6094c0fa8491094e0a9c11b41ff80ea0084048884300ea0114010805903fe18544328e53071620ca0ffc84304021ff408480750f1a07d40058325063e21a40ff825107fe2c1a100c04500b21874316820110c9011603a802100160114130820284af0f741f1824b0f0108d60f781f3042b1dd43b9819304f61de2109c7b30c621eba0b5c5f300b214443fb87a30c3a18b442d88570aba39d4387872102d61dac1098e5d03261f8a109c3dd07c6092c415420190860e2c128883283ff0f741f383e30ee2092c41941b384ae0c9c18c8015044e071c2a08c691b8223dc6f888ba822706cc4af81128367113c2298bc480b306cc02c807500160084033820112ae01d4010805904b607fa100c0750402394c0104201842a01d4132821300b2168401284ab042e080402282a905de0bb42ba855b0b4a12442f981b3064e0c943c487f9105e207442a824d070a057441f81770c2e19842db886303261c8411a87b6842b20740f5c85d070e20ba0a7c14f03d5080e659821484030164240829283ff0c9c18c84f51b7e13ea0fcc481004106ce03a878910be01d404481f103da1e9c3db82af03261f940d982870eb506ce03a808900160a3202cc05910be1f3c14081b303da08043f281930f6d06ce03a878880b301d400580590f1a1ddc0d9829905020a8a0d9c07503f201660d9885d052e002c0d9820300b2217c0ff84911cea1c5c333825300ea05dc15584a100490aae0ae8854854f1c5c42c866712e101662f989bd1372016410a82b30e6220cc153838f0e8d0a9e08e8c4085471d2c3bc82ad051b24d401042858086296a122c01b0999080e14b8491036601d4005832706320bbc00a82eb09ea0554261828505460a3471285f304062d6c1558021048a0a9a155c00b00ea03345aa85c50f1a1f4c43288b50ac62622101c327063213d40058075050a080c71242a78c6a145427c42a3801601d41428327063213d401b8e24850b00540aa8327063213d4142429785d601d475f41f983f21e3214ac9cb10a90a4e03a8020851b03a40228ca3137106ce03a81b304cb15c40128021096a11ca0d9c07500160c9c18c801509ea05540d98265038e0a1610980b116b5099600581b300ea00540aa8327063213d41018043169d080e005807500420914101878902721f3a0d9c075064e0c6427a800b011206cc7128021048b0c6401b8327002a24d40a4848a836701d400a8155064e0c6427a8039042602c45b9804b14a905a6193831f00260bac0b481670a2d02263c481f50ff101d603a86490366022412287cf050209660c987e4848f32641324245811206cc03a82018f4e0a5c3e74185892227220a4c2af048902260c28075011205220f5c2ef0ebd052619382ef042605342bf89768113085c0c284d70c92002c18c81490f42071c6348c65006e018c0118089055e23da044c1b300b2192403a86350c760af40448434830b002c0d98075064e0c6412c84f503d6091c100864900b218d41548185057a0c7c1428ea50972391401f4201842e0864100428585da0bac64b8307170109661428247030a06cc324800b0632096410081930072098c3cb828d0f25080610089b0850b002c32481610525091e0c2864902c2002c12f82930c920584005825f031e0abc03a8327063213d425c824684c71afc70a8e0e830b19240b0807500160c9c18c8263029613ec14a831900ea0c9c131814b09f606cc02c864902c2002c15481850509098e03a81b300b20a8c1548327063213d432481610016))) (q (ReplayFast.packedGroup 6 0x26441298e77033e1c5c28886671bfa1fda095c04505de00962bb8e1f029612c40124067812e03a402c80450256171c033412b812e03a40958045064e005409dc991033904ae03a8797008a00542bb857b0b9a1fd43e0815704c61afc09d81ab148d025e03a8045064e00542f980970166035c645812a829f0c9c00a804500ea02cc06b812b9bda066206bc9950ff1025e2f98075008a15bc04b8c9118fe028204bc0450be601d404b808902d6322c06b4097808a15bc1df8987012d035e03a812b0ef5025e022856f00ea02ac2f9809702d2008204bc56f05de0bb41df855b0b5a17cc2ea81f31916395c4c0828913661e5202cc075008a07b404b85f301ae06044c380b300b232a40834059808a17cc06b80750302261c05981f31922053c40d84af02ee107402c4177808a20dc0b5817683e7324400a8c8b1bf505de57581391cae1f220b5c1ef03ea09bc3ba414f808a324403a80e581ca008206bc075008a035c4c380a081af0efc1a986fd13f60b24212409783da011417782ed012e08640ff4097803e035c04b80e9029e01d402283251d9e05ac30f860f0ff61f9c433829d0b5209b434287250bca0f7411d824b106105ae0bb816a836707cc3d34177877e0d4c337416b80ea03a41db8325003e3b3c0f6814f02d6035c04b804505de0bb44c3855b0b4a1fe43f28863053a09b434287250bca0f741f1824b105d05ae02288410c3e20fa0a7c1ed003e01d40228327002a16540d980e903f21bf44c3863901ae07ec0b580970f3e1fcc42284ef049e0a844c885db038e1f7c2d28133033e09b42888687107219e43898e3302ea1f240a7883682d7007c0f681b301d207e437e80750b2a01144c3863902ee0bbc17681fb02d607f43ca81ff8b5a24cc2ad41fd9366018c0348735072a1e6a0b5c01f01ae025c0f681b301d207e437e80750b2a01144c3863902ee0c9427789910bb6071c76785a5026605ac33b86851c6607f414e826c83fb16543df806300d209520b5c24f0e4a0e440b587eb054217941ee83e304961f720b5c68d0e4a011414e82cb04ea09440fe8e5d07c605ac3e341fd8faa01a44114177808a261c0748075064a1ffc06b809703f61e5c27789910bb63b3c3eb85a5054a09b434287251cba0f74125817683f707ec4c68a33116606d458541fb8352256c45981ab111106ce2ca8075008a02cc0d989870c0e07ea0fcc01f00ea041c0328595039d07c612a81cf9356394c0e741ed808a15ec2b78579002601bc4d58e53039e07a642083851061073e1c8863680db0c9418f8593199e26841f18756803f007c0228229002601b20dcc8cb0fdd06ce03a804509be02ca0bac55f092616620b4c075008a03a40b480b303f6261a0b4cca9008902ae2c6858f0165007e00f8013008a0c941d880ab1d6a01d417782ed1ca605a42bd825b190226442ad8227076e05d467481b882d301141148169008a08a403a81b3039e0a2c3f783850fe1073e3e383850f8906ce3f9828b0f91066e0218a6e82ef1fc41f187fe82d707d40f98113112e1e741f187ac8227044c3c7401f8122007a0b4c7570eaa0e143ac401f82d2007c03a8045144a1d443ac874b03ea042402c8aff0452269a0b4c01500260244512875280eb0c9c00a88bd0336233c674804500ea004c175809100d600847378187060d054e2b7898682a3011408bc2ed08b90326114804480f70bb45084075808a0bb4009811702a2079c06483bf00ea0f340a989b5036637bc44888b700dd01d60a881e701920efc03d8117008a01d440b83cf00ca17644da81b3039d032603d804500ea0bb4064415180f6045c022807505da0b7c064c62902a2205a03dc117008a01d403d816901920b7a0b4c16900f601d402280c98c4e03220b4c045022e05a40f383bf02ee06cc0b581cf995a0b720d9c327064a0c64177831f047e0ab41588d071d9d05de03d804500ea06cc0bb82cf056617641e78822836705ac656417780f6045c022807505da0b743098151104501ee02282ed02a2011403a817700f603a20bbc075008a189c40e4173970e06720b5c173080a045c022807500ca05ac19380150a4622420b9c117008a01d40b9817700ca20720bbc1170042097c49688d90f2105ce313845482d301141768c65116e05a2064c8630c2603220b4c405022e011403a816902d7188c4d5416980ea132440e4117808a045c08d82ed1cd609540a8c579079e0dca064c81d10c616ac4cb407b8bf639ac40f407580f605b403a815100c6008203ac045019205a4313807482d3004c1b5806f063e147c01f40c986d6011419280130c52054408d83cd02a626d406b8d0f019105461b5801302a21204036415186d604d60098070816305b400a815105de02c42bb847109d21f3c09a87a68293092433d866702e504de17782ed052a07a42c8811d0aee31da091c3950e920e1c7298834823b0bbc1758169090d01ee03d811d02460c9c00a81fc8247097c2f98740823b011417782ed02461e3c2c785ab023a1e0c3c481810ab615bc09b411d82461e3c159807b0be6008408e889082471e2403d85f3008a048c3c1863f0f16142c08e83950e65048e2fd878b0f1212b4091413787221e2a089c25707ce1d8a03dc04501d2189c31480758c4620fc1c8885c80cf0c9c00a831f1c0e34e202cc1f502122c12022c075004a) (q (ReplayFast.packedGroup 6 0x19340aa80631c861c12033c06705de0c9c00f8075004a02ac18f8319008a0b141df8d070be60bb40e3806d029e09f42b789990ab626042d682890f29019e1778327003e01d401280ab063e0c6402282c5077e341c02c85f3002a019c0368097016637b469480451bda0c9c00a819f00ee36d204bc2ef064e007c03a802501560c7c18c8045058e0b141df8d0700b20bb42b789990ab626042d6827511a6025a036ce570aa5019e1778327003e01d401280ab063e0c6402282c5077e341c02c85f3002a019c2cf8987093a02ca033c025058a0efc1028058804b007c03a804505de0bb407485cf0b9200940c189870ab6019c1e780a101e60c9418f8ccf0b26268406480d7051601b43b040d78faa0f8c3e340c98f920a2c3ac40a1820604243ac406781d2019c2c68593039e07a44d5406780ce1c1c022801f0b92173c17782ed0306156a033c025003e011400983cf00d50096022801f0b92173c17782ed042e156c2c9858d03b60c9418c80630cf9007e0228319003e00dc01282170af6018c4c380a0804b007c6aa8075004a011418c801f006e019c3ff80c90ff616ac08340c98b5615bc6a040678bbe01d401287f304a21fc4033838b0ff5019e03a80450632007c01c899b0ff100960228319003e00e401b80670f92037407480250192266c42080d7020f260c0f840d780ce011408987c88193035c06e80e9004a011403a85ad019233e206ec0450632007c01c85f3191620fa033c0450632007c01c80670be617fc3038c8b10c6139442e4067808a03a401280670b56183c2ed813b019209d40228319003e00dc07480250b56260c30681f10fcd032618c801f1b8230d2033c04500ce0282034c2cb053e0a843de406781d200940348066804b011418c801f007213bc0c1802480d301142d683f1008a0c6400f8039006e266c03480c9140501a602285ad01b9019e0228319003e00dc18f85db0ade019c3e882750fce2e1c01f4067808a15bc18c801f019200da00fc01f008a01a403381250ade04ac08380e8825705b403a80450be602cc6f68c8b04150496033816d00d2060400f8075008a261c08380e90166329c03a80e90b3602ca083c52f0441019e0348181003e01d402282eb00ce261c102877b103603a42978ebe80cf019c022856f0af201a400f82050f160e443bf406780d201d43f98067020e040c3ac8065008a25fc30f8ca880cf01a400f804500ce1f2404b85790ade25fa04bc0750fe6060402282ef05da261c42282a1012e156c089c5ad01af09d43ef406780d2060400f8075008a15ec4c380670a5a14ac07487050165019e03480450af601d43f9801f0bb206044c388450542079c17782eb0be6149c297861f08d6121c420883700ce20e204bc7f303ce0bbc2c8858d015620e442080e9049e14b429782cb08d61a3c41b871302e901a603a87f9003e025c0f383bf00b203a403a8025008a33e42d6806901ae037612882290fba0e143ed40d7803e025c0f383bf00b203a403a8025008a33e42d6806904f209d406e875a81430944114815e80d301d43f987df04ea1f2413c875900c601a4128815e812f025c022801f03ce0efc4c3857b00b203a401285ab117e0c9418f801301421004729806e8143028400f81e7077e0164074804500ea0edc01285ab117e035c048812481af01140f383bf130e15ec03a832500263b3c0378e3701260ae40eb8d448143011400f81e7077e261c2bd805901d200942d588bf0269025e04b8045003e079c1df89870af6016407480250b5622fc3068013026a2e1c03781cf1409025e022801f03ce0efc02c80e900ea00942d588bf0c1a06e43f9405980ea0114050815301ad009603a8045076e22ca00fc075004a1fe4022811300ea025c0748025076e04ac0c188b3038e1f9403a809701d200941db80451166016400f85ad170e264467c81250b3e0ae40bd8c3c829701d412c825c827701142bd87ce8257009400f8275107e03763e7806300d20372089c075012e03a401283b7008a0c9c00a81b3077e22cc089857b0275044e01287a705121f3a064c065039d019e127822502e90096012804500b2007c03a8327002a019c03181730249019e0648059002602440374025808a0bbc27781c7004a011400f84ef038e04cc033809701d2183c30f805901f20c9c00a812b0b3e05544c885db033e169428880690226213c42b88670f16057424a82a103ea0cb2089c24f0296056c0ab87170226199c42d8dfd0f1d056e1c8881882af39dc0ba878682270a8438787190e421a442f282cb03ea044a0a5c24f0f0620dc24c81f511f104ae0228067012e03a4307861f05de0bac25488970256210442288370f9220e4127849302ea1c3c13a86df0fbe22b40c987b28257011444b82ef05d612a400f84ef038e04cc0d08067012e03a4307861f00b201d4192831f025616b41398193117e049420188e5039e1ee442b88670ede07bc28283e7178104ae502812b0f9609d43f0412b825608ac3e6412b8abe093c2dc8493087a05d438787170e221c8436d867708ae056c0958e330f7d04ae172829d04ea1cb43ea85a91cba178c1f283df1bc1019e04b80e9008a187c03a82ef05d61fec03384ef038e04cc095814b0952225c3fb87c111a221c438886771c65052e03a87f5026603a4022861f0ff60c9c00a859f0ef6) (ReplayFast.packedGroup 6 0x4d60c481d1008200f474c80e11afd020e1868082826739e41bd83a707a104ae0ef8ec0824b03041eb4123839200f2045c12d011504762e8863311c1045e04882411a31044e66b8a1e82130b0c163804e820f0e941ad80dc820b002c5a7410380162e5a050c00b014103ee6018eaf0d59028605080a9146e012c580401380260f0a075c0131a650216009808481d3004c66140e58026314206ec0130655035e0098c2a802f004c00b40a98152035c00584d700cd035e05080a909ae0112062c70b167d02a605480a1018a002c0338353126602c2062c0a901422904050895b06a602c6009812d037e31c476e853e8153002c05440ad946228ec00e80b28153028406280a90026071c05881d519c20cbc06b802b00962c1c586830d081e24a405686b281af0cbc51e8a43081e0c3449486b30cfe2554056c01306960ba4665872b073619b402a80cb1b7102a606280a1002602a41a582e906a624cc05888870b6a0cbc67081d5015a00ac0258b0d160e103c186892919961ad41d186970cda38ac02a80cb1cfe0dac6d540ad80260074197834b06a628cc5218a3d012e28fc186837912521ad435986970cfe1cac70282f505f219b41b5844708ea0eac06580ad088a31441f98368818b028405480b1018a032602580ab81562c12062c01d069628ec059c36d12962f52058ca3500962bfa055c507146502a6575804b146102862ee8ce10141029e1ce84090779028605084d700862c4457f8b1d014e319458a40a785d20ccc053866d1b5e2c5c17f86f70d761baa053c4c708921bbc2ac40a19aaa221a04fc1c912dd025e00e8440811f14a46a5408b899e222a044c01303a901ee06086a080f3171419984e3061224da03bc013011d01d606180a680db0ca4369406980862e4a033c06700d2012c0218b1280d3019c0218afe80cf012402380598a962e3a022c54b146900de6708b98804b354c1ac81c904fe0c0a011c1b103562d3a00fc2330ca10056213841d16d9004e012801f002601142ce84d50045004e01b8013101a00dc02c801501d217f403381231045019e01b8013004a060400a801f008a261c11e8801070e200a009c01f004a005402282eb060e390c46e8e5300b203a4009806700d208242fe875d04f20a3c3f38a01018901a600f8025002a011417583071c86237402c80e900d217f40914069836e1d72033c02503a6007a009c01f004a005402282eb060e390c46e8059030203a4009881f0bfa208c4c3857b00e1016603a8025003e01e43fd804500ce390c72987f1070e0162033c0fb00ea1fb202cc1170fdd009603a87f9008a009402c885d00ce124400a80e900ea004c17585fd10c6261c1168239077e059c0f380890366277c134406789220bbc17585470aee091c09b4059804a124400a801f008a13545f98022804b01d43fc801f002a03a4012885d0bfa218c01b881d0e6207aa01bc151003d009601287cf002a007c03a804501d6135440e8743006e2134405887d01121e2409c8148806f011400f84d50e860054075881d0ade163401287cf00ea0bbc1768c7d01121e241df81490ab604cc05884f31119009600a80e9003e01d402282170af6261c3fc88630bfa027c42e4015808a007c3128621002a01a42bd807b00b20094033824f0be601b41508077059600dc045407b88ea0bbc24889cb04d2053423740778d1e1c4c0128067049e011400f86250be616642b0807a80b301a40128045003e189403a805880db007c02286110c4a218a034c01f008a18443128863008a007c312802500da06cc034814a80db01b404b80768117022c3f24097804a0a84033824f003e011431285f305d61f9404582cb0d1e1c4c0c288708117040c07f875b170e1db203bc01f008a18943e7406d804a007c022862500d309d43e74067803e0114310862510b9005600f80450c42189442e8025003e011430886250be60bbc175824f10aa218c08e82a10922019c3e788710e1e1c5c38c87210cce1a440348015043208e43f2848f0b5239ca00ac045003e18943e78611023a12442c88025064e0bbc176831f0ab615dc14487a704ea1f940a581930a3a058c00a4069804a007c02286250b5a0f6a033c045003e1894308811d0922009443182a10b22093c2f9807505de0bb417582170af6156c2d285ad0b921f94033870f0e321c8434885e3006e1404618825c80cf16642b08879103900de1658279020a1d6c0318742802b00542c88025003e011430886250be601d4193831905de0c7c175851d042201a424783bf01fe05644598e25033e00dc5c387630ed204e40b840598112225c0d9402580ea011400f86250ff1007e03a8045004a016407480670c3e1fec03a802500b203a4022801f0b92173c3f982ef05da06042ad85930151016603a8025008a019c0c0805901661fec4c3857903e1016603385f300b1019e01280750ff1016603a8025008a32440724025803e01d40228327064a0c6417782ed063e00942f980ab058a0efc02c8d0700ce00dc1e98579130e156c05985ad1ac232443268283012e3892033c2ef064e007c03a802501560c7c18c8045058a0efc683805900ce00e463588a7058e0b142f9808b1c4606f4241845315d5019e1778327003e01d401280ab063e0c6402282c5077e341c02c85f300ce01b40598ded008101b602280151922)))) (q (q (ReplayFast.packedGroup 6 0x1d40188ce100960cd41a1805b00820d3c0058acf01162d5c0be86450d6a109c0eb40758de200c403a8bd915be03c46aa8a8881e3301c2e085f3026a2eac0d48cc11d9901d60188ce100ea03c46aa8a9281e301d407881051aaa1704210834f065e2ba4513839f0bd904161a38a9e81e335545394075809601d408280f1026a2ed2082c135159d03c62e084210886315435c80f080eb04d45e0405b80162e4a020c00b178100c6018870300e900c603a8343008217cc67081150116046c03a83430be6016c2f0803100820b14670808b123203446c48a4d034604140ef411580ea0d0c02d80410bc217cc67081a903be022c08a811b8bde351426985e9191a08bc08d4115858a17842f98919020b25a44ae8d1880eb01d46aa800c80eb010401882c500ea016c2f085f319c204145b38151086607a2082c5e1020a355454341058816392c39486c507ae0d1c0aa407580b6010401885e10be633840178105058a059c0d48479022a04946a28074824b03844fe81e7123208c401e89690d463a7a08ac2c50bc217cc67081150bde351426985e9191a08bc592811b8a82089c0c74115805e05544528919023633044a3410580b6010401885e117ae067c72581250d8a1ca2020c0310082002c08280410e06002c0188ce10be6016c2f08041076a2b2c05b81ed130a2292020c03100160104018800b171e2ea40ce805b0bc217cc67081630b82049409d86cb16a61b54592860b0c1236d414486a513b6240a082ca5f01a7034c6c440419aaa297a018c5f319c207b4082832f0062016c2f0804112460c1c0f385f3058a246468c818d03e5010620a835506b201040e4835f02170d6420a83550bc21aec359850d0e021abc23a8d1d06060c4c0b941058be633840f6810b0062079c02d84150bc217cc4a38c6b00960b1408a891914da07cc1bc8233070224f2018c05b0be633840188105021607b41a1801d065e10542f085f3128e256435a86bb0d2e1b5417a8447099e13d42dc83cd0c16229414582791206242438181ce822b043c6a9870d114a045448c828f04f223cc0c98908820b016c2f085f319c2042c0058c6b03da07ac52d4031806204140058d55148d0416018805b0bce17842f98ce1038a04d44b188cd03e607b409c841502ed00c602d841506aa17842f98ce1020a042c0df8135006206840ea870302e900c61a183110062077c4a3811b02b9077e18888f2837f338402d85e1082a17cc00588cd03e606fc01841d580360cd401986450d6a075a018c3430622251c479891900620a4445283cd12a505de2f981de820b338402d85e10be605dc08281bf03a907b62f78e651d8107ae38180d1158e02dc45241d586860c444798031114a031c045417799c217cc02d85e1082a04d40ea8b9082bb00c4452410b80b610542f085f319c210cc0f48947058232346fc88f480b7338402d815d17be05dc5ba810b1aaa2a3a085c1a319c2079c2f9810b1412281c38180d11a32024457280b702b207b460c417780b605746708bdf038a2a3c0d4810b06861c0c045415d80b633842f381eb009607d40bb8d55003a0cbc0ae804b03ce17cc4be81f1154905de6708d5502ed07d66aa8a788273034468c80910272047a0f9c96905b507ae02581eb1aaa295a0f5c1c512fa02c20bbc34d009600740598a9680b7338402d81351761016e2f98ce102ee016c0f5832f003a05740058bc713ba0efc0f8cd1901a202440f6c18d11be00f4424811e80b705dc670800b16ba33844ee8343037e04b4592808b19ea016c00b417799c205dc0f68135177604ec0f7cd5514d107b609a8b9882ef33840f5800b17762d740bb81c514d107ae0058b9882cf27ec0b3896a83d3251c269890c83bf10cc4a341dd875603920eac5c108662514646894682bb05740ea417780360d3405940a7815e029a085c10b181504ee0d784788027004c0bb813b0c0e17fc4a8413b82ee24642fd8914821711e4609400d801a042c09d8a6e83b70d0c19483a9074e118427a408b837e022a03dc33d00f5075e197835e816303a4058418986760622092c33f0249051619e814483ab0cbc6a441d386861a6a0e8c0e9133d02a617b80a8839f15ec46341b9867e0f2a01dc345007506de449855481d70284590407f807e01fc07581430041009e1838c6118be009a0d9c91711360a1c482418f858a063a042c367010a0e0a0d8c40f1725031606281b10366170c59740c5818a0c8c59b41b38832102c59641b188561c2c20a8b38833f2f5c2058bd8833b06742058421175506765da8415175106664928417118501860308ef0831f24144808281122d062600d8c9c830b042c5738c0d07962a420c1c2c51219055617d8155150d05465438151151104ee19a813a82ef251c4a185fd121903162e580c4814f0cc40534175816e2aea002c005143d05ce1ba83ea82bf057c0b8c86d007d05ae0268a5a82d3012452d4167835211e20b1c04f175211e45d5415f846601fc0c7802082bb32d44ac415b816e056622781578676091207ec07310e613d2061c0910e3a030c1d780e301f9055605d8a22829f107c0a7415381d2064203ac0e100e905462058a90829f0db4088414d82121af4581414b80862e5202dc27100b505261b88d96828b0e7c0a2413b865e0cc4538413982f632f209ac1bb026904de06881dd085d) (q (ReplayFast.packedGroup 6 0xec026804b0aa2011402580f714da259c0e88a79098e0ba44668333069a027415d8a20813b031c1d580e11c762522007c07f000e003c63580cd0396013405083591de6057a007c07f0086001c01d809d009a012c022800f14f502760d381ad149101fe0038c65008600ec0038be100fe019c537407f93ce31ac218830b14de00ac03f80f703a203545ef84c7013a02e60c38d18813b03dc5e782e913ce07445ef88cd13ca2f6c75f847702f6123465e8941007a22ac0e483e10d5101fe6358a6f035a01fc0e3809d179e0c14473409d98d629bc5b0802b06161c0c56a83a302fa03fc321407f96c229bc0d68bdb005b113405c400f838e10c420788ec800f00ec003804317ea2f744f886fb009a012c58d8a77001e006668c8c6911be0c02007cbe717ba102409f834d073a27c437d835f0d661abc0488ce91a3231a40678307062e19943868dbd02c203640738d7710de0b441f78267043a01cc2ef85790c69001e01d8007001e010c00c802d009a2c52016cb6715ae0e8c016813f069a33845f481ab098e01fc0de812d063a34043d2801704d602bc3588051013901fe0d58ce117d22d9c56b83a3005a04fc1a6807f17a23bcc1a882e310961b3a03fc4c716ce2b5c39581468033010c0078007007610241ce801900fe013421a883b107a235c082cd0b1639006601d800f00fe006407dc04d018b3bcc050401988120b8c02681b7003101fe00780430076001c5b38ce108121bac35a86c5195618bc0a28ada801f001c01d804317ae003c0628b13017e06ac2068309081a0e740d58e2d016a1b0c26386af00fd031619e839d13ce2d9c07b81d115aa2f3c06a8bdf005a0ba426c400f801e031407d8ef3179d03ee5eb8b13073a38b436586c30dee1abc31788c917bd03165eb8b13081a2d845ed82e3089a006621a893e801f2f5c00c8141001d00665eb8bcf080e0cf45b38ad5005a04143618144801f2d840d38bdb05c6113406288ef0b8a253444b8091019e0e8445080bb15a9001e00c800f0076010c0258a7114da0e74204834d0dd61acc33f86af1ad203ec0038a788033010c007830b007629bc5eb8bcf005606b403380fd16c20064082864301823952082c39d01ff1a0c6708bde81fb02446138ce880ff03ec5ef400f8076003c021804b009a01141a6830b14e20d647038409073a288401680f71492069c67483050dd60b8c70e86b310961b3c35780fb14f1003e07e807f0086003a05cc2e3038e23ba007c55114de2f5c4f38b6100ce0d6438680191c0e36f406c80e715aa02e472a864b0c8634646af865f187605b45ed86ab089a003a07ec04314de019c07bc2fd0e19022e64a808b00e103c61c0823303c9034e1bc887712760e5449340c5889a3882052c6a71b0902664998ed281172304035407f834e06b4526403b80d2022c01d807f0096026405280c4816f0bc41b580cf022e00d2052cc6b0666010c5b389e917c62b64016839f014a07445f78e35035613640de87a4814b2fac17180a516ca212c0d38715016d0296226844b16c9022e034808b007602940258c6b0131029605280c580862fb2052c03b014a022c0218b6717c62b64016839f1de62f4c20d82e911ae02de6708bee814b00ec0258099808629ca045c06900ff010c01d804d162d01061ae8c03007236f4066807f01ed00ee0218bd8806317cc0098031001600ec0208c65165e031421b80b68083002c00985f30082016e21580a4808300ec632800b002600c458385f3018a10dc16f81828077002c018801300762cbc5448047175500ee0058031007601240268a628077004c0058031147a012c583403180b600c40e08343007100c6005803b083200c4009808b0bc217cc08482df0082338448785ef1cca0afc01e408b99c2022a02dc03b0832004c2f9843700b602da045cb2b1761016e0e1808b007600c416380130be610dc20c8ce100b633846058a8f027634f45ba408b807600c400985f3086e338400584190be62e3c5ef82c900b717840f4403b8062004c2f98ce1166a178401d834300b62c0c16f814d123217bc6a285af191a08bc0c78b250ca5016e00980310be6338459a85e1007610440dd834300b501062f98438807717cc21b80c519c2010459a4031802600c40f384150be60b7c1628439121900c600980310132002c045803b082a17cc052c439016d00ee6708b0d03820d0c2f983110075022e2f98ce114d228cc2f0808a807710542f0803b128d022e21c84150be6022a04cc415002617cc6708437014a002c04c80b785be0424486409999c2026458640a5882a17cc0058aff1732178408481e88117251c0f485ef057e03fc454403180263384045800b0062012404cc34d082a02840eb807586b217841a6841500e9022e009800b00922bfa03ac6b30216143435781c908ea1c7c6a6830280b733841888098808317844a381e91a8a3234483827b128900c60248b0c802700c403a801317b2002c381804101a62a22020cadf17560d0c0d480b7099e022c0ab8189088e0dac068809101fa3462009c0750e06179c03a8343006217cc670804100b6079c0788105065e022c069897314a2004c540809703e22a6a009cce10be60b140f684cf06b2354c38680e5014a034468c8ce90d4621f400981b2820b31ac53940f19aaa2a7a02dc0310082002c6aa8a628083) (ReplayFast.packedGroup 6 0x3a52007c1a9001d00660968d01037a018400b40138b8a106c00a4001805a33840008181004e00a400981810052354c07b8d19003205842188d8301e500b60138001030200a40e64027804e0002015cc051d35009e0488e4c80331c3407383591c0e06040148d531dd635f40488d1902c21b3400c80ef06050066267846d0912153c1d980dd09e234e2009cce10a6d003e0d58a8c8003003c0008d7d00250056199807906120c4c2f6400f8002003c2a58c6b0be635f466084330be6242c2ec8944801f00544ab8015077600042f9800f0a96271c00c8d7d1a6a0744014806901022e640f68b8d06f2083a00cc0010be62e542cb80f70031003e0078001066600541dd854b1afa01a40138029171a256435d86b30e021abc01b84c70316027c68e4027866600b44ac8075006d005600a800f008601fa00cc307004e248200ac00f0002152c4718015021a29e47248044802b012c007c0590032003c634831b012231ac00080cf181217cc2ec82c50b82228c48b80bb00562b8a007c01918d6003c5eb80010b7a31a4048831b0079003e00c80cf006a06840008c6b0b7e0fb40de85bf0be6176400a8b6d128a003c1118432807b033c5eb85f30bb20b14451891701762b54015c3a1040e040200cc01900862f7200cc19b035a00ac000830b0b7e152c6be86f117b22b541d18d7d17b217cc670812b0bde2f7c2f0835510c23782007c5d90b8a02ec45140019afa0002006c36d031100060018d55001e00340018ce10032179c0008343007a29ec53984310ba2103c0148a6d06f204cc498403d8bce00f4550897300f500f619782e70bce034401f89290d6a1acc34b803d00521c0c5428083145d00fe4be88e1155500060068ce10032179c007800114f200fc538403b861a00ea01fca73012200a469a8a6d01e20de4186882d007500060068ce1003215340078001152602cc00e80b914a100060068ce10032003c2a685e7012200a467480211a6a03c4260840f03ae1acc33f803f000200746b48a4a807f103c0eb86b50d2e02cc7028a7f06d6034a00cc00f001a25ac014896d00ad003e006800319c2003c0278a5f14b629945348a63065e103c75e86b50d8a1a5c74d803d148e2984061836d123634ba007c00d00063384007801914f5003e007800d0006338401f806d010a2a82036c32f010a2aac5538929041a1ad4542869701ee3a6c52c403f8a9a33a40398307153203dc059801d14b100f62e8843101a20f5416b8dd6801f00340018ce115162a4403985d108623384547896d151225ac068868b1bae36dc19081db1a22111c526843f02de029453e8303192a2692006c00319c200ac00685e7007e00a4349803d009e003c4e38b9317322e34186803b00f62e4201dc2e901e9003e2f3803b08620474057800f0342133c0e9403b80762ed420d836d03721bc4567403b8bce00a4207803b173e0db40dc86f1159100ee20785e700520cd404880211a6a05fc0c680f100760c3403689d111be2252036c2e700560e7418a8e9280772eec4ee836d007606e45684057812210b40104029860a3bac014403f8006338401f803d010a013a01fc00d19c2012c039804e8077024401d403d8096003201dc6e10742038c06f886e801b000c670800d009e0eec4e68b8f175600ec5d48085130a2382006c003001a00f40488ce90042034402b80e9060a12e41bd8dd7141a237c08f8d0512d2343201ec03d17b21b24603403d801a00f41b189e700d900f600680030de20244674802101d234d418284b9031a03c401e80d911be27f434e89f8807b03a401f803d1a0a34fc0d0815503122ad41b689fc80db024467480211a6a151200cc08500e500360018ce1001a00640428be08033000c670833b003601f40428c1b00322b9c07b806d16ed0216218809119d2008406883070d16375c09083590232128c181407d9c0e0eac06383590d160062006cce1001a01cc5f0400d801a000c00d807d1982303400c836d06b2381c0c2407d99c201ce0488ce9004203a41838eeb06b2354c3868dbd02c2039c43782d10be2043c039808b0a8630bc181407b81a22382036c1a502b500ee1ce801b06da101c06081108033282c5068c1517c22ffc6708c1f183611dc04b8b7703da233475f816d091a05ec376894f197a111c455803f1a7e0fa406b8143010a24e2007c5d1068602540368156800f06a40c440038006001c4ab4003801e001c001804318ca2e42001c003000e00ec1da839d086a010c5c781b1107620f446b8036800700ec003800f00b231ac199834d0032000c368807b17222edc207844b06be1ad434b80b680f7171437586b50d8a029c680400398d60ccc1a6800317222d54207872e800701ec0a085c500062e545a7844d10f61baa00cc0fd005a0efc02189c7003100b6183814b05c600b448e407b83423802016c44d0d8d003e003804f0076010c03d8a5b036a003c07b81c711ce0c14016400f94b606d40078431171e2e3403e81b106f223b40e38d35010224c203ecb8d05d2271c19983bf172a00b40e888cd1d7e2e6404e817b098e11dc5638cbd024601f2016cb9514b606d40168b4e80f7019c52d400f971e296c199834d17220e742048e0b00f5001e0038043001e09dc5ee8c6b1ba901fe0258a76808b07843568c350e35003e003800f0146003c03f8043000e))) (q (ReplayFast.packedGroup 6 0xeac37f802d0a9601346c5402d875618f42e9812d044d006e018800b00c2004c03480290a960cec058802f005a190c61d8033009200f400183430036014c06580708037002c0098031005201a419d80610a9602c4017802d0c8630ec0198049007a1abc325865f035e0efc01d83a301b6006c049808d156a3a2c6a980348037005c094800b005e00c40148069003601bc10f8cdf027900f602880550a1200ea019c00b00d2152c044800280633194011401d803a00ba016c0bd0261008e6708002801f00041a181a9008e013c02d807b05ce0cec00d83550066190c3238eb90d3200b426281590072008c16f80850872010420880310bc22264721890f00ca003a016c06d016200b2011c08f088e05e2001c00b0002000c0118d5500860052011c03f00c6011c01140038002000a006c00d009d0076023802a801b011c0024003803a010c034801d001a025c20f80030086012c0218059010606ac26386f5016a315402b81450ce200f2001c0bf00fa01fc001862f098e1bd405a868918aa017c048814504d6026c03a40978086013a00ecd55001a00140068097004a02fc058802b003a31340a7805f073e36bc03a4097801a355403c400d801a019a041c0590c5e012a006c00d00c202c401781af024e01a2006c00d008e013a006c1a90106003204ac3ab19ae032c03b86ff01da04bc0c840918586171414d408b87560372035c3ab00aa1bfc035407180e236ac736406b99d623dc035408788320ee2007cc8d0bd216c41e840038006003a042c0030299020e0018ed08103000c600407f80062a3a03ec003151901ee0018b3480f3000c51c40758006288a039c003152101b6001899c80d3000c5c7406380062ea2030c0031399017e0018a8880b7000c597405980062f7202bc00317b1013e0018b12809b000c4f3404b80062f7a024c003175501160018b028083000c59b403f80062cb201ec00315a900ee0018aca8073000c5984037800629f201ac003173900be0018b52805b000c578402b80062932014c00314bd009e0018a8a804b000c4b6402380062a1a00ac00317ad004e00180011605001653780038006012c00180050055000e0028003001601240144003800a000c670800b03dd00160028049000a004c00a800b000200bc0644015800a0124002804b002a008c005800101420c1447f837506b202a44428005066a0d3c00185e7099e3a240728aeb07360eac15b866d011e05f402786430bc210547554015801600040028003009600b2009c0050092002c00080050096004a002c025006e013400580010046179c00a80350016009c530836d000a298c0008435008a2974273803b102a39e44124005806e009c01a804d001629840058d7b1b5e03640024037806a009c0058001069e008c0018e890159009e0018d55004e013400580010046179c01b8015860a005201bc035001600dc53189630002009c214832f05ce0d3c0118a5d09ce0c3402f8a1f02260eac06586ff01da072c0a940378112000a01ac025004e002c0b540278016000406280238046009c0058049000233840258b0c804f008c013802b809a002c000800319c2355452140278016008c0018ce103dd008e01a804b006a0134011803503ce00041a7800301423bac01580b10002009a015c03503ce0004050802b06b200f4001402b804600d40f38001065e000c0448d55147a28fc0158a30804700d4025803503ce01340008022806b00d401b8049007d00de01c8036807f002c4b18003016200de01a8025009200dc197800b006a29941798a46807307140014037801600d40128168806b000c005800100262c2401a8d55015500d6000898d000600d40588aea806b0004009832f00063a6c34c86b7125200b60448b06805333840008b0c804f02b4012cd550005008e0018d551469000e2a580030046079c0008dd48047000c081401586b20262001c00300160004033401380162bfa001c013001600540118025005206f401c818702ca117c2338cdb1a02018c74b84eb0005008e0058001002a03ec013801300160054034854b00522e4401b84c7004602d2014c0010189009e63280258a96016200cc00b000100562a58013002a006401481e700020ccc02680a1162e1c34207892901b21aec380802d162a009c1ba8025020900b60508333068a0334020803f163900a60f380010666013458b8aed036e24a40d386b5195633842708b1c803300540f38001009a28d200ac013003200546328333001600040cc8b9315fe00b45c8835f0d761acc38086af0e1a03644358375004a00da00cc01300160c1c1df833300522e4c4e38b8d041a078c5cc40158016296a009c00b0086005400580570032016c0008daf123e06ac009401980020d4c52d89c706b636f42eb81950031005600580430016015c00a80588053000403080a0802b016c014802308360052014c00115fe2bb40d38013015e00a401a83ad032e01da030c04d172900562e280bf0029016e0008b15009a2e4202cc00b0002016202bcc6500ae002c0218059946a0134142405780b203e402b405980020d5c764813680af35f405040038002000c2f9805a808b106c2148a3a807f0d3c386835902e2021c01287011d41009e01386ea807b2c9463880e5056a3572016c34d00d100a605f80bb0cd9009e64d834d0812) (q (ReplayFast.packedGroup 4 0x65c46d400981f20004002854b00160d0c1b7837101d20094265810700be104c004835901ba022c1e283c100ea226406d801f1226220a004c0f9000200142a5834306de0dc407480250996041c02f8037002a0024183809500e9005601b8e7900be0de4004803d1139004607c8005008e003e005800d00020dac01480bd031100360d781a300510016002800b00d10016006800518ca0052002c3b5004500066708003005a02bc00d80310016000401a8033000a01e4065866d0016003a002c031003600b401a8033001600041618933008e001403f805f007a00ec058802b0022005c094802f004e312428c8020805f00247798036804312440b78c49089e196c0fb86e90392354c01740118016000402f80af0022014402e84dd1b1e00840e4865502da19cc0fb403d819601d201dc1a3035200ac01280b08067002c0008032806b006c018800b00020224019c54b001900be01386f3006d00b600d80310016000400680030a9600b400d803100160004044802f00f219b4040800e805f152c00580010062006c016802f00a20224187803300fe017c03a80350caa1b540b881d90b7217440438072806b02046c74033808e006a017c031001600044998003002e04bc0968dab01d20c3c121807103b236f2016c0e9061e01dc02a8dab0006) (ReplayFast.packedGroup 3 0x8c00080070015000600380010006006407540018062000400c81a900f100061ac80310032000403c800506d600340c481dd0101000e00c8007000a00041b5854b19c201ec004806d0dfa000c1a18c65029201e408381a9031238ac02d869506f219fc6b78039012a0202005c00b0025003600580668013002c0224007801203e4011800d001e0044051800106d603e400280b1004a02f400340118016018405880f90019003e005801d01f23554006c54b000900260118c650016000407c800d06e20dbc00280e90a960d0c00782c300220094265810700be00240578081075601dc0458cd706b2367c01b837900d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24188 : (runProg 6 (evenMask 217) (s24188,get4 s24188 0) p24188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h36 h44 h56 h66 h68 h71 h74 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s24188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4556 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1236,(R Z6616 u104 104),Z1236,Z1236⟩,⟨Z2430,Z7782,Z2430,Z2430⟩,Z3276⟩,⟨⟨(R u91 Z548 91),(R Z5047 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1507 30),Z7004,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2627,Z3574⟩,⟨⟨(R u8 Z788 8),(R Z5604 u56 56),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1814 u67 67),Z7425,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2806,Z3824⟩,⟨⟨(R u68 Z1027 68),Z6100,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z2221 u108 108),Z7557,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2982 121),Z4284⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z4616,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R Z1331 u10 10),(R Z6922 u98 98),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2449,Z7834,Z2449,Z2449⟩,Z3302⟩,⟨⟨Z647,(R Z5179 u56 56),Z647,Z647⟩,⟨(R u27 Z1560 27),Z7030,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2676,Z3642⟩,⟨⟨(R Z825 u72 72),(R (R Z5783 u36 36) u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1895 101),(R Z7453 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2858,Z3880⟩,⟨⟨Z1095,Z6332,Z1095,Z1095⟩,⟨(R u37 Z2287 37),Z7655,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3102 u108 108),Z4348⟩⟩,⟨⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72),Z4664,(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72)⟩,⟨(R u91 Z1391 91),Z6943,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2523 121),Z3341⟩,⟨⟨(R u30 Z691 30),Z5366,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1606,Z7315,Z1606,Z1606⟩,Z2693,Z3727⟩,⟨⟨Z909,(R Z5843 u56 56),Z909,Z909⟩,⟨(R u37 Z1915 37),Z7480,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u121 Z2931 121),Z4104⟩,⟨⟨(R u85 Z1131 85),Z6396,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2356,Z7680,Z2356,Z2356⟩,(R u30 Z3174 30),Z4428⟩⟩,⟨⟨⟨(R u74 Z491 74),(R Z4719 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1426 91),Z6976,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2574,Z3508⟩,⟨⟨(R u71 Z752 71),Z5463,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1657,(R Z7373 u104 104),Z1657,Z1657⟩,(R Z2776 u56 56),Z3786⟩,⟨⟨(R u91 Z967 91),Z6054,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2067 57),(R (R Z7523 u98 98) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2949 57),Z4188⟩,⟨⟨(R u85 (R u71 Z1190 71) 85),Z6492,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨Z2386,(R (R Z7747 u98 98) u104 104),Z2386,Z2386⟩,Z3219,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4572 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1245,(R Z6624 u104 104),Z1245,Z1245⟩,⟨Z2437,(R Z7805 u104 104),Z2437,Z2437⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z560 u67 67),Z5077,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u30 Z1511 30),(R Z7011 u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2642,Z3602⟩,⟨⟨(R u8 Z797 8),(R Z5704 u56 56),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 Z1873 37),Z7430,(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R Z2829 u56 56),Z3837⟩,⟨⟨(R u68 Z1032 68),Z6296,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u44 Z2227 44),Z7562,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4628,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u27 Z1364 27),Z6928,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2453 44),Z7846,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3306⟩,⟨⟨(R Z666 u69 69),(R Z5294 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1571 27),Z7034,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2680,Z3661⟩,⟨⟨Z830,Z5793,Z830,Z830⟩,⟨(R u101 Z1901 101),Z7459,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2896,Z3888⟩,⟨⟨(R u30 Z1109 30),Z6342,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z2310 101),(R Z7661 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3118 57),Z4360⟩⟩,⟨⟨⟨(R u8 Z368 8),(R Z4677 u56 56),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u27 Z1397 27),(R Z6949 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2547,Z3376⟩,⟨⟨(R u74 Z702 74),Z5397,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1626,Z7334,Z1626,Z1626⟩,(R u101 Z2729 101),Z3746⟩,⟨⟨Z920,(R Z5853 u56 56),Z920,Z920⟩,⟨Z1958,Z7484,Z1958,Z1958⟩,(R u121 Z2935 121),Z4120⟩,⟨⟨Z1148,Z6460,Z1148,Z1148⟩,⟨Z2368,Z7684,Z2368,Z2368⟩,Z3187,Z4444⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4732,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1430 91),Z6980,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2585,Z3515⟩,⟨⟨(R u71 Z758 71),(R Z5470 u36 36),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7383,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2790,Z3794⟩,⟨⟨(R u91 Z980 91),Z6068,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2112,(R Z7529 u98 98),Z2112,Z2112⟩,(R u57 Z2953 57),Z4232⟩,⟨⟨Z1202,(R Z6552 u98 98),Z1202,Z1202⟩,⟨Z2401,(R Z7757 u98 98),Z2401,Z2401⟩,Z3258,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4588 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1252 u72 72),Z6662,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2441 44),(R Z7809 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3293⟩,⟨⟨(R u74 (R u68 Z602 68) 74),Z5091,(R u74 (R u68 Z602 68) 74),(R u74 (R u68 Z602 68) 74)⟩,⟨(R u30 Z1515 30),(R Z7015 u104 104),(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2647,Z3619⟩,⟨⟨Z809,(R Z5739 u56 56),Z809,Z809⟩,⟨(R u37 Z1880 37),(R Z7444 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2839,Z3859⟩,⟨⟨(R u85 Z1069 85),(R Z6312 u98 98),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 Z2235 44),(R Z7646 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4316⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4640,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u91 Z1380 91),Z6932,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2477,Z3310⟩,⟨⟨Z673,Z5345,Z673,Z673⟩,⟨(R u91 Z1585 91),(R Z7297 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2685,Z3670⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5819 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 Z1907 37),(R Z7464 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R Z2906 u104 104),Z4052⟩,⟨⟨(R u30 Z1113 30),Z6356,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u101 Z2322 101),(R Z7665 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3143 121),(R Z4384 u36 36)⟩⟩,⟨⟨⟨Z406,Z4688,Z406,Z406⟩,⟨(R u27 Z1402 27),Z6954,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2558,Z3441⟩,⟨⟨(R u74 Z710 74),Z5417,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1642,Z7341,Z1642,Z1642⟩,(R u101 Z2740 101),Z3753⟩,⟨⟨(R Z930 u66 66),(R Z5870 u56 56),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1969 37),Z7503,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2940 121),Z4148⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),Z6472,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z2376,(R Z7735 u98 98),Z2376,Z2376⟩,Z3198,Z4460⟩⟩,⟨⟨⟨(R u74 (R Z510 u66 66) 74),Z5022,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u85 Z1493 85),(R Z6995 u98 98),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2592 u98 98),Z3547⟩,⟨⟨(R u71 Z765 71),Z5502,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1733 u36 36),(R Z7403 u104 104),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2795,Z3811⟩,⟨⟨Z1011,Z6082,Z1011,Z1011⟩,⟨(R u74 Z2162 74),(R Z7542 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2974 121),Z4248⟩,⟨⟨(R u8 Z1213 8),(R Z6560 u98 98),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2407,(R Z7764 u98 98),Z2407,Z2407⟩,Z3263,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4600,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6712,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2445,(R Z7813 u104 104),Z2445,Z2445⟩,Z3297⟩,⟨⟨Z640,Z5141,Z640,Z640⟩,⟨(R u30 Z1519 30),Z7026,(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2662,Z3635⟩,⟨⟨Z816,(R Z5749 u56 56),Z816,Z816⟩,⟨(R u101 Z1890 101),(R Z7449 u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2854,Z3864⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z6318 u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7650 u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3074,(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4656,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u91 Z1384 91),(R Z6938 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2486 u104 104) u108 108),Z3315⟩,⟨⟨Z680,Z5356,Z680,Z680⟩,⟨(R u91 Z1592 91),Z7305,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2689,Z3692⟩,⟨⟨Z898,(R Z5828 u56 56),Z898,Z898⟩,⟨(R u37 Z1911 37),Z7474,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R Z2911 u104 104),(R Z4084 u36 36)⟩,⟨⟨(R u85 Z1124 85),(R Z6372 u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2350,Z7675,Z2350,Z2350⟩,Z3158,Z4412⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4704,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1422 91),Z6958,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2564,Z3464⟩,⟨⟨Z724,Z5443,Z724,Z724⟩,⟨(R Z1653 u94 94),(R Z7357 u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2758,Z3776⟩,⟨⟨Z936,Z6043,Z936,Z936⟩,⟨(R u101 (R u71 Z1997 71) 101),Z7508,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u121 Z2944 121),Z4164⟩,⟨⟨(R u71 Z1182 71),Z6484,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2380,(R (R Z7743 u98 98) u104 104),Z2380,Z2380⟩,(R Z3208 u94 94),(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u27 Z522 27),Z5033,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u30 Z1503 30),(R Z6999 u98 98),(R u30 Z1503 30),(R u30 Z1503 30)⟩,Z2606,Z3566⟩,⟨⟨Z777,Z5508,Z777,Z777⟩,⟨(R Z1786 u36 36),Z7408,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2802,Z3820⟩,⟨⟨(R Z1015 u4 4),Z6092,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u44 Z2175 44),Z7552,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2978 121),Z4268⟩,⟨⟨Z1229,(R Z6572 u104 104),Z1229,Z1229⟩,⟨Z2418,(R Z7771 u104 104),Z2418,Z2418⟩,Z3268,(R Z4540 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4560 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1238,(R Z6618 u104 104),Z1238,Z1238⟩,⟨Z2432,Z7788,Z2432,Z2432⟩,Z3277⟩,⟨⟨(R u91 Z550 91),Z5066,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1508 30),Z7006,(R u30 Z1508 30),(R u30 Z1508 30)⟩,Z2630,Z3577⟩,⟨⟨(R u8 Z791 8),(R Z5649 u56 56),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R Z1817 u67 67),(R Z7426 u104 104),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2817,Z3830⟩,⟨⟨Z1028,(R Z6262 u104 104),Z1028,Z1028⟩,⟨Z2222,Z7558,Z2222,Z2222⟩,Z2998,Z4288⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z4620,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨(R u74 Z1347 74),(R Z6924 u104 104),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2450,Z7835,Z2450,Z2450⟩,Z3303⟩,⟨⟨Z656,(R Z5188 u56 56),Z656,Z656⟩,⟨(R u27 Z1565 27),Z7031,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2677,Z3645⟩,⟨⟨(R Z827 u72 72),(R (R Z5785 u36 36) u56 56),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1896 101),Z7455,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2886,Z3881⟩,⟨⟨(R u30 Z1106 30),Z6336,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z2291 37),Z7657,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3103 u108 108),Z4352⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z4668,(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨(R u91 Z1393 91),Z6944,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2529 121),Z3372⟩,⟨⟨(R u74 Z698 74),Z5370,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u30 Z1620 30),Z7316,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2695,Z3742⟩,⟨⟨Z910,(R Z5847 u56 56),Z910,Z910⟩,⟨(R u101 Z1939 101),Z7481,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2932 121),(R Z4108 u56 56)⟩,⟨⟨Z1137,Z6400,Z1137,Z1137⟩,⟨Z2358,Z7681,Z2358,Z2358⟩,(R u30 Z3176 30),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z4720 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1427 91),Z6977,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2578,Z3509⟩,⟨⟨Z753,(R Z5467 u36 36),Z753,Z753⟩,⟨(R Z1658 u94 94),(R Z7374 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R Z2777 u56 56),Z3787⟩,⟨⟨(R u91 Z971 91),Z6056,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2093 121),(R Z7525 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2950 57),Z4192⟩,⟨⟨(R u71 Z1193 71),(R Z6536 u98 98),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2388,(R Z7754 u98 98),Z2388,Z2388⟩,Z3233,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4576 u36 36) u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1248 u72 72),(R Z6626 u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2438,(R Z7806 u104 104),Z2438,Z2438⟩,(R Z3288 u56 56)⟩,⟨⟨Z565,Z5086,Z565,Z565⟩,⟨(R u30 Z1512 30),(R Z7012 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2644,Z3613⟩,⟨⟨Z804,Z5725,Z804,Z804⟩,⟨(R u37 Z1875 37),Z7431,(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R Z2830 u56 56),Z3841⟩,⟨⟨(R u68 Z1034 68),Z6302,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u44 Z2229 44),Z7563,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3015 27) 57),Z4304⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4632,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1377 27),Z6929,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2455,Z3307⟩,⟨⟨(R Z669 u69 69),(R Z5303 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1572 27),Z7036,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2681,Z3663⟩,⟨⟨(R u65 Z859 65),Z5799,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7460,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2898,Z3891⟩,⟨⟨(R u30 Z1110 30),Z6344,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z2311 101),(R Z7662 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3132 121),Z4364⟩⟩,⟨⟨⟨(R u8 Z369 8),(R Z4679 u56 56),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u27 Z1398 27),Z6950,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2553,Z3378⟩,⟨⟨(R u74 Z704 74),Z5401,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1631,(R Z7335 u104 104),Z1631,Z1631⟩,(R u101 Z2732 101),Z3747⟩,⟨⟨Z922,(R Z5857 u56 56),Z922,Z922⟩,⟨(R u37 Z1959 37),Z7486,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2936 121),Z4128⟩,⟨⟨Z1155,(R Z6462 u104 104),Z1155,Z1155⟩,⟨Z2369,Z7685,Z2369,Z2369⟩,Z3192,Z4448⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),Z4939,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1447,Z6981,Z1447,Z1447⟩,(R Z2588 u98 98),Z3540⟩,⟨⟨(R u71 Z759 71),(R Z5472 u36 36),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7399,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2791,Z3795⟩,⟨⟨(R Z985 u67 67),(R Z6070 u104 104),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z2117,(R Z7531 u104 104),Z2117,Z2117⟩,(R u57 Z2955 57),Z4236⟩,⟨⟨Z1206,(R Z6554 u98 98),Z1206,Z1206⟩,⟨Z2403,(R Z7759 u98 98),Z2403,Z2403⟩,Z3259,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4592,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6664,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2442 44),(R Z7810 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3294⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z5115,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u30 Z1516 30),Z7022,(R u30 Z1516 30),(R u30 Z1516 30)⟩,Z2649,Z3620⟩,⟨⟨Z810,(R Z5743 u56 56),Z810,Z810⟩,⟨(R u37 Z1885 37),(R (R Z7445 u98 98) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2841,Z3860⟩,⟨⟨(R u85 Z1070 85),Z6314,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 Z2236 44),(R Z7647 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4320⟩⟩,⟨⟨⟨Z272,Z4644,Z272,Z272⟩,⟨(R u91 Z1381 91),Z6934,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2482 u104 104) u108 108),Z3311⟩,⟨⟨(R u30 Z674 30),Z5349,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1586 91),(R Z7299 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2686,Z3689⟩,⟨⟨Z883,Z5820,Z883,Z883⟩,⟨(R u37 Z1908 37),(R Z7465 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R Z2908 u104 104),Z4060⟩,⟨⟨Z1114,(R Z6362 u98 98),Z1114,Z1114⟩,⟨Z2325,(R Z7666 u104 104),Z2325,Z2325⟩,(R u121 Z3144 121),Z4396⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4692,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1403 27),Z6955,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2560,Z3443⟩,⟨⟨Z712,(R Z5421 u36 36),Z712,Z712⟩,⟨Z1649,Z7342,Z1649,Z1649⟩,(R u101 (R u85 Z2742 85) 101),Z3754⟩,⟨⟨(R Z932 u66 66),(R Z5871 u56 56),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1970 37),(R Z7504 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2941 121),(R Z4152 u36 36)⟩,⟨⟨(R u85 Z1178 85),Z6476,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2377,(R Z7736 u98 98),Z2377,Z2377⟩,Z3201,Z4464⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z5026,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1496 u94 94),(R Z6996 u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2593 u98 98),Z3550⟩,⟨⟨(R u71 Z768 71),(R Z5505 u56 56),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1734 u36 36),Z7405,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2797,Z3813⟩,⟨⟨(R Z1012 u4 4),Z6084,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7543 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2975 121),Z4256⟩,⟨⟨(R u8 Z1215 8),(R Z6562 u98 98),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2413,(R Z7766 u98 98),Z2413,Z2413⟩,Z3264,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4604,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6917,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2446 44),(R Z7814 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3298⟩,⟨⟨Z642,(R Z5144 u56 56),Z642,Z642⟩,⟨(R u30 Z1524 30),Z7027,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R (R Z2670 u36 36) u56 56),Z3637⟩,⟨⟨Z819,(R Z5774 u36 36),Z819,Z819⟩,⟨(R u101 Z1891 101),(R Z7450 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2855,Z3866⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z6319 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2276,(R Z7651 u98 98),Z2276,Z2276⟩,(R Z3099 u108 108),Z4336⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4657 u56 56),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u91 Z1387 91),Z6940,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2487 u104 104) u108 108),Z3316⟩,⟨⟨(R u30 Z681 30),Z5360,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1596 91),Z7308,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2690,Z3694⟩,⟨⟨Z901,(R Z5832 u56 56),Z901,Z901⟩,⟨(R u37 Z1912 37),Z7476,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u57 Z2916 57),Z4088⟩,⟨⟨(R u85 Z1125 85),Z6386,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2351,Z7676,Z2351,Z2351⟩,(R u30 Z3167 30),Z4416⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4708,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1423 91),(R Z6972 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2567,Z3489⟩,⟨⟨Z728,Z5456,Z728,Z728⟩,⟨(R Z1654 u94 94),(R Z7360 u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2771,Z3780⟩,⟨⟨(R u27 Z941 27),Z6044,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z7509,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u121 Z2945 121),(R Z4176 u56 56)⟩,⟨⟨(R u71 Z1184 71),Z6486,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2381,(R (R Z7744 u98 98) u104 104),Z2381,Z2381⟩,(R Z3209 u94 94),Z4480⟩⟩,⟨⟨⟨(R u27 Z531 27),Z5036,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 Z1504 30),(R Z7000 u98 98),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2613,Z3568⟩,⟨⟨Z778,(R Z5573 u56 56),Z778,Z778⟩,⟨(R Z1787 u36 36),Z7409,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2803,Z3821⟩,⟨⟨(R u68 Z1018 68),Z6094,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z2217 u108 108),Z7553,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2979 121),Z4272⟩,⟨⟨Z1231,(R Z6606 u104 104),Z1231,Z1231⟩,⟨Z2421,(R Z7773 u104 104),Z2421,Z2421⟩,Z3270,Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4564 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1240,(R Z6620 u104 104),Z1240,Z1240⟩,⟨Z2435,Z7789,Z2435,Z2435⟩,Z3280⟩,⟨⟨(R u91 Z554 91),Z5075,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1509 30),Z7008,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2639,Z3591⟩,⟨⟨(R u8 Z794 8),(R Z5659 u56 56),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u68 Z1854 68),Z7428,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2824,Z3833⟩,⟨⟨(R u68 Z1029 68),(R Z6264 u104 104),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u44 Z2224 44),Z7559,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4292⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z4621,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R u74 Z1353 74),Z6926,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2451,Z7836,Z2451,Z2451⟩,Z3304⟩,⟨⟨Z660,(R Z5189 u56 56),Z660,Z660⟩,⟨(R u27 Z1566 27),Z7032,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2678,Z3647⟩,⟨⟨(R Z828 u72 72),Z5789,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1898 101),Z7456,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2892,Z3882⟩,⟨⟨Z1107,Z6338,Z1107,Z1107⟩,⟨(R u101 Z2304 101),Z7658,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3105,(R Z4355 u56 56)⟩⟩,⟨⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z4672,(R u71 (R (R Z352 u67 67) u69 69) 71),(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,⟨Z1394,Z6945,Z1394,Z1394⟩,Z2537,Z3373⟩,⟨⟨Z699,Z5371,Z699,Z699⟩,⟨(R u30 Z1621 30),Z7317,(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2700,Z3743⟩,⟨⟨Z911,(R Z5848 u56 56),Z911,Z911⟩,⟨(R u101 Z1940 101),Z7482,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2933 121),Z4112⟩,⟨⟨Z1140,(R Z6454 u98 98),Z1140,Z1140⟩,⟨Z2362,Z7682,Z2362,Z2362⟩,(R u30 Z3178 30),Z4436⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4724,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1428 91),Z6978,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2580,Z3510⟩,⟨⟨Z754,(R Z5468 u36 36),Z754,Z754⟩,⟨Z1659,(R Z7375 u104 104),Z1659,Z1659⟩,Z2778,Z3789⟩,⟨⟨(R u91 Z973 91),(R Z6062 u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2102 121),(R Z7526 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2951 57),Z4212⟩,⟨⟨(R u71 Z1194 71),(R (R Z6538 u98 98) u104 104),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2390,(R Z7755 u98 98),Z2390,Z2390⟩,Z3234,(R Z4500 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4580 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1250 u72 72),(R Z6628 u104 104),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2439,(R Z7807 u104 104),Z2439,Z2439⟩,Z3291⟩,⟨⟨(R u74 (R u68 Z593 68) 74),Z5089,(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨(R u30 Z1513 30),(R Z7013 u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2645,Z3615⟩,⟨⟨Z806,(R Z5734 u56 56),Z806,Z806⟩,⟨(R u37 Z1876 37),Z7432,(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R Z2831 u56 56),Z3854⟩,⟨⟨(R u68 Z1035 68),Z6304,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z2230 44),(R Z7643 u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 (R u91 Z3029 91) 121),Z4308⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4633 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1378 91),Z6930,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2464,Z3308⟩,⟨⟨(R Z670 u69 69),Z5340,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1580 91),Z7293,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2683,Z3665⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5817,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1905,(R Z7462 u104 104),Z1905,Z1905⟩,Z2900,Z3922⟩,⟨⟨Z1111,Z6353,Z1111,Z1111⟩,⟨(R u101 Z2317 101),(R Z7663 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3138 121),Z4368⟩⟩,⟨⟨⟨(R u8 Z373 8),(R Z4680 u56 56),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u27 Z1399 27),(R Z6951 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2554,Z3380⟩,⟨⟨Z706,(R Z5404 u56 56),Z706,Z706⟩,⟨Z1640,Z7337,Z1640,Z1640⟩,(R u101 Z2734 101),Z3750⟩,⟨⟨Z924,(R Z5858 u56 56),Z924,Z924⟩,⟨(R u37 Z1960 37),Z7487,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2937 121),Z4140⟩,⟨⟨Z1157,(R Z6464 u104 104),Z1157,Z1157⟩,⟨Z2371,Z7687,Z2371,Z2371⟩,Z3195,Z4452⟩⟩,⟨⟨⟨(R u74 (R Z507 u66 66) 74),Z4940,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1473 u21 21),(R Z6992 u98 98),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R Z2590 u98 98),Z3545⟩,⟨⟨(R u71 Z761 71),(R Z5490 u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7401 u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2792,Z3799⟩,⟨⟨Z989,(R Z6072 u104 104),Z989,Z989⟩,⟨(R u44 Z2128 44),(R Z7540 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2956 57),(R Z4240 u56 56)⟩,⟨⟨(R u8 Z1207 8),(R Z6556 u98 98),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2404,(R Z7760 u98 98),Z2404,Z2404⟩,Z3260,(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4593,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6696,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2443,(R Z7811 u104 104),Z2443,Z2443⟩,Z3295⟩,⟨⟨(R u68 Z608 68),Z5116,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u30 Z1517 30),Z7024,(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2651,Z3632⟩,⟨⟨Z813,(R Z5747 u56 56),Z813,Z813⟩,⟨(R u37 Z1888 37),(R Z7447 u98 98),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2850,Z3861⟩,⟨⟨(R u85 Z1072 85),Z6316,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u44 Z2239 44),(R Z7648 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3052,Z4324⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4648,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u91 Z1382 91),(R Z6936 u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2483 u104 104) u108 108),Z3312⟩,⟨⟨Z675,Z5350,Z675,Z675⟩,⟨(R u91 Z1590 91),Z7301,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2687,Z3690⟩,⟨⟨Z894,Z5822,Z894,Z894⟩,⟨(R u37 Z1909 37),(R Z7466 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R Z2909 u104 104),Z4064⟩,⟨⟨(R u30 Z1115 30),Z6368,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2329,Z7673,Z2329,Z2329⟩,(R u121 Z3150 121),Z4404⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4696 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1404 27),Z6956,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2562,Z3447⟩,⟨⟨(R u74 Z715 74),Z5431,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1651,(R (R Z7354 u98 98) u104 104),Z1651,Z1651⟩,(R u101 (R u85 Z2745 85) 101),Z3756⟩,⟨⟨(R Z933 u66 66),Z6041,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1972 37),Z7506,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2942 121),Z4156⟩,⟨⟨(R u71 Z1180 71),Z6478,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2378,(R Z7738 u98 98),Z2378,Z2378⟩,(R Z3206 u94 94),Z4468⟩⟩,⟨⟨⟨Z512,Z5029,Z512,Z512⟩,⟨(R u30 Z1501 30),(R Z6997 u98 98),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2594,Z3563⟩,⟨⟨(R u71 Z770 71),Z5506,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1735 u36 36),Z7406,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2800,Z3814⟩,⟨⟨(R Z1013 u4 4),Z6088,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z2170,(R Z7544 u104 104),Z2170,Z2170⟩,(R u121 Z2976 121),Z4260⟩,⟨⟨(R u8 Z1218 8),(R Z6564 u98 98),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2414,(R Z7767 u98 98),Z2414,Z2414⟩,Z3265,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4608 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6918,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2447 44),(R Z7815 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3299⟩,⟨⟨Z643,(R Z5149 u36 36),Z643,Z643⟩,⟨(R u27 Z1554 27),Z7028,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2673 u36 36) u56 56),Z3639⟩,⟨⟨Z822,(R (R Z5775 u36 36) u56 56),Z822,Z822⟩,⟨(R u101 Z1892 101),(R Z7451 u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2856,Z3868⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z6320 u104 104),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z2278 37),(R Z7652 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3100,Z4340⟩⟩,⟨⟨⟨(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72),(R Z4659 u56 56),(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72)⟩,⟨(R u91 Z1388 91),Z6941,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 Z2490 57),Z3326⟩,⟨⟨(R u30 Z685 30),Z5361,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1597 91),(R Z7312 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2691,Z3725⟩,⟨⟨Z904,(R Z5834 u56 56),Z904,Z904⟩,⟨(R u37 Z1913 37),Z7477,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u57 Z2929 57),Z4092⟩,⟨⟨(R u85 Z1127 85),Z6388,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2353,Z7677,Z2353,Z2353⟩,Z3172,Z4420⟩⟩,⟨⟨⟨(R u74 Z486 74),(R Z4712 u56 56),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1424 91),Z6973,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2568,Z3491⟩,⟨⟨(R Z749 u7 7),Z5461,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R Z1655 u94 94),(R Z7371 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z2774 u56 56),Z3783⟩,⟨⟨(R u27 Z945 27),Z6046,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z7510,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u57 Z2947 57),Z4180⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),Z6488,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2382,(R (R Z7745 u98 98) u104 104),Z2382,Z2382⟩,(R Z3210 u94 94),Z4484⟩⟩,⟨⟨⟨(R u91 Z541 91),Z5039,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u30 Z1505 30),(R Z7001 u104 104),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2616,Z3570⟩,⟨⟨(R u8 Z782 8),(R Z5577 u56 56),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1788 u36 36),Z7410,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2804,Z3822⟩,⟨⟨(R u68 Z1021 68),Z6096,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z2219 u108 108),Z7554,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2980 121),(R Z4276 u36 36)⟩,⟨⟨Z1232,(R Z6608 u104 104),Z1232,Z1232⟩,⟨Z2427,(R Z7774 u104 104),Z2427,Z2427⟩,Z3271,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4568 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1242,(R Z6622 u104 104),Z1242,Z1242⟩,⟨(R u44 Z2436 44),(R Z7803 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3283⟩,⟨⟨(R u91 Z557 91),Z5076,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1510 30),(R Z7010 u104 104),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2641,Z3593⟩,⟨⟨(R u8 Z795 8),(R Z5689 u56 56),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z7429,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R Z2827 u56 56),Z3835⟩,⟨⟨(R u68 Z1031 68),Z6294,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u44 Z2226 44),Z7561,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 (R u27 Z3012 27) 57),Z4296⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4624,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R Z1355 u94 94),Z6927,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u44 Z2452 44),Z7837,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3305⟩,⟨⟨(R Z665 u69 69),Z5206,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1570 27),Z7033,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2679,Z3649⟩,⟨⟨(R Z829 u72 72),(R Z5792 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1899 101),Z7458,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2894,Z3883⟩,⟨⟨Z1108,Z6340,Z1108,Z1108⟩,⟨(R u101 Z2307 101),Z7659,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3106 57),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4676,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u27 Z1396 27),Z6947,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2541,Z3375⟩,⟨⟨Z701,Z5390,Z701,Z701⟩,⟨(R u30 Z1622 30),(R Z7333 u98 98),(R u30 Z1622 30),(R u30 Z1622 30)⟩,(R u37 Z2703 37),Z3745⟩,⟨⟨Z918,(R Z5849 u56 56),Z918,Z918⟩,⟨(R u101 Z1941 101),Z7483,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2934 121),Z4116⟩,⟨⟨(R Z1147 u94 94),(R Z6456 u98 98),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2367,Z7683,Z2367,Z2367⟩,Z3186,Z4440⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4728,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1429 91),Z6979,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2582,Z3512⟩,⟨⟨(R u71 Z755 71),(R (R Z5469 u36 36) u56 56),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7376 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2779 u56 56),Z3792⟩,⟨⟨(R u91 Z977 91),(R Z6064 u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2106 121),(R Z7527 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2952 57),(R Z4216 u36 36)⟩,⟨⟨Z1201,(R (R Z6540 u98 98) u104 104),Z1201,Z1201⟩,⟨Z2392,(R Z7756 u98 98),Z2392,Z2392⟩,Z3245,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4584 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1251 u72 72),Z6656,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2440 44),(R Z7808 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3292⟩,⟨⟨(R u68 Z596 68),Z5090,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u30 Z1514 30),(R Z7014 u104 104),(R u30 Z1514 30),(R u30 Z1514 30)⟩,Z2646,Z3616⟩,⟨⟨Z807,Z5737,Z807,Z807⟩,⟨(R u37 Z1879 37),Z7433,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2837,Z3858⟩,⟨⟨Z1037,(R Z6310 u98 98),Z1037,Z1037⟩,⟨(R u44 Z2233 44),(R (R Z7644 u98 98) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4312⟩⟩,⟨⟨⟨Z247,(R Z4636 u56 56),Z247,Z247⟩,⟨(R u91 Z1379 91),Z6931,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2465,Z3309⟩,⟨⟨Z671,Z5341,Z671,Z671⟩,⟨(R u91 Z1584 91),Z7295,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2684,Z3668⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5818,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1906 37),(R Z7463 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2903,Z3942⟩,⟨⟨(R u30 Z1112 30),Z6354,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z2320 101),(R Z7664 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3142 121),Z4380⟩⟩,⟨⟨⟨(R u8 (R (R Z378 u4 4) u7 7) 8),Z4684,(R u8 (R (R Z378 u4 4) u7 7) 8),(R u8 (R (R Z378 u4 4) u7 7) 8)⟩,⟨(R u27 Z1401 27),Z6953,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2557,Z3394⟩,⟨⟨(R u74 Z708 74),Z5415,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1641,Z7338,Z1641,Z1641⟩,(R u101 (R u85 Z2736 85) 101),Z3752⟩,⟨⟨Z927,(R Z5865 u56 56),Z927,Z927⟩,⟨(R u37 Z1961 37),(R Z7502 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2939 121),Z4144⟩,⟨⟨(R (R Z1174 u7 7) u21 21),Z6470,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨Z2374,(R (R Z7733 u98 98) u104 104),Z2374,Z2374⟩,Z3196,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u74 (R Z509 u66 66) 74),Z5021,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u85 Z1487 85),(R (R Z6993 u98 98) u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2591 u98 98),Z3546⟩,⟨⟨(R u71 Z764 71),(R Z5495 u56 56),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7402,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2794,Z3810⟩,⟨⟨Z1002,Z6078,Z1002,Z1002⟩,⟨(R u74 Z2150 74),(R Z7541 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2973 121),Z4244⟩,⟨⟨(R u8 Z1209 8),(R Z6558 u98 98),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2406,(R Z7761 u98 98),Z2406,Z2406⟩,Z3262,Z4520⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4596,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6710,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2444,(R Z7812 u104 104),Z2444,Z2444⟩,Z3296⟩,⟨⟨Z618,Z5127,Z618,Z618⟩,⟨(R u30 Z1518 30),Z7025,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2656,Z3633⟩,⟨⟨Z815,(R Z5748 u56 56),Z815,Z815⟩,⟨(R u101 Z1889 101),(R Z7448 u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2853,Z3862⟩,⟨⟨(R u85 Z1073 85),(R Z6317 u104 104),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u44 Z2242 44),(R Z7649 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u44 Z3069 44),Z4328⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4652,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u91 Z1383 91),Z6937,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2485 u104 104),Z3314⟩,⟨⟨(R u30 Z679 30),Z5352,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1591 91),Z7304,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2688,Z3691⟩,⟨⟨Z896,(R Z5824 u56 56),Z896,Z896⟩,⟨(R u37 Z1910 37),(R Z7467 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R Z2910 u104 104),Z4080⟩,⟨⟨(R u85 Z1122 85),(R Z6370 u104 104),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2332,Z7674,Z2332,Z2332⟩,Z3155,(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4700,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1421 91),Z6957,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2563,Z3449⟩,⟨⟨(R Z721 u94 94),Z5432,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1652,(R Z7356 u98 98),Z1652,Z1652⟩,Z2753,Z3775⟩,⟨⟨(R Z934 u66 66),Z6042,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1995 101),Z7507,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2943 121),Z4160⟩,⟨⟨Z1181,Z6482,Z1181,Z1181⟩,⟨Z2379,(R (R Z7742 u98 98) u104 104),Z2379,Z2379⟩,(R Z3207 u94 94),Z4472⟩⟩,⟨⟨⟨(R u27 Z518 27),(R Z5032 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 Z1502 30),(R Z6998 u98 98),(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2600,Z3564⟩,⟨⟨Z773,Z5507,Z773,Z773⟩,⟨Z1765,Z7407,Z1765,Z1765⟩,Z2801,Z3816⟩,⟨⟨(R Z1014 u4 4),Z6090,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u44 Z2172 44),(R Z7545 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2977 121),Z4264⟩,⟨⟨(R Z1223 u56 56),(R Z6570 u104 104),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2415,(R Z7770 u104 104),Z2415,Z2415⟩,Z3267,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4612,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1307,Z6920,Z1307,Z1307⟩,⟨(R u44 Z2448 44),(R Z7817 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3301⟩,⟨⟨Z645,(R Z5174 u56 56),Z645,Z645⟩,⟨(R u27 Z1558 27),Z7029,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2675,Z3641⟩,⟨⟨(R Z824 u72 72),(R (R Z5779 u36 36) u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1894 101),(R Z7452 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2857,Z3875⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z6330,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z2285 37),Z7654,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3101 u108 108),Z4344⟩⟩,⟨⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72),(R Z4660 u56 56),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72)⟩,⟨(R u91 Z1389 91),Z6942,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2516 121),Z3339⟩,⟨⟨(R u30 Z687 30),Z5364,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1598 91),Z7314,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2692,Z3726⟩,⟨⟨Z906,(R Z5839 u56 56),Z906,Z906⟩,⟨(R u37 Z1914 37),Z7478,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z2930 121),Z4096⟩,⟨⟨(R u85 Z1128 85),Z6392,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2354,Z7679,Z2354,Z2354⟩,(R u30 Z3173 30),Z4424⟩⟩,⟨⟨⟨(R u74 Z488 74),(R Z4716 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1425 91),(R Z6974 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2571,Z3495⟩,⟨⟨Z751,Z5462,Z751,Z751⟩,⟨(R Z1656 u94 94),(R Z7372 u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R Z2775 u56 56),Z3784⟩,⟨⟨(R u27 Z954 27),Z6048,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2032 u36 36) u56 56),Z7511,(R (R Z2032 u36 36) u56 56),(R (R Z2032 u36 36) u56 56)⟩,(R u57 Z2948 57),Z4184⟩,⟨⟨(R u85 (R u71 Z1188 71) 85),Z6490,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨Z2385,(R (R Z7746 u98 98) u104 104),Z2385,Z2385⟩,Z3211,Z4488⟩⟩,⟨⟨⟨(R u91 Z544 91),(R Z5043 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 Z1506 30),Z7003,(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2618,Z3572⟩,⟨⟨(R u8 Z785 8),Z5587,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1813 u67 67),(R Z7424 u98 98),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2805,Z3823⟩,⟨⟨(R u68 Z1025 68),Z6098,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z2220 u108 108),Z7555,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2981 121),Z4280⟩,⟨⟨Z1234,(R Z6614 u104 104),Z1234,Z1234⟩,⟨Z2429,(R Z7775 u104 104),Z2429,Z2429⟩,Z3274,Z4552⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24188 ok24188)
