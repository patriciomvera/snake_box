import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s16970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8559928836122088685576) (lf 57349) (lf 57349)) (node (lf 11585104751533025091610) (lf 8117414159328276348964) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8657838175) (lf 3359007)) (node (node (lf 9887652997285959254020) (lf 103363488743436) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1630403) (lf 131407143526599) (lf 3391845)) (node (node (lf 51129505521677) (lf 8781641049076476379150) (lf 51129505521677) (lf 51129505521677)) (lf 6375989319) (lf 1666398940121808978) (lf 136352529055790)) (node (node (lf 55528357437477) (lf 122058944790596) (lf 55528357437477) (lf 55528357437477)) (lf 1549304248956256280) (lf 139104664527069) (lf 9150539907251877609496))) (node (node (node (lf 1335435) (lf 120955406614536) (lf 1335435) (lf 1335435)) (node (lf 33539064438813) (lf 129755526299716) (lf 33539064438813) (lf 33539064438813)) (lf 141302345474209) (lf 3506479)) (node (node (lf 1712289) (lf 8781641047976964751372) (lf 1712289) (lf 1712289)) (lf 12027736546106338197510) (lf 15638257865) (lf 3449251)) (node (node (lf 18144022454295) (lf 122056126218266) (lf 18144022454295) (lf 18144022454295)) (lf 184724396580942) (lf 16712114405) (lf 123158389325888)) (node (node (lf 126455045701766) (lf 130856648556636) (lf 126455045701766) (lf 126455045701766)) (lf 1810525) (lf 1153061709118554302) (lf 8486511165991677591580))) (node (node (node (lf 882795696314450053) (lf 8707502790911056789516) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103916332548252) (lf 8781650087062056714310) (lf 103916332548252) (lf 103916332548252)) (lf 59930162520133) (lf 3375425)) (node (node (lf 14429708439) (lf 114358739402766) (lf 14429708439) (lf 14429708439)) (lf 1044949476249731208) (lf 68726792429613) (lf 1008889885857349643)) (node (node (lf 7010483411371519295630) (lf 1343524) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 51132995625029) (lf 136905574121656) (lf 963886881576763476)) (node (node (lf 1360121175480778766) (lf 6936714450018637217824) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 139103053717661) (lf 14167680482238421270592) (lf 125357748158510))) (node (node (node (lf 1188963496369373188) (lf 140746884644876) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 17114325179) (lf 9445804952201567518828) (lf 17114325179) (lf 17114325179)) (lf 134706081079493) (lf 3244369)) (node (node (lf 102815008792731) (lf 120955809267726) (lf 102815008792731) (lf 102815008792731)) (lf 1925339) (lf 17114718443) (lf 13423370280)) (node (node (lf 123705863954589) (lf 1818718) (lf 123705863954589) (lf 123705863954589)) (lf 122060220809414) (lf 2072701) (lf 1135033563021803622)) (node (node (lf 1564839) (lf 8560226086891635212320) (lf 1564839) (lf 1564839)) (lf 140202833862871) (lf 3211529) (lf 1144040762612105318)))) (node (node (node (node (lf 90119) (lf 90169080578056) (lf 90119) (lf 90119)) (node (lf 137451705696443) (lf 8707854084876131860516) (lf 137451705696443) (lf 137451705696443)) (lf 6510321745) (lf 3277089)) (node (node (lf 9961593105863866925062) (lf 127552744914956) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1459212463387459588) (lf 1071983720075411622) (lf 3309929)) (node (node (lf 121506840682651) (lf 9445732842930482954254) (lf 121506840682651) (lf 121506840682651)) (lf 6375989263) (lf 2056419) (lf 109964250480692)) (node (node (lf 125906229436549) (lf 140750642741316) (lf 125906229436549) (lf 125906229436549)) (lf 8255168603) (lf 9445872513900345131228) (lf 9150593950447406153752))) (node (node (node (lf 7158066364012550996100) (lf 7674728314962298044424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35738221977629) (lf 129757136912476) (lf 35738221977629) (lf 35738221977629)) (lf 1153045214564843680) (lf 3473717)) (node (node (lf 14161240211) (lf 9445732841830971326476) (lf 14161240211) (lf 14161240211)) (lf 7896134315035445444742) (lf 1117020816129425608) (lf 3391869)) (node (node (lf 18144022421519) (lf 90170691190816) (lf 18144022421519) (lf 18144022421519)) (lf 15101206729) (lf 16980549845) (lf 138551552344128)) (node (node (lf 57728185999397) (lf 130856782774366) (lf 57728185999397) (lf 57728185999397)) (lf 68725718556701) (lf 2105473) (lf 9150620974244193681436))) (node (node (node (lf 2617319431) (lf 87970325725196) (lf 2617319431) (lf 2617319431)) (node (lf 1135011022429913244) (lf 8191345275000580702288) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 64328477483077) (lf 3547567)) (node (node (lf 3825410057) (lf 129751902421006) (lf 3825410057) (lf 3825410057)) (lf 12175328519692063621130) (lf 15906726117) (lf 107212853215260)) (node (node (lf 18144022470681) (lf 114360215797796) (lf 18144022470681) (lf 18144022470681)) (lf 134705007206597) (lf 8389615675) (lf 1008923977362178134)) (node (node (lf 11363716799950966136868) (lf 9445471644047699640352) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 9298167940976811278492) (lf 17249067233) (lf 1144024268595511348))) (node (node (node (lf 13490135177) (lf 87970325725196) (lf 13490135177) (lf 13490135177)) (lf 70922862534689) (lf 9003074085041039229092) (lf 3424597)) (node (node (lf 8043492070650799079562) (lf 130851414065166) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14832738501) (lf 1144045712696983758) (lf 138551552344104)) (node (node (lf 10805813401) (lf 2097280) (lf 10805813401) (lf 10805813401)) (lf 6510272597) (lf 68727329366109) (lf 900805697581842456)) (node (node (lf 4362543157) (lf 8707863089876363362336) (lf 4362543157) (lf 4362543157)) (lf 140202699579551) (lf 3195149) (lf 9150548947436481200212)))) (node (node (node (node (lf 77978150488493595035746308) (lf 120955406614536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1548349) (lf 9445732855025110859812) (lf 1548349) (lf 1548349)) (lf 53332555735073) (lf 3457321)) (node (node (lf 1171593) (lf 8117414146134136815628) (lf 1171593) (lf 1171593)) (lf 8412670172896167502018) (lf 66527500754985) (lf 3309935)) (node (node (lf 121506840682637) (lf 9445804900524521013262) (lf 121506840682637) (lf 121506840682637)) (lf 13893165199) (lf 8389599349) (lf 1135014320561684532)) (node (node (lf 1026919682161262724) (lf 130855172161606) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 16846135515) (lf 70927023726687) (lf 810733698323677212))) (node (node (node (lf 2483134469) (lf 9445732839631948070920) (lf 2483134469) (lf 2483134469)) (node (lf 68723839311901) (lf 130856782774366) (lf 68723839311901) (lf 68723839311901)) (lf 15504023779) (lf 3522871)) (node (node (lf 5838675991) (lf 9445795892225754628108) (lf 5838675991) (lf 5838675991)) (lf 128106595147973) (lf 16040960235) (lf 3473791)) (node (node (lf 52228882882575) (lf 108862389141536) (lf 52228882882575) (lf 52228882882575)) (lf 14430150867) (lf 16443416757) (lf 117661167542358)) (node (node (lf 89464347826474012186542088) (lf 140753327095916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12839492374438441811996) (lf 70927023808609) (lf 1144037459110920232))) (node (node (node (lf 4764852231) (lf 107761535320076) (lf 4764852231) (lf 4764852231)) (node (lf 4362592287) (lf 9445795929609149972560) (lf 4362592287) (lf 4362592287)) (lf 107598678076773038304280612) (lf 3293509)) (node (node (lf 1269787) (lf 8559982882616152113166) (lf 1269787) (lf 1269787)) (lf 1925325) (lf 1135037413930598604) (lf 1144021518205829148)) (node (node (lf 35736342732825) (lf 129753378816036) (lf 35736342732825) (lf 35736342732825)) (lf 134154714497220) (lf 16980599003) (lf 1035951072684589152)) (node (node (lf 134153036562613) (lf 120957017227296) (lf 134153036562613) (lf 134153036562613)) (lf 69825498701911) (lf 17249018081) (lf 139651399532608))) (node (node (node (lf 221195) (lf 8707583855704349605900) (lf 221195) (lf 221195)) (lf 11806492703664705601568) (lf 9003074085041038983332) (lf 3195229)) (node (node (lf 1286173) (lf 8781496933888400261134) (lf 1286173) (lf 1286173)) (lf 14832738445) (lf 1958097) (lf 13086752812)) (node (node (lf 1008894837821505688) (lf 122058407919676) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6510272537) (lf 141304224768189) (lf 900818891721572376)) (node (node (lf 3825541145) (lf 103365099356196) (lf 3825541145) (lf 3825541145)) (lf 9371954918371161129118) (lf 3326221) (lf 76974940848136)))) (node (node (node (node (lf 1597573) (lf 130851011411976) (lf 1597573) (lf 1597573)) (node (lf 68723839311931) (lf 127555966140476) (lf 68723839311931) (lf 68723839311931)) (lf 8657838113) (lf 3359023)) (node (node (lf 1319053) (lf 8781541968785162420236) (lf 1319053) (lf 1319053)) (lf 8412670172895966150788) (lf 1621361843598295080) (lf 3539315)) (node (node (lf 990879889489084556) (lf 103364428267546) (lf 990879889489084556) (lf 990879889489084556)) (lf 1712209) (lf 8389566549) (lf 1144021520219095098)) (node (node (lf 3154452519) (lf 140751448047696) (lf 3154452519) (lf 3154452519)) (lf 14967070875) (lf 14093889002892771967038) (lf 6862999529118679597084))) (node (node (node (lf 13221568645) (lf 9445804897225986129928) (lf 13221568645) (lf 13221568645)) (node (lf 68723570745373) (lf 8560280145480326545468) (lf 68723570745373) (lf 68723570745373)) (lf 15504007331) (lf 3473723)) (node (node (lf 10268893319) (lf 1163278) (lf 10268893319) (lf 10268893319)) (lf 1044949476249747652) (lf 16846282987) (lf 107212584779800)) (node (node (lf 122606352326811) (lf 127554087092256) (lf 122606352326811) (lf 122606352326811)) (lf 14430134419) (lf 13872528070710125199416) (lf 136352865214584)) (node (node (lf 59927477723149) (lf 127553684439066) (lf 59927477723149) (lf 59927477723149)) (lf 123709890928845) (lf 70926889590849) (lf 123158724870188))) (node (node (node (lf 11208351879) (lf 122055186694156) (lf 11208351879) (lf 11208351879)) (node (lf 4228243487) (lf 8781695136252470034526) (lf 4228243487) (lf 4228243487)) (lf 125909316706469) (lf 3162443)) (node (node (lf 85231410240267290920763402) (lf 8117306060842591354894) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1925327) (lf 69826438291503) (lf 1144021518340046878)) (node (node (lf 10625756950164884652056) (lf 1605700) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 5839151175) (lf 17114816699) (lf 1117018065000661092)) (node (node (lf 1396149973103722518) (lf 130852622024736) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 69825364451359) (lf 3318163) (lf 1117015866312949856))) (node (node (node (lf 1155085) (lf 6936714439023520940044) (lf 1155085) (lf 1155085)) (lf 581699) (lf 13208364209916567371814) (lf 3162463)) (node (node (lf 33537051025421) (lf 9445669792535699652622) (lf 33537051025421) (lf 33537051025421)) (lf 5436465223) (lf 2105577) (lf 139651063988268)) (node (node (lf 1351717) (lf 140750105870396) (lf 1351717) (lf 1351717)) (lf 8120868889) (lf 141304224719037) (lf 1135017067461705752)) (node (node (lf 16711622837) (lf 129753378816036) (lf 16711622837) (lf 16711622837)) (lf 6510338141) (lf 3424531) (lf 9445363544462503018504))))) (node (node (node (node (node (lf 90117) (lf 8707502788712033533960) (lf 90117) (lf 90117)) (node (lf 105016045559963) (lf 8781496945983028166692) (lf 105016045559963) (lf 105016045559963)) (lf 6510338081) (lf 3440927)) (node (node (lf 918820095354028164) (lf 108861046964236) (lf 918820095354028164) (lf 918820095354028164)) (lf 1728707) (lf 131407143297191) (lf 3359079)) (node (node (lf 51131384602653) (lf 9445723835731228196878) (lf 51131384602653) (lf 51131384602653)) (lf 7449731143) (lf 2056437) (lf 138551552344110)) (node (node (lf 55528894308389) (lf 127556503011396) (lf 55528894308389) (lf 55528894308389)) (lf 1794139) (lf 139104664527037) (lf 8265105198911463276568))) (node (node (node (lf 1335443) (lf 127552476479496) (lf 1335443) (lf 1335443)) (node (lf 68723570860077) (lf 130855037943876) (lf 68723570860077) (lf 68723570860077)) (lf 1153045214564942032) (lf 3375413)) (node (node (lf 936836692953890952) (lf 9445723834631716569100) (lf 936836692953890952) (lf 936836692953890952)) (lf 127007486189767) (lf 16712016101) (lf 3539321)) (node (node (lf 18144022454287) (lf 127553684439066) (lf 18144022454287) (lf 18144022454287)) (lf 184724396580942) (lf 16712114389) (lf 125357412614208)) (node (node (lf 22542605918217) (lf 140752253354076) (lf 22542605918217) (lf 22542605918217)) (lf 51133398294557) (lf 1153061709118423230) (lf 9371954881531346681884))) (node (node (node (lf 1105927) (lf 8781289767206029213708) (lf 1105927) (lf 1105927)) (node (lf 138551150198964) (lf 9445732873716808532038) (lf 138551150198964) (lf 138551150198964)) (lf 64328745951333) (lf 3408193)) (node (node (lf 1253401) (lf 120955809267726) (lf 1253401) (lf 1253401)) (lf 745551) (lf 1639378441399517284) (lf 1008889885857701912)) (node (node (lf 8191210140627843104918) (lf 103365099356196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6241820741) (lf 140754200363192) (lf 1008922877850550356)) (node (node (lf 1360147564766552102) (lf 8117306070738196004896) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 9298167940976811344076) (lf 14167680481138641207360) (lf 139651399532590))) (node (node (node (lf 1188972292462395396) (lf 84671790792716) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 17114325151) (lf 130307497435301) (lf 3260753)) (node (node (lf 102814874558611) (lf 122055320911886) (lf 102814874558611) (lf 102814874558611)) (lf 1794187) (lf 17114718439) (lf 123158389325864)) (node (node (lf 10805829785) (lf 1900648) (lf 10805829785) (lf 10805829785)) (lf 122060220809366) (lf 68727732019293) (lf 1135043458626453624)) (node (node (lf 1368215) (lf 8191345248612301635616) (lf 1368215) (lf 1368215)) (lf 123710025162911) (lf 3227913) (lf 1144050658216755320)))) (node (node (node (node (lf 155655) (lf 1114120) (lf 155655) (lf 155655)) (node (lf 1126004373065261210) (lf 8781641061171104284708) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8657838173) (lf 3326241)) (node (node (lf 9961593105864873598986) (lf 129751768203276) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1459221259480481796) (lf 1908841) (lf 3195245)) (node (node (lf 103914386186381) (lf 8781695092272004923406) (lf 103914386186381) (lf 103914386186381)) (lf 7449731087) (lf 2056403) (lf 1008913530995081268)) (node (node (lf 98967120789636) (lf 120959567364166) (lf 98967120789636) (lf 98967120789636)) (lf 8255135771) (lf 9445872513899808129212) (lf 1026906483658653724))) (node (node (node (lf 872488965) (lf 8191237149027105013768) (lf 872488965) (lf 872488965)) (node (lf 68723839311925) (lf 130856648556636) (lf 68723839311925) (lf 68723839311925)) (lf 1153045214430625952) (lf 3359031)) (node (node (lf 115459056910483) (lf 8707908114877520871436) (lf 115459056910483) (lf 115459056910483)) (lf 8486430125394151096454) (lf 1925227) (lf 3416479)) (node (node (lf 34636831121423) (lf 1310752) (lf 34636831121423) (lf 34636831121423)) (lf 1712329) (lf 16980549813) (lf 139646432993344)) (node (node (lf 57727112224777) (lf 129757942218856) (lf 57727112224777) (lf 57727112224777)) (lf 12839492374438441861204) (lf 70927023841401) (lf 1144024267119116318))) (node (node (node (lf 4764803079) (lf 90169349013516) (lf 4764803079) (lf 4764803079)) (node (lf 138551150149788) (lf 9445723872015111913552) (lf 138551150149788) (lf 138551150149788)) (lf 57731139018789) (lf 3195205)) (node (node (lf 87971199107208) (lf 130851414065166) (lf 87971199107208) (lf 87971199107208)) (lf 1695949) (lf 16980484331) (lf 109961632899100)) (node (node (lf 35736342749213) (lf 120957285662756) (lf 35736342749213) (lf 35736342749213)) (lf 1098999269653364932) (lf 8523833435) (lf 1117010368419266646)) (node (node (lf 1387172460931514421) (lf 103364830920736) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 9298154428528259072156) (lf 17249050873) (lf 1144024268998164538))) (node (node (node (lf 900803497552822404) (lf 6936696424625011425292) (lf 900803497552822404) (lf 900803497552822404)) (lf 11806208975238779568160) (lf 8707908163813707907236) (lf 3211609)) (node (node (lf 8043618172539944263818) (lf 140747018862606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 15906480325) (lf 1958125) (lf 139651063988264)) (node (node (lf 123705863938201) (lf 108864268189756) (lf 123705863938201) (lf 123705863938201)) (lf 8120885333) (lf 68726792364093) (lf 1008889885857513496)) (node (node (lf 8120639541) (lf 8781695102167609573408) (lf 8120639541) (lf 8120639541)) (lf 9371954918371161194702) (lf 3244301) (lf 9150593983432754987092)))) (node (node (node (node (lf 1106053) (lf 122054918258696) (lf 1106053) (lf 1106053)) (node (lf 35738222026805) (lf 8781713118765142343716) (lf 35738222026805) (lf 35738222026805)) (lf 70925010313249) (lf 3522857)) (node (node (lf 1319055) (lf 9445615748240659480588) (lf 1319055) (lf 1319055)) (lf 7822338331541218279556) (lf 66527500738601) (lf 3482023)) (node (node (lf 121508719763613) (lf 87971265249306) (lf 121508719763613) (lf 121508719763613)) (lf 16040845519) (lf 8121131109) (lf 107214866481210)) (node (node (lf 1026919682161262724) (lf 140750776959046) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14832853147) (lf 69827243663455) (lf 837755296490553372))) (node (node (node (lf 4630618117) (lf 8781695088973470040072) (lf 4630618117) (lf 4630618117)) (node (lf 33538661785629) (lf 129757942218856) (lf 33538661785629) (lf 33538661785629)) (lf 15772459235) (lf 3326265)) (node (node (lf 5838725143) (lf 84671925010446) (lf 5838725143) (lf 5838725143)) (lf 110514274869385) (lf 15906726115) (lf 3539327)) (node (node (lf 52231030431759) (lf 114359947362336) (lf 52231030431759) (lf 52231030431759)) (lf 14698586323) (lf 8121131113) (lf 123158725681248)) (node (node (lf 33538124849165) (lf 140753461313646) (lf 33538124849165) (lf 33538124849165)) (lf 123709890978005) (lf 70927023808577) (lf 837768490630152236))) (node (node (node (lf 4765048839) (lf 108861046964236) (lf 4765048839) (lf 4765048839)) (node (lf 8523358271) (lf 9445804936808404729936) (lf 8523358271) (lf 8523358271)) (lf 128108474425541) (lf 3342661)) (node (node (lf 17044376608787) (lf 87970459942926) (lf 17044376608787) (lf 17044376608787)) (lf 1679499) (lf 1957999) (lf 107212987432990)) (node (node (lf 53328528777241) (lf 130852890460196) (lf 53328528777241) (lf 53328528777241)) (lf 1098999269653364932) (lf 16980598971) (lf 1117015865977405536)) (node (node (lf 134152768102564) (lf 122056528871456) (lf 134152768102564) (lf 134152768102564)) (lf 53332690001951) (lf 1157564759124410592) (lf 1135030259721961536))) (node (node (node (lf 1155211) (lf 8781370831999322030092) (lf 1155211) (lf 1155211)) (lf 11806492703664705568800) (lf 1892455) (lf 3244381)) (node (node (lf 18143888236557) (lf 9445615749340171108366) (lf 18143888236557) (lf 18143888236557)) (lf 15906480269) (lf 1941737) (lf 13423370284)) (node (node (lf 11208532131) (lf 127555966140476) (lf 11208532131) (lf 11208532131)) (lf 8120885273) (lf 139105067180253) (lf 900822190256504856)) (node (node (lf 8120639529) (lf 120957285662756) (lf 8120639529) (lf 8120639529)) (lf 9371954918370892693662) (lf 3162383) (lf 76974940848136)))) (node (node (node (node (lf 1204359) (lf 140746616209416) (lf 1204359) (lf 1204359)) (node (lf 33539064504365) (lf 129754989428796) (lf 33539064504365) (lf 33539064504365)) (lf 70925010214945) (lf 3408175)) (node (node (lf 1712269) (lf 8191345237617185357836) (lf 1712269) (lf 1712269)) (lf 1630279) (lf 15638257893) (lf 3252619)) (node (node (lf 990895282853224602) (lf 107762474844186) (lf 990895282853224602) (lf 990895282853224602)) (lf 184724396580942) (lf 8389566517) (lf 13423370304)) (node (node (lf 6912548903) (lf 122060555403356) (lf 6912548903) (lf 6912548903)) (lf 14698569883) (lf 141304358887647) (lf 810733699129049116))) (node (node (node (lf 11074117765) (lf 78074720927756) (lf 11074117765) (lf 11074117765)) (node (lf 103916399665309) (lf 8707854102468317904964) (lf 103916399665309) (lf 103916399665309)) (lf 8634112179769926238370) (lf 3506491)) (node (node (lf 14429659287) (lf 103363622961166) (lf 14429659287) (lf 14429659287)) (lf 936859236700815496) (lf 1126030764565946594) (lf 109964250251288)) (node (node (lf 122606218076303) (lf 129753110380576) (lf 122606218076303) (lf 122606218076303)) (lf 8043744303020015894674) (lf 140754200461544) (lf 138551888470140)) (node (node (lf 1351139265865949220) (lf 130852219371546) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 139103322218709) (lf 70926889394241) (lf 139651399532588))) (node (node (node (lf 13355835527) (lf 127552744914956) (lf 13355835527) (lf 13355835527)) (node (lf 8523341871) (lf 8781713150650979549278) (lf 8523341871) (lf 8523341871)) (lf 130307766132933) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 8191093037137563779086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1695883) (lf 13503584176538450182222) (lf 13086588968)) (node (node (lf 10625756967207516225564) (lf 1622086) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 6376054855) (lf 16846250171) (lf 1135032463510175844)) (node (node (lf 1564857) (lf 140748226822176) (lf 1564857) (lf 1564857)) (lf 105784551419033653416149022) (lf 3547567) (lf 1135030264822464608))) (node (node (node (lf 1206980094170578948) (lf 8560027917512914272268) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 680003) (lf 13208337187768711561254) (lf 3318163)) (node (node (lf 51129237069837) (lf 8191345238716696985614) (lf 51129237069837) (lf 51129237069837)) (lf 6376005711) (lf 1908945) (lf 13086752814)) (node (node (lf 29140078338083) (lf 108864805060676) (lf 29140078338083) (lf 29140078338083)) (lf 8120967193) (lf 141304224653533) (lf 1144024266716463128)) (node (node (lf 16711622809) (lf 130852890460196) (lf 16711622809) (lf 16711622809)) (lf 53332690051153) (lf 3162395) (lf 78074452492296))))) (node (node (node (node (node (lf 155653) (lf 8781289765007005958152) (lf 155653) (lf 155653)) (node (lf 138001394393243) (lf 8781541981979301953572) (lf 138001394393243) (lf 138001394393243)) (lf 70925010329681) (lf 3490079)) (node (node (lf 1171471) (lf 120955675049996) (lf 1171471) (lf 1171471)) (lf 1859779) (lf 1071984270166999238) (lf 3457383)) (node (node (lf 51131384569869) (lf 8707863079980758712334) (lf 51131384569869) (lf 51131384569869)) (lf 5302181903) (lf 2007267) (lf 878304193998700596)) (node (node (lf 55528894341157) (lf 129755526299716) (lf 55528894341157) (lf 55528894341157)) (lf 6376104027) (lf 139104664395965) (lf 9150548914451132366872))) (node (node (node (lf 1597587) (lf 129751499767816) (lf 1597587) (lf 1597587)) (node (lf 68723570860061) (lf 140750642741316) (lf 68723570860061) (lf 68723570860061)) (lf 1013431976714698912) (lf 3391797)) (node (node (lf 1234031379621265427) (lf 8707863078881247084556) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 127008023060679) (lf 15638241481) (lf 3187075)) (node (node (lf 34636831121435) (lf 129752707727386) (lf 34636831121435) (lf 34636831121435)) (lf 22549364817) (lf 16712114357) (lf 126456924258368)) (node (node (lf 57727112241161) (lf 127558247841886) (lf 57727112241161) (lf 57727112241161)) (lf 68725718605853) (lf 1153061708313116862) (lf 8486529180390187106332))) (node (node (node (lf 1006706695) (lf 9445372553860781031436) (lf 1006706695) (lf 1006706695)) (node (lf 1135011022429913244) (lf 8781695123058330501190) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 59930430971973) (lf 3440961)) (node (node (lf 1677910025) (lf 122055320911886) (lf 1677910025) (lf 1677910025)) (lf 876623) (lf 1639370194860933164) (lf 1008913529116033048)) (node (node (lf 8191210140627843072142) (lf 107763145932836) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12544308438262509879364) (lf 8523849851) (lf 1117009268907638868)) (node (node (lf 11142328850567594819598) (lf 8191093047033168429088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8265136760400524181660) (lf 17249067261) (lf 837768491032854580))) (node (node (node (lf 1188972293469052934) (lf 8707556834106585333772) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 70922862583841) (lf 134705543946405) (lf 3293521)) (node (node (lf 102815008776339) (lf 127552879132686) (lf 102815008776339) (lf 102815008776339)) (lf 1925259) (lf 17114718415) (lf 125357412614184)) (node (node (lf 123705863954585) (lf 1933420) (lf 123705863954585) (lf 123705863954585)) (lf 118211594469526) (lf 70926889492573) (lf 1144050657881211000)) (node (node (lf 104465954029718) (lf 8781641058972081029152) (lf 104465954029718) (lf 104465954029718)) (lf 140202833862815) (lf 3326217) (lf 1144052857240010876)))) (node (node (node (node (lf 548871) (lf 107761266884616) (lf 548871) (lf 548871)) (node (lf 137451571470490) (lf 8707863092075386617892) (lf 137451571470490) (lf 137451571470490)) (lf 6510321697) (lf 3375401)) (node (node (lf 927828394254614662) (lf 130851279847436) (lf 927828394254614662) (lf 927828394254614662)) (lf 125908377215173) (lf 66527500755045) (lf 3309933)) (node (node (lf 121506572230797) (lf 8781713106670514438158) (lf 121506572230797) (lf 121506572230797)) (lf 14966972615) (lf 1859795) (lf 1026927929504596020)) (node (node (lf 125356406513826) (lf 127556637229126) (lf 125356406513826) (lf 125356406513826)) (lf 14967087323) (lf 9445872510601273245884) (lf 1035913683047612444))) (node (node (node (lf 2483101701) (lf 8560280116893024223240) (lf 2483101701) (lf 2483101701)) (node (lf 35738221912093) (lf 127558247841886) (lf 35738221912093) (lf 35738221912093)) (lf 6913040483) (lf 3424567)) (node (node (lf 1237015) (lf 9445777877827245113356) (lf 1237015) (lf 1237015)) (lf 8486466154191170060422) (lf 7449976939) (lf 3383707)) (node (node (lf 52229017165839) (lf 103364830920736) (lf 52229017165839) (lf 52229017165839)) (lf 1843409) (lf 16443547861) (lf 139651063988288)) (node (node (lf 57728185999369) (lf 130857453863016) (lf 57728185999369) (lf 57728185999369)) (lf 12839366271999406669852) (lf 70927023841377) (lf 123158724870184))) (node (node (node (lf 1543626759) (lf 1146892) (lf 1543626759) (lf 1543626759)) (node (lf 4362592315) (lf 8781650092559614853200) (lf 4362592315) (lf 4362592315)) (lf 64328745918533) (lf 3227973)) (node (node (lf 101165808427158) (lf 140747018862606) (lf 101165808427158) (lf 101165808427158)) (lf 1679555) (lf 139104127639781) (lf 109964250284060)) (node (node (lf 53328528793629) (lf 122056797306916) (lf 53328528793629) (lf 53328528793629)) (lf 120960574963908) (lf 17114833147) (lf 1135024766928781398)) (node (node (lf 103916265447589) (lf 107762877497376) (lf 103916265447589) (lf 103916265447589)) (lf 9298167940976408625308) (lf 141304224751841) (lf 123158724870208))) (node (node (node (lf 106507) (lf 8117288045344570212364) (lf 106507) (lf 106507)) (lf 11806492703664705601592) (lf 9003056068993060733092) (lf 3227993)) (node (node (lf 8043618171440365453450) (lf 8117414147233648443406) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 13758931085) (lf 1958121) (lf 107214463729708)) (node (node (lf 15100813469) (lf 114361826410556) (lf 15100813469) (lf 15100813469)) (lf 5839167513) (lf 114852675792889672658419772) (lf 1008889885857529880)) (node (node (lf 4362543145) (lf 9445777888822361391136) (lf 4362543145) (lf 4362543145)) (lf 8265145767599913156766) (lf 3260685) (lf 9150593984532266614870)))) (node (node (node (node (lf 1204357) (lf 127552476479496) (lf 1204357) (lf 1204357)) (node (lf 35738222026797) (lf 107764756545596) (lf 35738222026797) (lf 35738222026797)) (lf 8657838161) (lf 3375405)) (node (node (lf 1712271) (lf 8560181039900245147660) (lf 1712271) (lf 1712271)) (lf 8412634141899923931268) (lf 1621361843598311524) (lf 3424627)) (node (node (lf 121508719730829) (lf 90170288537626) (lf 121508719730829) (lf 121508719730829)) (lf 14966972559) (lf 8121131061) (lf 1116999922454822970)) (node (node (lf 125356406513796) (lf 127557308317776) (lf 125356406513796) (lf 125356406513796)) (lf 14967070931) (lf 69826438225983) (lf 85766202294300))) (node (node (node (lf 4630814725) (lf 8781713103371979554824) (lf 4630814725) (lf 4630814725)) (node (lf 68723570810925) (lf 130857722298476) (lf 68723570810925) (lf 68723570810925)) (lf 15369789603) (lf 3391803)) (node (node (lf 10268893331) (lf 87970459942926) (lf 10268893331) (lf 10268893331)) (lf 128106595147913) (lf 16846266603) (lf 3277185)) (node (node (lf 86441664369572614550798358) (lf 120957017227296) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14295916691) (lf 8658034793) (lf 125357748936804)) (node (node (lf 59927477723173) (lf 87971265249306) (lf 59927477723173) (lf 59927477723173)) (lf 139103053766869) (lf 70927023611969) (lf 98960341893164))) (node (node (node (lf 13355786375) (lf 114358605185036) (lf 13355786375) (lf 13355786375)) (node (lf 4228341807) (lf 8781650099156684619868) (lf 4228341807) (lf 4228341807)) (lf 128108474425509) (lf 3162439)) (node (node (lf 32437673631771) (lf 8560009904213916385294) (lf 32437673631771) (lf 32437673631771)) (lf 1695939) (lf 61030076833839) (lf 109964250300446)) (node (node (lf 53330676293661) (lf 140748495257636) (lf 53330676293661) (lf 53330676293661)) (lf 134155184283844) (lf 17114816747) (lf 1135030264486920288)) (node (node (lf 134153036538020) (lf 127554087092256) (lf 134153036538020) (lf 134153036538020)) (lf 69825498701855) (lf 3162371) (lf 1144030867007455316))) (node (node (node (lf 1171595) (lf 9445453618654073847820) (lf 1171595) (lf 1171595)) (lf 11806492703664571351072) (lf 61029942616135) (lf 3277149)) (node (node (lf 33537319477275) (lf 8781541969884674048014) (lf 33537319477275) (lf 33537319477275)) (lf 8707854109071898083468) (lf 2105581) (lf 125357412614188)) (node (node (lf 15235063971) (lf 129754989428796) (lf 15235063971) (lf 15235063971)) (lf 8120967253) (lf 139105067180221) (lf 8264979098121896673304)) (node (node (lf 94300641436780481642561560) (lf 122056797306916) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 9371950412022486253726) (lf 3260687) (lf 7674476113383164837896)))) (node (node (node (node (lf 1335431) (lf 8560027915313891016712) (lf 1335431) (lf 1335431)) (node (lf 33539064504349) (lf 120959433146436) (lf 33539064504349) (lf 33539064504349)) (lf 141302345490653) (lf 3440943)) (node (node (lf 1319049) (lf 8560280119092047478796) (lf 1319049) (lf 1319049)) (lf 12027736550504854511682) (lf 136904835916005) (lf 3408249)) (node (node (lf 990895282853224588) (lf 108861986488346) (lf 990895282853224588) (lf 990895282853224588)) (lf 184724396580942) (lf 7852564533) (lf 116561319460928)) (node (node (lf 6912598055) (lf 127558113624156) (lf 6912598055) (lf 6912598055)) (lf 16846119067) (lf 140204578824415) (lf 837755296893321244))) (node (node (node (lf 13221601413) (lf 78074720927756) (lf 13221601413) (lf 13221601413)) (node (lf 139100906021045) (lf 8191291226307494019142) (lf 139100906021045) (lf 139100906021045)) (lf 1876069) (lf 3522875)) (node (node (lf 10671546515) (lf 107761669537806) (lf 10671546515) (lf 10671546515)) (lf 8560226109437932765320) (lf 1941613) (lf 954870333587488792)) (node (node (lf 122606218043535) (lf 130852622024736) (lf 122606218043535) (lf 122606218043535)) (lf 1744981) (lf 1153058410180968632) (lf 139651399639166)) (node (node (lf 61026049777679) (lf 140747824168986) (lf 61026049777679) (lf 61026049777679)) (lf 123709890928797) (lf 70926620958785) (lf 1116994970222805038))) (node (node (node (lf 13355901063) (lf 129751768203276) (lf 13355901063) (lf 13355901063)) (node (lf 8523341855) (lf 9445804944504986124382) (lf 8523341855) (lf 8523341855)) (lf 134705812644037) (lf 3178833)) (node (node (lf 85232590957988797898440714) (lf 107761669537806) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1794243) (lf 13503516619794991923246) (lf 107214463729704)) (node (node (lf 10625756967207516225560) (lf 1704016) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 122609976631495) (lf 16846119099) (lf 1144039662764933220)) (node (node (lf 1515687) (lf 8191237162221244547104) (lf 1515687) (lf 1515687)) (lf 105785658228184424664121374) (lf 3383707) (lf 1144037464077221984))) (node (node (node (lf 1206988890263601156) (lf 8707601870102859120652) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 811075) (lf 128108608643271) (lf 3342687)) (node (node (lf 51131384569883) (lf 8560280120191559106574) (lf 51131384569883) (lf 51131384569883)) (lf 7449747535) (lf 2105553) (lf 13423370286)) (node (node (lf 55528357404707) (lf 114362363281476) (lf 55528357404707) (lf 55528357404707)) (lf 1549291054145634328) (lf 141304224653501) (lf 7896161310237346398232)) (node (node (lf 1531963) (lf 140748495257636) (lf 1531963) (lf 1531963)) (lf 53332690051105) (lf 3195163) (lf 78074452492296))))) (node (node (node (node (node (lf 548869) (lf 9445372551661757775880) (lf 548869) (lf 548869)) (node (lf 104466222637210) (lf 8191345250811324891172) (lf 104466222637210) (lf 104466222637210)) (lf 53332689952801) (lf 3211553)) (node (node (lf 9961593097067773902854) (lf 122055186694156) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1613893) (lf 1071984270166999206) (lf 3539303)) (node (node (lf 10478164998020239958042) (lf 8781650056275731136526) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 7449862223) (lf 2007251) (lf 107214463828020)) (node (node (lf 125906229436579) (lf 130855037943876) (lf 125906229436579) (lf 125906229436579)) (lf 6241869851) (lf 139104127525053) (lf 8486511163792654336024))) (node (node (node (lf 1597603) (lf 8560136001704948105224) (lf 1597603) (lf 1597603)) (node (lf 35738221977645) (lf 140750776959046) (lf 35738221977645) (lf 35738221977645)) (lf 9445746397716005126304) (lf 3424565)) (node (node (lf 10403111059) (lf 8781650055176219508748) (lf 10403111059) (lf 10403111059)) (lf 8486466157489772093634) (lf 16712016073) (lf 3219847)) (node (node (lf 52229017165851) (lf 130852219371546) (lf 52229017165851) (lf 52229017165851)) (lf 15101206735) (lf 16980549861) (lf 136352529055808)) (node (node (lf 31338833158153) (lf 129757271130206) (lf 31338833158153) (lf 31338833158153)) (lf 68725987057693) (lf 1148555359906676926) (lf 9150611967044938924060))) (node (node (node (lf 1543577607) (lf 84671790792716) (lf 1543577607) (lf 1543577607)) (node (lf 138551150198940) (lf 8781713137456840015942) (lf 138551150198940) (lf 138551150198940)) (lf 59930430971941) (lf 3522881)) (node (node (lf 2214797321) (lf 127552879132686) (lf 2214797321) (lf 2214797321)) (lf 876635) (lf 1639378441399517228) (lf 1116999920173121560)) (node (node (lf 1318945) (lf 108862657576996) (lf 1318945) (lf 1318945)) (lf 121510330785989) (lf 8389615707) (lf 1135023667417153620)) (node (node (lf 1482805) (lf 8781388857392947822624) (lf 1482805) (lf 1482805)) (lf 9298167940976811344028) (lf 17249067257) (lf 1008916279774150708))) (node (node (node (lf 1188972293469052932) (lf 8781343810401557757964) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 70922862567457) (lf 9003074085041039229124) (lf 3342673)) (node (node (lf 120407194820755) (lf 129751902421006) (lf 120407194820755) (lf 120407194820755)) (lf 8634058124478226382986) (lf 140203773485287) (lf 136352529055784)) (node (node (lf 15100813471) (lf 1949806) (lf 15100813471) (lf 15100813471)) (lf 999917328870719638) (lf 70926889361469) (lf 1144052856904466556)) (node (node (lf 1515577) (lf 9445723845626832846880) (lf 1515577) (lf 1515577)) (lf 122610245099679) (lf 3178765) (lf 8265105231896812109908)))) (node (node (node (node (lf 548883) (lf 114358336749576) (lf 548883) (lf 548883)) (node (lf 137451705688218) (lf 8781650068370359042084) (lf 137451705688218) (lf 137451705688218)) (lf 70925010313297) (lf 3408169)) (node (node (lf 1171597) (lf 140746884644876) (lf 1171597) (lf 1171597)) (lf 117111478853765) (lf 57731273498665) (lf 3285391)) (node (node (lf 121508719730843) (lf 9445795893325266255886) (lf 121508719730843) (lf 121508719730843)) (lf 16040714439) (lf 137455329886418) (lf 1116999922052169780)) (node (node (lf 125355399856260) (lf 129755660517446) (lf 125355399856260) (lf 125355399856260)) (lf 14832853203) (lf 2089087) (lf 1116978477548240924))) (node (node (node (lf 4630585349) (lf 8781641045777941495816) (lf 4630585349) (lf 4630585349)) (node (lf 68723839311917) (lf 129757271130206) (lf 68723839311917) (lf 68723839311917)) (lf 7181492323) (lf 3473719)) (node (node (lf 2080579607) (lf 8781713105571002810380) (lf 2080579607) (lf 2080579607)) (lf 8486466157489704943750) (lf 8255299691) (lf 3408255)) (node (node (lf 52228882915343) (lf 107762877497376) (lf 52228882915343) (lf 52228882915343)) (lf 6107603027) (lf 16443547829) (lf 116561655914580)) (node (node (lf 10920940896786378440740) (lf 130857722298476) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 12839492374438441861148) (lf 70927023841345) (lf 139651399532584))) (node (node (node (lf 2617368583) (lf 103363488743436) (lf 2617368583) (lf 2617368583)) (node (lf 4362592303) (lf 9445732879214366670928) (lf 4362592303) (lf 4362592303)) (lf 59930162274341) (lf 3260741)) (node (node (lf 101165808427144) (lf 84671925010446) (lf 101165808427144) (lf 101165808427144)) (lf 1794253) (lf 16980484325) (lf 1116999920441557020)) (node (node (lf 53330676293663) (lf 127554355527716) (lf 53330676293663) (lf 53330676293663)) (lf 134155184283858) (lf 16980599019) (lf 1026943873429831776)) (node (node (lf 134702859460773) (lf 108862389141536) (lf 134702859460773) (lf 134702859460773)) (lf 1826911) (lf 17249050849) (lf 136352864600128))) (node (node (node (lf 122891) (lf 8191075021639542636556) (lf 122891) (lf 122891)) (lf 96718788228421268288241696) (lf 9003074083391570215076) (lf 3178845)) (node (node (lf 8043618172539877081226) (lf 8560136005003482988558) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 15906611405) (lf 2105583) (lf 107214866432044)) (node (node (lf 15100813465) (lf 120958896275516) (lf 15100813465) (lf 15100813465)) (lf 8120967255) (lf 114852675792889672658288700) (lf 1035911484024406040)) (node (node (lf 8120705081) (lf 9445804910420125663264) (lf 8120705081) (lf 8120705081)) (lf 9371954918371161194654) (lf 3293453) (lf 9372063005305799114848)))) (node (node (node (node (lf 1335429) (lf 129751499767816) (lf 1335429) (lf 1335429)) (node (lf 35738222026781) (lf 120958896275516) (lf 35738222026781) (lf 35738222026781)) (lf 6510223393) (lf 3440941)) (node (node (lf 1155209) (lf 8707754992490189996044) (lf 1155209) (lf 1155209)) (lf 8412670170696942895236) (lf 1621361843598311464) (lf 3473779)) (node (node (lf 846764701413228684) (lf 1261594) (lf 846764701413228684) (lf 846764701413228684)) (lf 16040714383) (lf 8389566565) (lf 1135014320964337722)) (node (node (lf 1368103) (lf 130855843250256) (lf 1368103) (lf 1368103)) (lf 16846151899) (lf 14093889002893577273406) (lf 1008892084880785436))) (node (node (node (lf 11074084997) (lf 9445795890026731372552) (lf 11074084997) (lf 11074084997)) (node (lf 68723570810909) (lf 8781541995173441486908) (lf 68723570810909) (lf 68723570810909)) (lf 15772475619) (lf 3440955)) (node (node (lf 10671562903) (lf 90169483231246) (lf 10671562903) (lf 10671562903)) (lf 128106595131529) (lf 16040943843) (lf 3309953)) (node (node (lf 105014166282395) (lf 122056528871456) (lf 105014166282395) (lf 105014166282395)) (lf 14698602707) (lf 8121032761) (lf 126457260564582)) (node (node (lf 59926403915789) (lf 108861986488346) (lf 59926403915789) (lf 59926403915789)) (lf 121510733455517) (lf 70926889590881) (lf 102258876825644))) (node (node (node (lf 10134610055) (lf 120955675049996) (lf 10134610055) (lf 10134610055)) (node (lf 4228341791) (lf 9445732885811436437596) (lf 4228341791) (lf 4228341791)) (lf 130307497681093) (lf 3227975)) (node (node (lf 50029859676187) (lf 90169483231246) (lf 50029859676187) (lf 50029859676187)) (lf 1794255) (lf 69826438324271) (lf 1116999920575774750)) (node (node (lf 53330676293657) (lf 1540156) (lf 53330676293657) (lf 53330676293657)) (lf 1761367) (lf 17114816731) (lf 1144037463741677664)) (node (node (lf 516153) (lf 129753110380576) (lf 516153) (lf 516153)) (lf 69825364451415) (lf 3252619) (lf 1144031966519083094))) (node (node (node (lf 1269899) (lf 90169349013516) (lf 1269899) (lf 1269899)) (lf 565315) (lf 57731273252903) (lf 3342685)) (node (node (lf 51129505521691) (lf 9445624756539425865742) (lf 51129505521691) (lf 51129505521691)) (lf 1695823) (lf 1941713) (lf 136352529055788)) (node (node (lf 124255955353763) (lf 130854501072956) (lf 124255955353763) (lf 124255955353763)) (lf 6510256153) (lf 139105067049149) (lf 1008916277895102488)) (node (node (lf 12416622745) (lf 127554355527716) (lf 12416622745) (lf 12416622745)) (lf 1843297) (lf 3326223) (lf 8781280757807751200776)))) (node (node (node (node (lf 1597575) (lf 107761266884616) (lf 1597575) (lf 1597575)) (node (lf 68723570860085) (lf 127556503011396) (lf 68723570860085) (lf 68723570860085)) (lf 123710025212065) (lf 3457327)) (node (node (lf 1712265) (lf 8707854071681992327180) (lf 1712265) (lf 1712265)) (lf 12027664488512300269574) (lf 16712016103) (lf 3424633)) (node (node (lf 1302559) (lf 120956614574106) (lf 1302559) (lf 1302559)) (lf 22549241934) (lf 16980582645) (lf 117660831105088)) (node (node (lf 15503515811) (lf 129757136912476) (lf 15503515811) (lf 15503515811)) (lf 9224371956933029675162) (lf 1153061709118554334) (lf 1144024266984898588))) (node (node (node (lf 13221798021) (lf 8117206980551277395980) (lf 13221798021) (lf 13221798021)) (node (lf 139100905971869) (lf 8781587036667273412678) (lf 139100905971869) (lf 139100905971869)) (lf 57731139264581) (lf 3350935)) (node (node (lf 14429642899) (lf 108861181181966) (lf 14429642899) (lf 14429642899)) (lf 1044949476249747592) (lf 68726792478765) (lf 963877532842246168)) (node (node (lf 122608365592719) (lf 140748226822176) (lf 122608365592719) (lf 122608365592719)) (lf 5704933445) (lf 140754200461496) (lf 139651400097918)) (node (node (lf 61027123585039) (lf 90170691190816) (lf 61027123585039) (lf 61027123585039)) (lf 139103322218653) (lf 14167680482238421467232) (lf 123158724870190))) (node (node (node (lf 1122313) (lf 130851279847436) (lf 1122313) (lf 1122313)) (node (lf 12819325087) (lf 9445795942803289505896) (lf 12819325087) (lf 12819325087)) (lf 128108474179749) (lf 3211601)) (node (node (lf 87421711769747) (lf 114358739402766) (lf 87421711769747) (lf 87421711769747)) (lf 1925315) (lf 16040943847) (lf 13086752808)) (node (node (lf 10625756967207516209176) (lf 1802332) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 122609976533143) (lf 9372081034554964132026) (lf 1117019164512288870)) (node (node (lf 1515671) (lf 9445615759235775758368) (lf 1515671) (lf 1515671)) (lf 105785658228184424395685918) (lf 3178761) (lf 1144039663100477540))) (node (node (node (lf 1206988891270258698) (lf 9445471633052583362572) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1614019) (lf 131407277777095) (lf 3514795)) (node (node (lf 33537319477261) (lf 8707854072781503954958) (lf 33537319477261) (lf 33537319477261)) (lf 5436465167) (lf 1153052362330144976) (lf 125357412614190)) (node (node (lf 29140078370853) (lf 120959433146436) (lf 29140078370853) (lf 29140078370853)) (lf 1549304248956272664) (lf 141304224522429) (lf 8265096191712208519192)) (node (node (lf 1414197357364871227) (lf 7305757420083579682852) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 6510338129) (lf 3490077) (lf 8117206978352254140424))))))
set_option maxRecDepth 524288 in
private def p16970 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa2a24ac49703021252591c6550bbd2c8619a80aa963f17cc0434b1d88fe0a9a53cc31314f12c6e2968468963302ac0144b1795120aa2588cb1105152c1e0198af186860a2206ec45908ca143a007c5fb070e037400785f8954f11d41504a41808a018251ec02b00f51df601982888d6f0d6c34d46b5808a021a356c30f05511aae02280888d530c4402d808c8d4f156413082088d4b002c04346a188fe0aaa205c05b08151a6e028829e8d330ba458a469780562c1a34ac2f9063d1a3e13b8af08d0301b455345d784ee175a33fc53106a119a61bd877c851309dc144428b84ee0a2a06cc07101b1037603880dc853b09e414e42a184f20a8206dc07101b5022e037808a810f01bc043429f84f20a7a03dc06d00f501fe036807e810301b40404649947a0be4520440b861e102a31ec6490c79184e32486128c5f1a8431745d58d421752052c6a1014918fe350866883eb18fc0fa45f78c7e17da164c6a7059117fe33f85fe8cf71aac35446798d561a0231ac6ab0c69186635686188c031ab4300466d8cf61ada32dc68f0d69196634d866c8caf1a6c32b45f98d4a17e2008c6a5002118ce35286788a031a64280462f8d2a1402316c6970a010b2632d82c88bf3196416441f58c6607d20ecc62f03b1175631681d8814b17e405240118baa0042537c30500de29ba58ac03905292b1e0398ac6958b0ce456243f384fe0fca2c6c0770b1903ae03b80ea81db01dc07640ef80ee03ba157c281055d0a9e14082a694d701d4535408d80ea0232074c07701d10cee141833a810701cc041429384fe0a4a533c51d14cd0ab614082ac85530a04154443b850a10ea148c27f05210a6613f8298852f09fc14b429584fe0a52587c27f161d1e2613f878896270cf41e24b118c961782587c03f05d20d242328298961b0c3c1734a4d87222932348c67b0d212c2e229845d0a1d2c26174827f057e0a522ebc033036e113c2eb4b0380da2c0a583cacb00c207c45384b0588ea1252580c03316012c0e0158b008bcb18fc2f24b0180f617c62f8863f0cce0c7a4f8c1b713e110360258aca832b031c206815e831b012c57c4017832a005c0c64a4d871e143a51eca3d06020c0c526463183b219243184aff88560fc22fec6a70bf917a635385e895fb09fc01f829495f71c8439685b10e4d2be6063806095ef104c1d74af58662143a579c01d031d181633f860495e300cc22285d695df10341d64403818e0192093c12708062bb6063815895d70eb4574c6710cbd1a2e34586a70cbd2b962f8863f0cce2b22033c2e915c90196033800100c92b9613f8ae507852b9e1a48347147d2b961a4834715c52b061c68ac08c1718fc3054ae385ce28fe25c84b70a1d28f65208a3f060e28f2520c2fd05f62902570c55304112b7e142850e95bb18fc2f846098d1e1822338c6a70ce12b6e32f841706492b661c683f095af0e3420e83f095ab106c1924ad382060eba568c27f05da00f422f8294959f10541924acd805601f2565c02b00c515e601c806a8ae315c42bc850e94af015415982aa949f1dec1bd87e2949715ac0dc8105098e17bc03f4a498812105c4f1440b88fe0ac415543f988160fe41ff840914ad0fe62058a4b07f2293a205c401082a102c5244ac988220c92346c67b0d192b1e176808287e700fc14b43ef87e60b5c1f744e585b20b841f644e189ca13841734ac5817e0d8a315c2610c552b0e0fb81d09583107c1e44abf84ee00cc18e8289157b192c32f4abb80fa2ae618e8ab78be218fc33345e38d36178a55ac6a70d152ace0fd8a74956302dc0664aaf81aa0802556c07700ea05060ef81db0281192e353864a954f09dc0198aa700f52aae1988364955309dc03e8aa785122a962f8863f0ca52a8e33c86a50cb9189e3508626954324bc42880f3123529c60d781d914e218321aac13503b20d543014a9f820a25ca54ec54d0b3d1a4e09789128c231a4c3084a9b90d2221407b88628d3f1a8434f491981e6246234ec6250d39181e0ac85e90d4e181a323c91901f625ba2edc5db0c8d1a1634986848a7b14940fc853c8c4b1aac312462b8ab2168a2eec5dd0c560762341c6ad0d0525264a5840f12912a660808912952f2a5442480f710ad2a5607d80f312692a4e2ac850e952315240ff4a8f8ab2083a546c181035d06860b981a095170cc41a8458d872603a22c5c58d0a06162a544c0bb150f0cc41b14a85849e09ce1398a6983b229c43204471833e10e4243446b8a06142c1a740cf88d6141423840cb819e077c06546898a5a119a2ecc5d90d11193634d864c8cd7192c353866a8f1300f45344785838a1e060ec861d06ab1a8431642ab85020aaa1a6c34d0a0e0d522ccc25b0b320714358c6b10c3f1a4c30f477f8efe1e043c283690f112a0e0fd85428f0707ec2a0477f8efa1e0c1b5877e8efb0dbc1ba877c950309dc222802f0515175e03e85eb0bae193414546758d1e19d253fc277089e00d41454a7d805a06ac0314a7b8b02143a53cc39905cd01f6036807c94ef012c0314a758a3e14fa044c06f01111956352865494e707643118a718d5a18aa537c051011129b62f385f38d4a17ca2fdc6a50bf517be346867b0bdd083e130820e841709842ac820a94d70c5c0464a6985da0a52533c1e9030a089c0e44a6581760d8a3dec24d049e1ef2531c42d08f1) (q (ReplayFast.packedGroup 6 0x189c0e54c498b5e2a2e2a285968a8315fc1e441f98a622a2a027c52503f10136026804f0ba907e60fc8540988f175430e81c2988b0a041418c008bef17dc1ed4c43820201fa620c037039a062a61fc10d010516162c2850e97cf17cc5f34b1186122c4261ecb87064930ae0258c2b0d292d6e02d866516b61a4416384da987701445534c3995d20eba61bc2df005130d60268129010d177e2ef806098670114015831f0cbe197433085e90be6178c51e808700c203c4618c11f018605c2579c5b50f9d004e0098af2985f007423882aa96a300b45a847ef8b221fba33ec431090917de33e85f7010d30b617f8045063e30ae5c3806296470c7c5c38aca881b1a545c3840c8f0b093c3c24a77809629dc5918aa696b70c4432e863316b60f72191c3fb06450a5e01c829688f710b423d4b77805e197c32e86610c9619542f18b77051530a617e832087db0c141f64c27882e031c5cf4c25955222aa0e7c18f002e05d40e7850e81b70e1c07b80da96df00bc144469b870a18cc2f983fd16aa04b40218b6e87db19542f980510d36021c1ab83ec984701145eb81811595308617782e109960f2a150c04b0541307e2b084c2983b03c45894c1b81820d8a60cc0a90675305e294834e982b023c42f4b85871a10745c24c138122206257ec2b115f930461f18776981f00ac5cf4c0d85da0a4a605c38d061a0faa604c03d0531301e0178b4e980b198c18e4b0d85022c32601c05b06220aa258ec30f1639300605d8364864f0aa4193830d08512e7e02282ff173e01825ffc2e905312ff61508b81063d2fee08f8a6a97f30be45fbc41706392fd6011819097e7101c18e4bf1860a1a6a5b8c2ff06392c4609786b48f6b0ba41484589877614a42c4479587ca098c2d2411585e20454041479386ca2dc41b1479181ba08ce01f8298844308b411982210f8908763c982170f22084c3ca42178f26085c10e87b48f6f06e458847b3808a177c03147938f261ecc11487b697df044c1234b11836627e205cc02f16222faa05ac0b9016a00a25f6cabd06392fae017806097d30bfc04443c7822615fc1e34be78cba0c7a455c445051521ee0288bc083a714c40e946af90f6113c455456f8ade19ec3574a8583322a12045c2ff01152f961ff832385f60c8a5b5c2ff063d2aa655e831e8fdb14545b547eb80662aa23f4c04500c51f9e02e82aa8eff01145e046698efe19a43f3837106da1faa3f3c7e906ee1fb2334c3790cd20dcc3f34be3895a0bf42fc43df823e0d5c1ef4b9397260c821f6c11f07d92f8632f8bdc97bf0e1417d82c8879b014415043c7878e0b3c1e64bdd88120c725e9c5e90be62f4c03d4bdb80662e9a5ecc1090b192f5e0158bd5808a1aac0438acb00c2096405781990d2d2f4e0008086853f012c14f4bd188120d0c18e8bcf957a0a225e6c03300f52f2e0c5818f094614f25e4c39901d515462a7855105cd1a862468a62856b0ad402a86a0978f09fc17482e6898b00c422384c48a3314641d4856e84df16bc129826e978b138c2d24bc3847e2b0a5e0c2ff063e2e540444bbf871a0c4c1734b09807e2c225dec031036e01f25ddc00100f52ee617e831e976f012c5dacaa717672e0434a4bb182022dfc5c6440f881e0c6a5d7c5610785139616c84e507d6098c2d0460f8c2218a2228c1af0c1e114233cc10907260f12307c6790c1d2eb620b8b9f15f12eae5d48ab717192ea60158ba7820201ea5d2c2f91747105c5d0c18d173f2e1c18e4b1f872603b22efcb1f0bbd2e7625a84b306922e6e1a3850e973310440918b9785fe2e4418e4b958bee199a5c9c5f90cb92e4632e85f30d692e3e0918086971b104418e4b8b8cba0c6a5c4c02d16a21a545c3c5e50ccd2dde5bb82a0970b15ec1e14b8388c6005a584c46316112e0632b866096ff2adc03d44c5898a17bc03e4b7d80562dee34a8b79956e01f25bbc48f14ed10d61408435086200a415682ab061a2b125bac41d07912dce1868a8896e30c341554af1805e2bc2339c2bf0f1119be0288305010d067e0cf866f0ce617ec32680db000a0a225a3c2b7168d2dbe1ed835705512b860768ae101d12db62b2841307612dae0f5853896d30f241e285290a9e143a5b3c55904c216821cdc39d07362d9622b84610a1d2bbe5928b550bee19da21cc1230d69067e1a18aee82ef067c21c81768cd70a24335837c96c70c1c2fc4b618676143a5afc13d027e07925aec33906c92c961fe8b2496b7047c0464b5986ba0cea31ec63d0a01015e02b805903c92a9e1818aa694f328fc53c459b87ea0fb42cd842a8beb056430485f496af00dc0354b55861204b40434a6d80a20c1409180f3010e29b403d4b53895a1312258c4b114f301dc53c4ae184be2b825a8c1ab14ed2d3e0638a40954b00cc2228aa500f51a8618786a0969b0bcc5a5c03b01052d262928b38968f0bac22d8b1486b70d6c5a2c30308ea0a72552caa505152d0e25a84b30a1d2d061ad829e94f70bbc17383c9096a29ea59fca4d0a1e12d41734b3d84fe0bac1734b3585d62cd259dc17508fa10ea59cc1f90a7d2cde011818e966b118c57e4b3383f20742598c2eb08ae11841468a4d079613341734b2f8736143a596c2eb0566118c58a4b2b807e118c14c45a784c215642d34b298862121a593c53115852c961c283ac82f705ec00844978896) (ReplayFast.packedGroup 6 0x5cc34788c684bf0bdc0f2825f013e25740b985d7806601f419dc5e918f9097e17b809f03ca05cc019807d0bd2197c4608ad509f223320f2c1e501120bdc04f81730066339c49941e5811222d20b9c2f7012205ca0e7c3bd069905ce17b809f104e1a0c45c895d0066175c07880f30202257c48b8173051619343308c7a82e70e4c17b8037006610f40e6818f166e265c5b5817301da097c0f2865f040a192c0e78289067a0cea2ebc0330d1a01ea27dcc51156e2f6a17bc80b0087010c27d80951502194c2f282f70d0513ee4b184fb00850bde60388b880872574021880a8173016c24181a08087175c0198683139e22e44b18445150230945528ca70c9a0bdc0798661064a054c05c8043011a245c09d8960939f00cc6134997821e2cdc2c645d792ba175c405481d80663254044893c8baf175c40e8ba112b52076044881d09da276240ec089103a273a2ebc9970d0613b4245808505361aa408f85d712cd1a0e044892a8baf175c0198bb90cbe199433086670c961a442f1860b05162be402480c70806105c0ae81ed035e1834341861908f6336412781c0932f01e405180898126022246fc445132920ce6558694905b06dc4fd4827836e250240ecbeb1771203e18485f890031594664452f8a5e2b0a156c0550559022645c8089014200cc222828b0c9a19845b5895c811302244b14697895a130a328ca9f1339177e02285de878f32e45dc40899172022404e848b00660f1c17f880b16d6197c32e86610c9617cc2f18c2305150f1e050895c811300cc0448651078e01f42f4865f159e2332044c09d014200cc673803300fa175c245880f09da02244cb44fd8372255a1e3c09d078e13f44ae4089861601142f385eb0be6178c04380890d2e0182328c0a111bd0f1e27c80330ca20bfc61283c7100206dc5ea881c900333a432843c78ca213e40bc84ef100206e401982ff184a01b413b8bd51066209c2568b6b0cbe17a432582c900f60a241d1833d078e20b25eac03305fe30945b588ab8cba19842f985e317ad200627c865109de05e401982ff184a01f42f585e30bce17cc17f8c9517aa20ca346c5e90cbe2daa328c4f9006619442778bed037233b4455828911de0cf41e3465189f200cc40086510ca619343468add0cc201ec47288e1088a309419282c5074e130a676cc7711d12fb63478033192a242a400c0331156200457888fc960f10245f68b0699d70e740774bcf979e0c7a674c03319cf0bfc5bc4ce5806632544654697815e09640de86968efb17a4325877c99c7016c1544af78aca2bda670c32d0eed337e2bf842899bb18440d74b6982122da266dc28502ea00a21c4c4af071217e266cc2fd095a137266bc357023e31d25c5c2fd171503f62b580fd075d33563308be49897312c31b4cd3805e30925d0c417005e0be45d04cd1868610246514beb8cbe192c5b786610bc6197432a82f9053e0db45f54ccf805e0be45e8432f8c620cbc2804ccd82ea10ea335c0c70cd52fee0218bfa999710241924b75871a2dd2664c4ad098d19ae1a1866a8d3b08ac34e4cc78d2a2af424b4cc583ba0332661c1e102852aa653f82f91551104e05e8412833f0d0c1c380f7033d330608f86a8997f04fc3544cbd958a00a21d6c38701ee0eb261fc2f1187d29ae09f8a6a997701c41c38b8d19732f8c32e4cb7821a2da61c980ea95332da4173441384be03940a1415b8826099c0ad4a95952a2a6448f4b37802a2cda65accb501d9246607f8918996b02a45a14c2185de30842684cb381fe25ba658c935020a24b2657c0f9122d295617e82fb14a932b60198b7996f20c7a59fc2ef167d2c960808b2499570be4654c04b16ed329e6408bf2994b012c5534b2f85fa259a1cec39d165d328e1448ca1957a0c9264fc2fb17a1327616782e109a1326e32f832299332ae403d4c9785820aaa64ac07d19270bf42f84c918032009c0c541cd839a005a0f2c0c103c9038612180e10495323e17e806d160132362258c7898af0bbc2c3811315812a8e1628aa2950b07b4542400f80e2003a110ca9d18ad085e110821699170be45c644c5836e1312207c2fd081d32260178af8949701b4525469d83d61a7235bc3050d6d27c60dc89f0892f00d424b4c87805a125a624c25318910f3618283cc878f10841e34ab38b9a2aca606c03d181930261768c0883a707dc0e94bc38a562f0a555c0bb15553216640831e9907074400b4c81957a0a2a63fc39302120f2263ec65f18f7105c5b84c79851631de55e8bb898eb0e141ed4aa3870a0fec26b832315460f7260ec2ff17a10fce22f83f28efb1df460e8bcc958f00f45634c7385662c52638c39116c92fae0258bea85430be41504c6f8726043c1e54c6d83f614fa635cb8d156e310a634c2ff17b9319e18682e698cb0bbc1e24bf385f62fca631c35706fd2b7e1418ade98c300bc5e842c385860c72571c5230a750ece13f834707662b8a180c04b060130161d682fb0cea301262fc5e917c12cae1758b2a98bb00e41598292972306ac0168c2c8bef0bfc5c88b8c87fb04b418483fd070a17da628c2ff17192d8e1c28b628d3b314434e87ec96830bcc041430186022d0262dc46d05d611a262cc0bb0199315e315824698ab144c24981f30a71314e0cc81ae8397146c0e54c518a2a0722627c1130a81313628f853a9897))) (q (q (ReplayFast.packedGroup 6 0x2f1a5dfc13917b12b9e5738b6e963731cc58d8c5c976703ec51e4bab85fa2f725c2c10b16951e761778b848f37048c337469d8b721a720d8c1c90c1e06c229dc49f0a76150c282879983ba121a10ec0f91165085e10e82170f3a1e6410a879a8f3b089c10d879c964312cc21d40bd817a037c5904ba396ca31ca5b7c27f05d22efa589cb9506492b6e231803f031d2ae607d807a956f0be45d54339867202fc0554ab197660a82262c031036e13141628b78953f016c18882aa952f0bfc3554a718056339a22dc2eb08b60ac414a4a1b80562de24fbc65f17a619722fdc5fb12fb197462848df8bd22b6a42ac319014517ee2f985fb01b5211e0158c268f0f00bc60e461985d60ac454f45ef85f22ada1f5cab914790f6e0db8bbd0bde2d4a1c5c05b06220a0403a838a876306ac032438b99c630bc65e4389800e2f8a004c009001a2f8a1bec1030761010e0218ac312b50cde158833e80872a9402d831112ba0bf402184ad097a134c048833701960e2c20b80c7063a199433086910bc6196403283db0562216c414838909b6163c1be8a970d5204ec423437d81e20f6c158831105d20e34354837d07d6107427f43db90aa1aa21c5c38b082e25f21c5c02b00b60c4417e84ad097a134c042838b082e031c18e8b790cbe19943308667037217a434885e30cb2182c20186a9023e04ec4fb882919b2136c12d861887170ba418882b119c6105c614865f0cc217a432c8a3d01e21aa4063837c866f257402d831105fa010c25680910196105c614865f0cca197433086910c66178c32c833710b2031c03288df10b606ac425882909b60e242c880f10d5221841c5842510ae1b043618bde87170bf401f80910196016c188827f097a134c03a82e907160f6c1578471005202f43c3814303c2286a3c3c2e904fe0e4c5e38437097615441e5828d166d0f6e08f8357054a03041ed8787150e0e0c2e783ca91bf0ac43fac77709f210a219bc4171852197c2f48ba912be105c614865f156a199434885e9175200ac51e80f100fa06dc3fa80ff0cce182c33085e300b60c4417e84ad097a134c0428337055e11cc66c84db04b61aa408f80c70c330574032819903da070427f86190b5219041364337901a0ba4078833706620f2c1e285610852130c2bf843d0466237a3fac311095a0ac467186a901820d8c19b83310fea257a4becc290cbe17a45d4895e86ff0dfc055437d871a0d5c1f18b1306f921561888c1119c520a6239849118c60aba1c5c05b062209fc25e84d300ea338c6178ac5005200fc1c5880d98361aa23fac2e907962ac43da43899852199c30583888c5b2a1c1e5447b886e121a1c5c5070a1a0cc423487b4871333040ac437f8a1612ea19fc45f1745010e0488043067d035e32f831e808725643fa80d705fa02440178043184a216a06bc09101ae0cfe406809101021fc206bc7f51586256417e84ad012200bc02189e1063e197c325828b089a1104425802f05fa0c7c32f864b051610f4332869116de199c30586610cb2178c32e82770916105c0638c89067e01940048049008e17e41c1882901e20dfc42c8389108e035c1c5815d0c5a07b466e438982762cdc074437f8bf20e2431686850c2211ec0d784db03e60f5c1bf482982be05640f6825114e11fd604888550fea0204414485581222154021897c97b700ac64a467d80622ec2331c67d08e2063a32dc1b71929170e2e1865b0cc52f565ef8c9a975f00b457c4ac3811e2b0a5d1c03f05d20a52561cac312b92dc62c3890696d313cc49d4ac39586213258cc2e9161e00fc5ff843d08b2130c5268bae95870244495880b06062ade0158ba282fb0afc59a401182fa0042558c43d183d195e1c78c708603195c1804aa58122202a54fc45b052129de0168a7694ff0e1c07b8af694ef06ac53b4a358aca1a5a1d8c56b0761286e24384710a1a2c623f7c5350fdd27ee32f8bb893ef01ec079892286b7195c1ad46838d0601f232bc65719a91bd637681830de91a0e2f486828d171a2c5a949f1806a32324f0cc7714fd0c6e20d831a939f10441fd886e92670a241a18856914f0bf417d88a681c3092c0708118923f24cc4fb46478c8e03e4082891e932b03cc4924907806617a4325807b05160a2407889068f6f040465945858aee1612101c9f10405133626683c28d4b30ec51a42038f6e286a09bc13704062da206dc1230d4a036a499c1b3143124c640e8962920f10f419e8c2091bf250c07f892891ab0be418e48d3820225ba460c9570366250240ec4f30d1d1fae063893a8d1f02044b2468d85fa241a341c65f17ed177e650828a82a705340a985de8baf161c61042f781fe25da040c2f7013e02020b9c12d0cdd020617b80910d06175c0b980330d1a1a3c4b680ff010217ac32688df05151a3e34686830bae00cc03e85e90cbe1a3c63d88c68d1b1a0c2eb80890d1a1a3c4f0468d8d06175c04480330d1e339c46a45d785ee027c17b809112ba1a0c34687eb0bae1a0c34687eb006601f42f4865f05ee0ad45fc88be8fd70bdc3418089056a00cc03e87eb0bce17a432a865f11a62dc41b489308d1b1a0c019868d00fa17a432f8c7b0d063392346c81d0d0705cc27e436986d22fc212fc0ff117505ce17b809102e507960fd8ab082e705cc17b825f03ca027c347899483cb05cc0f285d704be) (ReplayFast.packedGroup 6 0x1ce228cc019003e2a0c035451581fe0232289c861093b127404d8998893b09fc4c48097093a0a044c98ba11035086e28986f104361c1a289c21504261bb224ec43313b512461b9871e886710cc04c888e835f26d430681ae88670a045138433013a124410589310d1e01445da849d09d620e224ec05105fe2ddc34a436986d22f32248c20b00f2028413f8281013a024c044880711f223cc47b890f176e13ac48844338142266220cc28104fe0ae21e9c731188a1aea167c281132509c63a18745049b0a0c140837b06de1af46008740844b09fc1a6420b84fe26220fec6c90e26089439440d981a207f410580d9023e2b5a0e3c02515c1061e0e3818701fe040c42b4229917e329446541f78a6a10643ec41d785622c720e4c5ab0a8a14620e3ccb11091062638185b90e01061e0c388d30a8222420c3ccb110d505a604a8bec82c7146c0bf81c90c1e314a0aac7bb02d21f8c0e387c902c61a8c2ed87d10fba16f40f781870312174c4bc81550f3e08ec3e5824d04d906260c38bc303ad061e117822d0fca2f0c3cf4169949e1f720b1c7dd0be21f443ee85bd06ea1f54298873f0e7a07dc0e98b2704221ebc62a87df030e06241b780b50fae058c0b48331151209c41678ac1069d071e3f187dd038e0dd43ea41c78fc61f743e885bd0a260dbc3eb837b0ef608a41988a8915560c343d787e30fda122c28a81c703de1cfc39e83d309221f7c3f0852d0862143c3e18397093a191431381c902f210cc62d82e68a271f4428987dc83af1e7c0aac15503ad144e35185db0fc608a42de81ef093a1f0a114c22904561e7c3f283750faa0dbc1e085290a2517c61bd877a8a270d3c19887d6893b093c13643d38fa21f240c187e30926144c0f983d3039218a43088c530f850f4e11387ba84e314a43cf83f7028e1eac0b882510be21f5c1e980b306de1f8c3c987830b52075c32286410c4e180409a80d50f9608f43dd87c914ce1f7c24e87af04e21f822f8c52915562a24198830d15b20d3a1e4c38d079102362f8807e80af015c04641b18a3a060c0d846578652129415c45418206213a21dc409086b0bfc55d439188421502171c2e918ba0d1c1a48c7300aa0acc01c82e3072210d4287438f868e0b5e5268a988557195c64e401d85d20e3c1c88b0b05220d2416b82e1149a11f421d801d0555307e6188086947f29341a38a3f178d160e0178c8485bf0b7c2bac5750b062b7a4bec2c70985042e0858ac68ceb0bc4041464d871a313a1d5c2ff12f90b0e327864d0cea198416183aa974b00b45d24c0587f60e146024c1b8cde2e5434a4c118d9a21a2603c46b18112f8e483865e8a1b107428643b7862e019a05ac0b501990cfe15b833e80cf0ef41db83c100cd1a760d5869c87670d241d9480f80de203a539c25114e62cce28d822b03911e4e2918c6c884f0ef421345258a4a2cca071c3310f2502ae19a80e301552d365a682f108c62cac5ce83c109a111a619e8468977700540744b8185fe0bf4421434b877a0d2a557c3bb06952a6e2f98438952b016c1888c968d03123c3404a8b956a2d4a519c4750e6d168e1f482630182168c285836684e700bc02282ff063e2f041ea8c2d0cba06640f885f304e6021c30689b584b202bc2ee4433899210ca43ec95f0f4f040449547a5922e03cc49540fb81f62a6a3c7c1b714650956194842883ff09540ff40fb820203ec4da478d952a2a6a366c9d7036e26fa1eac2ff10f90b961728c3685bf0b3416f84d085330bac14c425784ae2aba12ec3d504ba2a2a365c6cb0d9a00a23c5c78b0f1e1e9a3c5c7a50f1612343c647a58922124c3d24a4987fe2922167c2cb059e0fc2553c97912e210144b648f391e624c442247a9855a0aa418784708f1f1ea4247878e874f0ea41d387428c3718d430d4a8d8d2a2e045f844cd82761aa21fec2f1173a1334604412f825e2a32184c30907f91f1602887c5154d2e5e17f812312fb021c2f9897c8f0315542cf450d85de0e342bd879d07920cf45cb419381ba1e442878531032514263c081c0873f1434284839e974702dc46ac3e502851a060c1894e8bf70bfc2fd43698d0217a41b4865f11a92e5e0788680971717a464d4b5d85d63172546c3ff172d1fa65f18b8a8f8b2e045b5468b8d1630a22f3ca3f16dd0da61b485e68d3b1fa42f0864b190d09d624981830d3909ce0cc8a8c84e307b40cd827283af09d40eb8270844708d411187c48407080c4404b5b80a22cc25aac039180d2cc65aa8b9517e52c9601c82b300aa01aa2d8c5b30b611f4e1798ba2877303043e940bf817e2d721d9c3b907651a6e13f8b30860f0c1c5ad43fd8d360ff42f38bba8c0f181c51e46b78a5a0d3a1f7c6a707dd0da632a83688bf30bfc35b400d861201bc2f985f9001a2d5258bc321067a2baa56ecc73052e0b2c58b40db8cbe036c32e445b807a116a543c603026921f618f8b87148114160168c26814f1434282834e80bb017405382a9018216323f3c7e7150d1f4e1f18a86860711d4256830309b916c62d585b10fa51abe3578445089621f233bcb2502022bbc33b800115ba2e9a603cc730566015421a8b1a9747043401e80828d6f0ffc18e8b810d6d11a621e8c08886710cc23442d9896a0b6402a8c5d17460cc41544bed81262b0a5f5c39900ee0a0463340db8bfa17cc06d4bd3973a)) (q (ReplayFast.packedGroup 6 0x1c9c0c681450e5a0a141418a9316ce134c2718189053a09640ce81d90d0a1a841b587230a5a1c720b1c089028a1cb40c687270b6e1c841f0871f07ca09fc0b181cf0c01058e04486d30e4e041c38381eb0a3605fc364410781122d2439381070e3e058c300410785060a140a280890e5a05bc5498b490e4e06342db872102d61b2414083e10b462994369810702921ae20b7c08902a22d24393818d0b6e1c840b582dd059a14c41e5820b065210aa0b5c089028a1cb40b2871d0e4e13dc289416584fe0a0c1de835282a302240b2815101a31c8406881fb0e36129c2a140d18d7203441bb871c81a3034438d4151811205940a881450e5a13dc38f816f0e3a0db435c4165831a060c2db80890e42059c0448183031a16dc39081650d72065c0a280890e5a18ac1f0849082cb06340c185b701121c840a2872d028e05940b58725151e041a0cbc14702da041e04486d30e26152413f86c903fa095c06a863b0bfe041c1d083a9069a1c720c1c0890e4d05fe6258256828b0514044818d02fe16ac393417f81121ca20b1c27f050619fa0b0c1510e5d05162c78089031a1d0c056c6f10e3502260c680890b1e16bc3a1860f0de21cea044c18d01121d9c0a2876302c21d6c056848b091a121414e40ad81121d9c0c681450be21d8c0f781610eb613dc3a6827f050602b40b181890d0e184c1b587470cfe0b3c388818318a502b60448767031a05142f8876303de05843ad820b09ee1d34194827f05060a045b3871706d60aec15c874700be128433f829d059e02b4388416389a6138c0c4829d033a298a0b0c18d028a082c0a2818d0be209fc1408656828b04a40a2415184fe0a0c291414581120514253873a828b02243b381450ec214f4388875b004e006437481910d01051624f848481a3129c57140ad891e066c10981b081130224056818d0b7603443148151028a04a43a74151894e1cca0a2c43d0dc6009c00c853d090a064438586810ea1034604480ad01a204a411786f1028a122c24f81510dfe1b940f6816316921c320a8c51709821b8437e873703da06640c0842d08a1051604480d1015a04a4378853d0e6a08bc39f86e10dfa1c2424281ed02c6123c39b4129894610ca068c0890de602b205bc6050c4102b60c685b90d9e17c430780ad0dae02dc38a85590c5609841f085a103121d2c27180b3053a067437b860f0b721a9c11d870f03d229cc0bf82ce816f02b40c685b90a92086405b81ed059d02de0c680b70dae09441428281031207fc31b86390c6a187c321826b01a2065c0ce8489053903462ea8129038102de36b82510c1e134c271829d031206740ff861b038502b60c6860f0be216e414081610c1a1af41f285a309a61c543a581890f7a152410c80ad0d8e0db43a2832d084d02b60c685f10c1e0f941318bc5053a067405680b701a2051410080850c72187c0e240ad84c605945d14089831a09fc14082450be202b404486ed041502b60c685b9044a02b4236870e815b03c40c685f10c1e1c9411885b904fe0a0c14081510a322aac3a583510a5a1d640c480ad059d054611881e903961894321818d02a20624127826a811303c40c685f10c1e1c942dc82dd059a0f2c3a283a90e021e3442b808909e6267a044c0890df50b7e0b7842a848b2d24078873d044a08c40c685bb04fe0a042ee83a712de267412287030dda1bec0c68285050618a454985210e9e111416f899e8e0706342dd87330e5e1cfc54184f70d76188e1b68730874f0e9c1d486f10e5d17765a480f10e7a089411885dd0752129c39745dd81e21cf4125896e86a714c41a9446d81e20b74166827f05061c0a056c24f03d2060c0cc846d0c4618942ee8643015a02cc13586d7028e098c46a47438c521cb439485ad0e411d0628f849c8e7b0b74166827f0506148c1e545bd8b7a2bea392c2dd004a03b435e80e88c1f183c2dc85b30ecd1c0e33f83ca8e030b3400c80828df709fc4ac46f58e861d4c1bc836b0d8a31143a445bd8b7a1d5c2d987528b7b16f42da87648de71bcc378c27f0502129c376c329057113de141828109ed148e29183508d7b0f943154485850a0a0424246418dea05fc0c0870c8c5318a43b385b50ea918a62dd85af0ead17c62f887630b7a1d52313c36b0e9118462948aae8c1f1d942d787628c1b06342f885b90b5e1e543b2460186d61c722f8c5b90b761d4a28cc6c70b721ae2289c36b0e3d1216271848489ef0f841b0449d8a9a2b7a236c1e9166506260c486fa859f0b3c3744433850a09fc013801917961484236429d853a1d82167c6df0b721b9a14ec75f0b721c92105c71b0e7216e439d418d841606344d884f3031a0a7424e827f050210cc45888ad09ee0af416744338a2610cc49882cf85020a740c682cf050a146427584850e6e11d45298833107114665288833106d144e2198281031a0b3c14284f109ee12145308a3314bd10ce13f8281053a0cac15e418d84fe2894040849d04fe009c00c8893031a10f4227818f10fd063613f849d11260a743fc802f0516194c2f2827f093a224c167829d0ff200bc219818d10e90a761408993013e26641058433013e144c13f8281012224c4347848b0572146439c829d116a01445da84eb13dd0a7617c803317f2105c32f865d157e192c32a836b0516123414e45d386de1cc22a0c6bb06f6) (ReplayFast.packedGroup 6 0x255c078810b09f22db44de421b88be0bb4119833d05f224ac4618411171a197c338837d075a255c08588b28403086c115895902220802115c097044b261c5d088188437230c04b88bd199e1fea106c2190436083411389ab166a025c18c82be841b0894106822789e62592112c92b17422614279898283cb023c0f24223812220ba0e7c56b12fa073a10dc85b09e6217210cc20b1099085e20d84071151084e04b882a841f23240488816841b025c40a420b925625045d28201812e202a0ffc097103d07be0f78c7a82232784017811083fb025c40441f3812e20620f7cb950f3507b620d840714b907ae20d8407142107a61638af6830315940c0869683cb0c64561888c83bf042c4a14035889e00d20e8c4bb02d5073e2b58ad28393023c3fd41c7811e22da0e2c803158620d2088c051177219745e085f3022219ba0d7c097111100d664580351901069e01c819d85d22cac2318347173a13442b980ec8033006416b40b5803202d20c8c0190961063e00c8b3e831b00642a84189803229ea0b7c01914f105b600c84e082d700641734029803200a20b2c587120e197c34a4161869211746044157867a10245758c68829f006458782e9062e01d414a829308b20edc1d9838e825701bc01682f904f2197c32e85f30caa29bc33782a1053e30ac0de84d5037e02cc0d382c916c604aa0a2c06f005a012c17c82790cbe197433085f30caa178c537866f05420a7c031819d04b202cc0d385d50c62180c3438479085e0b245ef8387026904ae2ea8387150d04a6275893a82232ac40ce8c2b07aa07c40d7405796be015a013c0af004d041e1748109079503b60c7801702ea14c428740d58a5a2bd2068cb7f15a902b61c98c6481130be45fe4083860a30d43378a6f0256311a034cc1b151a21ec059802784b2311a00fc0ff037201fa00cc6fb04fe0a0400f832b0572006427c8088804b00bc1ea401980320cac00f401984fe009c00c8281003e02b40128069031a16f4253812901060af429e819101a204440ab85751285020e2a9816080d3007c13f82810576007c01280690b9602b40e74025803e02b4083816d028a009400c82cd010614ac16e8285004e0a0c2e786f1031206340a78165031e075411e80ed0b0a1e340b3816b02de16cc38a86f701aa1d620b7c7190df21d7406ac0d5030224520a2c107003e05140f7852b0d721c740b78b3906f21c9a0c4c28504fe082a0b7c1450a560a1414182810b9a1c9c0b7871f06ca15c40ef81d082db041c1df823f003e09fc14082bb02da025c08e41658dd61b9c2d986de820f041c1df816d0b9e10aa083c1070aa6140c1208c9103fa05920b5c6d70da616cc36c4107820e007c13f82810cae09040b2c0270032064408880d11285041e0b282cd0032020c648820d15be15d4293868f020d05962e782dd004a03a40b382850506086416e81c682c3147c56f411184361c4c0ff8704815b05940b0854d015a007c16e82cd0b8a129425381eb1922063406881890392162c35383c502d6044437a416b8436071438a411181e20a044ff896d083605ac4e0811110f107260c4854d015a007c0b084a501a217140c68c9103d6129c14282830b0a252437a41898a9a02b42e28285050606242c281c902da10aa0e4c725041e09020c4c54d015a007c0b084a501a232442e28165091600642c586a7077e19d4498821710f105962798160828b09fc140814482c3106400f4157812e1a3c425414f8da21b3c2d986c8815b0a141418200803f007c056814f0b8e1d04044414f803e053c39940ad8e361ccc39f80ad029f1ce42a0873305020dd43978aab0ba502b62da818d0b961cec05682110456149438440ad8b6a06342e5873b015a1acc2ed816104de051c0a781570daa079435d416183da1b82056cc4903120f3c1e886d503d21cc200fc6e102c21ce40f980270032007c012816504461cec05685c90e361cfc0e486cb042609fc141852d069507261298545015a16a4288828504fe08c413686450c861a7c33d8539039215b4245872f097a1a22111c5cf0a4e063424e873f0b661c6a0b2c1610e721cd4111816503de1cea0b2c1f3004e006400f8025015a16a42e48c550e361cfc351827504a6176c384826d02ca08c4365422382c21ce4109c2130e5d08662c2842a84270dac1bc83d282c30a0c14085d102c202b439d8ab314ea1aec0ef83650c45082e26784a508cd0806295850e83ff089c37741fd850a09fc267846e838b07141388c4506ea189a0f7c27f050618420f5c5290939071613881c506f20ddc3a941c58d8a071436341cf83d607bc0e7874906f61d2a0f7c6c50d8e0dbc35f41eb85ba0a0c16a828106c20d9406083f083d30a0c14080c106cd073e1b983710ea5022604480ad0e51072e17084e482d701b40b541c586ea09320d8c1130721068620e864c833701543d44197845e088a0c4c5ad04b9061622a8b3a8307117c57e405980b20682056c561015905fe16882d882d70be458041638062196a021c1470085056e1708cb482a3040c0ad414580d20aea083c84b01a3190437286dd030a1b6a056c089020e034408380890159041e0c6808902a21c9c2db8721020e095410541078112063439385b70e42041c38381eb028a1cb41f083e50e3e1b4c0b587130a92087c0b1416f86e61ae20b5c0b30112)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1426d83d7001100464a0812b002206ac206401185f204ac01880111762029417c803100222ec449580b3812622e2052c7c518d217e432f865d0bd217cc32a8ab914de19bc1e68bf10166096423b8083838602dc09a40118256053400884eb01061f145154083839205a4470401183be053409584eb05f200c40368279002224ac06980510f8a29b40b98c7b0cbe197433385e90be6195403d8a6f0cde30d41e68bf104b205240a5847706b2070c041861d035214dc0fa80a502f5034e008892b05d600c417c8173082e0c7432f86650bd2176403d80f101a6304c47440d3863211d41ad8ac3092a14d4475857b16ea238a008c14705f200c403682790d2a2de432f86650cba06cc2f485d90be6195403d81a100a21f1443d8a8d0cde0f342fc8259016611dc0e1861d0c42175430281a90a6e04d424c80d30021068627a86950cca17640d08535092a11d404e8093100906864bc8c570342024441c835b10610686484835b1221053609584c51452077c143812b0062131434a865f0cca197433086670bd217642f986550cb201ec0d084d3038a21ec546866f079a209412c80b308ee070c30e863f0baa06a404e892b029a05240a583590a6e0e040fa84990a3a0d120e2c4c5041d0686018812b0d2a131417c8b790cba195433285d90d4a06cc4ba82e9038a068429a849508ea20d4048890c838b0c640f981c48343024c486890f06b6068448241df83de04ac27586950cbe192c24b8a230d2a197c32584970f8a077a0f7c12b098a1a5432f864b04d507261118900825704ac0c0c035109905f60c08800828b04144f9412b926225044b1817d006207240a2812b03fa00c4423820102e504ae49581ef042604ac6344213813a202a0f7c1ef09e606dc5144201836e20845a38a28828b07240be82f9143a0514423812b17b905160be81c9143a00c40a281fd86762e9a0a2c1fd125504ae0958144839305f410082131172072455b81fe8393072451484eb02d228aa109caa5042623245a387fc8427084c17c8c5f1779084e01887ff168e23fc0db817304170274495420182fa00c417c8201082e0c7432f85e9174e2872100c92b012622f20ffc0931255077e46e8091103d05f64b1817d036e089a0bec1df02fa24aa0efc1df03fe07bc1008301145a315c48f4201813a208a0ffc1df0f1e07ba0efc4f303bd07f604e881e83bf077c0f7c03116f506c61c981b083bf06dc4b241c9836e2df20c8cbd1114105f6018817385f21a0a0b3cb4712a104e6298834e81df00d4425403b8fe200d601a820b007603ba088c4eb119103be61f81ee81bb059c5dd40bf977e107c09c8bc9017e0fba01ac95f012e00d403c82f90536037404c892b0222104418e824f0cba17cc32a80ef046632a4179824502e630ec4098191044903be07782f908220c7432e86550be605cc61d8225130a07fc4c040dd806a01e414d809901ba0442077c08f1179037617c895919a6202a01ac097039200d403c829b0132044412782f9053602644958411063a197432a808f01ba08a446440dd85f20a6c04c892b08220c7432e86550be6122c18c817300a2021c5f88c3b023e0d5c0be82ed170a01cc4d789a70732079418983f50ce61a9c06e80a901dd07261768035013224ac34a824f0cbe2e1411f41c7870a0fec61c8322806b071c01a8200838f00d40ef81c7012e07220f9c0911191072617c809912562e3433085e316a207220e3c035038d077e03c829b0132044201ac1ef00f20a6c04c892b022200d40f981df04260bcc10d824103f9086e03c829b0132044401a81f31256077c10982f300a207bc0c88b311335084e11e8a3a83ff0bcc0c841df80a22ed411582f9171a197c3258051176a2cc40f781df174a125c4c282f30322084a0efc051166207bc4a882f303bd07ce03c829b013204440f981ff043609064d08a770481086e0f982ed03de086c12881911335094601a81f3133d086e04c8b5b125507fe0f9894a83fb01445988bb5140e064450541f3806a01e414d8099022224ac02881ef05f20eac5c68b31176a197432a8bf103fa2e940f9829b125601e4088811f06ae07f45d2831905da07fc04b8191102507fe10d89a683fb01445da82ed03bf254c4a88191129900d604c892b03be094401a894b155225fa01ac1fd006a07fa128c0991256257c0f7810b0d2a197c11fcab50ce208fc4ab41df80f20a6c04c81110d2a197c55a8671125607bc17c805f1712334c1288945047e077a135c497144107be0f7891684170264105426189d624920f7c1ef04bb023c45c41ef83de094a12bc4f316110956017869c84a70264495425190222e244a5424f922e0264047892b0bf622e2114c4eb04521fea126c4111255091604b81c88483025c408423f8822073a11eccc7141108ce17c8079053604444958b8d1952205a0f2c31303c908c61cb816a845f024441d421b86260e642cd4111822208662768962841b00bc6164201811e230a0f2c397097205aa088c21903ca0834426892b04020444176821b00a226742088b97135a30a432f8671156a26e45c281cf1431086e17682f904f2242c47e8cbb08222e34468865f170a19c455a88ef039f073c234837c8223231c4d680971306044440a420185f224ac10082ed08be08cc19e821b00a2257c2088b97171a197c338837d1696) (ReplayFast.packedGroup 6 0x68c62340838056011417f8147010504460818111028e0864015804505fe020e5b5877f0106197461685f3034a06b404381330262311a041c02b008a0bfc5b5877f0cbe19741ea8c2d0bd217cc0d28bb3010e096405780828223019442640898aca0222081c85500cb0264081806503b217ec08840f78ace099c1114065820601945cc892a80cb232c45a8001117e075c46380f708222b2411a865f0cc2199c33885e30c1629fc063819500ca05640d681a5024a0484534826c820705b40818261124d040e08181d9825224f2081c1110206042c01e8c510cce182c4d78b4112ee03c40ca826709ea26ca081c10b09d625d40818c510cce182c0ca826709de26c2088c111119505b60ec8001136e05b44dd81d7137105b648988cf00de0bb45c88ac90cbe24543388b4b02da03c41638af7137a13bc4dd41d9847a24aa0ebc2b10f12114c60682ed00e6075c0ec81e501a908f611a810b12ad08d62088ac90cbe19c455a81ce82db0004459891d008a0bfc1768913082201cc1d083190bee2cc408f8c27000e2e4c1c1892712420c3c277816d15fd003e256838705fa30a43f4865f0cba09f413d8671001e0ebc5488569046908ee5dc8b87076108d62b1863c8467309c4e6400d870a00320d9c1b3143508c62f4865f1995074e5c88a1e83630ba40d840e38566015452b82ad01c6074a107c2fb041d08be5f18bb8845700044c542298002251a112c4450bbd088e20a85350b862b3a10ec001117d086e162808c82930aa46178148842700044c841df85d600e45a382b318ba31cc02a8461069e0cc40ef82db0551083e17f868c838f040420382fb18d632640e384bf0005081e16d843114ad0806000897a83fb00044c740038006001c5ea41f9962e30220fac00110a507be000895a83d3300c66b86a883bf015419a8331033600a20e9c2cb18b901ae0e9806a83b30ac423f830f0fce075a0e4cae51885071600e861906222f4a0e1cbd9124d034607f80d083830c2c21c40d1806603420d4c7810b3e155c0b541a789d6217a0d0c31100b6164417d84050cba0c1c31984730d520f7c15740f981f2081c03b816a833f2b8c595414583660512083c393020d064e1ca8b58830300fc0c940fb874203ea0bfc44504e505ee17083fc82eb0bf465d401d856200720aac2b302fd04e63ec87cd0b660552095c573025502de09c80b682e7336c5b0416f82aa05bc2d88af282df1f743ed85ab0fb105a60fc83c282cb085c437840110e905361ab830882930ce401440e9873a03a208ec7c70f7208d43ed40f98aba082205fc1b3017d03ae175803718e5034e20d8407148502fe01886828167112c642408989de2112034c21d117500561c98295052200541e08ae080a304b4349404b95722e9c489403b873e05aa01bc077073605aa008c19f10c9000600080110166060401b800080230be418f81810056012c008817905f2197433085f30bc629bc3378acb00c20664057825917ae07c40ec8bb70c3e070a000c001101500de2f7892a806b0cec00f4001807600440008037067e027401a40018416004401d800105f200dc19f82b708be0a5c19e895f09f225a418d8ae916d900ee14d818100d200ec02880891256194406980f112e617e407c89a5017e248a044c0ff12e501460698051007601a401b801103021f145468357041603fc3db891916620bdc587814912e100ee01d820a80d30274034800103020be427e808c80d324ac01dc03701a6258c00086950cca19b432f8ab50ce201440448473151a0d5c60d8123023e197459887c50022259c4b0891700d20e6418983ed09de03ac2c783f712d200ec4af40d3812222e201bc181000202044ac403590fa0602000c9650536004401a84f30122000418c803701a622f43e28982806f02440c089310f8a22e2000c035000213cc048818112c61f14461809d0f4d000601a800109e6258a000c181176a2ee40008b7e806b25940088319053605945a380d3029a00440b28b4706320a6c069801102ca2b6c0ba803709d60a6c5a3866317062cac2988463166e0244105804f030200d417c8147135a1e2c08e811904761a5467588cb023e27da0b2c16f02d213ac4c3818102ca0bdc105416f82d205362758181029a082a0b4c4eb012206044658369130d053608089a081d70e4c174803f021e265c2c680eb08b2008c0548205032505261c682e900ee05bc5738c18826b15a422184c282572c3c01f8bff199a2e6a07ec38701f903be1a38b2a81a7069c58440b7802a2fd2029c4b5046100ee2b285bf0b8212340a581e90985004601d801101dd00ee0958b8900a6004401d405380a604d42758011025600d404e892b082e0c9432e86551876217a029c053029101a618983f505c213a2029c0b702561a5422386650cba176432a80d300a601a2052c7f70122210a029c6950cba195433286910cbe2ad417c8475187612b45da80a50d2e28d418184db00a6158c12d85970d62070205bc0b7029300d4008885c816f04ac05b812b088e1a5433285d901a6197432a806982920f3423b80688293004401a87f3026b004401a822e81a706a429b8498816f1a5433285d90d22197c55a865d088e0be423a835b095a2ed45a9869706062c1426d8009036a14d4299854b04b615bc2cb40a58d2a197432a86650d220be423a84ad176a)) (q (ReplayFast.packedGroup 6 0x13e2108c32807712f4092403781e20faa00ac015007600dc42e80a700561fac5cf88c8807700dc514885d00c200ec1588113041e022c09b81b10b4a01a42bb820f064219742f9808b07260ba4027858901ba0a4a027c20f0fba013c48689050b22243a034c11303620ac4174824b17de31bc5a4820506920d1c585850f08fa12a2030c319010606c427f4037806e13cc2c382eb00c203bc587846301cd018606488b8806f13cc442820f06320c7c32f865d0bd217cc51e80f10146083c18c806109ea0fe42118037009e067c48088fb11fa1fbc48140618b4e08842be8246806f13d4030401592ca213401b8319002a028a025c319009606cc5534015841e0c6400a806909ea2a9c18f865f0bd232bc51e406980560bac64c832101e2197c32e86610bd217cc2f18acd118203bc5878b2b08c601a402280871482039c08f80c3077605c200ac2eb02120e4c07483f70cf231fc1a3857315c2008c5b280b1002903a61c98077041e0c8432f85e9159a230459a846301d2132c5e382a3025503a6175810706920d1c0734037909a00dc107831f0cbe17a43238a3c81cf2d0c2684037863200dc27a83f8806f13cc01b40e1807e0672060ca4d079502c61a38349072601dc5ce850f178e0a8c59040a787fe105c4f44083841e020c18f408b8642020e32e85f3124a269c58888c880c70aac1e14061841e0c64211804f11b2240447d88fd120606ac2c887b0809f011460f8c0e809707ac4e48405138900de0158a5519320c8455d80f10cba17cc01b8b2b014e230c5958463008a021c08f8b83166e14c40744037828a00da01dc3ff134d00de4768a01172228e2006c22312a9002e0d08ad4800b00140058bac800f17cc00340038006202a004c105149606e410d4007825a0034551808a800725640258007011e256402580070182000c00381ef001210440f780070006002404983a1006e1e34354811f1756199c3058aec806f07bc00384cd0005002604986a902762eac489865f0bd22ecc424400383de001c049831100b6021417e83a1149200dc25686a91852047c32f86650cba19842f486910c66178c07c8083070a000c1ee835700121654157806300c211cc0f880b119b206642844037863207bc00380930742109452482fd019600dc3f586c30d821aa408f876d17c217a407c8aa317bd00de04983a105d613cc01b878d023200ec3544037874213cc0498319084a2924188805b00ea0bf426986a9023e2eac32f865d0bd218cc07c81e901060d5c1578471009e00a405480e701be039401b8b3d02b60a64265853101c1013e1d0828f09ea19a40278c4d01c103e642c8ba9126d00de1758461006d030604982fd17ba0e840c3865f0bd228f4426403b8622016c03a84d30632292421287970182050c0f082630f46136401d87a08183078c06082af0077121c23d803a81ef08242ad80f8800f07bc08880f7023602640858ac701e204cc45a82fd171a1974459838702ea00240038bac826722d420882fd1192116c09088b308c60e1c0fc411b83de044407b811b05fa026445a8411171a197c3388ab5039e22ea08dc133013200f41d088e702362d02099c09909a604cc1768b4b01e200f41d083191192118c5958c07067a30144628beb09ea10ac0768331039504ce45a88c908b6048606388b70476231a07ecc2915d20df207bc1ef022203dc090809902162b1c07880fd1732245a07ec0fd122504860f7811101ee026417e892b08222e3432f8671156a073c4ab40fd808a01bc5dc8bc10cbe06fc3388409001f03f400740f785da01cc04c8ac701e203dc158845b03061e24606845d08a60cf402284d3074224ec235834f15de0ccc0ac830d03a103de07b8ac701e202640858121026617ec48b41338266244c595838702ad048649d85fb124903de07b845b05da060c04c89f9005a04820acc505141903de04c8965125613d44ab896301ee25a209ac02d129904ce4948b9112710446088884d00560bf42048c99020a255a088c3190222028a098c0c70475048661389d682230444090884d117200ac0a382fd008a04c44b18b6b0efe2c8c1ea865f0cba06f40df81ad0bd217cc5d98087015e0d52098c045005601b425684bd028e0bf426983fb17aa0c8c64c865f0cba03c455a85f30d56021c0de81bf023e04c409285a912c604d459183d5035a030c0b885c904f609f454286310e56164c2804125863213fa090c11103de048441e83a103de004c09284f9111d0496207865f156a21dc016817d185904861d080130242058c46b41218916058c09084f913f9048617e88ab081d0446113884d117200ac10882fd008a258c18f8a1b172230b41ea865d037606940d685f30c2a1aac4da8086819325045c8896280cb14141144037968600da025c0650126012c60a80c5927a2ea42f4865f165e2f72025c06501260324025808f1099012e015804b08220312025c02b0d52044409082310095048609d893682230e845c5810390fa28f2064c06501920004047885281930194049892b049a00ac062cba9020217ac2f685e30c12031c57c8bfb02b1020e17d83fb18e901964ac8065020622e4088808310bd004e0c182d1030a117c15883f30596005c009846b055214c457a40838106011417f840918d2303c32e8661018a03242f985e30d56021c565825917ae) (ReplayFast.packedGroup 6 0x1eca020c04505da01cc186838d02d605ec4ea83f7064a19842f18a7d137d00fe04c8b68806f2d044eb4027882e00665898438800b00f4002820f12be006401f8027187e00da013c03d05da009c5a58c3f01e201045dc86670c16231409388b2808301145988bb90cba17cc21c8920804f009c090403f813224f401e8099187e244c5dc865d0be622d401dcb11126d006604c82b115a2032c00c80990632105c06387f4804f01145988135184d00663c4843d013224f401e811501322ee449689290cbe06d45454005807a00644af80990196094c0138c3f000a00de46582ff18f6197454d8926800b00f41868c3f05da2d2c0788253022a00dc17e8bb90cce182c32f85fd082e031c002815f116622ec13388cd083a03643b582150ee900de5dc865d0be6070448b4027804e00ec0168952804f2ee433085e3024201145d78940803300640a3802701960ac43c4830d181a0d1c5858073071a2f1c2a7855b007a045422e8ad103aa00dc063803f0ee21dcc3bc821f128500fe016803b984e232a01bc2b1028e1e241868c0d068e2c2c039838d178e153c2ad80370aaa12ac01e811508ba2b440ea843d1772197c55a8b5309862b1c1de8ad9028213e40cb89790a7e106c09c402785621e2422e830d181a0d3c1ae849b054d006600c82b1013201cc186838d178e1e2460683471616153c2ad8027006f3034176810d196e0f245ba8b1f0772006c193402780e60c341c68bc705621e246068347161615542a7803d022a117456881d50132009c1fb8ad9028213e429f816f127d009e6068ac7077a04744e540198132274200ac95903de005400c80268047265406384170c0d006600a8023109a024c01d804100320bec4b0401985d21aa408f840b00b60c5c04280750056134c18c803707262f1c06584b9096e258c2628a1b063e06e432f86610cce17a455a85e30cb2182c51e80f10096250420b80c715f2100c01f8b0f003205740248047035a20a40a78a3f02e61e14152876e80970e4c5e384b709560ba44df89cb161e28fc0608cdf1631010652483250cbe17a4081403b8d5204ec495891701e6237c51e4037863e197c2f487a51479008e0018015109a0c640518023004f13ac4b2402392be008c01b88b90056134c17f877f16d60f54616865d03e206942f980270d6900de276803b11ca0bfc455803680772ef427685e90cbe00de5f28a2c8047107c01d88b88033008c0548180802b000c00a801910a225fc0258201130e024c18883190582300c617803705de005c020858700a6013c1c9810f00ba18b2029c2fd13ba0c7c0d084f513bd010618c82c107160c441778c03153e01d44e6804f072605ac020847b03c607741b185070992320a027c2fd17ee197c2f48aa11479005e177831100b601d41c6835d00a605ac2598b430d5216041f1805902d2062405e80d505ca005c020404b930e13cc01bc093130a0c6402189cc803300544288019117a00ac1194019802a261c00c8003002a287442888dd006e12f417e802b008a074c025821114e22ee41ea8c2d0cba07c42f98a97010e06f40df80af0376175430b404b806e324c51e8acd09ea287c50a8a25045a08e4111403791ba0bf40274019802a261c27988dd10a20bf42458019003a0fdc455831c803b0bf4619401982c6288200ac003002a006411580931256007418c8257000213cc4c88001128e04c44c6401d925600044c883190086263a00cc0150006257c00c801d00d2022c4b2809312ce01d418880e101620bf401b83f709ea012c174858700c500de18c8075062202c404184f5085200dc0564083862201d40418a9f0f6a2ca435481e3198502c61748349068e2e740c78bc708ae0ed4073408b90ba024c070801d00d2022c27a81648117216c19286610bc6212c1d880c7109101a600e82e9062201d41c68bc700d2259402984b3173a1aa43ce813f00b216846018c0b07ee2cbc041cb2b00562aec18e865f0bd228f4078869b0bae2302034c31100ea0e345e3809305d2217402984b3173a2cac3ce88490d5204fc2d0805918160fdc063885b064a19842f183b1109501661c6835d07c6063c2c083c2803b0c4403a82b1003a071454f8c03178e11f406180750562071404983370fd6032c02c89af00d20bf4354813b132a2c0a034c2fd0056020a02ccc0310e2105c3bb83e30d5100664af80b100d2006402c8967007e12f4049802b0622016c03a831905fa010c5ed8bb913a606e41ff81a1139632644ed857f01e203a412382af08e200a420986a880b30064049808b105a03e456685e90cbe2fcc52c84c5141d006625e831100b601d41c68bc7020e00fc354813d0276052400c82af08e210dc1bf8028803304ec587803f071a024c174831100b601d41ae83e3054a0ce406e805919b60a345af8019039a045a083c093011620b407c88df159903e64e384c513d503a601f8b0f0622016c03a8ac519b629340618bc681bb0ba43c8818d0785032661e83b0818712ec285880c80d3024c03440b181260cdc0348967011700ac25e831905fa010c041cc1116f101a6446831900862122030c09310d9005600180151172213418c895f0146107c01dc2ff186500560f78003002a22e4426895f0632028c107806100760cdc015882d16f1018601d848b1772058c455404f8632013c27f403b8076))) (q (q (ReplayFast.packedGroup 6 0xe403b8029000a0a5c2188579016a13e43cc4005897a000c19e8c1700d6001401682028027000c1868a5700160044614865f156a3324159868b087a0a5c58a82d30ad6158402a82a906be00e4009888102ee00a4035802d848602ac125401385662c54169829700aa0c34154835d14ae00e405b8029002611c2011c0910005004620480108033000c005885e802f102420b89d08023105c436400b8566015418682a906ba1e2435b8c0c800b104407e40039016005c04780170022000c0178319003213ac00281ff0002002c32484f501a60c7432f85e90c960a24145833d087a07d45e680f101fe175c4b5400b83fe0014275802309ea002c0f68b2f09d60c7432f8027920e17a42c382f71799002e013800b01a22b544b88b710cbd009e01789fb004b17a43258bcd05120a2c07880ff067a10f42eb897880470c440ff8147000a0bbc18c84eb00ea0a1c45384f309ea085c0d4858308520b0454f853b0f5a1f6409c84931159006e4f689f1139100160ff8005003600042758417165e0c7432f85e9120e2f342c380ff12d5006e0008853000b0c64275828709e6001200cc003002e006c00c89650102009401182fb19a6216a012c4ed0632010c040885e8047020442c401b800600040128965002e0c64011801b062a000c040804310be02e42768cbf00ae1aa41e7808500060a1c18c8417018e0b0460183e307d21ddc3d687bf0fba07ec0cc81390b31008e000800300460096013898e8047006c00b802510ba1aa408f813b0045009e00080811105009618c8003002e006c02d8315010a0a1c0408043111a13b453586a9152a1abc067811f0906015c0f38003005e0a2c32985e50c9e18241438319082e031c64482c102ba012402387850f81006e00b80030033024c49d80811091005e45c80170132000c017803e802f00440018319002e2134051868f09d6083c00d8cad063e197c33285e9120e19b45e688c50d1e161c2b0893109d613d400c891111e20076116822280331a3c27a856112620ffc00c88cc803724c400d812f06321a3c275820f17ce1ad408f8a9704aa122c14382c1003a254c2c1843d166e070a00ec48b09d600bc13b8c791772007432f865d041a10844838493153a31343f183d909ae203a00dc9310d1e122c18c84eb050e0b044d48a71091600bc63c8bb90cbe083427a85e9120e124c5e68587189a25c411687ce803314d42c885be802f00440018319109a1a3c00b80a30a1a0bbc275838d083e1df432f8bb9159e244200bc31901460bfc34782ef071a107c3be80d6802b28a42758a2a8023004404780030036004400188c3013200bc61389348023000c00a801109d61a3a008c003002a005c275802f0022006404989cf004a009c64f88a4804f00bc1128888804b07d404989cf062e00bc02d847f055e0d5c012802f0cd5009664f886e803313ac017889f11360bec61284ed1139004600084eb0126009400c889710e21aa408f813b0021006601284ed01260004013892b00322252013c4ed0d520a1c18c8a9500ea13ac17a82c118060f9c26f8b0c804b024c275802f113e21b4276889d088a177c20d84ef1145006e0178cd0802f221400a800309d600bc00b8c1d1081005e01784090686307457880890585005600d801500060094013801701260312013c99f134200044c58093004e00b427a899b0016268a016c9e31772068427a89e6804f024c266878d191d009600d8003004a005c42f40259142009443682fd005e2fdc32f864b126500960a380608037000c00d89a10f0e232a00dc2fd002a000c0178277003601b44988bb913e231e421f84490cbe32b45e785e9179a257c082834107460b2425781bb0c5e185a00dc003110a005e17e8c60802b000c00a8081002e217a00cca81157a2b2200bc081005e0c6417e804317a2018200ac00301022e040178191000602045c0802f17a212b45dc865d0be6197c55a802f190a11042268bcf04ee20fc0378045041a00940bf86b517d20f1c0f884c704b202bc0de8547065d001654a82c108e2005c60140039016000c00a800504020064047821c803300dc1154005802a000c002801b011e22f400a80050006006c4bf809905e2009c0868b4b0031009e013892e803700f44af802d187e097404c82ff008a010400d831f0cba17cc5c7891680370bb45a58b0f05fe0264187807312260c7c32e85f30d6a00ec08f8b6f071a179c033835d03260fd400d84e7055d010602282ff063e19742f9892b171e2452016c099011e22e4016803f984e24aa002c015011e00540018005040208ac00088bf006f0264495803d022a0bb401b810d1696019201bc001123a25ac07a82ff0002247420b8036800b0054001800512b100de06381230bea10e2013c2ff18f6197454d891a803324bc613802d12890016002895f01320064065803f004e2d344644027813222d40638417116e03244634019807a00dc00c8c3f169a0bfc0138924803325943e980c7082e0bfc5cf802d0032245201fc03d022a0264176807309e60ac4568816112ea1fac3c48c0d03aa0d1c1588771007e029c3bb83bb077a1de411b8768807f0ac4186838d02d62c2c0c6855b0ef2087c3b94037807a026401b803f013204341768041161e24ec0778b2b08c60f0407340419276010449482ff005a24e449b81ab00a2) (ReplayFast.packedGroup 6 0x4401982ff00022ec4006800b09d6005400c8a0a802b0044006800500020bfc00c8033001613ac20b8ca3190a326419e843d01e203fc2eb8a028023000c0058097034e0036002800d00320042006c001001a005417f800500662ec44a5400d800a004400c8005002200cc00082ff002e105c21a8c991262002c11785610b0e003200bc4f50015004600584f3000a00544f88010802b00540014001802e000400c8001002e20740098017000200cc17f8ce7179e0cf400d8b071385006e00584eb138e253c64780f1006631e421e822f09ea175c2b0801b003a270200cc03305fe02cc498400d928608b400640178026000c04b8848802b025c425400b800e1a3c00240018002004c49740098002261a002c95900030014275801f0002000c00284eb00120ad44d5800300120acc02a831900322d5c002801507420ad400584650f0613bc16f8017000213ac0fb89b08033005400b800509d6001c00082ff0051005e0028013000204a200ac005000213ac004899f000600545928013000a005c00c401580020014275800300120ad400a8a28803f00040f980028013001427581fd0003000c0f78005056a258c00180911172003c00181ef00aa0acc18c8005091602740048b5700020e8400584650f0613bc21581f712d1003e10580028017003c0054001800607bc02a82b3000a02740048b570002257c00bc05505661ab405d830f14ae12041748b0f18ba033451f8021188100260048003013a001c00b81c9137e00c421d4017904e001a004c1ef00060014275848b002a001c04e89f3006206dc00b84348003001c000800912ad00660028003056a015415984eb002a027400f8b568003000c002800100aa0acc0488019005a02745ab801f11c100b60018005056a0244275801511c1006600280010006015415982b509d6027400c802d16ae007c4b7402d802a285a00cc003000201541598005000e027400c8b570372007c17f8079030e023200fc05505661ab405d830f14ae120417482e30d322c3c62e80cd01aa28fc54481db155a12e42ce80f707e20eec2af4019800e06e417f8003000a0ad427580150a2a2742000c0010006024445f8007002624ac19d8001003e25aa008c1af000500160088005005e084a002c011000a000c0098001005a00f400180110122232c0098011006a24f44d78953082e006201ac005000600e40088035022a217a016c0030072001401a81150022004c000848b006e00b44c840358006025c0008013002200140018035007600f619f802d148900ee00880030122217c465801112ee004c17f8011127a02fc4a94035802600440008003012200142458037005a24ac47a8a47113200d451b402d85d231746398b2508b200b201bc48b0022000c0028015148e22642628a0480230004008895b005f000c00282e918e6115c62e8b47013a2c94016c2b3007200dc0168c590176077424380e2805b015415682a916520b6c016401192b6000c00282e918ba31cc04e82b300aa00e4008801516ae00dc017852f031500de6178b73033500be01782db061a2a240cd8c41016900be02a82a9185e310462c401585d231cc5aa820716350046002800712ca000c174833f18e610f41ed8940800f000c04b884c800b07bc4af80110026001400a800713b2000c048802f16ba0cf44748677146100be08080550566243452d8677067a3174165814d0551001e009892b002a000c0488011041e001c5ae8b2d067a00bc0808bb1180a00c446d402f80062d7419e8677165a2ec401889f4800f000c04880110026001447380030122083c5c6865d000e28ba014cbb10062254200ac003012e004c002885d03be000a008c013000a004400a80110026276400181df002600a4001809100260014008890d05fe00bc33e8a12805f0c3400180970122017c5c080a510e622bc0aa80eb18d2036c43340118022000c009800503be28a2008c013005200440018013000a077c49d401180220bf400182b300aa0c34154835f14ae004c0028bb1006200bc2bc8037198a2ca201bc167000500be1598b1505d62542008c003012e004c002801103be21c2016c1dd016900460098003012e0044186800505fa000c190865f0ce2222c0aa8b5d01d60cf41d6886280270274001400592be001400989d9005a071c518402d8006025c4464013800a004c49581c712c1004e00180050046025c43489cf1852197444380071079002e02a82b315b9001601480050026279400184170046240400588a11416006601881b70869004e014800513b20014009882d0391004e00c8005800a004c00b8c290cbe17a45de802913e5004e002800300162212002c013000a12f401680290d9900b603680171852197c32e85e9156a01fc03e8cc9074a0e22009c00505fa2ec4018802912810016001800b097a004c0148c11000a00a600182b300aa0c34154835f14ae2d5c007843108be3314243400f8566015418682a906ba00e414b846b01d9001600982fd095a000c1868a5708e6002c0088c290cca1a4426d858f09ba096c333860b0cbe2ad4159805505520d7425e8039063205dc007807707320014014888f085628d41f8843d023e037c072829702a2305c03582490405003e614865f0ce203ec4318071001d0016001830d14ae05dc009800b05660154154835d06be)) (q (ReplayFast.packedGroup 3 0x2005c001013e202a004c32b19c1001e0a38005800202844954003909a026c000c95d0046000c00584eb0002232a001c2fd0002000c048800d000a0024003400d8016003c00280030002024417e8417000e00cc1178c990b0e097a004cb07118500060068001001613ac008800909f62684008800918f6197c0068001001613ac01340118002002c27580131279002600580010011003600180970016069c000c001000e001400784fb12bd000600280071262001c019800b0002003c0bc82ff097a2ee4647822f16f2197c32e80ff0ac215ec01285f30446052c1328269010e013430b81ba801313ac0044001800a) (ReplayFast.packedGroup 1 0x8095117200140018966800b13c4000400380160214003800300f2001400680c70056028c5a785e10bd2032c015830b00f6054c004400d813e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16970 : (runProg 6 (evenMask 217) (s16970,get4 s16970 0) p16970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 50] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h36 h38 h44 h72 h74 h85 h88 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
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
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have good : Claims4 f s16970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6744,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1470 u25 25),Z7516,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u44 Z2441 44),Z3460⟩,⟨⟨(R Z272 u38 38),(R (R Z6960 u21 21) u85 85),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u101 (R u65 Z1698 65) 101),Z2632,Z3776⟩,⟨⟨Z686,Z7161,Z686,Z686⟩,(R u37 Z1969 37),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4412 u87 87)⟩,⟨⟨Z896,(R (R Z7252 u10 10) u74 74),Z896,Z896⟩,(R u44 (R Z2249 u36 36) 44),Z3201,Z5026⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z6812 u21 21) u85 85),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1508,(R (R Z7594 u21 21) u85 85),Z1508,Z1508⟩,Z2477,Z3542⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z7025,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,(R Z1788 u36 36),(R u120 Z2679 120),Z3861⟩,⟨⟨Z725,(R (R Z7183 u10 10) u74 74),Z725,Z725⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 Z2974 121),(R Z4528 u96 96)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z7281 u10 10) u74 74),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z2329,(R Z3259 u123 123),Z5173⟩⟩,⟨⟨⟨(R Z87 u74 74),Z6898,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1547 u86 86) u96 96),Z7789,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,Z2547,Z3614⟩,⟨⟨(R u91 Z557 91),(R (R Z7045 u10 10) u74 74),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1870 u108 108),Z2771,Z4093⟩,⟨⟨Z771,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z771,Z771⟩,Z2122,(R (R Z3102 u108 108) u123 123),Z4592⟩,⟨⟨(R (R Z1169 u21 21) u24 24),Z7400,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,Z2374,(R Z3288 u56 56),(R (R Z5545 u36 36) u87 87)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z6916 u10 10) u74 74),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1592 91),Z7852,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2584,Z3691⟩,⟨⟨Z647,(R (R Z7101 u21 21) u85 85),Z647,Z647⟩,(R u101 Z1901 101),(R u120 Z2834 120),(R (R Z4276 u36 36) u84 84)⟩,⟨⟨Z807,(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),Z807,Z807⟩,(R (R Z2217 u108 108) u123 123),Z3158,Z4704⟩,⟨⟨(R u91 Z1387 91),Z7464,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2414,Z3352,(R Z5782 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6750 u10 10) u74 74),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1495 u85 85) u89 89),Z7554,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u44 Z2446 44),Z3472⟩,⟨⟨(R Z323 u8 8),(R (R Z6967 u21 21) u85 85),(R Z323 u8 8),(R Z323 u8 8)⟩,(R (R Z1734 u36 36) u38 38),(R Z2646 u123 123),Z3799⟩,⟨⟨Z701,Z7166,Z701,Z701⟩,(R u37 Z1973 37),(R u121 Z2939 121),(R Z4432 u36 36)⟩,⟨⟨Z929,(R (R Z7256 u10 10) u74 74),Z929,Z929⟩,(R u37 Z2290 37),Z3205,Z5039⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1512,(R (R Z7620 u21 21) u85 85),Z1512,Z1512⟩,(R Z2486 u108 108),Z3568⟩,⟨⟨(R u65 Z450 65),Z7030,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1813,(R Z2697 u84 84),Z3874⟩,⟨⟨Z729,(R (R Z7188 u10 10) u74 74),Z729,Z729⟩,(R u120 Z2054 120),(R u121 Z2978 121),(R Z4548 u96 96)⟩,⟨⟨Z1004,(R (R Z7285 u10 10) u74 74),Z1004,Z1004⟩,Z2348,Z3264,Z5184⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6902 u10 10) u74 74),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1551 u86 86),Z7803,(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2555,Z3620⟩,⟨⟨(R u44 Z585 44),(R (R Z7050 u10 10) u74 74),(R u44 Z585 44),(R u44 Z585 44)⟩,(R (R u37 Z1888 37) u38 38),(R u120 Z2780 120),(R Z4148 u96 96)⟩,⟨⟨Z778,(R (R Z7207 u10 10) u74 74),Z778,Z778⟩,Z2160,(R u57 Z3112 57),Z4624⟩,⟨⟨(R Z1329 u25 25),Z7410,(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2379,(R u120 Z3298 120),(R Z5616 u36 36)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z6933 u21 21) u85 85),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1625,Z2589,Z3710⟩,⟨⟨Z666,(R (R Z7105 u21 21) u85 85),Z666,Z666⟩,(R u101 Z1936 101),(R Z2858 u87 87),(R Z4308 u84 84)⟩,⟨⟨(R u72 Z814 72),(R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85),(R u72 Z814 72),(R u72 Z814 72)⟩,(R u44 Z2224 44),Z3175,(R Z4911 u36 36)⟩,⟨⟨(R u27 Z1395 27),Z7480,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2427,Z3373,Z5793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6758 u10 10) u74 74),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1500,Z7560,Z1500,Z1500⟩,Z2450,Z3512⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z6986,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,Z1759,Z2656,Z3824⟩,⟨⟨Z712,Z7172,Z712,Z712⟩,(R u101 Z1997 101),(R u57 Z2947 57),Z4464⟩,⟨⟨(R Z933 u84 84),(R (R Z7263 u10 10) u74 74),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u101 Z2310 101),Z3219,(R Z5089 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1516,(R (R Z7625 u21 21) u85 85),Z1516,Z1516⟩,(R u121 Z2516 121),Z3579⟩,⟨⟨(R u27 Z522 27),Z7035,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1847,(R u101 Z2729 101),Z3884⟩,⟨⟨Z742,(R (R Z7193 u10 10) u74 74),Z742,Z742⟩,(R u121 Z2093 121),(R u121 Z2982 121),(R Z4560 u36 36)⟩,⟨⟨Z1013,(R (R Z7291 u10 10) u74 74),Z1013,Z1013⟩,(R Z2355 u38 38),Z3270,(R Z5402 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6907 u10 10) u74 74),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1559 27),Z7816,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2563,Z3639⟩,⟨⟨Z618,Z7064,Z618,Z618⟩,(R u101 Z1892 101),(R Z2804 u86 86),Z4188⟩,⟨⟨Z789,(R (R Z7212 u10 10) u74 74),Z789,Z789⟩,(R (R Z2167 u74 74) u108 108),(R u121 Z3137 121),Z4656⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7417 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2388,(R u120 Z3307 120),(R (R Z5716 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6943,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R Z1630 u24 24),Z2593,Z3743⟩,⟨⟨Z671,Z7126,Z671,Z671⟩,(R u101 Z1940 101),(R u120 (R u88 Z2895 88) 120),(R (R Z4328 u86 86) u96 96)⟩,⟨⟨(R Z826 u96 96),(R (R Z7243 u10 10) u74 74),(R Z826 u96 96),(R Z826 u96 96)⟩,(R u44 Z2230 44),Z3188,(R Z4981 u36 36)⟩,⟨⟨(R u27 Z1402 27),(R (R Z7490 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2432,Z3380,(R (R Z6714 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6762 u10 10) u74 74),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1504,(R (R Z7584 u21 21) u85 85),Z1504,Z1504⟩,(R u44 Z2454 44),Z3536⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z7007,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,Z1763,(R (R Z2673 u36 36) u56 56),Z3841⟩,⟨⟨(R Z719 u74 74),(R (R Z7177 u10 10) u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,Z2011,(R u57 Z2952 57),Z4512⟩,⟨⟨(R u27 Z941 27),(R (R Z7271 u10 10) u74 74),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z2317 101),(R Z3236 u59 59),Z5115⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1520,Z7719,Z1520,Z1520⟩,(R u121 Z2529 121),Z3594⟩,⟨⟨(R u91 Z546 91),(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1865 u108 108),(R u101 Z2740 101),(R Z4080 u96 96)⟩,⟨⟨Z754,(R (R Z7198 u10 10) u74 74),Z754,Z754⟩,(R u121 Z2106 121),(R Z3074 u59 59),(R Z4580 u36 36)⟩,⟨⟨Z1115,(R (R Z7328 u21 21) u85 85),Z1115,Z1115⟩,Z2366,Z3277,(R (R Z5466 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6912 u10 10) u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1570 27),Z7844,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2577,Z3661⟩,⟨⟨Z639,Z7089,Z639,Z639⟩,(R u101 Z1896 101),Z2824,Z4252⟩,⟨⟨(R Z799 u8 8),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u44 Z2172 44),(R u121 Z3144 121),Z4684⟩,⟨⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7421 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2398,Z3326,(R Z5771 u36 36)⟩⟩,⟨⟨⟨Z247,Z6948,Z247,Z247⟩,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3750⟩,⟨⟨Z679,Z7151,Z679,Z679⟩,(R u37 Z1959 37),(R u120 (R u88 Z2903 88) 120),(R Z4368 u86 86)⟩,⟨⟨Z883,(R (R Z7247 u10 10) u74 74),Z883,Z883⟩,(R u44 Z2239 44),Z3197,(R Z5019 u36 36)⟩,⟨⟨(R u91 Z1424 91),(R (R Z7498 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u44 Z2436 44),Z3405,Z6730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1476,Z7520,Z1476,Z1476⟩,(R u44 Z2442 44),Z3463⟩,⟨⟨(R Z298 u86 86),(R (R Z6962 u21 21) u85 85),(R Z298 u86 86),(R Z298 u86 86)⟩,(R u101 (R u65 Z1703 65) 101),Z2639,Z3784⟩,⟨⟨Z687,Z7162,Z687,Z687⟩,(R u37 Z1970 37),(R u121 Z2931 121),(R Z4416 u87 87)⟩,⟨⟨Z898,(R (R Z7253 u10 10) u74 74),Z898,Z898⟩,Z2276,Z3202,Z5029⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6814 u21 21) u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1509,(R (R Z7595 u21 21) u85 85),Z1509,Z1509⟩,(R Z2482 u108 108),Z3563⟩,⟨⟨(R u72 Z401 72),Z7026,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1797,(R u120 Z2684 120),Z3864⟩,⟨⟨Z726,(R (R Z7184 u10 10) u74 74),Z726,Z726⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R u121 Z2975 121),(R Z4532 u96 96)⟩,⟨⟨Z992,(R (R Z7282 u10 10) u74 74),Z992,Z992⟩,Z2336,(R Z3260 u123 123),Z5177⟩⟩,⟨⟨⟨Z88,Z6899,Z88,Z88⟩,⟨(R (R Z1548 u86 86) u96 96),Z7790,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2552,Z3615⟩,⟨⟨Z565,(R (R Z7047 u10 10) u74 74),Z565,Z565⟩,(R u37 Z1879 37),(R (R Z2774 u38 38) u56 56),Z4095⟩,⟨⟨Z773,(R (R Z7204 u10 10) u74 74),Z773,Z773⟩,(R u44 Z2128 44),(R (R Z3103 u108 108) u123 123),Z4596⟩,⟨⟨(R (R Z1170 u21 21) u24 24),Z7405,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,Z2376,(R Z3290 u56 56),(R (R Z5550 u36 36) u87 87)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6919 u21 21) u85 85),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u91 Z1598 91),Z2586,Z3692⟩,⟨⟨Z650,(R (R Z7102 u21 21) u85 85),Z650,Z650⟩,(R u101 Z1902 101),(R u120 Z2837 120),(R Z4288 u84 84)⟩,⟨⟨(R u72 Z808 72),(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),(R u72 Z808 72),(R u72 Z808 72)⟩,(R (R Z2219 u108 108) u123 123),Z3166,Z4724⟩,⟨⟨(R u91 Z1390 91),Z7474,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2415,Z3353,(R Z5787 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1496 u89 89),Z7555,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u44 Z2447 44),Z3475⟩,⟨⟨(R Z324 u8 8),(R (R Z6968 u21 21) u85 85),(R Z324 u8 8),(R Z324 u8 8)⟩,(R (R Z1735 u36 36) u38 38),Z2647,Z3811⟩,⟨⟨Z705,Z7168,Z705,Z705⟩,(R u37 Z1974 37),(R u121 Z2940 121),Z4444⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z7259 u10 10) u74 74),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R u37 Z2296 37),Z3208,(R Z5082 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6843,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1513,(R (R Z7621 u21 21) u85 85),Z1513,Z1513⟩,(R Z2487 u108 108),Z3572⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z7031,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z1814,Z2700,Z3875⟩,⟨⟨Z732,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),Z732,Z732⟩,(R u120 (R u72 Z2056 72) 120),(R u121 Z2979 121),(R Z4551 u96 96)⟩,⟨⟨Z1005,(R (R Z7287 u10 10) u74 74),Z1005,Z1005⟩,(R Z2350 u38 38),Z3265,(R Z5276 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6903 u10 10) u74 74),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1552 u86 86) u96 96),Z7807,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,Z2557,Z3633⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z7051 u10 10) u74 74),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R u101 Z1889 101),(R u120 Z2781 120),(R Z4150 u36 36)⟩,⟨⟨Z780,(R (R Z7209 u10 10) u74 74),Z780,Z780⟩,(R Z2164 u108 108),(R u57 Z3117 57),Z4640⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R (R Z7412 u21 21) u85 85),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2380,(R u120 Z3301 120),(R Z5671 u36 36)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6935,(R Z191 u84 84),(R Z191 u84 84)⟩,(R Z1627 u24 24),Z2590,Z3726⟩,⟨⟨Z668,(R (R Z7106 u21 21) u85 85),Z668,Z668⟩,(R u101 Z1937 101),(R u120 (R u88 Z2889 88) 120),(R Z4312 u84 84)⟩,⟨⟨Z816,(R (R Z7239 u10 10) u74 74),Z816,Z816⟩,(R u44 Z2226 44),Z3178,(R Z4959 u86 86)⟩,⟨⟨(R u27 Z1398 27),Z7484,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2429,Z3375,Z5799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6759 u10 10) u74 74),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1501,Z7564,Z1501,Z1501⟩,Z2451,Z3515⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z7000,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,Z1760,Z2662,Z3830⟩,⟨⟨Z713,(R (R Z7173 u10 10) u74 74),Z713,Z713⟩,(R u101 Z1998 101),(R u57 Z2948 57),(R Z4472 u96 96)⟩,⟨⟨(R Z934 u86 86),(R (R Z7264 u10 10) u74 74),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u101 Z2311 101),Z3225,(R Z5090 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1517,(R (R Z7627 u21 21) u85 85),Z1517,Z1517⟩,(R u121 Z2519 121),Z3587⟩,⟨⟨(R u27 Z531 27),(R (R Z7037 u10 10) u74 74),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1848,(R u101 Z2732 101),Z3886⟩,⟨⟨Z744,(R (R Z7194 u10 10) u74 74),Z744,Z744⟩,(R u121 Z2096 121),(R u44 Z3066 44),(R Z4564 u36 36)⟩,⟨⟨Z1112,(R (R Z7292 u10 10) u74 74),Z1112,Z1112⟩,Z2356,Z3271,(R Z5431 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6908 u10 10) u74 74),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1560 27),Z7817,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2570,Z3641⟩,⟨⟨Z619,(R (R Z7069 u21 21) u85 85),Z619,Z619⟩,(R u101 Z1893 101),Z2806,(R Z4212 u96 96)⟩,⟨⟨Z790,(R (R Z7213 u10 10) u74 74),Z790,Z790⟩,(R Z2168 u74 74),(R u121 Z3138 121),Z4664⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z7418 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2389,(R Z3313 u96 96),(R Z5736 u96 96)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6944,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R Z1631 u24 24),Z2594,Z3745⟩,⟨⟨Z673,Z7136,Z673,Z673⟩,(R u101 Z1941 101),(R u120 (R u88 Z2898 88) 120),(R (R Z4332 u36 36) u86 86)⟩,⟨⟨(R u65 Z859 65),(R (R Z7244 u10 10) u74 74),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u44 Z2233 44),Z3192,(R Z4992 u36 36)⟩,⟨⟨(R u27 Z1403 27),(R (R Z7495 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2433,Z3382,(R (R Z6718 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6763 u10 10) u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1505,(R (R Z7585 u21 21) u85 85),Z1505,Z1505⟩,Z2455,Z3538⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z7022,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,Z1765,(R u120 Z2674 120),Z3854⟩,⟨⟨(R Z720 u74 74),(R (R Z7178 u10 10) u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u57 Z2953 57),(R (R Z4516 u36 36) u96 96)⟩,⟨⟨(R u27 Z945 27),(R (R Z7278 u10 10) u74 74),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z2320 101),Z3245,(R Z5116 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6884 u10 10) u74 74),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1532,Z7756,Z1532,Z1532⟩,Z2537,Z3595⟩,⟨⟨(R u91 Z548 91),(R (R Z7042 u10 10) u74 74),(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1866 u108 108),(R Z2748 u85 85),(R Z4084 u36 36)⟩,⟨⟨Z765,(R (R Z7199 u10 10) u74 74),Z765,Z765⟩,Z2112,(R (R Z3099 u108 108) u123 123),(R Z4584 u36 36)⟩,⟨⟨(R (R Z1117 u21 21) u24 24),(R (R Z7330 u21 21) u85 85),(R (R Z1117 u21 21) u24 24),(R (R Z1117 u21 21) u24 24)⟩,Z2367,Z3280,(R (R Z5472 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6913 u10 10) u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1571 27),Z7846,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2579,Z3663⟩,⟨⟨Z640,Z7090,Z640,Z640⟩,(R u101 Z1897 101),(R Z2827 u56 56),(R (R Z4256 u84 84) u86 86)⟩,⟨⟨(R Z801 u8 8),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u44 Z2175 44),(R u121 Z3149 121),Z4688⟩,⟨⟨(R u91 Z1379 91),(R (R Z7422 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2404,Z3339,(R Z5772 u36 36)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z6955,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3756⟩,⟨⟨Z680,Z7158,Z680,Z680⟩,(R u37 Z1960 37),(R u120 (R u88 Z2904 88) 120),(R (R Z4380 u87 87) u96 96)⟩,⟨⟨Z888,(R (R Z7248 u10 10) u74 74),Z888,Z888⟩,(R u44 Z2242 44),Z3198,(R Z5020 u36 36)⟩,⟨⟨(R u91 Z1430 91),(R (R Z7499 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2437,Z3441,(R (R Z6731 u10 10) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1483,Z7537,Z1483,Z1483⟩,Z2443,Z3465⟩,⟨⟨Z300,(R (R Z6965 u21 21) u85 85),Z300,Z300⟩,(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),Z3789⟩,⟨⟨Z691,Z7164,Z691,Z691⟩,(R u37 Z1971 37),(R u121 Z2932 121),Z4424⟩,⟨⟨Z901,(R (R Z7254 u10 10) u74 74),Z901,Z901⟩,(R u37 Z2278 37),Z3203,Z5033⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6815 u21 21) u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1510,(R (R Z7596 u21 21) u85 85),Z1510,Z1510⟩,(R Z2483 u108 108),Z3564⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z7028,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,Z1799,(R u120 Z2685 120),Z3866⟩,⟨⟨Z727,(R (R Z7185 u10 10) u74 74),Z727,Z727⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u121 Z2976 121),(R Z4536 u96 96)⟩,⟨⟨Z999,(R (R Z7283 u10 10) u74 74),Z999,Z999⟩,Z2339,(R Z3262 u123 123),Z5178⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6900,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1549 u96 96),Z7792,(R Z1549 u96 96),(R Z1549 u96 96)⟩,Z2553,Z3616⟩,⟨⟨(R u44 Z574 44),(R (R Z7048 u10 10) u74 74),(R u44 Z574 44),(R u44 Z574 44)⟩,(R u37 Z1880 37),(R (R Z2776 u38 38) u56 56),Z4096⟩,⟨⟨Z775,(R (R Z7205 u10 10) u74 74),Z775,Z775⟩,(R Z2142 u10 10),(R u57 Z3106 57),Z4612⟩,⟨⟨(R Z1173 u24 24),Z7406,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2377,(R u120 Z3292 120),(R Z5587 u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6929,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,Z1616,Z2587,Z3694⟩,⟨⟨Z656,(R (R Z7103 u21 21) u85 85),Z656,Z656⟩,(R u101 Z1903 101),(R u120 Z2840 120),(R Z4292 u84 84)⟩,⟨⟨Z810,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z810,Z810⟩,(R (R Z2220 u108 108) u123 123),Z3172,Z4728⟩,⟨⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7477,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2418,Z3359,(R Z5788 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6754 u10 10) u74 74),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1498 u85 85) u89 89),Z7558,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u44 Z2448 44),Z3508⟩,⟨⟨(R Z352 u87 87),(R (R Z6969 u21 21) u85 85),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1752,Z2649,Z3816⟩,⟨⟨Z706,Z7170,Z706,Z706⟩,(R u101 Z1995 101),(R u121 Z2942 121),Z4448⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R Z7261 u10 10) u74 74),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,(R u101 Z2304 101),Z3210,(R Z5083 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6870,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1514,(R (R Z7623 u21 21) u85 85),Z1514,Z1514⟩,(R u57 Z2490 57),Z3575⟩,⟨⟨Z512,Z7033,Z512,Z512⟩,Z1815,(R u37 Z2703 37),Z3881⟩,⟨⟨Z733,(R (R Z7191 u10 10) u74 74),Z733,Z733⟩,(R u120 (R u72 Z2057 72) 120),(R u121 Z2980 121),(R Z4552 u96 96)⟩,⟨⟨Z1009,(R (R Z7288 u10 10) u74 74),Z1009,Z1009⟩,(R Z2351 u38 38),Z3267,(R (R Z5375 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1554 27),Z7810,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2558,Z3635⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z7052 u10 10) u74 74),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R u101 Z1890 101),Z2784,(R Z4152 u36 36)⟩,⟨⟨Z781,(R (R Z7210 u10 10) u74 74),Z781,Z781⟩,(R (R Z2165 u74 74) u108 108),(R u121 Z3132 121),Z4644⟩,⟨⟨Z1344,(R (R Z7413 u21 21) u85 85),Z1344,Z1344⟩,Z2381,Z3302,(R (R Z5710 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6940,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R Z1628 u24 24),Z2591,Z3727⟩,⟨⟨Z669,Z7122,Z669,Z669⟩,(R u101 Z1938 101),(R u120 (R u88 Z2892 88) 120),(R Z4320 u86 86)⟩,⟨⟨(R u72 Z818 72),(R (R Z7240 u10 10) u74 74),(R u72 Z818 72),(R u72 Z818 72)⟩,(R u44 Z2227 44),Z3180,(R Z4972 u87 87)⟩,⟨⟨(R u27 Z1399 27),Z7485,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2430,Z3376,Z5820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6760 u10 10) u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1502,(R (R Z7578 u21 21) u85 85),Z1502,Z1502⟩,(R u44 Z2452 44),Z3527⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z7005,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,Z1761,(R (R Z2668 u36 36) u56 56),Z3837⟩,⟨⟨Z717,(R (R Z7174 u10 10) u74 74),Z717,Z717⟩,(R u101 Z1999 101),(R u57 Z2950 57),Z4504⟩,⟨⟨(R (R Z935 u84 84) u86 86),(R (R Z7268 u10 10) u74 74),(R (R Z935 u84 84) u86 86),(R (R Z935 u84 84) u86 86)⟩,(R u101 Z2313 101),Z3231,(R (R Z5091 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1518,(R (R Z7630 u21 21) u85 85),Z1518,Z1518⟩,(R u121 Z2523 121),Z3591⟩,⟨⟨(R u91 Z541 91),(R (R Z7038 u10 10) u74 74),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1854,(R u101 Z2734 101),Z3890⟩,⟨⟨Z747,(R (R Z7196 u10 10) u74 74),Z747,Z747⟩,(R u121 Z2100 121),(R u44 Z3069 44),(R Z4568 u36 36)⟩,⟨⟨Z1113,(R (R Z7294 u21 21) u85 85),Z1113,Z1113⟩,Z2361,Z3274,(R (R Z5432 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6909 u10 10) u74 74),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1564 27),Z7835,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2571,Z3642⟩,⟨⟨Z621,Z7078,Z621,Z621⟩,(R u101 Z1894 101),Z2819,(R Z4216 u36 36)⟩,⟨⟨Z793,(R (R Z7214 u10 10) u74 74),Z793,Z793⟩,(R (R Z2169 u74 74) u108 108),(R u121 Z3142 121),Z4668⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R (R Z7419 u21 21) u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2392,Z3317,(R Z5760 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6945,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R Z1632 u24 24),Z2600,Z3746⟩,⟨⟨Z674,Z7143,Z674,Z674⟩,Z1957,(R u120 (R u88 Z2900 88) 120),(R Z4348 u86 86)⟩,⟨⟨(R u65 Z866 65),(R (R Z7245 u10 10) u74 74),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u44 Z2235 44),Z3193,Z4995⟩,⟨⟨Z1420,(R (R Z7496 u21 21) u85 85),Z1420,Z1420⟩,Z2434,Z3386,Z6723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6802,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1506,(R (R Z7591 u21 21) u85 85),Z1506,Z1506⟩,Z2464,Z3539⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z7023,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,(R Z1786 u36 36),Z2675,Z3859⟩,⟨⟨(R Z723 u74 74),(R (R Z7179 u10 10) u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u57 Z2955 57),(R Z4520 u96 96)⟩,⟨⟨(R u27 Z954 27),(R (R Z7279 u10 10) u74 74),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z2322 101),Z3251,(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6888 u21 21) u85 85),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1533,Z7771,Z1533,Z1533⟩,Z2541,Z3596⟩,⟨⟨(R u91 Z550 91),(R (R Z7043 u10 10) u74 74),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1867,Z2753,Z4088⟩,⟨⟨Z768,(R (R Z7200 u10 10) u74 74),Z768,Z768⟩,Z2117,(R Z3100 u123 123),(R Z4586 u36 36)⟩,⟨⟨Z1167,(R (R Z7331 u21 21) u85 85),Z1167,Z1167⟩,Z2368,Z3283,(R Z5529 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6914 u10 10) u74 74),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1572 27),Z7848,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2581,Z3689⟩,⟨⟨Z643,(R (R Z7097 u21 21) u85 85),Z643,Z643⟩,(R u101 Z1898 101),(R Z2829 u56 56),(R Z4264 u84 84)⟩,⟨⟨(R Z802 u8 8),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R Z802 u8 8),(R Z802 u8 8)⟩,Z2207,(R u121 Z3150 121),Z4692⟩,⟨⟨(R u91 Z1380 91),Z7448,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2406,Z3341,(R Z5773 u36 36)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6956,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u37 (R u1 Z1678 1) 37),Z2623,Z3757⟩,⟨⟨Z681,Z7159,Z681,Z681⟩,(R u37 Z1961 37),(R u120 (R u88 Z2905 88) 120),(R (R Z4384 u36 36) u87 87)⟩,⟨⟨Z890,(R (R Z7249 u10 10) u74 74),Z890,Z890⟩,(R u44 (R Z2245 u36 36) 44),Z3199,Z5021⟩,⟨⟨Z1447,(R (R Z7500 u21 21) u85 85),Z1447,Z1447⟩,Z2439,Z3443,(R (R Z6735 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6747,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7552,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2444,Z3470⟩,⟨⟨(R Z322 u8 8),(R (R Z6966 u21 21) u85 85),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1712,(R Z2642 u123 123),Z3792⟩,⟨⟨(R Z694 u10 10),Z7165,(R Z694 u10 10),(R Z694 u10 10)⟩,(R u37 Z1972 37),(R u121 Z2933 121),(R Z4428 u96 96)⟩,⟨⟨Z918,(R (R Z7255 u10 10) u74 74),Z918,Z918⟩,(R u37 Z2285 37),Z3204,Z5037⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1511,(R (R Z7604 u21 21) u85 85),Z1511,Z1511⟩,Z2485,Z3566⟩,⟨⟨(R u65 Z443 65),Z7029,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1812,(R u120 Z2690 120),Z3868⟩,⟨⟨Z728,(R (R Z7186 u10 10) u74 74),Z728,Z728⟩,(R u72 Z2046 72),(R u121 Z2977 121),(R Z4544 u96 96)⟩,⟨⟨Z1003,(R (R Z7284 u10 10) u74 74),Z1003,Z1003⟩,Z2345,(R Z3263 u123 123),Z5180⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6901 u10 10) u74 74),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1550 u86 86) u96 96),Z7794,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,Z2554,Z3619⟩,⟨⟨(R u44 Z583 44),(R (R Z7049 u10 10) u74 74),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u37 Z1885 37),(R (R Z2777 u38 38) u56 56),Z4112⟩,⟨⟨Z777,(R (R Z7206 u10 10) u74 74),Z777,Z777⟩,Z2148,(R u57 Z3111 57),Z4616⟩,⟨⟨Z1307,Z7409,Z1307,Z1307⟩,Z2378,(R u120 Z3295 120),(R Z5610 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6930,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1622,Z2588,Z3696⟩,⟨⟨Z657,(R (R Z7104 u21 21) u85 85),Z657,Z657⟩,(R u101 Z1904 101),Z2843,(R Z4304 u84 84)⟩,⟨⟨(R u72 Z812 72),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u72 Z812 72),(R u72 Z812 72)⟩,(R Z2222 u123 123),Z3174,Z4732⟩,⟨⟨Z1394,Z7478,Z1394,Z1394⟩,Z2421,Z3372,Z5789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6756 u10 10) u74 74),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1499 u85 85) u89 89),Z7559,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2449,Z3509⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z6970 u21 21) u85 85),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,Z1753,Z2651,Z3823⟩,⟨⟨Z707,Z7171,Z707,Z707⟩,(R u101 Z1996 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4460⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z7262 u10 10) u74 74),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R u101 Z2307 101),Z3211,(R Z5085 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6872,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1515,(R (R Z7624 u21 21) u85 85),Z1515,Z1515⟩,(R u57 Z2499 57),Z3577⟩,⟨⟨(R u27 Z518 27),Z7034,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1817,(R u37 Z2714 37),Z3882⟩,⟨⟨Z739,(R (R Z7192 u10 10) u74 74),Z739,Z739⟩,(R u57 Z2070 57),(R u121 Z2981 121),(R Z4556 u36 36)⟩,⟨⟨(R Z1011 u24 24),(R (R Z7290 u10 10) u74 74),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R Z2353 u38 38),Z3268,(R (R Z5381 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6906 u10 10) u74 74),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1558 27),Z7811,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2560,Z3637⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z7055 u21 21) u85 85),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R u101 Z1891 101),(R u120 Z2790 120),Z4180⟩,⟨⟨Z787,(R (R Z7211 u10 10) u74 74),Z787,Z787⟩,(R (R Z2166 u74 74) u108 108),(R u121 Z3136 121),Z4652⟩,⟨⟨Z1351,(R (R Z7414 u21 21) u85 85),Z1351,Z1351⟩,Z2382,(R u120 Z3304 120),(R (R Z5714 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6941,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1629,Z2592,Z3742⟩,⟨⟨Z670,Z7124,Z670,Z670⟩,(R u101 Z1939 101),(R u120 (R u88 Z2894 88) 120),(R Z4324 u86 86)⟩,⟨⟨(R u72 Z821 72),(R (R Z7242 u10 10) u74 74),(R u72 Z821 72),(R u72 Z821 72)⟩,(R u44 Z2229 44),Z3181,(R Z4974 u87 87)⟩,⟨⟨(R u27 Z1401 27),Z7488,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2431,Z3378,Z5851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6761 u10 10) u74 74),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1503,(R (R Z7582 u21 21) u85 85),Z1503,Z1503⟩,(R u44 Z2453 44),Z3530⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z7006,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,Z1762,(R (R Z2672 u36 36) u56 56),Z3839⟩,⟨⟨(R Z718 u74 74),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R Z718 u74 74),(R Z718 u74 74)⟩,(R u101 Z2000 101),(R u57 Z2951 57),Z4508⟩,⟨⟨Z936,(R (R Z7270 u10 10) u74 74),Z936,Z936⟩,(R u101 Z2316 101),(R Z3234 u59 59),(R Z5108 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1519,Z7703,Z1519,Z1519⟩,(R u121 Z2525 121),Z3593⟩,⟨⟨(R u91 Z544 91),(R (R Z7039 u10 10) u74 74),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1860,(R u101 Z2738 101),Z3891⟩,⟨⟨Z753,(R (R Z7197 u10 10) u74 74),Z753,Z753⟩,(R u121 Z2102 121),(R u44 Z3072 44),(R Z4572 u36 36)⟩,⟨⟨Z1114,(R (R Z7323 u21 21) u85 85),Z1114,Z1114⟩,Z2362,Z3276,(R (R Z5443 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6911 u10 10) u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1565 27),Z7836,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2573,Z3645⟩,⟨⟨Z622,(R (R Z7082 u21 21) u85 85),Z622,Z622⟩,(R u101 Z1895 101),Z2821,Z4244⟩,⟨⟨Z796,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z796,Z796⟩,Z2170,(R u121 Z3143 121),Z4672⟩,⟨⟨(R u27 Z1363 27),(R (R Z7420 u21 21) u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2394,Z3322,(R Z5767 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6946 u21 21) u85 85),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u37 (R u1 Z1666 1) 37),Z2604,Z3749⟩,⟨⟨Z675,Z7144,Z675,Z675⟩,Z1958,(R u120 (R u88 Z2901 88) 120),(R Z4360 u86 86)⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z7246 u10 10) u74 74),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u44 Z2236 44),Z3194,(R Z5014 u36 36)⟩,⟨⟨(R u91 Z1423 91),(R (R Z7497 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2435,Z3390,Z6729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6808 u21 21) u85 85),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1507,(R (R Z7593 u21 21) u85 85),Z1507,Z1507⟩,Z2465,Z3540⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z7024,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,(R Z1787 u36 36),(R u120 Z2678 120),Z3860⟩,⟨⟨Z724,(R (R Z7182 u10 10) u74 74),Z724,Z724⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u121 Z2973 121),(R Z4524 u96 96)⟩,⟨⟨(R u91 Z977 91),(R (R Z7280 u10 10) u74 74),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2325,(R Z3258 u123 123),(R Z5156 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6895,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1545,Z7774,Z1545,Z1545⟩,Z2544,Z3613⟩,⟨⟨(R u91 Z554 91),(R (R Z7044 u10 10) u74 74),(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1869 u108 108),Z2762,Z4092⟩,⟨⟨Z770,(R (R Z7201 u10 10) u74 74),Z770,Z770⟩,(R u44 Z2119 44),(R (R Z3101 u108 108) u123 123),(R Z4588 u36 36)⟩,⟨⟨Z1168,(R (R Z7398 u21 21) u85 85),Z1168,Z1168⟩,Z2371,(R Z3285 u56 56),(R (R Z5544 u36 36) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z6915 u10 10) u74 74),Z141,Z141⟩,⟨(R u91 Z1591 91),Z7850,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2583,Z3690⟩,⟨⟨Z645,(R (R Z7099 u21 21) u85 85),Z645,Z645⟩,(R u101 Z1899 101),(R u120 Z2833 120),(R (R Z4272 u84 84) u96 96)⟩,⟨⟨(R Z803 u8 8),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R Z803 u8 8),(R Z803 u8 8)⟩,Z2214,Z3155,Z4700⟩,⟨⟨(R u91 Z1381 91),Z7452,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2407,Z3351,(R Z5778 u36 36)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6958,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u101 (R u65 Z1692 65) 101),Z2626,Z3763⟩,⟨⟨Z685,Z7160,Z685,Z685⟩,(R u37 Z1962 37),(R u120 Z2906 120),(R Z4400 u87 87)⟩,⟨⟨Z894,(R (R Z7251 u10 10) u74 74),Z894,Z894⟩,(R u44 (R Z2248 u36 36) 44),Z3200,Z5022⟩,⟨⟨(R (R Z1469 u21 21) u25 25),Z7513,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u44 Z2440 44),Z3456,Z6742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16970 ok16970)
