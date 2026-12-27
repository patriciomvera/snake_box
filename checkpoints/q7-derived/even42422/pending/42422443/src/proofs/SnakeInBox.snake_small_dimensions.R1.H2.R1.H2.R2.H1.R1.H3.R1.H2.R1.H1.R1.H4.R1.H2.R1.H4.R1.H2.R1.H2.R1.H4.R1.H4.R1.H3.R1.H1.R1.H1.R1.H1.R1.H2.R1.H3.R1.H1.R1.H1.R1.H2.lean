import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 9150593950447406153752) (lf 3154452519) (lf 3154452519)) (node (lf 14966972559) (lf 1212436) (lf 14966972559) (lf 14966972559)) (lf 69826572574823)) (node (node (lf 9740205152082650513412) (lf 1116999920575774750) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11363716797751741415444) (lf 8265042151815214858270) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16846119067) (lf 127558113624156) (lf 16846119067) (lf 16846119067)) (lf 16712106216)) (node (node (lf 5838675991) (lf 900825487919087680) (lf 5838675991) (lf 5838675991)) (node (lf 95509714830349899919622172) (lf 9150666020136072118318) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8634112179769926238370) (lf 8389599329)) (node (node (lf 846763051944411276) (lf 1135033563021803622) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940559313576148996) (lf 9372063014101892137072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 57731139051561) (lf 3424567))) (node (node (node (lf 1204359) (lf 900827138058944536) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378440712) (lf 6346436651858344083484) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430134419) (lf 90170288537626) (lf 14430134419) (lf 14430134419)) (lf 140203773452463)) (node (node (lf 774704907278172292) (lf 1144021519011135528) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1368215) (lf 8855337967672552390696) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 122059079008326) (lf 139103322218653) (lf 139103322218653)) (lf 17114816699)) (node (node (lf 84122774184073) (lf 1135012668542779456) (lf 84122774184073) (lf 84122774184073)) (node (lf 139101174472877) (lf 9371846814931498893376) (lf 139101174472877) (lf 139101174472877)) (lf 125909316706469) (lf 3211529)) (node (node (lf 122606218043535) (lf 6420169582758764707864) (lf 122606218043535) (lf 122606218043535)) (node (lf 7896134315035445444742) (lf 122054918258696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132506789388457) (lf 3342663))) (node (node (node (lf 2483134469) (lf 878300893853155356) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966965370914) (lf 8264979100320919928860) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 990909030104334484) (lf 127553684439066) (lf 990909030104334484) (lf 990909030104334484)) (lf 16175177961)) (node (node (lf 5570207763) (lf 954870335063883822) (lf 5570207763) (lf 5570207763)) (node (lf 12953526441) (lf 7895990184446622285868) (lf 12953526441) (lf 12953526441)) (lf 123710025195679) (lf 139104664527069)) (node (node (lf 8043492070650799079562) (lf 1008922877850550356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 9150593976835685220424) (lf 4228243487) (lf 4228243487)) (lf 9003074085041038983332) (lf 3522835)) (node (node (lf 6510092317) (lf 8486258962213521129496) (lf 6510092317) (lf 6510092317)) (node (lf 15638012101) (lf 8559982881516640485388) (lf 15638012101) (lf 15638012101)) (lf 893035) (lf 3277149))) (node (node (node (lf 1006706695) (lf 1135014318951071772) (lf 1006706695) (lf 1006706695)) (node (lf 129754989961356) (lf 9150611967044938924060) (lf 129754989961356) (lf 129754989961356)) (node (lf 999917328870719638) (lf 127554355527716) (lf 999917328870719638) (lf 999917328870719638)) (lf 8389566517)) (node (node (lf 117108257235091) (lf 1026927929504596020) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 9371846803936382615596) (lf 1548349) (lf 1548349)) (lf 9371950412022486253726) (lf 140204511707358)) (node (node (lf 6241361941) (lf 1035951072684589152) (lf 6241361941) (lf 6241361941)) (node (lf 106115624304824) (lf 9298239993616737894484) (lf 106115624304824) (lf 106115624304824)) (lf 1908841) (lf 3309861)) (node (node (lf 55528894341157) (lf 9150368770466037219352) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925259) (lf 8560280119092047478796) (lf 1925259) (lf 1925259)) (lf 13429788191944845590572) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 8855464059666025971736) (lf 11745435815) (lf 11745435815)) (node (lf 1974479) (lf 130851816718356) (lf 1974479) (lf 1974479)) (lf 69826438291503)) (node (node (lf 13490135177) (lf 878296496611885096) (lf 13490135177) (lf 13490135177)) (node (lf 101716973625493) (lf 8264916056523206393896) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718556701) (lf 129757271130206) (lf 68725718556701) (lf 68725718556701)) (lf 16712007864)) (node (node (lf 10268893319) (lf 963875882702389312) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187757) (lf 8855446060660679245876) (lf 106115557187757) (lf 106115557187757)) (lf 59930430971973) (lf 8389402689)) (node (node (lf 990895282651824268) (lf 1135039060579942512) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026937276696404162) (lf 76974940848136) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 66527500509225) (lf 3309885))) (node (node (node (lf 1335435) (lf 1026927927625547800) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 7822176177757792567324) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132995625029) (lf 1261594) (lf 51132995625029) (lf 51132995625029)) (lf 8855513644349823500462)) (node (node (lf 1216014783430647814) (lf 878307491996762156) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825639465) (lf 9150593959243499175976) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520860) (lf 122060555403356) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2072701)) (node (node (lf 101165338640532) (lf 954873085252239432) (lf 101165338640532) (lf 101165338640532)) (node (lf 139100905971869) (lf 8855446067257749012544) (lf 139100905971869) (lf 139100905971869)) (lf 134705812644037) (lf 3195149)) (node (node (lf 999903581552459926) (lf 8412417942723020161048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 5682236762817187397644) (lf 1646665) (lf 1646665)) (lf 136905372803273) (lf 3195211))) (node (node (node (lf 4630814725) (lf 900805696709787676) (lf 4630814725) (lf 4630814725)) (node (lf 7315234853) (lf 9150449837458353291292) (lf 7315234853) (lf 7315234853)) (node (lf 1098999269653250196) (lf 1343524) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2007267)) (node (node (lf 14161191059) (lf 1035935128356700206) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 9297969755648862617644) (lf 16711622825) (lf 16711622825)) (lf 123710025097375) (lf 1139548161054703836)) (node (node (lf 1286173) (lf 1117009268907638868) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 8855464086054305038408) (lf 12953575583) (lf 12953575583)) (lf 13208337187768711561254) (lf 3277077)) (node (node (lf 1297089473536049180) (lf 6420241640352802766872) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1044945627757707400) (lf 122055186694156) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726115) (lf 3318163))) (node (node (node (lf 9597689991) (lf 783713205909569566) (lf 9597689991) (lf 9597689991)) (node (lf 7449468943) (lf 9372026939125384740892) (lf 7449468943) (lf 7449468943)) (node (lf 8255152219) (lf 1605700) (lf 8255152219) (lf 8255152219)) (lf 16980582645)) (node (node (lf 117108257235077) (lf 1135014320561684532) (lf 117108257235077) (lf 117108257235077)) (node (lf 68723839311931) (lf 9150593961442522431532) (lf 68723839311931) (lf 68723839311931)) (lf 794719) (lf 1148555359906676926)) (node (node (lf 51129237020685) (lf 1117015865977405536) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953567416) (lf 9150612004428334268512) (lf 12953567416) (lf 12953567416)) (lf 57731273498665) (lf 3457321)) (node (node (lf 99517413499043) (lf 9150422813661565763608) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302181903) (lf 1163278) (lf 5302181903) (lf 5302181903)) (lf 139104127639781) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 711652313336627224) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 9150666008041444212760) (lf 15503581351) (lf 15503581351)) (node (lf 1974497) (lf 8117459186528457113620) (lf 1974497) (lf 1974497)) (lf 132507192090799)) (node (node (lf 1171595) (lf 900827139132686376) (lf 1171595) (lf 1171595)) (node (lf 1098979476296204436) (lf 8264979106917989695528) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12839492374438441811996) (lf 107764756545596) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8389615675)) (node (node (lf 10671546503) (lf 1026926277485690944) (lf 10671546503) (lf 10671546503)) (node (lf 103916399665309) (lf 9371846811632964010042) (lf 103916399665309) (lf 103916399665309)) (lf 59930162274341) (lf 7584096321)) (node (node (lf 6375596059) (lf 1135043458626453624) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 8559955857719852957704) (lf 1630279) (lf 1630279)) (lf 128108608659625) (lf 3195205))) (node (node (node (lf 1597603) (lf 1116999920173121560) (lf 1597603) (lf 1597603)) (node (lf 1044928033423917192) (lf 9150341751067296202780) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510330785989) (lf 103364428267546) (lf 121510330785989) (lf 121510330785989)) (lf 1974385)) (node (node (lf 13892837519) (lf 1008913530458210348) (lf 13892837519) (lf 13892837519)) (node (lf 4362543129) (lf 8855464068462118993960) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 129757271130206) (lf 69825498701911) (lf 69825498701911)) (lf 8389501021)) (node (node (lf 10404224882845128286226) (lf 1026930679290298440) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9298023808194401697948) (lf 9150666030031676768320) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 134706081079461) (lf 3326221)) (node (node (lf 2080612377) (lf 6862900447727854010392) (lf 2080612377) (lf 2080612377)) (node (lf 57729259970569) (lf 8117234002149041668108) (lf 57729259970569) (lf 57729259970569)) (lf 9150666052579048063176) (lf 3391829))) (node (node (node (lf 10000375941) (lf 1008892087766876188) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 9150485866255372320796) (lf 59926403915789) (lf 59926403915789)) (node (lf 1540282755446259734) (lf 130852890460196) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 1859795)) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 4094124059) (lf 8855301941074556616748) (lf 4094124059) (lf 4094124059)) (lf 140202699612319) (lf 9335178535360133824700)) (node (node (lf 6241361947) (lf 1008923977362178134) (lf 6241361947) (lf 6241361947)) (node (lf 17114325179) (lf 9150620998433449492552) (lf 17114325179) (lf 17114325179)) (lf 128108608413863) (lf 3162395)) (node (node (lf 811043) (lf 8264916047727113371672) (lf 811043) (lf 811043)) (node (lf 1695939) (lf 8560136003903971360780) (lf 1695939) (lf 1695939)) (lf 1126030764565946594) (lf 3391845))) (node (node (node (lf 13355835527) (lf 900827138461597726) (lf 13355835527) (lf 13355835527)) (node (lf 130854635823270) (lf 7379454321087469649950) (lf 130854635823270) (lf 130854635823270)) (node (lf 14967087323) (lf 120959567364166) (lf 14967087323) (lf 14967087323)) (lf 16980549861)) (node (node (lf 6641530511650192507012) (lf 954870335869190202) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33539064438813) (lf 9372026947921477763116) (lf 33539064438813) (lf 33539064438813)) (lf 6913040483) (lf 8523849793)) (node (node (lf 121506572230805) (lf 1144037463741677664) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 9298276029010826690656) (lf 680003) (lf 680003)) (lf 66527500755017) (lf 3309867)) (node (node (lf 125906229502117) (lf 9298023787849274884120) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695943) (lf 7305604288900155785236) (lf 1695943) (lf 1695943)) (lf 139104396091565) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 878300893584719896) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 9372080980121890029592) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430150867) (lf 129752305074196) (lf 14430150867) (lf 14430150867)) (lf 140203907735727)) (node (node (lf 147337511018500) (lf 1026927928699289640) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515687) (lf 9371810772940340330536) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 122058944790596) (lf 121510733455517) (lf 121510733455517)) (lf 16980599003)) (node (node (lf 1677910025) (lf 1080969473014235200) (lf 1677910025) (lf 1677910025)) (node (lf 139100906021021) (lf 8265042170506912530496) (lf 139100906021021) (lf 139100906021021)) (lf 128108474425541) (lf 3318163)) (node (node (lf 87421577519247) (lf 1144052856904466556) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217821732469624815622) (lf 1114120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136904835915977) (lf 3342661))) (node (node (node (lf 1409359877) (lf 1144021517937393688) (lf 1409359877) (lf 1409359877)) (node (lf 1342104577880981538) (lf 7379472334386467536924) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 121510330671253) (lf 108861986488346) (lf 121510330671253) (lf 121510330671253)) (lf 7584194665)) (node (node (lf 1155209) (lf 1135014320024813612) (lf 1155209) (lf 1155209)) (node (lf 12953526453) (lf 9150666016837537234984) (lf 12953526453) (lf 12953526453)) (lf 105784551419033653416149022) (lf 114852565098911132447113276)) (node (node (lf 102815008792731) (lf 1135017070347386952) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592315) (lf 9372062987713613070400) (lf 4362592315) (lf 4362592315)) (lf 9003074085041039229092) (lf 3260687)) (node (node (lf 6509813785) (lf 6346436649659320827928) (lf 6509813785) (lf 6509813785)) (node (lf 110514274869385) (lf 84671790792716) (lf 110514274869385) (lf 110514274869385)) (lf 9150666052579047833768) (lf 3473751))) (node (node (node (lf 13221666949) (lf 1080949681804935196) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 9298167905236374257692) (lf 130303739076749) (lf 130303739076749)) (node (lf 122060220809414) (lf 108862657576996) (lf 122060220809414) (lf 122060220809414)) (lf 8121131093)) (node (node (lf 46732801187861) (lf 954870335466537012) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466222637210) (lf 8265042159511796252716) (lf 104466222637210) (lf 104466222637210)) (lf 8265145767599913156766) (lf 69826438225983)) (node (node (lf 51129237069837) (lf 1135024766928781398) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 9372026963314640552008) (lf 1581121) (lf 1581121)) (lf 1071984270166999206) (lf 3326235)) (node (node (lf 1351717) (lf 9297933715856727310360) (lf 1351717) (lf 1351717)) (node (lf 1794243) (lf 8117459182130410602508) (lf 1794243) (lf 1794243)) (lf 68726792429613) (lf 3457383))) (node (node (node (lf 1122313) (lf 1026927928028200990) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 1818718) (lf 14967070931) (lf 14967070931)) (lf 16443547829)) (node (node (lf 7822230220957683957892) (lf 1035935129162006586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738221912093) (lf 9371846805035894243374) (lf 35738221912093) (lf 35738221912093)) (lf 15369789603) (lf 8523751521)) (node (node (lf 103914386137229) (lf 1135032463510175844) (lf 103914386137229) (lf 103914386137229)) (node (lf 1859779) (lf 9150621013826612281444) (lf 1859779) (lf 1859779)) (lf 62129454227529) (lf 3473717)) (node (node (lf 8412526037914533249156) (lf 9298059816646293913624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966972615) (lf 8559982885914686996500) (lf 14966972615) (lf 14966972615)) (lf 1135039063399415980) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 9298167903037351002136) (lf 6912548903) (lf 6912548903)) (node (lf 16040714383) (lf 120956211920916) (lf 16040714383) (lf 16040714383)) (lf 62129856897071)) (node (node (lf 9740205152083657170950) (lf 1134993976845107230) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11363716799950764670996) (lf 9371846796239801221150) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9224371956933029675162) (lf 129757136912476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 136905574121656)) (node (node (lf 5838725143) (lf 900827140743299136) (lf 5838725143) (lf 5838725143)) (node (lf 95509714816837451367415836) (lf 7084387492795500675124) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1876069) (lf 8389599297)) (node (node (lf 990878240020267148) (lf 1117024658312331376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 9372081028500401651824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66528037642313) (lf 3506487))) (node (node (node (lf 1335431) (lf 954870333587488792) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 6420223628153316507676) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 7305649328194964455450) (lf 14698569875) (lf 14698569875)) (lf 140203773255855)) (node (node (lf 1171471) (lf 878300894926897196) (lf 1171471) (lf 1171471)) (node (lf 104465954029718) (lf 9150485872852442087464) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103053717661) (lf 127556637229126) (lf 139103053717661) (lf 139103053717661)) (lf 16846250171)) (node (node (lf 101715094446217) (lf 1135014321366990912) (lf 101715094446217) (lf 101715094446217)) (node (lf 139101174472861) (lf 8855392024062220468288) (lf 139101174472861) (lf 139101174472861)) (lf 134706081112293) (lf 3227913)) (node (node (lf 122608365592719) (lf 6862891440528599253016) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486430125394151096454) (lf 127552476479496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835899593) (lf 3408201))) (node (node (node (lf 4630618117) (lf 878304192388087836) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 129752707727386) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 132507124990184)) (node (node (lf 10109185061857406386195) (lf 1008901983371526190) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 12953526425) (lf 8264925065921484406828) (lf 12953526425) (lf 12953526425)) (lf 140202833862871) (lf 139104664527037)) (node (node (lf 8043618172539944263818) (lf 1026937276360065108) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 9298167929425630068808) (lf 8523341855) (lf 8523341855)) (lf 1892455) (lf 3178773)) (node (node (lf 6510092313) (lf 8855193843688383250456) (lf 6510092313) (lf 6510092313)) (node (lf 13490495625) (lf 90169349013516) (lf 13490495625) (lf 13490495625)) (lf 8255299691) (lf 3293533))) (node (node (node (lf 4764803079) (lf 1144000076588236828) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9150620974244193681436) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 129753378816036) (lf 1794139) (lf 1794139)) (lf 7852564565)) (node (node (lf 117108525670547) (lf 1035935128759353396) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026805) (lf 8265105209906579554348) (lf 35738222026805) (lf 35738222026805)) (lf 1843297) (lf 140204511707326)) (node (node (lf 4093878285) (lf 1080987065200279648) (lf 4093878285) (lf 4093878285)) (node (lf 106115624304824) (lf 9372026969911710318676) (lf 106115624304824) (lf 106115624304824)) (lf 62129454243941) (lf 3326245)) (node (node (lf 88255274378863047984037892) (lf 8264952076524132401176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173398139018) (lf 5682263785514463297550) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 132507057873125) (lf 3309933)))) (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 9150611964845915668504) (lf 11342766215) (lf 11342766215)) (node (lf 16175079625) (lf 8117414150532183326740) (lf 16175079625) (lf 16175079625)) (lf 110620845065368920025317422)) (node (node (lf 13490266249) (lf 878300894658461736) (lf 13490266249) (lf 13490266249)) (node (lf 103915996881045) (lf 9150359772062875484200) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492374438441861204) (lf 130856782774366) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056315)) (node (node (lf 14429659287) (lf 963877535526600768) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187741) (lf 9150593965840568942644) (lf 106115557187741) (lf 106115557187741)) (lf 59930430971941) (lf 8121098337)) (node (node (lf 1302559) (lf 1144046256076603504) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 7305577260705321746440) (lf 954873085387358340) (lf 954873085387358340)) (lf 132506789404901) (lf 3350935))) (node (node (node (lf 1597579) (lf 1080947482781679640) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 8412471988117571960860) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327672045637) (lf 120956614574106) (lf 64327672045637) (lf 64327672045637)) (lf 9372026984762365821102)) (node (node (lf 1216014783430770703) (lf 900827139401121836) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 9298167911833444024360) (lf 3825639449) (lf 3825639449)) (node (lf 1135028616763703452) (lf 127558113624156) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8389615725)) (node (node (lf 101165338640520) (lf 963880284506996808) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100905906333) (lf 9150593972437638709312) (lf 139100905906333) (lf 139100905906333)) (lf 134705812644005) (lf 3244301)) (node (node (lf 999903581552459918) (lf 8855139800492854706200) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 81373255860236) (lf 57729259987013) (lf 57729259987013)) (lf 136905372803241) (lf 3260747))) (node (node (node (lf 10000343173) (lf 954848892238331932) (lf 10000343173) (lf 10000343173)) (node (lf 4094009357) (lf 9371810766343270563868) (lf 4094009357) (lf 4094009357)) (node (lf 1761367) (lf 120957285662756) (lf 1761367) (lf 1761367)) (lf 2007251)) (node (node (lf 10403111059) (lf 1080971124630487086) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 7084387488397454164012) (lf 16711622809) (lf 16711622809)) (lf 140202833862815) (lf 1139548161054703804)) (node (node (lf 1946378261) (lf 1135023667417153620) (lf 1946378261) (lf 1946378261)) (node (lf 17114341567) (lf 9150611991234194735176) (lf 17114341567) (lf 17114341567)) (lf 131407277777123) (lf 3326229)) (node (node (lf 1297089473536032792) (lf 7084324427007554584600) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 745551) (lf 127552744914956) (lf 745551) (lf 745551)) (lf 16846266603) (lf 3342687))) (node (node (node (lf 13355786375) (lf 878300893987373086) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 9298275991627431346204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241869851) (lf 120959433146436) (lf 6241869851) (lf 6241869851)) (lf 16712114405)) (node (node (lf 117110136316053) (lf 1144021519816441908) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064504365) (lf 9371954890327439704108) (lf 33539064504365) (lf 33539064504365)) (lf 794717) (lf 8523849849)) (node (node (lf 51131384569869) (lf 1135030260728823904) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953551032) (lf 9150666047623862812768) (lf 12953551032) (lf 12953551032)) (lf 66528037642343) (lf 3522857)) (node (node (lf 125905692598437) (lf 7379562404179991855128) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449862223) (lf 122055320911886) (lf 7449862223) (lf 7449862223)) (lf 139104127639725) (lf 3482023)))) (node (node (node (node (lf 9518817198302440767492) (lf 878294296514854936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515783) (lf 9298239960631389061144) (lf 15503515783) (lf 15503515783)) (node (lf 131956429406408) (lf 8560181044298291658772) (lf 131956429406408) (lf 131956429406408)) (lf 140203907735783)) (node (node (lf 1269899) (lf 954870334661230632) (lf 1269899) (lf 1269899)) (node (lf 1098981675319459988) (lf 8265006128515753967656) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709890978005) (lf 129754989428796) (lf 123709890978005) (lf 123709890978005)) (lf 8255266875)) (node (node (lf 14429708439) (lf 1026927930309902400) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021045) (lf 8486511182484352008250) (lf 139100906021045) (lf 139100906021045)) (lf 64328208785445) (lf 3162371)) (node (node (lf 2080563215) (lf 1144050654123114616) (lf 2080563215) (lf 2080563215)) (node (lf 56630687899719) (lf 84671522357256) (lf 56630687899719) (lf 56630687899719)) (lf 136905372803303) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 1134990678310223896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 6641602571436743295004) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785941) (lf 8560136011600552755226) (lf 121510330785941) (lf 121510330785941)) (lf 62129856946281)) (node (node (lf 7600842271574514024582) (lf 1026927928967725100) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825541145) (lf 9150611973642008690728) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 129757942218856) (lf 53332690001951) (lf 53332690001951)) (lf 8389500989)) (node (node (lf 10404368998033204142098) (lf 1035937878545055816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9298023808194401632412) (lf 9298239982621621616704) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 130307497435301) (lf 3162383)) (node (node (lf 4362330141) (lf 7084261376612771282968) (lf 4362330141) (lf 4362330141)) (node (lf 1477237857281687560) (lf 8191020978444014092300) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 9150666052579048063144) (lf 3490133))) (node (node (node (lf 11074117765) (lf 1008913529384468508) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 9371846795140289593372) (lf 59927477723149) (lf 59927477723149)) (node (lf 122609976631495) (lf 7305757420083579682852) (lf 122609976631495) (lf 122609976631495)) (lf 137455329886418)) (node (node (lf 29139004497941) (lf 878304193998700596) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751533025091610) (lf 9150449846254446313516) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 140202699579551) (lf 1139544861982818492)) (node (node (lf 15944730714125) (lf 1026938375871692886) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 9371981927318366765128) (lf 12819226783) (lf 12819226783)) (lf 131407143526599) (lf 3195163)) (node (node (lf 11208532131) (lf 8486276976612030644248) (lf 11208532131) (lf 11208532131)) (node (lf 1794255) (lf 107761535320076) (lf 1794255) (lf 1794255)) (lf 1941613) (lf 3457381))) (node (node (node (lf 13355901063) (lf 954870333990141982) (lf 13355901063) (lf 13355901063)) (node (lf 130853629116558) (lf 6420241643651337650206) (lf 130853629116558) (lf 130853629116558)) (node (lf 14832853203) (lf 127556637229126) (lf 14832853203) (lf 14832853203)) (lf 16980549845)) (node (node (lf 7822122132367603810436) (lf 1008908580441292858) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738221977645) (lf 9298276000423524368428) (lf 35738221977645) (lf 35738221977645)) (lf 7181475939) (lf 8523817073)) (node (node (lf 103914386186381) (lf 1035953271707844708) (lf 103914386186381) (lf 103914386186381)) (node (lf 1614019) (lf 9372063005305799114848) (lf 1614019) (lf 1614019)) (lf 66527500754985) (lf 3440943)) (node (node (lf 6641602578041397330052) (lf 9371810764144247308312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1827023) (lf 84672327663636) (lf 1827023) (lf 1827023)) (lf 139104127590573) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 878304192119652376) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 6862900449926877265948) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698586323) (lf 130851816718356) (lf 14698586323) (lf 14698586323)) (lf 140203773485287)) (node (node (lf 147337511141389) (lf 1080971124227833896) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515671) (lf 8265042157312772997160) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 127556503011396) (lf 139103053766813) (lf 139103053766813)) (lf 16980598971)) (node (node (lf 1677893641) (lf 1080971125838446656) (lf 1677893641) (lf 1677893641)) (node (lf 106115557138605) (lf 8855337980866691924032) (lf 106115557138605) (lf 106115557138605)) (lf 128108474425509) (lf 3416479)) (node (node (lf 105014032031887) (lf 5829873772398985314328) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023060679) (lf 120955406614536) (lf 127008023060679) (lf 127008023060679)) (lf 136904835915945) (lf 3162439))) (node (node (node (lf 2483101701) (lf 711654512359882780) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966160048162) (lf 6862999529118679597084) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 134705007206549) (lf 8117459189826991996954) (lf 134705007206549) (lf 134705007206549)) (lf 132507192107241)) (node (node (lf 9530605704) (lf 864786795295408174) (lf 9530605704) (lf 9530605704)) (node (lf 12416622761) (lf 9298275998224501112872) (lf 12416622761) (lf 12416622761)) (lf 105785658228184424664121374) (lf 139105067180253)) (node (node (lf 120407194837147) (lf 1144024269602144328) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592303) (lf 9372081002112122585152) (lf 4362592303) (lf 4362592303)) (lf 8707908163813707907236) (lf 3293455)) (node (node (lf 6510092319) (lf 7379454317788934766616) (lf 6510092319) (lf 6510092319)) (node (lf 15638012103) (lf 7305604284502109274124) (lf 15638012103) (lf 15638012103)) (lf 9150666052578913616040) (lf 3490135))) (node (node (node (lf 13221798021) (lf 1080971123422527516) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884109) (lf 9371954881531346681884) (lf 130304812884109) (lf 130304812884109)) (node (lf 122060220809366) (lf 8781541981979301953572) (lf 122060220809366) (lf 122060220809366)) (lf 8121131061)) (node (node (lf 83417800140907063963435012) (lf 963877534721294388) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 137451705696443) (lf 8855337969871575646252) (lf 137451705696443) (lf 137451705696443)) (lf 9371954918371161194654) (lf 140204578824415)) (node (node (lf 51131384569883) (lf 1026943869671735392) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592317) (lf 9298276015816687157320) (lf 4362592317) (lf 4362592317)) (lf 1044962122311188646) (lf 3277089)) (node (node (lf 29140078370853) (lf 9371720692151699734552) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925315) (lf 120955675049996) (lf 1925315) (lf 1925315)) (lf 13429788193594314408036) (lf 3539303))) (node (node (node (lf 40134926082057) (lf 1080950781316562974) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661720085) (lf 8264979101420431556638) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846151899) (lf 1900648) (lf 16846151899) (lf 16846151899)) (lf 16443416757)) (node (node (lf 7822230220957885309060) (lf 1080971125435793466) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723839311901) (lf 9298113871936450363438) (lf 68723839311901) (lf 68723839311901)) (lf 15772475619) (lf 8523751489)) (node (node (lf 121506572181645) (lf 1144039662764933220) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 9150666049822886068324) (lf 1613893) (lf 1613893)) (lf 62129454227497) (lf 3506485)) (node (node (lf 8412526040113556504708) (lf 9371846792941266337816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714439) (lf 90169885884436) (lf 16040714439) (lf 16040714439)) (lf 1135037413930598572) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 9371954879332323426328) (lf 6912598055) (lf 6912598055)) (node (lf 1695945) (lf 127553281785876) (lf 1695945) (lf 1695945)) (lf 69826572574767)) (node (node (lf 9740205152083657170948) (lf 1135014319085289502) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103916265447589) (lf 6641602578033813061672) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 130856648556636) (lf 1810525) (lf 1810525)) (lf 16712106168)) (node (node (lf 10268893331) (lf 954868683447631936) (lf 10268893331) (lf 10268893331)) (node (lf 95509714830349899516968988) (lf 8264979113515059462196) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 59930162520133) (lf 8389533793)) (node (node (lf 990895282651873428) (lf 1117024662070427760) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377215173) (lf 9372081032898448162936) (lf 125908377215173) (lf 125908377215173)) (lf 66528037642281) (lf 3522871))) (node (node (node (lf 1597575) (lf 1008889888743620632) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 6641584557038233780252) (lf 128104447402149) (lf 128104447402149)) (node (lf 8043744303020015894674) (lf 90170288537626) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372026984762366017742)) (node (node (lf 1215997190170861574) (lf 878304193461829676) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515577) (lf 9298059825442386935848) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 129755660517446) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16846119099)) (node (node (lf 828746454143238280) (lf 1144019867797536832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103915996946589) (lf 9298113881832055013440) (lf 103915996946589) (lf 103915996946589)) (lf 130307766132933) (lf 3326217)) (node (node (lf 855771350710796430) (lf 7084252369413516525592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 129751499767816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136904835899561) (lf 3457353))) (node (node (node (lf 2483200005) (lf 864776899690758172) (lf 2483200005) (lf 2483200005)) (node (lf 4094009381) (lf 8265006121918684200988) (lf 4094009381) (lf 4094009381)) (node (lf 1098995421161226388) (lf 130852219371546) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1666398940121808978)) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 6862999537914772619308) (lf 16711688377) (lf 16711688377)) (lf 123710025162911) (lf 139104664395965)) (node (node (lf 8043618171440365453450) (lf 1035944475614822484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 9371954905720602493000) (lf 12953575611) (lf 12953575611)) (lf 61029942616135) (lf 3195157)) (node (node (lf 1297071879068287000) (lf 9150341748868272947224) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 128106595131529) (lf 1146892) (lf 128106595131529) (lf 128106595131529)) (lf 909419) (lf 3342685))) (node (node (node (lf 1543626759) (lf 1144021518205829148) (lf 1543626759) (lf 1543626759)) (node (lf 3154436111) (lf 9150666010240467468316) (lf 3154436111) (lf 3154436111)) (node (lf 6376104027) (lf 130852890460196) (lf 6376104027) (lf 6376104027)) (lf 7852564533)) (node (node (lf 86321931657349) (lf 1080971125033140276) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738222026797) (lf 9371909854331165917228) (lf 35738222026797) (lf 35738222026797)) (lf 6510338141) (lf 140204511576254)) (node (node (lf 6241361933) (lf 1080987068958376032) (lf 6241361933) (lf 6241361933)) (node (lf 106115624304824) (lf 9372081013107238862932) (lf 106115624304824) (lf 106115624304824)) (lf 66527500755045) (lf 3375401)) (node (node (lf 88255274414894044026257412) (lf 9150395792063801491480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6375989319) (lf 84671925010446) (lf 6375989319) (lf 6375989319)) (lf 139104396091627) (lf 3342701)))) (node (node (node (node (lf 548871) (lf 702645114081869848) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 8855473066865280729112) (lf 15503532199) (lf 15503532199)) (node (lf 1843401) (lf 107762072190996) (lf 1843401) (lf 1843401)) (lf 132507192090855)) (node (node (lf 7379454317793297612932) (lf 878304193193394216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098981675520925860) (lf 9297933724652820332584) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12839366271999406669852) (lf 129757942218856) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8523849851)) (node (node (lf 10671546515) (lf 1008911878976176192) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472891) (lf 9150666023434607001652) (lf 139101174472891) (lf 139101174472891)) (lf 57731139018789) (lf 8121098305)) (node (node (lf 2080595983) (lf 1144046259834699888) (lf 2080595983) (lf 2080595983)) (node (lf 1026930679425286276) (lf 81372987424776) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 136904835916005) (lf 3547567))) (node (node (node (lf 1335443) (lf 1080971123154092056) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 8486258964412544385052) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132995510293) (lf 122056126218266) (lf 51132995510293) (lf 51132995510293)) (lf 9372026984762097385646)) (node (node (lf 10671480967) (lf 954870334929666092) (lf 10671480967) (lf 10671480967)) (node (lf 8120639541) (lf 9371954888128416448552) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232471708) (lf 129757136912476) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8389615709)) (node (node (lf 101165338624136) (lf 1008916277022687304) (lf 101165338624136) (lf 101165338624136)) (node (lf 7084401006900703232156) (lf 9298167925027583557696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 128108474179749) (lf 3260685)) (node (node (lf 999903581552427150) (lf 9297861658262689251352) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 40136939708425) (lf 7305577262904345001996) (lf 40136939708425) (lf 40136939708425)) (lf 132506789159081) (lf 3342667))) (node (node (node (lf 11074084997) (lf 954870333855924252) (lf 11074084997) (lf 11074084997)) (node (lf 7315365933) (lf 8412616103305648078876) (lf 7315365933) (lf 7315365933)) (node (lf 1540282755446358038) (lf 122056797306916) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 2056419)) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 9150449853405299277976) (lf 9297996777246626889772) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 140202699612375) (lf 1139548161054572732)) (node (node (lf 1946378253) (lf 1144030866671910996) (lf 1946378253) (lf 1946378253)) (node (lf 12819325103) (lf 9371972920119112007752) (lf 12819325103) (lf 12819325103)) (lf 128108608643271) (lf 3375385)) (node (node (lf 303139) (lf 7379472332187444281368) (lf 303139) (lf 303139)) (node (lf 876635) (lf 129751768203276) (lf 876635) (lf 876635)) (lf 16040943843) (lf 3514795))) (node (node (node (lf 10134610055) (lf 837756401438113822) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 9372062967922403770396) (lf 131404458745999) (lf 131404458745999)) (node (lf 8255168603) (lf 129755526299716) (lf 8255168603) (lf 8255168603)) (lf 16712114389)) (node (node (lf 117110136348821) (lf 878307492936286266) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064504349) (lf 9150666019036560490540) (lf 33539064504349) (lf 33539064504349)) (lf 15101321437) (lf 8523849841)) (node (node (lf 86322065875085) (lf 1135030264486920288) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 9298240000213807661152) (lf 565315) (lf 565315)) (lf 62129454243913) (lf 3162411)) (node (node (lf 99517145063557) (lf 8265006119719660945432) (lf 99517145063557) (lf 99517145063557)) (node (lf 6375989263) (lf 122055320911886) (lf 6375989263) (lf 6375989263)) (lf 139104396091621) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 783709907374686232) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 9298275989428408090648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167571) (lf 120956211920916) (lf 5839167571) (lf 5839167571)) (lf 132507192058031)) (node (node (lf 1155085) (lf 1008898684836642856) (lf 1155085) (lf 1155085)) (node (lf 1396149973103722518) (lf 9150449844055423057960) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 139103322218715) (lf 108864805060676) (lf 139103322218715) (lf 139103322218715)) (lf 17114833147)) (node (node (lf 14429642887) (lf 1035933476740448320) (lf 14429642887) (lf 14429642887)) (node (lf 103916399599773) (lf 8855446063959214129210) (lf 103916399599773) (lf 103916399599773)) (lf 107598678076773038304280612) (lf 3195139)) (node (node (lf 6375596047) (lf 1144050657881211000) (lf 6375596047) (lf 6375596047)) (node (lf 98530627489893313900199942) (lf 84671522357256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132506789404873) (lf 3260741))) (node (node (node (lf 1089541) (lf 1135014318682636312) (lf 1089541) (lf 1089541)) (node (lf 1044936279962452104) (lf 6862963500321660567580) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 117112149942421) (lf 107762474844186) (lf 117112149942421) (lf 117112149942421)) (lf 7584211053)) (node (node (lf 1171597) (lf 1080971124496269356) (lf 1171597) (lf 1171597)) (node (lf 8120639529) (lf 8855473075661373751336) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 130857722298476) (lf 69825498701855) (lf 69825498701855)) (lf 8389369917)) (node (node (lf 10404369013426501156891) (lf 1080973874818842696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298010295745849426076) (lf 9372026958916594040896) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 134705543946405) (lf 3211535)) (node (node (lf 6509813789) (lf 7379409281792660979736) (lf 6509813789) (lf 6509813789)) (node (lf 13490512069) (lf 8559955859918876213260) (lf 13490512069) (lf 13490512069)) (lf 8855486620552901755048) (lf 3359063))) (node (node (node (lf 13221601413) (lf 1026927927893983260) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 8855446047466539712540) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211661586583) (lf 103365099356196) (lf 118211661586583) (lf 118211661586583)) (lf 2007157)) (node (node (lf 46731190542357) (lf 878307492533633076) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559963) (lf 9298023798844391161900) (lf 105016045559963) (lf 105016045559963)) (lf 140202699514015) (lf 2089087)) (node (node (lf 51129237069845) (lf 1080981571400237142) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 9150666034429723279432) (lf 17114325167) (lf 17114325167)) (lf 131407143297191) (lf 3277083)) (node (node (lf 15235063971) (lf 8855211858086892765208) (lf 15235063971) (lf 15235063971)) (node (lf 1925327) (lf 8117450174931155845132) (lf 1925327) (lf 1925327)) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 13356032135) (lf 1008893187278503966) (lf 13356032135) (lf 13356032135)) (node (lf 130854635823246) (lf 7895981169550786134046) (lf 130854635823246) (lf 130854635823246)) (node (lf 16846135515) (lf 129755660517446) (lf 16846135515) (lf 16846135515)) (lf 16980549813)) (node (node (lf 7822230220957885309074) (lf 1008913531397734458) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738221977629) (lf 9372062976718496792620) (lf 35738221977629) (lf 35738221977629)) (lf 15504023779) (lf 8523817057)) (node (node (lf 121506572230797) (lf 1080989267981631588) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 9372081019704308629600) (lf 1630403) (lf 1630403)) (lf 57731273269289) (lf 3375413)) (node (node (lf 8412526040113757855906) (lf 8265042148516679974936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1958095) (lf 8117261028144852451348) (lf 1958095) (lf 1958095)) (lf 1135039063399416036) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 864774700667502616) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440740) (lf 7084261378811794538524) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14295916691) (lf 8560280123490093989908) (lf 14295916691) (lf 14295916691)) (lf 131407411994799)) (node (node (lf 1206988891270258692) (lf 1116999921246863400) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564839) (lf 8412616109902717845544) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 129755526299716) (lf 139103322218709) (lf 139103322218709)) (lf 17114816747)) (node (node (lf 3825410057) (lf 1116998270033264704) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472885) (lf 9150485886046581620800) (lf 139101174472885) (lf 139101174472885)) (lf 130307497681093) (lf 3383707)) (node (node (lf 122606218076303) (lf 6198808653873847435288) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023044231) (lf 108860778528776) (lf 127008023044231) (lf 127008023044231)) (lf 136905372803301) (lf 3211591))) (node (node (node (lf 4630585349) (lf 878294296783290396) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965370924) (lf 7084360458003596869660) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 134704470204565) (lf 120956614574106) (lf 134704470204565) (lf 134704470204565)) (lf 16175194349)) (node (node (lf 1204243) (lf 878307492130979886) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 9372062974519473537064) (lf 12416622745) (lf 12416622745)) (lf 123710025195735) (lf 139105067180221)) (node (node (lf 120409073901723) (lf 963886881576763476) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592287) (lf 9371900862525073948744) (lf 4362592287) (lf 4362592287)) (lf 9003056068993060733092) (lf 3326223)) (node (node (lf 4362313753) (lf 8264898033328603856920) (lf 4362313753) (lf 4362313753)) (node (lf 13490512009) (lf 84671790792716) (lf 13490512009) (lf 13490512009)) (lf 1925227) (lf 3178845))) (node (node (node (lf 7231862348606289805445) (lf 1116978478823964700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103365704188044) (lf 8486529180390187106332) (lf 103365704188044) (lf 103365704188044)) (node (lf 118211594469526) (lf 120957285662756) (lf 118211594469526) (lf 118211594469526)) (lf 8389566565)) (node (node (lf 83418980732527781374738436) (lf 1008905281906409524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 137451571470490) (lf 9150485875051465343020) (lf 137451571470490) (lf 137451571470490)) (lf 9371954918371161129118) (lf 140204578824383)) (node (node (lf 1946329101) (lf 1026943873429831776) (lf 1946329101) (lf 1946329101)) (node (lf 532543) (lf 9372062992111659581512) (lf 532543) (lf 532543)) (lf 1071984270166769830) (lf 3195173)) (node (node (lf 55528357437477) (lf 7822203197156533583896) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925339) (lf 122055186694156) (lf 1925339) (lf 1925339)) (lf 13429734148749317144620) (lf 3178861))) (node (node (node (lf 9740061028098481635332) (lf 1080971123556745246) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11363716799950966136868) (lf 7379562407478526738462) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967070875) (lf 1933420) (lf 14967070875) (lf 14967070875)) (lf 2039929)) (node (node (lf 1237015) (lf 1116999922454822970) (lf 1237015) (lf 1237015)) (node (lf 33538661785629) (lf 8855446057362144362542) (lf 33538661785629) (lf 33538661785629)) (lf 15504007331) (lf 8523620417)) (node (node (lf 121508719730837) (lf 1080990367493259366) (lf 121508719730837) (lf 121508719730837)) (node (lf 55531042054213) (lf 9150666050922397696102) (lf 55531042054213) (lf 55531042054213)) (lf 66527500738633) (lf 3359031)) (node (node (lf 8412526040113757855876) (lf 8855392002071987912728) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893165199) (lf 90169885884436) (lf 13893165199) (lf 13893165199)) (lf 1135039063399366828) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 11342766243) (lf 8486529178191163850776) (lf 11342766243) (lf 11342766243)) (node (lf 1843407) (lf 129752305074196) (lf 1843407) (lf 1843407)) (lf 69826438324271)) (node (node (lf 11342651529) (lf 1144001176099864606) (lf 11342651529) (lf 11342651529)) (node (lf 103916265447573) (lf 7822194198753371848744) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057693) (lf 127558247841886) (lf 68725987057693) (lf 68725987057693)) (lf 136905574121656)) (node (node (lf 10671562903) (lf 954870336271843392) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187765) (lf 9371846808334429126708) (lf 106115557187765) (lf 106115557187765)) (lf 55531981545509) (lf 8389533761)) (node (node (lf 990895282651873420) (lf 1135039056821846128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111478853765) (lf 76974940848136) (lf 117111478853765) (lf 117111478853765)) (lf 62129453998121) (lf 3391803))) (node (node (node (lf 1204363) (lf 1008913529116033048) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 7379454319987958022172) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 107762474844186) (lf 1744981) (lf 1744981)) (lf 9372026984762366017710)) (node (node (lf 1216014782356905990) (lf 864785695783780396) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362543157) (lf 9371846801737359360040) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 130855172161606) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9372081034554964132026)) (node (node (lf 84122707067016) (lf 1144021520621748288) (lf 84122707067016) (lf 84122707067016)) (node (lf 139100905971885) (lf 9371900858127027437632) (lf 139100905971885) (lf 139100905971885)) (lf 130307766132901) (lf 3178765)) (node (node (lf 999886538786652302) (lf 8264843990133075312664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486466157489704943750) (lf 130851011411976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 128108474212521) (lf 3162443))) (node (node (node (lf 4630683653) (lf 878307490923020316) (lf 4630683653) (lf 4630683653)) (node (lf 3020201997) (lf 8855301932278463594524) (lf 3020201997) (lf 3020201997)) (node (lf 9003002017000365523092) (lf 8560280126788628873242) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056437)) (node (node (lf 10403094675) (lf 1026927929101942830) (lf 10403094675) (lf 10403094675)) (node (lf 12416524441) (lf 7084360466799689891884) (lf 12416524441) (lf 12416524441)) (lf 140202833862863) (lf 139104127525053)) (node (node (lf 8043618172539877081226) (lf 1080980471888609364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 8486529204579442917448) (lf 12953575599) (lf 12953575599)) (lf 13208364209916567371814) (lf 3227925)) (node (node (lf 1297089471254331416) (lf 9297915701458217795608) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 15638012041) (lf 120955675049996) (lf 15638012041) (lf 15638012041)) (lf 16040960235) (lf 3162463))) (node (node (node (lf 4764852231) (lf 774706006654812190) (lf 4764852231) (lf 4764852231)) (node (lf 4228243471) (lf 9298239962830412316700) (lf 4228243471) (lf 4228243471)) (node (lf 6241869907) (lf 1540156) (lf 6241869907) (lf 6241869907)) (lf 7852433461)) (node (node (lf 99516339658901) (lf 1116999922052169780) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738222026781) (lf 8855446056262632734764) (lf 35738222026781) (lf 35738222026781)) (lf 6510338141) (lf 140203706269886)) (node (node (lf 6241624093) (lf 1117015862219309152) (lf 6241624093) (lf 6241624093)) (node (lf 12953567420) (lf 8855446079352376918102) (lf 12953567420) (lf 12953567420)) (lf 57731273498697) (lf 3408169)) (node (node (lf 125905424130211) (lf 8264979098121896673304) (lf 125905424130211) (lf 125905424130211)) (node (lf 7449731143) (lf 84671925010446) (lf 7449731143) (lf 7449731143)) (lf 132507057873069) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 878287699444989976) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 9150620972045170425880) (lf 15503515811) (lf 15503515811)) (node (lf 1974473) (lf 108861583835156) (lf 1974473) (lf 1974473)) (lf 140203907735787)) (node (node (lf 1155211) (lf 878307491728326696) (lf 1155211) (lf 1155211)) (node (lf 1098981675520925844) (lf 9371720700947792756776) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12839492374438441861148) (lf 130857722298476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8389615723)) (node (node (lf 14429642899) (lf 1008913531800387648) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665325) (lf 9298239976024551850036) (lf 103916399665325) (lf 103916399665325)) (lf 64328745918533) (lf 8120967233)) (node (node (lf 4228112411) (lf 1135043454868357240) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 8117233999950018412552) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 128108608659657) (lf 3178821))) (node (node (node (lf 1597587) (lf 1116976279800709144) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468516) (lf 8855193845887406506012) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12544308438262509879316) (lf 129752707727386) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9372022478413690945710)) (node (node (lf 11745353871) (lf 1008900883859898412) (lf 11745353871) (lf 11745353871)) (node (lf 4362543145) (lf 8486529186987256873000) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 127558247841886) (lf 1826911) (lf 1826911)) (lf 8389566557)) (node (node (lf 50031738724379) (lf 1008916280780783688) (lf 50031738724379) (lf 50031738724379)) (node (lf 9298023808194401697964) (lf 9371954901322555981888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 134706081079493) (lf 3293453)) (node (node (lf 8191210140077751713934) (lf 6346391613663047041048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 81373255860236) (lf 57729259986953) (lf 57729259986953)) (lf 136904835670185) (lf 3342675))) (node (node (node (lf 13221568645) (lf 963877533110681628) (lf 13221568645) (lf 13221568645)) (node (lf 7315234829) (lf 8486403079600620503068) (lf 7315234829) (lf 7315234829)) (node (lf 1540278906820018198) (lf 129753378816036) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 2056403)) (node (node (lf 945840594210685075) (lf 1135002772938129454) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1531963) (lf 7379562415175108132908) (lf 1531963) (lf 1531963)) (lf 122610245099679) (lf 1139548160517701820)) (node (node (lf 4093878299) (lf 1008923973604081750) (lf 4093878299) (lf 4093878299)) (node (lf 12819325087) (lf 8855473093253559795784) (lf 12819325087) (lf 12819325087)) (lf 131407277777095) (lf 3408153)) (node (node (lf 319523) (lf 7895981166252251250712) (lf 319523) (lf 319523)) (node (lf 1486246157188972610) (lf 130851279847436) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16846282987) (lf 3375461))) (node (node (node (lf 11208351879) (lf 864777999202385950) (lf 11208351879) (lf 11208351879)) (node (lf 104465350049934) (lf 9372080982320913285148) (lf 104465350049934) (lf 104465350049934)) (node (lf 6376087579) (lf 1622086) (lf 6376087579) (lf 6376087579)) (lf 16712114357)) (node (node (lf 117110136283269) (lf 900827140340645946) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (lf 15101313244) (lf 8523849825)) (node (node (lf 103914386186389) (lf 1144037459983581280) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 9372026976508780085344) (lf 581699) (lf 581699)) (lf 62129454243881) (lf 3195179)) (node (node (lf 125905424130181) (lf 8855301930079440338968) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449731087) (lf 127552879132686) (lf 7449731087) (lf 7449731087)) (lf 132507057823917) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 783709902542848024) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 9372062965723380514840) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 127553281785876) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 140203907735759)) (node (node (lf 147336437276676) (lf 1008913530189774888) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564857) (lf 9298023796645367906344) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 120959433146436) (lf 139103053766869) (lf 139103053766869)) (lf 16980599019)) (node (node (lf 1253401) (lf 1035935129564659776) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 9150593969139103825978) (lf 139100906021037) (lf 139100906021037)) (lf 130307766132963) (lf 3252619)) (node (node (lf 52228882915343) (lf 1144052853146370172) (lf 52228882915343) (lf 52228882915343)) (node (lf 98531217785703672605851654) (lf 90169080578056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132506789404841) (lf 3293509))) (node (node (node (lf 872488965) (lf 1143997877564981272) (lf 872488965) (lf 872488965)) (node (lf 3959808045) (lf 7084324429206577840156) (lf 3959808045) (lf 3959808045)) (node (lf 134705007206597) (lf 8117450182627737239578) (lf 134705007206597) (lf 134705007206597)) (lf 7584211049)) (node (node (lf 1171593) (lf 1116999921515298860) (lf 1171593) (lf 1171593)) (node (lf 8120639513) (lf 9150620980841263448104) (lf 8120639513) (lf 8120639513)) (lf 69825364418591) (lf 68726792364093)) (node (node (lf 10404369013426366930962) (lf 1117002671837872200) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298023808193998979228) (lf 9298276011418640646208) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9003074085041039229124) (lf 3244303)) (node (node (lf 4362330137) (lf 8264852997332330070040) (lf 4362330137) (lf 4362330137)) (node (lf 128106595147973) (lf 8707529812508821061644) (lf 128106595147973) (lf 128106595147973)) (lf 9150634525732254580904) (lf 3408215))) (node (node (node (lf 11074183301) (lf 1035935127148740636) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 9150593952646429409308) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976533143) (lf 107763145932836) (lf 122609976533143) (lf 122609976533143)) (lf 8121131109)) (node (node (lf 46732801155093) (lf 900827139937992756) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393243) (lf 9371810775139363586092) (lf 138001394393243) (lf 138001394393243)) (lf 9371954918371161194702) (lf 8523735135)) (node (node (lf 33537051025421) (lf 1117010368419266646) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 9298239987019668127816) (lf 17114325151) (lf 17114325151)) (lf 1071984270166999238) (lf 3293467)) (node (node (lf 124255955353763) (lf 9150359763266782461976) (lf 124255955353763) (lf 124255955353763)) (node (lf 1695883) (lf 108861046964236) (lf 1695883) (lf 1695883)) (lf 68727060930661) (lf 3408231))) (node (node (node (lf 7305658333200028598407) (lf 1008913529518686238) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 8264916051025648255006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853147) (lf 1802332) (lf 14832853147) (lf 14832853147)) (lf 16443547861)) (node (node (lf 7822230218758660702340) (lf 1026927929907249210) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723839311925) (lf 9372080991117006307372) (lf 68723839311925) (lf 68723839311925)) (lf 15772459235) (lf 8523817025)) (node (node (lf 121508719730843) (lf 1117018065000661092) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 8855473108646722584676) (lf 1728707) (lf 1728707)) (lf 66528037642341) (lf 3391797)) (node (node (lf 8412490009117514285188) (lf 8855337958876459368472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695887) (lf 8191048004439824875540) (lf 1695887) (lf 1695887)) (lf 1080994218402152620) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 878307490654584856) (lf 1138823) (lf 1138823)) (node (lf 89464347826474012186542088) (lf 8264852999531353325596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14698602707) (lf 8707854076080038838292) (lf 14698602707) (lf 14698602707)) (lf 140203773485231)) (node (node (lf 11611119757) (lf 1135014319756378152) (lf 11611119757) (lf 11611119757)) (node (lf 1564823) (lf 8486403086197690269736) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 120959567364166) (lf 123709890928797) (lf 123709890928797)) (lf 17114816731)) (node (node (lf 10330428896601853558792) (lf 1116999922857476160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557073053) (lf 9298059838636526469184) (lf 106115557073053) (lf 106115557073053)) (lf 130307497681061) (lf 3178761)) (node (node (lf 122608365592731) (lf 6346382606463792283672) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486466157489772093634) (lf 120955406614536) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 132506789388489) (lf 3227975))) (node (node (node (lf 1409392645) (lf 878297595318222876) (lf 1409392645) (lf 1409392645)) (node (lf 1342130966965354530) (lf 7084387479601361141788) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1098999269653364932) (lf 122056126218266) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16175194345)) (node (node (lf 1812111379) (lf 900827139535339566) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 9372080988917983051816) (lf 16711622837) (lf 16711622837)) (lf 140202833862875) (lf 139105067049149)) (node (node (lf 6862900449933387776138) (lf 1008922874092453972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341807) (lf 9371909869724328706120) (lf 4228341807) (lf 4228341807)) (lf 9003074083391570215076) (lf 3490067)) (node (node (lf 6509797401) (lf 8412471985918548705304) (lf 6509797401) (lf 6509797401)) (node (lf 128106595147913) (lf 8191048000041778364428) (lf 128106595147913) (lf 128106595147913)) (lf 7449976939) (lf 3195229))) (node (node (node (lf 1105927) (lf 1116999920441557020) (lf 1105927) (lf 1105927)) (node (lf 129753983254668) (lf 8855464061865049227292) (lf 129753983254668) (lf 129753983254668)) (node (lf 122060220711062) (lf 122056797306916) (lf 122060220711062) (lf 122060220711062)) (lf 8389566549)) (node (node (lf 86321931657363) (lf 1008913530995081268) (lf 86321931657363) (lf 86321931657363)) (node (lf 137451705688218) (lf 9298059827641410191404) (lf 137451705688218) (lf 137451705688218)) (lf 9371954918370892693662) (lf 140203773386943)) (node (node (lf 4093878293) (lf 1035951068926492768) (lf 4093878293) (lf 4093878293)) (node (lf 532541) (lf 9372081006510169096264) (lf 532541) (lf 532541)) (lf 1071983720075411622) (lf 3227941)) (node (node (lf 55528894308389) (lf 8264925054926368129048) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794187) (lf 129751768203276) (lf 1794187) (lf 1794187)) (lf 13429788193594314407980) (lf 3195245))) (node (node (node (lf 9740205143286557491204) (lf 1116979578335592478) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11363716799950966136852) (lf 8265006123018195828766) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14698569883) (lf 1949806) (lf 14698569883) (lf 14698569883)) (lf 1693419988130267192)) (node (node (lf 2080579607) (lf 1135014320964337722) (lf 2080579607) (lf 2080579607)) (node (lf 68723570810925) (lf 9150593962542034059310) (lf 68723570810925) (lf 68723570810925)) (lf 15772442787) (lf 8389599345)) (node (node (lf 121508719730829) (lf 1117019164512288870) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953868501719538221060) (lf 9298276037806919712880) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 66527500738601) (lf 3408183)) (node (node (lf 1368103) (lf 8855446045267516456984) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 8117306064141126238228) (lf 16040845519) (lf 16040845519)) (lf 1957999) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p23046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a463f4d51812602441a4811303490e8e07383df01260f5c048881d034e360426b81130056007c1eb87f91b0e1a24325845d07760e8c2c98412903b20744868d6b104920766a88d6d103935460e18d509b3716ac6864d0b81ce0f7c1eb8c2d09ba2f9443a86ef110d00a60158029002e007c1eb810b1a15039e0738d99812602445f48d97831a30a2482c2c1058621ee0478017003e024405d840d0119039e48280e710de104443d86ed0dfe221c43f8d958696364616283689857024c0478beb97d62ee4488c165185524166c080930122069c6aa80e70d5230b44928d2f0dd6246448e802b002e13b420589010d121a142ce86410cda24441c6890518d70df46354d818126024414d8297034930b604980911b01039e38386f101ce3554208898a81cf1c1c0738d9297d705340a88bc681cf06cc0db8beb06b21aa41f08093011e00a400b80910e0e1bc438180bb0822216441589831316061c0c1808705962fdc0738685065e19ac2fa81f904bd2fae2768d911b2a2f96049809117ca30b40c68bea97cb024c0488191032a2f926cac7071b27104443d4d918126024427681a69a870d646a1808f0122259c05d866d0d0a0b2c6c64d8f9a8624726c6c017003e19b43408685078e0b240464d8b88de065c0994d89853e0da2457c8c3046e22ba6c3c6850ff1361605f81328f2320143c84d8386ce0c7c185886710da08dc4348d57868e355a6c0c34906d20a6c0d24d7f826635f63a887269aef35dc04b4d7b8b5e344a6bcc41908b935de1bf8d758e621e2c3cc4d7386a609bc15081a49ae3035c13f4d6f811e024405d8411010e259c0e1882e9adb06ec4084d6b836e070c43a4d6992d6070c4194d6786a609ba6b2c5971ac1358e2cb861304693586106855a90c7217437988629aa7145c3294d459a8a09fa6a7c5a50d05351e1a483689a670ab46a34d11859219a42d5868292df0d54314496392de258c4c1870f123125be699896f0e1624324b7c70d0e1e258a3fcc96f1a211ed632c8cc90cfe1fe43da495f8cea0a4213bc09103fe080c100895f04ee230a4b7cd4f12dd2fde1a88d5297c71a543704bb38126023c5f18bb3029a2fda5f1c093012206540c88be29abf024404780ba8f6320243d84d3b894234ea6aec675051d34ee049808f1a75009e049808f004e005c07980f70652061a405c86f0e1a21ea3fcc80b0ff1356e6ad87030dfe24626adc9870e1a24826acc1b71aaa220a13bc61306aa09da6a5c2b51a951da63f587689aaf02441b4829904dd355604980910996069a6a9c0930d420b7a4b7c9250e1e25ba6a6c0911a9935460dc886e9a9f1bd437b890c9a9b18641394d4b84421ffe33f87690fd61ffa453c31d064e229c38788ae9a930ad432d81db1a8f19fc13e8d459a7e1fea6a1cd4312d61c0c4864d438e021c3c49041ab86ae06920d3c1a7053e06aa623c64d0d9106be1ab81ae8fdb0d2c1b447d9988e05345f041af8126024408981ae8f731ee43f587d88eef19ac6a082990d051d3e33782bf0d051c7638e87ed0c891d36695874c8e37040404984150cce035c08f874d0e9e1c7438d87b50eee1ec4664827f085e0b8417184e505b223ca6a0c4f50ab534fe40487769a7b1a84372477d8e3a1df414a47d590161f5269dc323030d34e634a86529a6f253c4af8393125934d669a87110e0a248269ac90d0e0e25aa699c91d0e22259a698c1f30a7d34be69787070dda2492697c9210df6265a0d7c4d3035d31b6350865298d731b43588c6a9a5b091c1248bcc998b1a846624c4f989e093c5e14d2b90161ed213ac6950dc509ce139829d04e908560e982149a531e543a4c7e70e91349e20c84448da711dc0a046cf8da6191c3674d258d360b72691c10b1a43106422d4d1f8c9a14e22a0c6730da114ee10784fd0ab10dae323864f088504b629d86490a81049e096829b024d0d9e1b5829706cd2a5654c8a930dea2a5268ec66d0d0d346e5978b6f0e1a2dca68ccb3116fe1bc45c04d178cee14da3fec34b0dc91f863f087938fee1e4a3c0c2c50d111dce02a838c84d709ac14a87730ffa1e0268ac3750745344e16486889a23264c4b386fd1239112622d829f0dc91106220864b0891343e085812a846b08342ae423184620a6411a4d0d85921a1a685c107020a13641ef80329a130b2c3444d0785961a1a682c2111a0713d42ac4d018cd61a02673c3af19cd33fe401876c99fb0db4284803d070133ee28485dc99f30ae41b24cf78e5a1f063f387c08ee319c432947198e321dc267ac5c707c533ce1c087178e2e1e4a3b0c7c90ec133c623c865299df18f42e385f68edf20143b74ced81523336666876e99d711f41f1475f80821d7c04c4ce98c8217da673c063010133961648ce38cd21a12670c2c90459337e161836899bb113432287b719b720243f747178e2e1cac04c479b90061e6a3aec75d100a1c8266cc2950eea202c3be4cd78eda200c3934cd580ce02a2669c3570d2a0392668c7270e67200c399475190061d42667c753199b201439a4ccb8fc61f24397475f83c61cac3fb875e9993105422640e589961b9206fc0df01ca00ca663c20d054533161a882de83df100c05941e783ce07bc0194cc3858604aa660c621197f08442af4cbd997a2df42bd8ab6997b158c2b48ab8997708342ac4cb98216116a65bc4f10a8d) (q (ReplayFast.packedGroup 6 0xdd41d3439f86ea0e7a0f7c09103dd02ce04880b28283024c0a0442586ee1092050c08f01410e961ba83a487430dd41d0450186f214021c4c37307110e3e1b9838e871b0dcc1c64d4b86e6352a41bc373106d1dce1b987729aa3054c05f8d7f013935363c887209a97016c21b8535071d350e1fd83e299cb11d467247e98f921fa269ec5190a52194a415c5c1049e20aa69dc05703ed33ce02182510a2233ca69bc3810fc31f842ee47258f161c9269ac6710d9534be35b848e99b7018c43a41fd852a191466d877e83eb07f400d81f49a1706641514ce588e6194a3e1c7c30bc11d5e38c87568f0b0a543c687848ea720143a94c6b805a03da1b0c2c106c130b62dd85b909ea157a615c4330ca50e2e1b9838a97ef1c84394c8050e512f961bb83e296370dcc02d838c90ff024c43f4abb921e249c37a891e932f11c425349938d3e1b92486cabb15561bd455f476d921a1db24c7c29704e1262e46184a887970f2c35a898789d6123a4c1c65312020de41f1496b853209c249fc015127d259e20c86528fdf1fbc322495b80a205b406380f8929f008c0fb493f804607ca496c411081a2c6a3a2c02507c502164028744810702140008082924b0ea4209491986e624642524921886e10c4480491d8e5a1d6c0e54919886e10c448249158c7e104a3a3c7f70e8d2436401878e92130824138490587c624062e785cd0ca523ce05f80da91bb00bc1f146df8dbe1372467c6490c9a1b42461c69b05b522ee1bc8652915f0b0c1b048a789ca123a44ac3cb1b091f9e1b983c3106d1cc63c587308eb71f9c3ad47bf900a1efa443c6730d95220e04980c70da521fe063847d028121ee01b809890eb00dc040486d829a20cc05f8d7e8eab1f9c3aa4869842209c2433c86301311f0e3f187c290c7332c2ef4851808635da41bc05908720e2a419c03f02ba025a417c203196d20ae01f809d104b332c2ee47e38f921f8a26fc2c70255136e26f83d309b520761ea83dd09b1205630b860f07c52046087845a901b0d4469e41e9861e0a3c14682d900ae07a4063803290170af414747f99ab624744c7870713051d7e0e6875e8f5b1eb41e747df857e1a12391c7f70e45039e16280298b521a22013c02701ce00a469d84110fbe2f94276890518560da467188590696218a3efc0e7004e0d9c18683211aae30b44348867046e21b2014c0e7004e024c0488029034e2f9443a81af89d231e2014c08f012202ec1eb80290ff2104c1de87df069606bc13a47df87be0f5c26e8d5109ad06be1f083df07ae0d2c1b48c2d1aae0a6c14c84d90c521174328855a8053023c04880bb07be005c00f83d7081e30b401484dc81cf06bc3ef802706b2039c6cc8d3511051f7e0d7802707c20f5c2088d57120a1fb431541af81ce02441398d6b119d00a63f682c305820232013c0e7005206bc013892112d61bf44cb4277900a1f7a013c029004e36040d782768ff3023c1eb809101760f1c209427799c61fe20d7c0271b0200a407381af082209dc671880b13161bdc4c1480b8df6202a13bcd2f130d06be01381ab117600a41f083d7082218ac6b541ab812602446b940278052039c049808f035606bc490886f124a2f942768c2b108a060c04780910176104448c86f3123a0e8c01341af81ce06bc0db8277132e20dc20883a31316202e386899284ef1bdc37d84111056261c1d18982835f221c37d8d92835700a41ef83d709ba2f9443a886f0dfa221a044cbc50057093c63e40298052023c1eb8091005635546c08963082602ec1e38688805700ac40e80e7102a02246ac8832811300ac40e881510f6023c04880bb005202244058ce510fd0226049808f036e06cc5f2882b101a13b43868183105e009e6c68026805700ac6aa80e70112366444140898056355401483a31b32202c43f402b915e00a6073808f0056005c00f83d7012200a4208881d035e02ec20783a1011a358c0448d691a2235bc3878d3718dd02261eb801f00560e844848901122a0e4c637402988221b54044881109d613a40498091037607041af870f18f231dc633802904ee04a40be81ab107509de1658d8110fd02266a68bf701ce023c048896b121a23cc461835f0176021c0448079112a24b413b83a312ce16246a5865b046e23744538c6687470b2c67140e787be00ac00b86a901ce0e8c41288af10a22434044892d1a861c0c252893f0716259c684859d0c8231ac4ad48af87ae0224209485190a20e8a412c3a3104a214616183690696342a412c3a30e121bbc408c811102b36644374811812602440838c2d034a0d5c492471b830620ea044c08f0122022405d43a390220e8c073871b035e20741a583690e020b146cc887e90230e8c073871b035e20745fb882511e621d40d8885106ce355c18f88ae8e370e8c07386a9012602444088357034a0a8413788151186360c0738091074620441ab8093034a0a84137881517ee23cc4a788250d52023c17481bd056202ec428807918ce22bc19288dd1a861c6c49f48158746204407386a91ada1c24048835701260694150826f1b0620526b6c8110746039c35481c31ada360e69a8d6b812235aa69acd81185a34d46c789190c7e1a226b6c09106ae024c0d282a104de36043f688ba9023039c1ef83d709b220745f28875102206fc6c1883a8747342c1d14d6b97d2) (ReplayFast.packedGroup 6 0x11944534e6b832e11bc73580a69d5311c41ff83e29d4f010412880989d4b000404b4ea399a2396240ec4251bc51eae2de86a90bf107461ea881d09ae0d5c37141cf839a07440e787aa9d43171c2fa4e9f83be09f410e87698ed21de2727ce4f1a651eae10e87ab0a293a762388e7e9d370f742fb47ab8f561d9a74cc3dd094d3a5e05e86d29d2b01440bd80a09bf300e46fc4d6f887a35ba749c47d1d2305b46994e8f806e3a360b280969d1711dc0a2448b9b321c7a097c76f0e521704127877f013602640978005047d0f3e1e787c10915378e2fe85f70d2e378a744c6510ba13a1e2e585c9086e10c43294013839a004a742c18d014d1d8e3b187e48ebf091c3af4e8380c6388e01b8e229d0307340f14e7f8802136273ecdcf120139ee2ee8ccb013139e6235877e89f30dd427c84f500660e9468a83f9102139de1f68195015539d61fc8d229ce70fe468a4e718e66361a737c47d035907c60f880f49cdb171c315476d8eda08fa735c73d0f5921fe0ce887e9cd30f4c0588d3292b701544ad4e6584363992715c2631c55399e16d86a307c5399601d850b1bfa1d740f14e638e4a0202730c47b08f2392a400c785100101260248511070537c62e087409b0f019c1f480a6985710ec615495b818e256c6c380a0878b0f146f84e5f8972112c1d0423b8b8208ea72ec1451bfe050272dc6b109d6124272cc26919a91e5615082708e931e543cc87490e4a395672a80dc9caf12a425386730d2e194a72ac00900fd394e05f8e249ca31a841a8c3510dc5393e1a781449b73011c6dc4e4d8832110a708c19509ce3842725c51d0a5e194a724c06300720ebc6a88d9f1bf1391e6d38e0d0fd31cf43e2473b8fd21cea44ac0611129391601c80611bf21c8438f87530e662252721c18d10053906089845e9c7f19c429c4e3d87d61d023a5c74b0f8938ee1be89129c7310cc6f24e378342068c1514e35884211726d3c4e71b4d38ce0b88e31818e0512717c3e3028a1a8c16d4e2d88e21292715c18b016538a606484530849389e14b81a89c4b064423781329c4705746e08df89c4301b403782a29aa30f9c6a84d0b8336342a70fc7b30f4d1ede6f283e28f631054226842f0f621eda70ec7ef09c1386e235818d0eaa04ca70cc02303f1385e3be8765044133ae4808cea9c2b18ac2c5862e9c2733340554d4386ea350a708ce0d038f071c3ad87389c1b0fb47064895831a22540534e0f817e0372706c195014d382e1a782da9c130eac6fd4e0780ce0fa40c6814d1c0b029c66880969c071b0421d84aa9c03171c675c09319d537fe1a788c29bfb086c6734dfb808614246f5cdeb012d37e608d807e8fa70fec3e94df78a9e16d26fac25900a602826a1c5c71a8537ce6ba8d588fbf19bc3ef4df18a4a355a6f7c0f10cf603ca6f6c0991bd735d41c04de98e6a379e39480989bcb172c6f1c5c90ca5378607880f30cf60a326efc0bf02a6362a6eec39704c6150c3144ddb848e35fe2e281cd1afd376639887ac9baf339432985cb07c51fd604884030c76171c29387f49bab15f45184dd386e60f8a6e8c65108b520162e383fb0c7620126dec3ed1b79373e06484249a9b00b40fb4d3b8a662c6a07dcd3b051d03d607d801901e91fd63fa8dc490eb00dc10d8da31a9a21d26e6c51d0a5e0e1467284ab1b9717a41f14dc988fe194a6e3cbf7013137162fa8be58d821aec6728be50ca5370e1a688c29b832fdc04b4dbf82d210b44284dbd832e029a6ddc42d01b91f4639787270e321ccc3e84db9885a0dfa6dbc7350e52026a6dac41f099a116a6d9c6a90be936c6393809c9b5f016c299838e9aa7148c6a94dad87aa17da6d5ccd7047536a62e3863b0bed369e232848c9b4b1cc404b4da38a1a0ec41c04da18ce61b326cfc79b0e3d367605f81550265366639980a68eab1d5439c80a69b27073411d4d8f8a9e0e7a675c3ff19d5363633b85389b0f03cc33c81f1057a0a326c2c3ad06fd360e3de848c8feb07543fa4d7f84d208ea6bbc4650f5935ce23581349adf10d43294d6d82d200fc04e4d6b80b20e3a6b4c3cd091d356e29085350ca5356621683829aa315141cb4d33818e0502679c037012d202602c8439071d20162a786288f9311bc3e4480380c2029a3fbc3fb07411fd628d854b0a011fce1fe807101651fc626e87ef8d420d4416d47eb832e362c00480a68fa7153c68a47d18152002c11d47cd820e04aa3e4c03f1aa11e3632d8d328f170db467943cb82ce0f2a36fc3ff0dbd0dfe1b6837e87070db41c1438186da0e021ccc36f07310e5e1b78396872b0dbc1ca47158f1a1c523b5c78d0ed51d8e3c587628eb31e2c3ac474b8f161d2a39ec78b0e791dfe402877e8027201400940c38f9a030a3ddc7cd0f751ece3e687b28f8f1fac3e947a58fd61e923d7c8090fdd1eae40487d08f0f20243c347898f921e223cfc7f70f3d1d0640187408e27200c38947a990061f1a322c7f50c891e9e3f986448f071fc432244178f5e105a1e7c7ab079d1dfe3d483ce8e831e9c1e742958f060a5239fc77f0529030e39f80c28e2b1d0406140138e2a004a389c713002534de1b683b10a1200f469b4cd587d233526abc04f0719204621088109a9f0b246a747778b1a1dda369c0930da5050e0498142827f024c09f4145812605120a3c093028d33f61d88cfc874f))) (q (ReplayFast.packedGroup 6 0x3ed614281f49f67031c0a34fb18c8e193429e4faf82260a8a09cc32f02720cda793c10702513c6e28186a90bf93c5e14581f49cd70fc478d4e1b87da39aa709c1511c350bc61348e1285cf0bc41734e7b84a239ea4adc95b1dfd3b661f48ed89de311ac7934dbf806e3c5a44ac039112928d67788a349b4700ec6d1441786da36fa1b8c371082d35660238d588c07158c3014223809a088a790c5691e413bce1fd8ef29d730ab475c482f8ad220ba3f0c7e107013eb620081a306aa02ca7d5c055071503ae15e80ea9f53042c6bc4d4f8cd6353a07dc0fb03e935461d58d509e531cbc2e28f289f4f041c0d64ed184d202aa303c607097525be4b786248b2313d42c88cba9be7010c6f98ed090a30db44284fa580aa028206dc11b01b5220e0b888829aaf0ee46ab4fa38786355a7d0c47702ee12aa4c5c4ed13153e7e324866b1f3b157c2da4f9b85961a127ccc3f107413e5e1fc83e29f2b12541f14f9380c238327c8c3e311770ddc45d491587ea2452729c14b1ca53e3e08d8e0f8296383a7c6c66d0d01078e03e800b03c524161b9843109262412296c3c10a5a2c6a7c5c36f08ca0f943a04f89878214941c64f8787da397a7c2c04f07720e2a76cc3ad1db112e60ca83ed09ce119425c4f8380a20282731ce630f313e0620c84589eff119471e4f7d875e3542316c5bf0c661772313c62d07aa189a7bdc0c7027d3de608581288c47187c31183e29eef199413f4603840a180c65b4f7583c209f27b9c07b04413dc61a6826e9d8b19b47624f6f840208727b6c66104fd3dae2d58d12851b19d41464f69858a338a7b3c6690d0136661aa86e699ff0d3416f4cf3869a18aa11ccd9919e504de67f8751047a08e41e6800f026d384e1f78e131afd3d961aa8eac9ec7093c6494f61832a30fa7afc67b1a4d3d7631e84129eb70ec463d4f598a0637aa7abc57b1bd51f4e1dd87d29eab1cbc38c823a9bbb0fa46ee4911829a24425f9c14d02ba2fca7a9c24718b920ee0a6818d10752fb60c6819117d93d4636385f89e9f05545de4d6d86ea0ddc5a844b99ada12e23e5c73d0f953d3618f83669e97059404d4f4982fe3cea7a3c17501413d1636286529e8311c41f98f409e870a1411481f29e8313b426e419787da065a79dc0531e753cfe1ed862e9e7b066c0638e2e9e7709540504f39858e08b279bc1d700653cd60338d509e670ba40e440a787b600ca032c0650326029a245c48b00fd1e863d0873d1cb12c7637e8b1c929f00544a74f31804614ec68a4dfd807637f2797c3f1077a01ac68a4f2d89ea155a6e0cdc100f935b63e5873d014d335e1238ddb19ae35b2135c33b04d53cae03183af19ce367c6a84f298e3208fa793c2d102b604da792c0710fa53c8e0b7887e8447088c0e981f28a6314c428f86529e43080c2a4c4f10a913c7e19086ce9e3b100c03885531a292376049848105ae2372770c3e91dc13c6e1dd84130986363a6eec0670e661e6c6ee80a89e3311ac0a881329a5f059c27384651a5d3c5e0b1809c9e2b010c1bf4f13876a0e2272fc4650f521ccc2738e0d032a017c72f4ee18f361ccc0338ed9014e112c77048758762018443a4f1187ba1794255439780c60e5a787c69d1d653c3620c8f0b8226116a784c5270bf93c1e1da838a9b4b05942478da50f893c1676e809c9e0719cc2214d7d9afa025a780c1651dba026a092c087058e049277fc055071d3bf603183ad00fd31ae02b8c6b03f53bee04f8260885f10542174ee78ed20a020fec4f103f939ce0a68eca9c3301c41fe83a09b1f0fec6c74b5182161172581c29f052e04aa566c40707412b2e0ee81df0609237646e81449593005470c4ac780ae03dc562c02d03f1065e0cb8802958705f407a4ac1893a28ce33986c885fb132c1ab86e681d31174739845a81c303a4070803285f3356c17ac05b071d0bc617c82fd05e22c0a176c2f505ce28cc1718a3685cf0bd417382ed158d28d65a88aa30ad62a7a17aca35158a0bd45654a7394e62b042598ac28213042456a8ac905c62b32084c10915960bbc563410985d20bdc56240eb81d63b9a082c109020a00ca77cc04301311fae3a8873307da1faa77bc51719c937ae0218dea9deb043c0194ef38aa60e9a773c67b0521029603080a496973b9c5a54b518b0a15bc5a84ef18ada160c2c38ab69ddf010c38b837e9ddb01840404eeb80e63452774c05701e1362e6678d8a9dcf3b9c77485870af22aca774cee7157216045bd4ee78b0616242be8ab09dcb152c6724b4b9dca2d2c5a4857f16a92d2e2bd858516953b965508aa30aee2a72771c727013136660308d990e4d3b860c584d89dbf05a47688edd99ee1232722c14b1c893b6e0218e8c90c7218c04e4ed980ce0e526cec46b1b393b5e3ac87c49dab170411f4ed3862603d2768c03f02d2025a767c06307293b360ac8ecb8086025a44ac11b029602fc06e87430e661d4444a4ec983e607dc2ce874e9d8f1b9c37082970c8e1a12762c5af1a193b0e30a8ec1842215620a1c47d02853afe34b869907c53af600a802303f53aee1df806b0fa539ee020850b1cf53ae632d867e9d6f197c15882f71ae11126323864b0986112275ac6130dcd3ace40a86e29d633ac45518a9f0aca2a72758ceb10afe15cc5a34eb196a215a45a54eaf8b8e17e2756c6950dc93aae3208412914f) (q (ReplayFast.packedGroup 6 0x11c4363817d09513fb62668feca13313443155097806e027284ac1731e7513f610784fd0ab5424e0c68d869ad3026c397872d0fc61f046b485e09c9b19b47265091858a19ac342508f84fa1da410f4a3f83ea17f46314a3d8556035c14047d789e21f5a176c5331f450b9e17682e7147e28ec1728a3c947f0bcc1758a3ea11b42348478b2b0df62dca847c6f90e222ce2846c70d0e161bcc597508b80ae0a2c0fd50898b92140211dc23b0e69392e7258d56a10f0dcc7544be1a10e2f840ae8c1ca10f05840b28bb4898f131c25f83e2819f108408780cea10b19b4342412f86960d1435340078e524064003812ea10701c41fe8d1482671d4c09947458122100c3a281ee944b035c51250818b8e3aa283fc5250be941f61158536869b33341a649a5934a06e40d88a44934b27b40da89a49e53092c80b4e719ce21c9a778c0bf1c25003e021824b013a3ca4393800f0ea23bc283dc0f3057a03e2807cde30d8217f279bc07107fa0dd4048900f1a2a20442a88f36a0f3148c6eb4c3b829a30ea7f1c07107fa0dd40488fe29c4b05347124fe3a01e3cc47f14ffd8e4e3b6a712c7511ffa0044712505d82ce41726ecc14d08de35f41f58097002237622efc2530bbd3a263278e88a0ef13ec2ac50758e62026a77bc5231ded30de0a68c36a0e7109c7d55071833a02ca837c24f0bb939fe23e819d1cfd41b635484909efb018c7be47c9859e051a0c8c1910f913f0e7e180b2a0d70eb4741506988fa06740a05067833a3eca831c03b20c53fa60638fe8a0cb11ac0a88986a0c7086c79550498d664122830c6b12049417e15a821ca0bb1adc24842938cea0a4a82dc8a303be22ca3abc75702612f460a78bd09bc3041c6f0505983be318282bc6c720153d16262845a8d7f1afc7a2505583be1e32829c6490ba1414621980c901e538c61458e30a09f28d45aa8b4f0ae62a82718c0571c61413633b843f2097194429e4135826204d400783cd047d37e60308df8a0930d7c1804e6f9cde0512718c38106fe140c2138e309f3301ac1de8f98a08f0a8414c8128a08b03342224f598bfa3f047ac84a8a03b063480e481d9bc6032440e50438d6a229a820c3dd0955405e2e29016a07f0fb42454f5982923d624cbc4ed132d207674d881ca07b063478c4ed18e663b42788c6c71e2140ee1658128a0731f7c342866b03f140de1a5862a847b333411e4de78086379a81ac34f035940ce0b78d32a02f010c80b4ed5831a3b52740c21b1d0140c61bc84fb07c540be67186850cda12aa6ffc8831c6637fc7ee502d82021ec276ac2d11daa003c09847e18b7e142431987e08bbf1acc2ef502b973e0eb464f502999560eac64f4ca3876232aa5cecca320520eac5ce50299746328e1d883ad1945257e4af832c9eff0fb43a047dd8d62177a1d2c06b07490f3e7bf83cf0fba0df481250278c9e1b2267dc63919f540962df86350bb5122e030848aa04714442848c60a04300b400d80f89bef0eec6fb45df8c6a177a6f6c5031bd9407e127887a9a6f16fc3198d36a03b0b446b9501b849e3be280cc24f0131405e1f7901584d21f463e88098a02737240a350118a5619c42dd452b8b7616e427a853e826f0b440ab81371b61146e295851b0ca5403e03883a0930f1ac44c34d75808612942548427029235d2806c9f7082227d2805c47702ee12a27edc28b1fb53f760b88fdc9c5b13b471650058a1a37aa615c0c71c663ee480282d718553f1623e8fc4a01305c443f50079966143463148c3868a0c34461486382d21ac44315001875a336a7dfc3e51f7d35f60a68d7d200140161bc81d50065297e2bf8a5ea00711dc0a35001829a3892142c28505993ffe15c82a29ffb0fac7df4ed79ff63b5c6ce4ffb88d610b40aa848c82b71adc0ad848e91e71f1c28a427b829e046c13d88f29ff3106465c80f09b7316fc1f3874099bb10ac2148cdc8e9300f408d8db9085a05843a44d299b7234a46dd4ff786961b9a16ec6a305b93fd60c8846f09753fce2aa83a69a1f204407c80f3057a343a7f8c1d50a01387e20a8e1f085d177e2df85de9fdf05ec2554fed8c420e9a718c0f9005a07ea62ac16d1c611f5e3d787d7105d048e0918288864b0c940fc4795853e1e5211dc76f047504862888c48818b05fc62a404b8096048406280f29fd70a740d44fe982de05127f3c10705450a261448ee8869b17041248d92844f0d3413841f3809a089c0f94fe584da1fca6ddc151007a046c05f8dba9fc720440194fe188d63f823b1c5c11d021d8c2f041e38ec21c8c0f14fe182a212327efc7bd1a5d360e23284e702c210b46c142159a1602bc10a4fdd88ee12aa0f9c28903e51e1e3c3873e9fb7031c0b78ee89f6711f47d94fd99cae0f8a7ebc16d1ef53f56026825e9fa71b146724f3d88ee3cf2719c4771c653f462758fcf86be07227e6c06900e20f225fac15d029a05945fa4d4d803235327e5c145019a37927e4c1891f66061a7e3c46b02b2123a7e2c19d03de3f0e01081469f830f742fc4f118bfa3c442fd4d75813a35d41bf4f298086055c1688f290139369e0b28da69d9f0f9c7674fbf88de1d0271ec4650b8a38f27dec72b0e461c9c3cd83e519b615a41cb4fbb88de064409a410d821a041c7744fb9818e05bc02b828b01f137262408dc89e7b024444181711e793ede00e803103e5) (ReplayFast.packedGroup 6 0x410633082f704f93bd63368f9a8e9b19bc15f82908cff195c33f4115822a3bd208fc101082a035c227874d023d3b9e3368d26843f19940ef8ee7043d03a620c80e8a00703cc07b828b030d3fce1f883bd08253d4e1d683968f5b16fc1f787ac9e9f091c80b47d184d2010412387d09e7f391483988949d6342d485c8b3a9cdf0ff40388e190b2a0e9a6eac56920b133c601b809917ee4002535c3b50ee51ede2b8897688c3134c1ab81130dca193c23047178a5e1eda1c1c0430e2e0e0a527c37706e612a422347ff949e295c3ff8a54949f293c535870514c9293e3858a4e8d4f1a9c45d4cc786e617e429f4cbda0823d4261ec6ed14d930ee1a38368986f0e2c29e4c339ea62f1a5eccc3b17b12f5661b8bd497eb028405d4b4797ea2d1a5e8c69f19e11d0e39987429787054486743e18e021bbc57a40a787c2029a5e0c5bb198e16c25dcce6706d12e1e32085fc8fb31f640a88c4096fb2e1c5e5821b17852dee2168c3c968f2ebc7a78bda94df0f6c2fd4a5d8ae615fc52e4a5987a23cfa528ca5914a22d1c52b4a5994de296437a8a6a955f021c0954a518e021bbc5364a4d955e2932513ca2714a12abe55785811ba92abe5308589145529365578a4c96f3319c0a78163177104de1258136969f0d240d44b478dd6296a55cc07507f63fca534ca630dfe1bac5344a4f8e02299a3ffc6ff149d19661ec84a6856b080482f82b50cb21ffa065c3ef0b7e032a55bc3a507420fec29d4ab5956a2f445e04ab5829a058c6194a9f8a4e16ea531ca6714d61bcc5374a4f94d61c2c52c4a3594c6413c51a85710b122ad2516c3490349289e51385710b1228b2513ca270ae6293a531d04f146a2df42ba8ab8834b2a7c0d24a5194a228c42ba8a62956706248018180955f289c2bf8a5095433ac455085670b0215f455b4aa1954215c42ba8ab295432abc2c48b78953f39bc09f4a9da1c232f45bd90e316f1121e2448487128115e62bc8ab50ace2a822bcc5690b022d3a2b6c5790ada15bc2c38b468adb15e454e856d155d15e62b1857b0af22a7a879c34505b5082e10590f2a0e70ea48394ee19dc21c7a87ec61904e1187e1ee84e10c3e42fa852c5cf07c51f1685287c49fdf05847234d3588e20dcc047817b101210e47d28fef1d7e34d287dc6d709ca2d1225cc061097143e639e8f92a07f065481f4cd199a238326f4c0431bd238327decfbd1bd543de4b78eaca1eb1a0468086690be924767478165123943ce10380329ec31a743704f1182fa3c4267ac36d1c792fb6048840319e92f9e5f68f6117cd43c601d807c9737312c640821b1735347e3238d1ea1df131472050ed8ca219342414687858a1a1a740c03b1d0143ae27584e9195143a6323864d0a7d439e08390e5899606a2871c56f1565437e1ba90dea1c343848718ab10aca2ad2871c57f0ae62dda870c5850ad615dc55750df87e20f8a86ec59b1ac1436e5ce8c9a873b2044019839d022a117a86cc07902553a462c0905894f305e453c4e67853a0a5c11647b786e639843db419f88fa3a4462a819f212a399a6f1cd3b04b214cc6d7840f086a10f46f14f918d7617943608f908fe311f47d990330fe142ce2e383ff1ba53e0e02c837307e60f0c7d1838b0cee398421a87b69ddb18ac31282110ab5397e1f681651cbd377e0a687eb0e4e39ca6dcc4651b723f7a6e6c3d31b99333e6ef8ccf032d368e34e90c09aff09246bf4d3d89da34b61f98412989f19cc6934ae584da07ba571c48108fe34f253cc25b1f0529de77687210f22368a2aec2bb05190e6e1cd855d054235e253ac2bb054512de37d8b74896b0fdc20944b39a5a313a258c4b115c629dc25b8aea896312cc53a84b114f112ce25984b515c9346685a8d1921662cd286bc299054204aa866c04f077201ac0464f6384963d8a85ac6d5216942c637b90b09bef18fc6fb4fbf86de3efa4adc16d12b5393e28f90cc9c6b031c7274a3d8cce28f2714c4791c51043e0878e34931711c44c54e2f812638ba6e6c3731b99395601c8e549caf0f7472b50d58d3a0f8a752c4351a79397e72f84b90e4e3a92869c18b028143461f687330e8200347064db986de36e2867c18d143d41e628b9078a19b07542a99088a197194429c50c984b217da137c96f04dd431e312896f1325431602a8f88a1870eb46ee50158ca219242214b659a023e346b54b63878224525b0c439164f016478346d387762452065c24f202901ce03980cb0742044c3694b259dd63482591c29f04dd182e3058b23164e1c1c5b24b238dda1bec592460b96c22c8c3788b628a8b1f7c07843e78c6615142df83e70c150c9619281f6a183186485fc3550dc542f63388c470a7d42ee5e9824f193942e68598d19216f42cc85b50b5a172346485990b4a1731bcc37d86ed166d42de3838b84a1671c3437b90b2a16b1bcc3758b32a1671c0c5c150b18dd61bd459650af98d231dc2168c00a15b1bcc37d8ad2a1572b4457786f115e138460b08e10a15311dc0b884a68c3b18741089076a14f369c0b28e470f8a0004852c7311d193e9677f8fa50be612aa725c5cb07aa01ac7c28e4b08320e827e4cfc902853e5e23e8093199b0dd47cb4241999a0902851c29920ed42867438dd28fbb3d2c66587dca13f005403a8d030719421e0ce84dc92432484843509d9aae36347c2509b89da)))) (q (q (ReplayFast.packedGroup 6 0x1ecc0e181b7168a10bc541444d8e122d12217c60f167e1054080844d085e12bc24284ee8c1f044c7a245d98cde2c1c4fd866d167a035c3348b5f058a1e0430781b50ef21f1c2ec87451a8e2a0a3a2cf4d0e8917662b0866b169a19bc583866916be195457085d903c214542788b530b26166c51f474593f606c4529460f85c20bbc588834506c914e6043812689ab0b1c26a450196ba2d143878b20868303f408383410ef907fe0ff82011fce2be226ac107155d0d061a08a82899b11c4254445182021df2204c393052a1eec2284363a1aa3aca13fce21016507be03d881a836b0aac7b641a58912300a096c0d901aa206200bc1a506960d9c18f830906c6005c12d8255011e0d2c1b482c505820a6c2078411081207bc0a1812d0dc6193c34f869d036a1362096c34b19be0da416082c5011e103c05c81ef08120a9417086130c7e04b423884cd073e31ec51384d504fe31740a88c2489ab2e7c0a88b9484ff086c13f83af18dd09fe53881b1137504b631f8613081e20541b9812d1542318413f84d510d606c440c44d589aa2274898881289ab077c43c81b1105109fe41e884103be21520f7c34b0ffa3ad47fb86470c9a18fc29c8aa118f5005e1a583690582069466f840f002e07bc82787fd1fee1a7430c88150e8a009400e808d017507be1a58cdf06d20b0420780170536069413f869f21821b8c31e84d5002a3f540f780ba89ab0d2c1b18367063e337c0d2836905360b04162840f002e09fc26684090d3e1b8c309839f0c7a18fc20890c108f211c41ee83090286200405d860f0166194c010802304be140429080f1168e1352400c0b7011a00840788b47144e31045f78cab09d62f0a307c2c5058202ec05980210046097c078860f168e14d426aca2718822e8c6558c9b21b634a460b427f84fe0f6c787427f8822102426c910506ee06d200bc01f002e02346af41b5a1be11720d2c367063e0c241a583690536360413f81b5034a443401784d1102906d613f861906960da46c082c1054a0a6c0da8cdf06ce0c8418f830906c6135437284d10996134c7e288430c32184c40a84a9005e0074078888d10ae20f4427880f107e288c420857302020cfc400488d816a2d1a421c34b06ce0c7c66f8369053609fc26a86e5099613446c082c5102a20c442f81bf12d1206e33281df211d185e5f98bd28c1f445c12f44d58c2e183c36d88dd035109fe1a583691b020b1416082990536337c1b38321063e0c241b18ff70dc60bf426a84af09a2134c323864d0d3a00bc00e8ccd145a051407884a9149e09fc473883110be26444ab894901a61984243902c84ff0b8489b827f0bde096c5a3884110aa297482a427f86e6190c89980b50ac214fc5a381d90f1a21020dac9b1036a0d2c1b48d8105820a9414d8cdf06ce0c7c18482e106c609fc34e881b035a06a405888dc90370d2c0da83691b020a64326869f0d3a33344d882c1054a337c1b3831f06120b841b186db09aa223447c881b11a6268c421427f8dca1b8c26884cb04fe206c40a427f84fe28ec0df8b0484ff184c32d89e701a606fc13f8a91162634fc2b987fb1d71279e421881493630d2c0da8369058a337c1b3831f061227a452189b10dca132c0df8b1693630d9c1a581b506d20b1418488fd1b021a7c40a84d58d3a1a7c1a583691b023fdc26a83e2836b0d2c66f84110369268e32d80d30ae644ba0dac367063e0c244f381b5134606e450d41b5837e06d44d849e786ce0c2418f8a4114f606c44f34a23840608145115137913e44d63808896a267190c20785b6999b184c75a8ccd0abd44c632d80d3225f351475c480190023ae21b1c2b906360d8a108c625042218aa3e5c7cb0975385e19d8201055e385a896c5c70c7618924c1c4330876260a29cc63f0c7a14e2412c8251d4d44ae1268c66a0f3013c1c54ad395a641e2894c3df17d9449e12b85fc997b1b1c65e5125901243fc6ad4e0388ea3afc2554cbd9ea2380c65e51238516408488a512196d62db43818b28a23f10c47eccce51fb12dd632083f10776104a0a9c15318512dce5b98b750e062cba88ec5531fe1446e67284311202374a88cc29b052e06b2579c3851a4d0426197810918cd2b4e5798ad50dd62b4a579c6f70de22bca83ccaf715ae1c0c57a43df88e60f7c1e990789cc33984859417982f23cea88bc2b9058207e2537d11104ae29ba88ac2572115444e339843ea2231af436188ba910f3afc443510f853a0a5c1194ded80861b1c7a885f5048637b2785c4cf1e1544361a481aca217171c31e90f48f57197434784f30c891dfe3df877f0f56123a7bfc4651efd371e1288dc68c6716fc31951098486405a883c4bb04c61b5431543bf80d60efc046510587e60f8a0cbcd8b032d440e1b58efe826704cc39a510182ee3a2a87fc0c900ae05f4145843301f1438e1f9847907c542e63208523217217e2536c45309dd292e5368a4914961bd45224a6da1c629b437e8a56a1c71bdc3878a5a9c070f747018e389dc7010c771455580ea155468a50e18c7a18aa84ec40312313b8e6ee8ee29bfb04140944919893e126425189189b8f01046e38dfc920b10dc4824e7b9f4613d484e46338c6639ea867c3c1071942e635e8652a0e70cf466c90408d9b0d5434a8ead04ea1b3484086caa0bf0b14842504f8696264a7f3c3531fcd) (q (ReplayFast.packedGroup 6 0x52440582911e762d1a0eec37306ee19ec223415582920f641b98377107d036617d81490e060d6457c83d906f20dcc1bb837501b2121425484ab1ac2279c57988e7169a0a9c33080d3154e3ea44ab84450c8e19dc860897702460cec0968a411aca0b1c51f820502521df43c28775100e1f6c52185110a1a1ae465b86910bfe0d4447e412981fa04a2096c33b054e077c1008a430eea1df407e810311020d5c87240d985f605243848707006200741ba8d291c4237a4707812d059603645a688db08163e6c68481dd0cd63dac81c85930912055449e894311b224a4449894503be0e4c61140d991be03644a041dd825a2be41ba840b1f36342432a866b1ed615842c98e3b01b2077464f4e3b86ea250c46c892911262514153902b03be080c03c908e9c431c0c1b988e701b211044a4412d825a236406988229c1f251c06c88e49bd30dcc2204d2986e611046944d9d960e249c49186ef121d362653d89270df2246a6c0c66914e135861ec837306ee12ac33684449abf357c4c4871112d9357e383870912c933463398a709577334455d4b4d87b200bc0a28b4d02812bce57987030dee266241fc83f095534ae339837306ee10fa694c94d01b223aa189c6750d360c4c3654cf986f20dcc335859d0a6d29ee53d87110df625c24d8ccf91362259267cc7110e1e2612668ccd112e21bdc4b44cd18e1e1bf44ca4a7b931a1bf44b248e38ed60872192c031003a16742d5832491b70ddc1ba8a7a83bb0ddc1ba88df11d6238c46b839314f6236a0edc37906e6076c0ee88e912f219e429f4ccd86be319a60bc66d087d304e1bc83730cd614fa5f7c37906e614dc29f85a51f6d2f4e33486950d912f0e1ec8373003a0ddc017886109561c0c42f8ef50fbe19b459f4bb9930a2634375898897571bd44c248b191621c2c45b4ba3863a33e25c8c347206d2dde45c88b70dfe22d25a9c8b1112e231446f81ff12d92d4633980f8969b132c4064a9186f20dd45484b49913e24e44bc8e9111d12cfe0788444967b2cf459f89710dd625b259fc6f50e02266259ec991132a1bbc4b4461586f20dd430a8cbe962f416c0ed81dd11c12c4e491837706ea279c48d87770e0a1bb448b890f124e0e4c53d890a96232c444f385a312692c462cf859d147527a64f48938960f2c1c4cc86fd12d92c1e38486f112e12c163ef88e8955f2abc4c8870f12d92be61b98c688cff0adc33f4af3932a1bc44c84aeb86ae09d2550cab11542227a558c89b0582246a557c7030e1225a2553c8310e06207a550c6ff11392a46309855695070de41ba89731ac2226253dc4c308b129de2b18569113529c634a88ba94870a9c82047b794861edc4984a438ace290a52ec9290ace250a45ec40f082222f444f9135113922f62b98575126d048e09188bc9483290444f4a5386f20dcc018801d1d92293e335853c9487159449b4237846e233251fca3f130129064478703113928fe4bf8703122d28ee48189370e0624e250dca1b131a261437b891a825f0f6c1ec82c5025e0d924f3c9e713122614381891a944f289c4b4896d0dfe2592516c86110b61bfc42f4a27944e26243858990944f1c1438089849437286c37d870d1329288e51186fb0e0e2662511c98d0de2262250dc9270de6247a4f4c07b1069279e4f389230dfe247a4f3c70d0e0e26424d8c70d12d1268e0ca8e0491f30b4409a48dd858230ea454cffb1c1e06e46ce48a380ce37a2446c40f120521ae2c38f5690af08342af484f85822ee2421ce3b120d0b9617288a905d62352172c2e505c6228a420c841114a0bfc47f484185d60bbc45c483f8cf6111241ec6710a6d2066200809108f642923b1c2490ec5204e10d83b114ed203e14d8d889003024c23b8d428fab1004229861f0fe51ece2e383f521c11dee25280ed09511da61088d410c49180e23d85308bb317643018aeb0de62ba23a2cb91075a304a337cd011469183e24a84a11cb9180e37c870b15e917665768af10dea2b9a1a0c32b068115e62bc8b49156215d45bb453999a220ca26ac3b71b1d10be04384de86c31a5433486ca8683128c6d042f785821fb20f9cbab02c22f1a091c8d10e062332016c1f3005a048a141c47d0802421a140c41b087d087e33b8af282570b14095868483ff19840ed827d0ed23dba095c1ff154e19543378b070cd62d3421782cb02562c84684856103be0aa461d8af9040208743b28767068234fc09480d1050107fe3368b3d0cde2c1c17b8a5301b219a45af842f02562c8410f82cb0caa07fc14181d9010e2ee217bc66916be19bc583842f02562c8410f866b169a195417b8ae103c207fc29c828283ff1dd43ea81fe85ef04ac590842f063e0d840438b02843f0b841778b11068a22ba0ffc12b164210bc165866b169a34247b5859b16b22d4c3018369068e2be2095c42f0cd62d343378b070cd22d7c15382f702563ddc82080d103be2a9c0ff8126825710bc684866916be04ac55385ab0e0e2d62095c7750faa04ac541842f1a1219a45af866f160e0a9c3358b4d0c96077c3838b590b262d4c7908203072241cc5a88103167d07fe043842e825710bc68485610cde2c1c15382cb0cd62d340838f270256034403c81ff09aa2a9a0ffc1ff043d14e60688538885f19bc583866d167a27ec06b866916be195432585d916423adc3ba877b1a56) (ReplayFast.packedGroup 6 0x1acc28a428f91ca109c00e802f01ee20b406b8bfc83fb07f437686ef12c907f64c486f912d903f609680e7034a03f44bc812d058a2be449c837d210a252a07ec1a5025a0b1436a83db07a20dd437780fd12ba102c3ef893103fa342461d8d6d0b26231c317895312e618241c98ca683fb0694470840b1262048c4a1801d004a00bc41480f701ae1e042d5808d113201ec5c640fd825a039c377812d058a03f40aa81fd210a25020fec12d058a1b54018801d06ea048c3ef88d903fa342461d8f6b1ada40e42c98a591182224c49e89450c12077c1c98c5a83fb048c16288d903bb208c018801d004a3dac81c8893011a077c03d8b9682ab24bc091892881fb1bbc0968af906ee0dd41be892f0f0215842c985ab1266224410187df11ae0aa40ef8155125611746b690ef01fa20844388a3d068633620aac1df0552080c32e868d082a238c2788644825b1b5406a8af91246367437681231236241c094c1a50816244c1be890281ab2be41ac80d50daa1bc46ce8af31446102c09181a5020324e44a5837d12f103561ac80d5025103b62c58a9081ab03544cc837906ee0dd40768d4f0cd61ddc0d2889f18da26046af8989055e080c47f856f11b63e6c19c8959106a04043be8765044210344f440ed81aa2be44bc80ed1abe048c4a5837d081a24e2091c373003a0ddc0178ef50cda42140aa82bf167d03b606a899901fe26044bc8af906f20ddc09185ab0b52227c49c837d129619b463680ed11fd048e06a899901fe26043a78123127235ec47489790062007444f81f91ba9048e3a7897915f200c400e83a906fa252c3368d9b03f22d2207fc593152103b677a8835056201ec582856904060b8c40d40d586f20dd438480d5024603fc0968853160e357c66090c1034a258432386a112ba366c47a8897054e0ba415782030ad216a449786b91dea209c03d881b11be0afc076828f064a0a42096c0ff01aa048c57c82fb03ba0a5420586150676236c1aa861921820bf437386470d161a842578f9b1b3607f4096833d0812224c4a2882306a224f2204c37d113225cc414895306a30abc1018101081107f644889291262208449588ef12660abc101865f0202105419c81fc852b07743838af906f20dd4511894712ea111c46d8cc10cbe24d44aa897d1af6105453b84f111361f7c47281df14861dd43bc871d0f8e1aac28a41dd8e0e0d641bc837706ea353c33587771f3606945118947113620b44be88db18da197c157820312aa23ec20a810106720ba43be82950eea1eec6b8844f11ca0e4c588874e81ff0354091870715f203fc0ee82fb06a210fc511840b034a0cea21fc70715f20f6c1e8837511b60bf406c86470d163e6c206843f0eee0694314443f8bfe10fc49a8891125224c449586130cbe10543eb8932887f111c309846106fa231c44c89731052254c2ba843e88c3230444989451046297449e843f80f6040470b435195f2353c6bd833b01b2191c6cd8d0d090e24d219dc93b12f60df44a641dd8e120dd45838d5f118a11844a88f6b1abe2c1c44b82a7055e08042b085930b3a16a44b0895d125e1ae41c98ef50a92209c3ed876b1ee503fe091870903ba2c1c6af88c510ee3dac44b80ff054f0cec4ae81a5834a0a9a07fcd5f0ac216a449786b91dea209c07f807b1c2d0cee2818897006200743a78a9103f2237c6ea896085f70dcc1bb866d02aa2f0c21f41dd81aa10440ee42a79a9e167452941dd82461c1c42d8a23119621f40aa88db128e255408181dd12ea19ac7cd81b7105907763838af906fa24d46bd889b0fbe0abc10088e503be41ca0d2c5ef19f105561b98377093e305a096c87906fa21ca094c0e5155d048e557835901cb10444f340d58e06035409180e5037a20c2072c14902462abc5798b4d0e0603940d988808247052400e802f02463bd43ef80f88247052400e802f0a8903961ab90e681b30d5c07240d581aa03640d287031bd2048c0aa88e6824705245578af3169a0d644f382fb0e060de41b9837706ea0a9c7b68775037a2a9c7d48957088a191c33b90c112ee048c19d812d148235941638a3f025208143be41a582921c0c1ec84ab034a252206cc0d502921c1c018801d1ac237a43ef81dd06a203642d185a90b5e25d40fc894711ca226c0ef848917fd03662b087df029235846f482fb0e0e2be43a280d90b2616ac2ce8c030d621abc24488d9128a224c4a182a71eda13c40ef88f30ef103661ba8947126a122406c8c108e8b05246b08de90e0e02e45d886b109122edc32089468d732be46af89410b3a19861be895c890f2be46a785ab088f25d41be894686a3077406a8af906ea0d442068447090e2ed405c8744890f0eac1d88bad01722e2a1a8c7df029235846f482fb0e120d642438c0b183a198419841dd81aa1f7c0a48d611bd20bec384870706b22be41ba81dd06a230446058c1d06620eac223840d0cc32be41bc8377160e31b4335895d0a12143460f8a6f17fd111e68481bd10410d460a48af906ea121c2448159128e25342058b4d12522fc41d58bf883bb03540a48d611bd21c1c1ba81dd090e12240ac8947129a164c2d48b4d11b625144948bf1072624f20eec1491ac2305206cc3ad171d035606c87df02921c0c1ac8af913ce2abc5798b4d02aa07744a480d5154e0d4433c897706fa102c51d4351857a))) (q (ReplayFast.packedGroup 6 0xb840d885f9054e1ff406c81e111090a9e1bc83730c8e43a429b8fb704520da20f0c2ad1312160c1ed8379095e130c4ac81030f1a1ed40ec894b0cee331a0d8c02906963d3466f880f10c22d3441a81b121ca22120efc0ed144d055601488e903c20352076c0e5063e00a40aa80ed090e26044c8857103be078447441df8696337c0148487106a0de41bb865b1d721fec69f81df18da19dc4a587ef05c20ac20efc017005222e442082f71a92227a0aac31f00520d2c66f801701ca055445c8835132225e415b82a70cae1fec69f81e111d2077c7ba41e185721fb20aac31f0696337c00b80e514e2334432a8675089e230c0aa848903c20df421f841511663ae415b80d705d635120f0c8d9128622b40f082eb0f190c7e208831e891323c41be88f688c321341be8854863f0c7c24380d4863f0c7c072891306fa241c66880d482ab15842c48154863f039418f8461090e2aba230c95d06fa25046688aae863f2abc38781eb94e219cc338844e82ab2a4418f40e581ca24bc0aa890303d61c3c49b41eb920607ac37e893a83d7360406a415581ca24bc23081eb0696337c2448155126912264108031003a00bc00b8a71115619cc3388675125203dc49881fb11ae035c0f08bfc83d71184072892f12761bd47b4893682ab29c4334870b126d0396208893501ca24dc0aa86f312750556208893502aa039449b870d05ee240a072c0e5127600a46c0893881cb055416480e519c624e2072c41107a20f6c0aa80e50daa189449a89330c021aa40f589310bea175c65a415588c2122449b8411126a138c1ed801d07a200bc1d18821024605546c0893b0df6240c16287df1876235c07b862b117e035c3028c088913224420889350062007433e8585091216ec498802912721c34379890312760d2c5d188d703f24162244c411126a00a437989391276121e3388a7088c300a449c444f929224dc1be8976887f20841be8828882b19c433a88e0881319d432942f385e622921c9c37906e617b429f43659362243c48f870b12350c1e1838a7b121d0d461a886f90de625a21a8cbab12c90d0e379870b12e10486634812118f90cf607c8b4683d716940f5433985360a84119411388ba044c26e432580f20f2218fc7b7150624cc2be897e81ab0354014892281fb00a407e899883d70f6c1bc8373063e19ac0f585f90a6d0c7e1bc8373149d076e0ec81da83a30f740e8430789c6362217ec66b17dd0bee01e8efc85d30ddc87142b1855635c2157c06b156d077637d81dc854f15f433f429580860e02147c3f51eb909f6334868684f70f0c83c4237883e3c2a110c3fb0aa908561a5827480531aa401441ff815a08520fec24d1da907be01f886283bb18c485b400f82ae003a06dc03901b506d601d827a825f0f747e5412b82ce3f4208fc63f1cd503961bc837521b900a6097802901ca047c5138b3d05ee1fb415c836705c20a9414c834b21fa04ac30981b5113a22dc46688e712fe22f40ff412b81ca047c59e8a2700520d2c3f6829921fa0d9c17082b9054a04bc17b837906ea39442af812b036b1c0444b8b530ae62582097c02901ca047c59e8017144d04ae47e8237116d047e20680e5005203f406a8af906f2007401283750822047c1a5812f126e26141b482c105862a84418808d0b0e01ec09588cd198216e45ce412b81ca00a407e811f06960da415c88e7058620c406a82c115420a941b382e1040207fc1108b770ece3d3469f812b10bd04be20886ff126a1bfc01480fd01ca047c1a580d506ce0da417082c305722ac441688e50b12352475c8b770ff60c7c69f8a2d0257034c0da411f932a1bfc4c640e581ca103408f4129962e226444581e11111047e0728123005203f457c811f21220cea08fcd95005103fe15481fe81cb00a416280fd01ca1fb413e40e78cc22502072c02901fa03946ca80e70255039601482c5075203943f681a5005203f457c83db07b20cec475866d03fa1a9a072c3a900520b140d280fd15f2039421380fe81cb0ea401482c5034a03f457c80e51dea03fe3f6833a81cb00a416280fd01fe03943f6883881ff0ea40d282c50cda07744a140e580520b1461d81a501fa1a1c6cd88bb0ac2164c09782e101fe03943f6897a81ff1fb445040e5855601ec40d820104062322014c0fd01aa2be41bc8377124e0a3c46a80e5023e243c382891b034a03fc0148913122e207c155812906fa159c483866d18da366c476888f05de080c0f7412981aa047c4878705111a246a08fc0e501aa0a3c46a811f081a240a08fc0d5025203f449388db1216048c4838af906fa244c6a7866b1626223c7cd82a9103e01ec08f41298246241c0948af881cb0354072428f81aa1f7c072c91f0e0203944874029834a244c57c82cb1dea241c1be8029120509f64c6870512e107f615c8345060e0d92096c29d05320da207ec0fd0daa04b45dc84111679077e1708366825b1bcc376899081fb2be4018801d025a03f40fe812304fa1f7c14788e90cce1e04848856112f20df40ef8938851f03f40fe812304fa197c376812d15f200c400e878121221584223893503bf35ec2cc81f903bd09f64a586ed128d077e36a83d107b6189413e8979131223a444f898103be1804632427d8dda1a344728975113625f415481df09e20a3c6b68955082a1c743ba87cf04fa) (q (ReplayFast.packedGroup 6 0x188e2e48ff08c2b107c22c460984861dfa302c503052918061ab8ae4826704cc6c345fb8e4e3d2a2fcc7291d1a31da2f7d06d0be916be6cf8ece83971c1c0e545ad8a7230020b5c16b208512a625384a90ce6411472e40cd819a051a2d5c11b007240fa2d4c71f05f5011601e881280270114009435180ce0d422d2c5c11c3516661ff85988b4711ec1b945a1880241c22cfcf2320ce11f40ce8e1c8b3b095c78b459988f6173c1b9459582f2319a263c11b175d0bae2e3863b08260bac77b84c685cb023c17241358ea61dbc09a457587fe11c404783af0b9e05ec4c18e988a8f081466487b90a8d15ce238840106e50d361a68cd48ae3170412686b700aa3eac1c684270a061f0c82e455586d640542e883728a9305b42a2c0c71c6a0de229fc4dd1f5e135a29bc11b207d145608d8c148993354c6d944c78d8e17d224fc3d10905007600e8818891b00746e54489803a380a243c01d1fb10d8e00e836288c30074443444f803a3e52223c01d2209045600e8114887f00743664415803a37f20cfc01d033d082e00e820a820b00740824413803a2fb21cec01d0739102600e8e0087c7007426343df803a42021edc01d1bad0f6600e862281c3007407043d1803a3afa1d7c01d1d510e4e00e8eb286f300747174377803a33aa1bac01d1029079e00e81e686e700741f140df803a037a019c01d00650d9612b8f0885d7007431d8bed07be0baa1b0c01d1e7a02c444143519b1636f21a1c42d09190cee3aa8d72866f398477f431f803a352c2018091071a0e2c290909d120a447a15fc01d0b8e2fb431d8403011e420415f83df0a9617d487b912c860f140c6d942fd86963ab217bce3704fd07c674a843902f607c440442eb84ba3a6a172c837087205ec4048dcd1f490afe00e85c7080602448948dc4856f1c0455242b583ee07d40ea867b0ca50ac633d82bb05210ab67c78c34836726940dd81b70366269a12ac67712cd084e7cc8f2f1f4609ec2c88d232199083e235886c83fb05ec74a808f08ee04420f4c14f03f9044600e80c700a231540a08e35035a446408381111bde07a407841fb893e127419b41eb80ce0fa470980031c0d07861dc8e4b1f2d076e00e817108ee031c72e8e351106014471784a91cd213240d8d1191bc206b20d2cdff0d8e3f72094c2a90af63a7a091c01d041e084c0194101803a264c86a86e481fb2d2c6a08a3481db06a413f40e7829a36dc84940e589a2264a06cc3f1076a0e8484f839e81ab0ebc741403184363132014c1651345007657c801d01aa00a4018801d01b2417c4c840d98cfa03b4207801d0cfa289c018905f01cd00c61ac801d01b20d2c0728561006203f408081b106d20d9c01488b905720b0455082e113223524474410181fa00c400e8a2681fb365406c403181ca036400e8017005200c40d285a9020100c60148561003a0f6c07689910b5a16542cf85fb2266186401840e581ca1e04073c40d01d9039606c801d01ca365451340e5881e365407640d9803a03f2018c89f1296234445c81db056900be5d280258236306200ec02501da103420782ad14e2007401280ed081e10341b286c506cd007601280ed081a103c156869503c20d9406c8031003a1b3c78f86c906460c7c050867103f612ca012cf690cd229c4012837906ee1afc695802f081e10440d280e701c900be01787df074600741bc802506ee1afc69580f706a203641ec8307081a0bdc60982fd04aa0cac0a28b4705d50096334801d004a0dd434083a30d0a0b2409185a301ca0234153412386ea19a434282c90fbe0e8c06c86cf06c200c400e802503f2048c2508343056e039404681290561048e1b9801d06ee00bc07884450cb2103420882f681b30364206841101da19a41a8812314e244440f582bf058a0bdc2f982e518cd07ae06c840d19c603b206cc3930d2a0cec1c980d9081e07ac1b2408b811608ca1c9c39301da103c1564393806200741e8837506a20d0c07284131d5617c42f68d1104fa1d3c8888ec902520b9462983ab18c10d0e207834286a31a6c19d43439ed20c1a19dc66911750bce190836685cb0b9447682f311a50c7e45888b4856f0cac77d42ab855644c2073c0e7056e210a17bc0e51086111c37d833a85d7216c42386fb10c90ade37e833a85632e5c1d68c58854f31bc1d68b9881db03b406c837906e6007401283d101fa19c41538a1b05622374160836906ce0d241918321222202cc5fa907d0a7d0ac606c82a701da286c07e83670ce20de41b98031003a0c8418e91111a610a9e07680d901fa19c41bc83730bda14dc2d0839308222aec15386cf1e3e0c747db40ed81b203b415880d901da0a9c24e80fc854f036455d82a701f90ac669580fc855b0d444ca834313190a9e1bc83770d7e0d9a0f5d11106cd077e36384b281db039407680d90676113c37a841101cd03b606c833b089e0394379844681b3077c06c80ed01aa0d2c1b480d5005200c400e82c10572445c2dd8b4883bf33440ef80d901da0394223870d089d077e34a81e101b203940f581df11c20df466888d883c30de41bb840883bf09e434a80d901da03941ec801d005e334422388430ffa1c2c0738cd31a7a0d9c18683230642051c07c80a1168e118206cc48701b105560438f3881b303b4072815503be279c014899106ce00a41a5827907b6) (ReplayFast.packedGroup 6 0x10e45818d07081e10142068997091222bc374868690f32fa405c8c7b10f2312443ecc69008a2e6243cc5ff0172164463d8c491732418c6374877876239121e2c3c5017521ce1348ced1afd21362068b588f430fc41da8b1b00b6036478385210832116c39dc2a10ab23baa1f3c73b07cd012e23b804a8da313b4266458b89da265c23084cc89b3265c26686731a4e0f5a109c3c11f46084c79784ed0b1634b2258ca731b3212c21ebc3d709b108f62df83ef04d20934168823d015116461f8808f14d6015406c83b51e0e3cc4218811508b60fe469e85e30c850abe79787e71f0a355c2c884f5055e433232ac7a11e69188e36b862287f30fe42388372882b405436843d795d6135a0a7c36703b9002e0a7800a8773024c615402d82de00b21d2c17d0ca90e860478548855f0ee402782af07423de408582990ab221321d0c06b074a0e8468183d7082921c604883fd10e23f8a157cf311cea0aba20ac29908290be626e84db08f211ec17c46619e9234d43304871a106033c68285a090db0dac22185d108360dca432c47d06e5218e7f683d890c3153c1fd8d8f1dd6116a0edc1751bea076a3abcbaf085a2f6a09ac47702e21512005c2d1031a04d439a8e85001600243ab823e90bf05240a8887f1775216e62e8247848e07346d58ef890af0d9c66689ee90ab086c62447d1831a0bc2009ce97002508ee11d80a88a9316642a487d0904f0a847f5482193f21bb44fd42f99af20be23e8c2f91ab610f44138d6e8c93192462347cd9022116c23f814085230cbc14b82908d4717143e8420f831a083a086c6a302190b6616d86a305b11a96079907b0f99152621a8e2889ab046c60743b7876e1dcc28c8fab011e1354410859904a90a8e23e854884471194868410d8d4a0dca016c28b005a40cc71a8223021a0a8a429c47d1f9121361dc806b074a03a47c2415988d6056476e8ecc908f37bc14080f28c13182439a48438d6231da067c3a11e62033a0d6c04d035900ce02783c507723e146ab806b0a5e110c20c803307ae0e82420ce710135012e0b8804a907f30047298c2882bf057c63345a58b4a30a2003c007184d20e65cc8835823630021dfc11b181906b611583be809734cc71a804b0359108620f842102891c761f6871c8cc310e4330471d806e1c72418c02101f100ce035841d08320abc019482d90223fe407c48298c96432a330cd4b1dfe14846728055011e05ec6878dcf0cc10ac62d888570b7503ae07582b10119209e480911c904710ec219848690430edc2a783fb164a1352368c36b04a9150636885410a6a0e3a341c52f0be9188e5b78ff717c61a0c3db44b78c4612dc596424b849623e23a5c3ef1c850d0e0a883430e9636ea357c1651db633dc357481f99ea3ff240dc0431b49206661d834712d51a7e7b086e10d3e0dca3e7c367199a2ca23e3c6690f8e1f3a40acaed0dee2b423dac5c90abd1a1e84686870f6a1c3c37e8b808f6b1a1c8468b350dea2cc23c6c3dd08ea11cc29885f48dcf2d545ac86eb16ad0b663bc82d90d4f024c1b946838dce1b8414b86470d0519961e990c686a311a435342eb82a20d4215fc2bf05d503f62b080fc82531994094474f9a021d3a32fc7050f69188e383878c8b3f149c32f42ff8802167a07fc2ff01fd147e28f86228a2f145c85c4813808e22a2405c0572005201e0be8cbc8fab193c3ea47fb9cf63cba33ec67d14d1067e049819e8c3f0f5430f47c78fbe338c11481f481170b0404545018a021f1c5a08b190dee1402356cb470d591fd63178ee88fdb192434147eb968a2d0c3758b408ef712943bd8f5e8f872dac3e18b6c8c0711e430146b985821ae23a7c74f1a2607d23ddc7050f751c4648686ef0e022af2356c7eb0d5a29943878a468d5b1c4435647eb94ae29543868a448f9f1d3c68681f48f932dbc5b686f116511f1e37a8b1c8f871bac5b740cf819e00ca3ddc70b0e222cda3dcc3fb06a63f923dbd1210f6e2dc43868b2c8f6f1c1c38286ff16551ed638886f916751e363768705165d1dfe1ab81008c572dcc8588b710de22caa1a9c35706a618aa3bec6731a711a1e8468d1b16d61bdc594457b8af61a1a2c2ca5514ae1bcc52d457b8af6161452f457b94ca15ec53041dda16a3ac468c81dd0dfe2ce23bcc6a505b51d9e08d80611c211d963f78cf305b51d7610d8c7a86030c045494755955a2aac3758aa88e8b01440b680a08d6b0a8422d8ab886bf0d5c756430195561bc4556412b8d6a04ac1af818b0f920c02350c19502c61a8238ec06100511c0e275818d1dad1abe21686af1be51b6e12e85fc845f088469190cd045e0a6c22d46cd9f6219ec37287688d73095c7da46b388d6056478246af9e361242350c4e91f9d0d461f480670d41000e1a887eb000636c2356c70b14911aae33b904b0889096e12d8f5085d71fd417546a789d61ab424746a1831a0cea34dc3ab082d120e7d890ed0906192c29e468d8db613ba314c093018e00ca137c26f0c51199e12c86668af32dac2068b548adb15b42bc468b8eba43c2343ca2f145615dc518467f807a398c1c0467b853a35044b746678a6633ba330c48905f1197e12b8da88cbb057460a41238246157a32dc6c7224d196621d8e388caf10e46728e7d1ba5195621c84892249056e235815a8c7711c4850462f80322b122d1c5cb0b45))))) (q (q (q (ReplayFast.packedGroup 6 0x30a40ba807290df052c6008c79007a0eb429b44218a722e820a5c421173104ce05f814b031a04ca210c42118d107be2e0824f03dd10862108c008a130fb40ca84e708ca441c73b44218a1231bc3fe8c7d02ba38244228c7b10661cb43e0815d084231dc2168e5a908b019c29c8c78906310b47f7450d8a1a37ca110c5030442408a284cb9918d231f44188ebb180231ec284815d0c7220aa418cb990ffb02e45e247f79f0e360a3b4c6c7092e36bc12e467b87ea18f42e385250ed219ec08042818ce60a023b2c3f50c7a171c87b86248dcb3e346808efe8d9b023c1d746b58c96409a346c5c1049e219a110c3bb0442153c31f8df719c216c233ccd6f164d18a61e0891507ea016443b90cf0b9e1a3470a45db8c7e0fd42a783bb073e18947758db488e73aec05d431f812618a4246426f8d6218e42ed41ef8c7207ba075c26f063e11cc075426f863e09ba1a9c29504860d4a265c09308ee0dca260cadf159e1c1c56d439d877a3cc41ce41878a7a061a23ac2e509dd11ce04783f50b8e0dcc31e8ef70bea1b04372426f87ea171c04783730c7a05ec23986b504de154c5f2882309590c7e1fa85c7011e0dcc028863d02f6113c2398475092610346fa8d0f091217d46a984f5089230dc3fb8679106106ae1fa863d0b8e1304265837303560c7a29ec63d0b8e33bc19585f489b30fd431e85c70eca1b3412b8eae89770fcc23884ed09b10cde2e383f5011e0dcc31e8471066e126e20d84ba866319c427a853c85db171c1fa808f06e618f424d809f1d5d03ae1e4828e809f0fd431e85c7006621b40278fa307860bb413d864f0ed219ec20d87fd1d5a0dcc757825d05be007c07583308cc306cc4cd86611439127e24f8372873b3e641ce8f2e8ecb1da433d8eac8dcb0dcc7728488845f09ec1e1822f1f311aae31e85c70d8e3d4471685f504ae1aaa224c6e50ed10bc60c080a3034e171c1fa863d1d763e647978ff30aa6442c1b38ccd05e20dcc2278ce508920772178c84505e221ba372c6e509120a746a046838b8e18f47a882570d8e17d475d8f99077a3cbc1108ff30aa614f4325844908b62c8c18f41a588ee024c1b98659034912ee7818683088506c62e3809307ea0dcc24084090c7a031c0b6876503610d4e2818cee81570fb431e87330f5202ac25d82630daa0c7a0d8cfd706a606c2436cfa304f614bc22147cfa02a21b2330c117038606f2157c213055d13363e7840f163104d61fa8660822304d40b6811117e90b5e26682d690e70c2487941bd936e29fc0de8a1e902f359c7b881468f9b027c4e44575932e313c368442189da205a1bcc4ed0ae90c4e1fa840d120a3eaa039c3f5077621846c78073084240d43e642d787ea024c23b8171018e220c7198e3506f20b5c7d3898301ea0c4c7ee44cd89da0fd4049887285d70f4426642d185a20baa43cc5cf0b9a35bc1c7487780b20f048678ea507150a8e1ff82a290e7166423b8093130642a2432c24f1145202e05e880a908f16646b741e783ce0232412cebb0ff5205e1e389148397072c2f040cb8032032a3e8c641045606b454f810b207518b6242816503e5076e3a281db14f202e408883f30fa10446063816d00a204444238b031f4e18b2409c41114a1145e7a481750a2d200e1e38eaa8fc31fec15781308427013c7cc821308291f4653c82a28ef30fcc0cf476387e621923a1c427132d1ba613489dc822b01547c4808f14d60fc41da8f0701b23cc421a81150e2e116a316c16d018e05043bc8fd6847702540b28bd481970f04867838b0a3214a4221841d2025001604d8ccb0c5900061f782690196093c002800104751a8e13480cb049e00147aa8f4a8ccb28042088a10882b0ed47838415071919561d486548c5311fc24085311d3516466ad8b1a80ef024c03b8628838f071c401458b8b1627dc20689fe8b1718c4207900c8a8339e439a8e84826314b409887a08077142c01d821b0ec5145e1f9858a899b016c2a0411182da04421a1c3ef0d45092e235834282af055c125448987ba19920edca7903b50c7e1fa8e6c85ef0fd489642f19766024c0a9808f02962efc0488195175104ae0b3812a85c710dc88d411181260442120c51719d1071620082f6836b016c18f4197885a204a0bfc3d10d9104167c68d0105e901de0828076826314b402d83b501b23c1c58d84530a6a110a06dc3ef10e503166a98ce8815316fc128863510490216129809c80272f1405c808502ea11dc0548c490bfe09cc093817507de20e46008b9900c209a40094085817202146248e9504861f446144085810a03140bf8c01173230a405f814b112a065c213899718f103166008b991852319c0da87430e9502166128bfd172e06343a5811b017e22540a587350e72065c21380850ea61d6c62f80db026207144cb82e3018902a674a81fd18aa38d427684cd062e262a009c2410152205c0c580130e6909060ba82f10482090c1678f4700323a2a120c3ef0b8a09a40e68241015507c62a685d0801721e45f48c7b017207c40298c69001605d47a38df504862e6469b8c7c80173d2463484891d2a090c12c8b990762002a244cc691732300443b8c28826b07f41f981348017319c0058b93185e00f43f0400b98fa0fbc2df800a83e331ec05c85ff0b2207c45cc8c6f1c9230020f8cd4b1e92023c0bd81f1106e) (q (ReplayFast.packedGroup 6 0xe03b80030052001c637806707d2011c04d8c9d186a06340f58e85192e1cd484d87530ede055c6484007805201dc0038c6e82570ea469e409b808602167038c28800f365c00340298006102463e8c6f00ee028c02382d7000611f404280291922094c64880770146011c16b8c97000611f40638f4b0e5e1cb43c4875b02550216051804705ae011c23e80430052019c1f48c6702c6094c0428e050e5e062c3c48fb3059e0bc2014d0330316093c0eb4003813601dc051802917ce0a8c6c387350e52000c4888ecb0361000e0518be71b0e1ce43ad87350e52011c0628c9d19320c1c61a814d0006090c40386a1192103167398ecb1df2310c0b182430c7a201c6184029813601dc1fa804701460b5c0148c95194a328464f863d034d00a604983f50362010c01485c70c7a064c1b983a90756118c240847f051e138c06281a71036132465740c5995240a44518243018906c664e8c99192e0c1c0d8402980ce0fa4658802919590b5e04983f505ae11dc2e383728137028c04d8be700ee001c151c39f1929001e1f48d870e6a1ca480d800683af21046c381650e6a379c64b409b80ee011c2e980a305ae075c633816304a6026c393872d0e661f0463c81951a5e361c64f41d7808e174c05182d700ee075c637816506de0fa41518463049e37c42fd42a380ce0fa42e980952066062c4208e05008642ea0ebcc971952219464f4077879a2f14023837900ee075c0238c7d18de108463b407783ae0f3402380a3081201dc5ef41d78146011c1e68bc500ee0de46348c6f18ee30a41b683e900ce0e0203bc051011e0fd40b680c708fa067c3b182a3017202840a285cd061e03c486b81d700ed044602880b902210f361e68bc507c6011c0518c7d18de31dc0ed842194f230a4168c2d118cd0f8e02380a3017203ac63e43cd98de31a45e283cd00ce0fa463c8c771c1a170439e8152879b31a463780a3008e07f463c8067078f0db42d243818b8215020d3c36d034d01ce1d8807286a702540b28851084e202c81e43078c7a3272178c163209109be4c383cd04dd096e04a81748497180c67741b189ce06c20c9c3f50b8e064a0d8c16500ce0fa41b7819508ca38343048840834f3ff43d487331efe16f428441978d6213ac6b441698a6243220acc54b1b91054e1b68d76829729e4028874504b206c2099c46507da37c47ef8c66808f011c63440ab89ce1f2a023c047180101ce393878f06a621ea023c0730156011c03081330812054c1fa863d0b8e052c013837302d2388a099c073008e02ac204813302b105a62e383a907620eb414784e302d2176c620824b195505a664f824b18710566857848a8267102431e85c70d9a34f45de83a91c8902ae600807307ea171c0cb81a7026632a421681690156056423186a7187d04ce0998c76834f011c0cb807307ea171c2658c79199e30a20cbc04700c201cc1fa85c7034e0c1c04783730b8e046c0cb825b0bb60bc46548749195d0bc601e8767194614da12dcca10ece327a0d3c0a300e60fd42e384cb17ce069c03c81270c7a21bc12d8367023633344d9419787ea18f42e385a8808f011c60041939dc63774121878f0c0a33ba099c465015710b420b81931dbd011e039863d0b8e02ac2048133012a054c0a584410306011a0acc15910a2064e27183a9051d011e20488330e4e1cac39687510e8e1f040238b9f032e2e52023c04710661cb43e0872b0e8e1c9c3a8840902a60fd42e38c77085a105c0cb884b075230e41b9828f097a3e62023c8330e4e1ccc2048153008e0fd431e85c71bba381c66a83a916f6098c147884b07c61eca0a5c0951a7a0ea46f6885103021d0a099c07301561024099814b01722e7c3818b94829710245ed8703177904ce039863d0b8e13b43668d3d075e2e241e390f50d560d9c4b140ab80e604cc17880ab0c7a0fd41c080950b8e20cc0ae87270e5a1f040a58ca9194210b46f98ff30a06138c2f7414b8f521ccc1fa863d0b8e064c2848ff3193d02ae31e85c717422e7c0ca84e702c21194055814a870302e45ee8bdb17ae0ef43fb42f1826601cc1fa85c709960e041788ba11bbe2e52178c095014601cc1fa85c709960bc41cfcca11bbe30e21c0cb99014601cc1fa85c7099602e45eb82f18d060bc2099c07300ce04cc1c0842100ce0fd429c8ca90d3632bc27788028703019c1c08ba110622e7a1c0c06701720c1e5ee87571fde2f6a099c06707d2011c1fa85c70146132c5f3813302a63812099c0a307ea171c2658be71b0e1cd43a98307011e02e41b98b9508c604ca183cbdd1ca62ef20c9c73309c60fd42e381951cee02ac13184630f660dcc0498d550e35052e216878f0f7a3564183849080eb3b846fc407398d231f46008073029631ec67e83b10f321c946fc40738c7e158403983ff095e052c0518381085a064c637854f0fa60eec369811f073e008403a84bd0c4e205c245c89518510e060a580730c7e15841c08c6f077634f463b4381895e064e2ff83ad07d200f408d8df909161c8438f81930f221ccc3cd838106fe335476c8f530a0a151a039c07318011d261d8874880e701cc63c45a9a18616a2039c07302961d9c63b407380e63002437c07902eb028c05d407398f2052c03980610a7101ce0a5886f180231e45e28c6f007a028c7c985370e6a0ec43a98c7b1ca6) (ReplayFast.packedGroup 6 0xcc1bd8003000231fa019c03300a2030463c8c69180231fc013803b1f0631f2060c051006631e46348c010fce009c63b8f830d4631f2028c033095e31a4600827b0fce109c02840bb983600ec60c408d87aa0f742a2407780663002027ce8d009e1c9a026c183149900fe5fb8e8c806702540ba803f01a23e641de804d00ee007c75d87fb1f0a00cc147841909da08ba03bc077009a00fc06882af18fe31247a78c6880ef013401f80d118fe01dc04680bb0426335c62b40bb8426325a046c04d011a0d0c62e408d90661cc4393836d0ac2013401f8f99089601e41c884171be60ecc3d187a5011a030463187ad0a0a143c05d40c1885a0db41f785070a2602ec3a085c30f5e03041b840bb88ce11a43c1408d807e2dd432084e322121aba03bcc7f009a023463b80770a1a3122046c0d1007e02ec0468c96817700cc3f0408d807e31fc0268f9908960fc41de80d1041e397c062808d193632bc05d8c40818b315c6128c5f017707843f0408d809a00fc0688633011a1fec64e408d806631a2035c3d10ba1013603580eb009a31fa035c04d007e0ef469d809a809b00fc0688001011a01ac2ff804d07e2009c1ce408d877a1f447cc406b9e5e0ef47cc83f108ae01ac0d6822b0c8240ec54f406b8bfe0134035808d1f2e009c067408d8b9241dc65d90470119024e0498a0b0b022712049c57d0b1226fa042ccb31c923292027c7a90e660fbc073403f809e021401f8c7f18de31dc7518e8c8003000463e404f807631f400f808502ba034404a80a30c7a171c1e280930306013c0ba83c31f4621b46968d0105d206ac42c884910ba20ec2c18c40809f060c00f804f02e9024e051801f07ea02542e380d101260dcc23f886d0175021601f80c507ea047c2e384cb010a31ba08fc0c501d700ec63e40c5823e009c07583f318fe31bc63480670002031463e8c490c7636ba08fc84518dd03ae41987270e6631bc1bd80031cb231fa073c4e708ca065411186071ced03161f7826919da376a055c36d0f59029663f863d18f9028601d8c7e813f0ed4637409b803e31fa03bccd718c10016127800480eb435c0aa40738e461d1c72a406598922e646378dc718f50156624875d173101161f6819501563e4a020c4931f5500ee01d8095014602ec01d8045012a174c25985c1003e20947d18503189201040e68ea70ebe1cbc39387e30ec21c6439985e103ca364c11f8c6f0d220bbc154826704ca0fa407382d300ca1e1a024c21b18b10116022825b00750116022801f0a5a3e8c290803b003e09ec213804900a2009c423405198ee429c63c404998ee30040f78c7a808b00ec04a80a3017600ec00f827b08623e8c28187e70786352c12785c1008a34f431885dd06ee1f945f99074808b007c13d84310fce0f0c7d1805b008a3e6403588111972009c0f3404598f216b40338c6e807701145e2804901722e646248c7700a231ec358803a80a3007c5cc8c7700c2170402a83c116c60edc8678fab09c631bc294857106de0fa41a68c670a82098c614862915c605cc6008839088605840e3841d21a5012600f80b9011e31245cc81cd04920c4c0308b6318f639940248c6f16c220e2024c2490a16086c3458e80808b01145e285c1003e0fd405c8b99009231e4028819f074205e461482d118dd01465cc808f090a174c00f8127180220e40b08f3f185242541758c670d6e09344ec809f1359012611187670f7a30046978594808b007c0288073008a0ea41da83c307fe31dc5cc8049180231bc238807480e701442768c7680a3007c028807307860122039c01f106e31da028c01f008a0ea41e18046808b007c1fa805b0089012600f8bc5026a31da023cc0118f216ac5cc4045871a0e2c2908bc518ee023c171402980c2391a00fc00318d1001e0498d4308fe1204063863d0b8e015c72785311b9217d433a8b508007007c12d802900060ef47cc8007051e12f40138d42800f001c63e4029800e007c0148045009218f40218003008e028c028806100e62f9c48882391d960fb4393872b187e32a439987510e4602941318805195e21d41d88c5f00fe045c1a940738006171c0498d430bb631e431e800307f63e4c0d3873300e632aa028c00307f62e840d38b9e80932e94658871d19590116003801f0146011c16b8029018a1c9c39980451bbe31e2022cc3f1f262e52014c003000e3e6422583bd003e0fec63e8c791bbe397c614880118ed007e003801f00521ff45e2808f0b3231f45cc8c7b0b8e18f4174804502d23122014c0070006011c05187fd178a31f45cc8c79011e076c53c80eb032a01847c983ed1a8630a46338c770e6a1ce423181510676139c3df875b1e66123a00fc0070006007c2a78c7d023e0bda00fc0030776363c22587d3003e005475d804710c2106420f8d0f1a862f7c5d28cb102f612e46564007800e010c0148c7b0b82093c80c872f0fc633ea014c007012a000c0518472800f1ff45e28007005231dc6148b9900c2000c02383c718f2012463d887d19fa31243cb878f02f21c643a881e918cd01260c6863f0a9e047c313826320ca1fa40524029973201840238379078e31e2003c7fd178a011c028800307f6028c16b816d18ee0284121816d018e01445cc85c1000e31e423e8e93033e31543528c49059e109c0e6876d0091001e1f690f902a5))) (q (ReplayFast.packedGroup 6 0x6ce33081b3037a06fc0e089b2839b18dc00641c79a2a154c17141b9940e15ac50541b583ba1fe408041b1894e3f4c25641ad89c606ae0628eaa834f0ec401b8e8d02ca3ef20cfc64720a503360ce80cc832b051c0108fac8123103c0488f1d21063864761860d0fe6133c223419393da269c3328a0506ce0c8c0c6c6eb1405061614d829f05420d8c29f417b821a0b7a0bcc5cb02c1003627486d702ea21340064175881e10445a2405180a215e20b7c19d05061fbc429416d96623d34532416987a21dc20b0c09107ee0dca0a8c5c70f6900a60088c690ac2121403c8165075237ac2818e8f0e561e4c01b837f215e04dc6248c7f080210340148151185214ec007911518cd05460a880110122028c200856102c20f247e683a708a631a420783a9026e37ac2818c4918fe30a428f8653001e319c361912682c300448418c6e82bf158420684110cde15b20a8c0110ac205940a8809b02c201c45de815f02cf02443b1861d0b4105860b2816110be2eb20afc1650136054404880a3080201c4841840d177a06742d0809b02a205940af847d1779057e85f84dc8077103401d4159932e106472b41578b5e336a0a9c6690d91052e1a2830b05b104de1d89004826b156c3134085810a1c2437e8abe82670fdc04883dd0c3e019c27041318826171c31e8091013619ec67787690be9047e1fb80911f22129208ac4b50021044e7ac82431df235d439583dd0f2618142fa411182ee0b62078c4090d8605643b240eb87ee024434f40e794ce2ccc7a68aee81bb3d2c67b88a681b7136467740c587ee0042060c1b5082902ee1da807100b621c458d40b980f2049a055c3550201028e20085a2814333fc16f834f0165026e05a8010811f27ac58c81b914f9021654c86ef152d01de1b38ccd0c6e13ac49684cc80c3018c33f40538ce605fa028c40f08222d02027c63d1d41012e7c68f671c59011e0b780f4808b1f146d34041812215ca01dc4c515990006000826a807304dc7158156805b008400a80f0805306743f8401f807200a2009c0b7002300045f4400d8bfe12bc2748622801708a47da4003801a0dca000c00318ee028c000801f009e004c7a4802d0022319c63c83f301722e640058061033e08f4614400b809e028c000801f0026023c005802d18f200442e98517185230046348b99091639143a5842706fa1cd471682770d524092016c04f0082000c63b802d095e004401d80a303fa31fc7c98c2900161cf4237804518d1002e00080a3002614b4005404581560042020c195003e011c0278c0107da000405184e901722e6441c8013038e3d240af401f814200460228041009e02e40238c7d011e007c1ef828f05ca0042020c04718fa013c0478407081a011400f85c70082374a022c047014601140ec8001002631fa022cc49009e31f40228047800631da022cdf5017209640298e951e8e0bb463f800b0c82149c78484a1008a36b4492404598522e647228c008017028c005403382fe0f44829402982360372006c1d100ce135a001c00318fe013c006808f090a007c07585c70c7a29e401485991cc23bfc6d085f4805300a4016c04f01722e62014c0eb0c7a0fd42e3804f001a007c051814b08ea0a3c0478373090a43b486283b51dda1b54231804518f10036006803b18fa013c006801f07ea014404784850b8e0cdc31e837309363eac008c3a9008d003663f8003800605441f7804f001a014463e8b9900c21d2c778873518021d4c53c901d18cd000e6148003189200442ff804f014600a40ed8115017243146378b9920c631ea014c051173220e460081611852000c62485ff009e028c03c812704e609a44d081730f9a0914633401198fa000c624804f0172012c5cc4003800630a401683ef00a200a46348011173100b604d80298006013c242802d006600a42ff803b0176310c79f80b9174900a6242804f000600b4019852d026202e40148077001a30a203bc04f18362e9c79f8c4480d7193c23d80670226135a033c47b0d3a0dca019c52d04b237d43338d3b0a6636bc0c2840d080a103c74d91030bfa3c0c19184190dca0f5c3708686805b013c6f1800318fa00ec614800d18fd00a660c8cb5010a2e92001c00318d200a4027802d0076199c63e402d8a5a31ec242813118fe31bc01686551a7500b6242813118de31fc2968c7b005a31f2014c04f212a023c051816d017237d404680330ec614b44ad8427005200ec3d08c7f18ce31e46dc8c6e8053324c5d28cb102ce00a2001c37b009e4254051803300ce000a019d0950ef20442001c37b090a1104051800304e60db4027808f18fe31f48578c6704d204cc35b8c7915f60fcc019876280cf028c1bd8003009e09cc24281db017211040938c7f215e2e6441a86e880a302e4027c0011789012e03080da802301841b685c50a810036025800d07de0044025c46b0b7e0fbc2a087ad00121d6481e40118022384a019c8cf00d500b613483e71cb1000612d8001185200cc1bd800318fe0fbc739818d1da21c9a000c03306f6000c63f8077000211f47a78f29202e312463382430059000663c805118de019c019837b000631fc1f780770002010c0518195009e228c7068e0518ee090c39b8163009619643cf8c67086635441208c7a80a300cc1bd800318fe01dc000804307e206940278c768003) (q (ReplayFast.packedGroup 6 0x441da8f131a423862099c01101ae013409983b521063c4c70c84b50c26348440781e68267009c008804f0136035c5b1804d07ee07bc2078173025a022c09a8101026612cc12f85d88267009c096813506d204cc4078fff00b60bd488b81f503aa13f47a682e31ade2a745f08188826b0d1c1a58135172107be06b8b631f462e6458d838d04620164093883518f6215404989ba83d714540b284c683732d2c63d40cf819e283450885651411033e06781b881c726a44d585d71359035e07180d6826719342e78eec81c7004402683f709de009c482404d80223e8c5cc8001003a013427680d701c60f0429690cf0c7e1dcc02c8127168e060c60081331d42097c259811b133d04ce0088ac11e0611e420940e3802202d4026800101c60164206838c81c7035c7c684ed1f462d1c0c18c7b01c608c40998b1a81c72934205857a81af10341c4404d80023e8c5cc8b63009a038c17a8eff1ad608c409380d703062d1c63d8c0110aa07ac4ce8a290e9a289206bc0270002265c71683df03020cac19484b318f6300442a89b9150a035c54340e3804e248400880b5004e00447d1800116c601341c38133087a10d47c6801d07ee038c0fe8367101e330c109817f03de0814107820b1e2e2df2102c243040907be0fe836703de084e677863d0b8e0c842fa41ef9f4607f44078cc306ce038c000804d026607bc107cf4d06361fd412f41ef80223e8c000804d070e04cc0718435084e00745cc820503dd082e5448a8d0e022a2a102c2b5096507f601380111f4600045b1804d026610f47c683f703fa090c677817f081e05ca0fecfa3084e2f145cc81ef806e000448890970e5a1f0463b8027000213ac72d8f010d66118c8598c2e81c700440138fa300022d8c02683b5070e04cc21e84351f1a00741fb823103de038c0c3820b02fe08cc16088790ca63fc40b98d6303cd07be0088fa316c60ce426f910f046201341da801d07ee21e432981611fe2083453a802d081e07bc057862105f107be0089099016504ce093809b026507ae63d8231081e15ea026c02716c600047d1877316360e341c4823100b23e344908c7b168e01320f4ce671211079e31581e70e021bd43878b3a83cf079c37e87091709079e59b86ef1671059e3ca81668327064c1f08adf00f627620c9cad900f6064a0ecca21147201ec4cf413d804e043409e90310ca506663ca8d20832b004401383f709da11c400141898cfa298c61e8a648193032428d41358b9a04d2076c0ed0021061614d8e2682f7004423e819d1ca2065413a41798dce05e45af86f316b505e637686ff16b905ce3db87bb02e61c243808b3082e71eec599870f16fd011601b804482df12dc3e4416780220a6c14f819904fd052e008848102f1033e2b18577141d012e00880270802012c25d863b132d012e0138011080213b42d1804b033a0a0c82b87ef1566008485f85a0809701e40c086c7019e00440138d3d0d8e38b4200847109da01e402580030736087c32d8231028f2a7463d40cf8022009c71680410b9210042768471081e178c2f3863b030a000c3bd8d7900e2420c0678cbb03ea017205bc011016e049c099cb4703063004008840d016e2e6408d89a709d631da088ca0514061bc44f640cd82f60cba065c09b019600440008111071a0e246bc80150f2a1682065c001021e04cc008847d033a051c06580cc826700440ce9083021e1fcc2a882268223004423e8161033a100427081331ca23f0a087c01100e2059c84140cd804e0044000847d0802043c0eb8411050639fc0c28e51019a1172087c011178a02dc25a84e318ee040e5cc8441024e0594747872d0f8242bc41a849113fa1c1c48e405f9ec644ac5e64001804e004420480b70002017c0ce847d04da10040b08133021e051c16c903320d205cc41c8127062a052c0ec83d9050618442e6801d081a079408882a70205044625990bb00b62c6c12a838a820727ac4fb870713f1017e013801108fa017c841840d07b20a0a02fc01100e21f4c0b34025906a2732000c011033a1004059802120d202d403680151f8a1fcc08880b70812052c000818905b205bc3f786cf05fe2c0c2088d7901ee1f7c0ee4001802210047e2819d01660084834814b029202d402f8023002a02dc204847d20660b5418a812704fe0a94012800109663d0c3a78285042e2f145cc803710723702000c01108fa05840ce840109c2186c05b8fc501660084834814b0bfe049c5cc8835139e26bc4e989c91396040c1028000804b00440ce840108fa3f1416a827f016e40cc09380b3004241a418c831502c217340a580b500da01bc01180150fe62e642048d79004a0a0c20684110716189c2ad8f430966130415383bf03cb27544ec8707139500960138011033a1004059806d0fe61174325847d1f8a0b5413f802120d20c4418a9033029602d40118015022202dc20484c306ea12d41d480251e8612cc0f24025824e2e6434082cd042e07940f3802501061c843948bcd1d1e32b20f3c24f178907960938b9903c320d40edc9d1135e06ec4e54111804e004423e819d080213b47a083af1cfe1b7c1ec85cd1f8a04440ac41d98632370a0ebc027002201c423e85a10822111c6d1828283831b1c3208364837b0044013840108e213b435f84530005038600880b71731037e06f80e1094d) (ReplayFast.packedGroup 6 0x7ae013843e83d3009c38b41e5882600420f1c02721bd075673f80108397420c00841c7804e0f7a0d1d0670021068679b8010833b4024008419b9c6e00420ccce190021065e0ff8010832b342c00841939f9a00420c6cfc50021056601383da827b1fcc008413b9f5a004209cc02707b104ce79280108263009c1e841279d3a0042088c0270725042601384f8820b21fc00840d9804e3712068c19b002102ce059801080df01bc008406d80da0042067c4030021032e013837280d301a400840c1833a004205ac1a3002102c60d08010815b02b400840af815e0042055c0b1002102a61fe801080e301c400840998e5e078c395404d808a31e200cc0030a4a31f400c804d0136000c2968503006a2d8c2778027002214b400980030a06026c0268019006a14a41fb852502fe2e6400e887704be12cc41a81271086276201acc51179e32141288165032d006602683c1003234f431f8c7e80330044013804d01520f0441b809b000614a428c852d00262e6428183f7003231445e78c8b181209447538ce509d2057408d872f0e5a0dcc3f1875b0b7a072c2ee40198022009c05483c10136000c29285290a3214b428183f71e4a33941718373071616f4480825f0966006401a8bc501321094397845f0fc60a6c14f880f0bc21a1408086a915a5013602680a98006149463e404d81362f1431a85bf0782000c281852d0a4a026c0268093106e02a439787e320dd02a6753883317f5024e5e38c830152312a026c0030a4a004c5cc8503005e00dc746872f007f1f8c8308c7c805f026c5e2402d8022016c1da80c11c31000e00880b5178a00fc001838d00b23002001cfa3173200b4001802f18f500fe0658fa3173200b40018c7b009a02ac01b80d10236024c1d483b5010600fc64f40939f46049c0018c7b005a2c6c1c48231202a26fc4dd80930ace39344e080d90aad032e0018c7b0196041431b80ce820b202460040cf80223e8c4048127009a000c63d802d1732057408d810504622c6c17a80bb081e3b1411a80ce820b00440138fa31012049c0018c7b005a0fdc4df89c3133a103c1c489bb0932024c2b383731a3a428c4e040cb805a31fa055c0371e5631fa026c011000631ec05a802d1f462e6442a8b1b178a00be63f809f006e39247be8c010f3a20242fc4003804e00447d183c10a5a433c00a83f7019602cc02c8127006a00641c480b5005a000c34f804d086210dc08281090d520f4424b849d06e63aac25a85bd0d9618c435f84fb04be12cc2db802f109e02aa084c02700220f041c490cf002a0fdc06580b300063e8c05a852d003200d402c802d0d3e013408284370862044406b8109170e12ca088c01107820e240268437086214b405a825f0c82379483f40d7804e00441fb810d014204f41a782d901ae1044805410995a60d9c6a391010309041601387df210a0b1414b818509963a1c259825f020a44042308108820b132c74385bd086e10c4093813d05b2035c0fd81390c621aa401780ab9396276c37e89d0805f2e640178867098d013600883f7005a000c867805907820e242778eab01560132074c11101d2286438489f281d31bbc37e89f0809b004401383c1000613bc25a863107ee0e247558053005a1a7c8678015019602cc7d18059024e02d45cc80e9009a060c09d855481d313bc0f590eb019b28140c68664809b009c00883f707820e2400184ef1d56014c25a802d0d3e204a001c011219e00541fb80cb016601641e08389016a00b40d085a1034603341b5901503062d1c3718003082200ec06b855f053242145e040038022009c80a83f71d5612d402988130cda3934026800280a7009c02940cd8022433c00a83f7019602cc0d08fa300b2049c1e083890a5a02d40168b99032a13b469e804109a635e40748eab0c6215342cb859302b212cc12f81490946079c10583590325032e0088027005a0fdc05780cb019a3d0403390be819b004401383f70782032c1c480cd020a04c420884932062035a098c011019a02bc1e083891f020fdc016852d016a3aac13184b304be12c463c410587820e240168cbf01ae190420881050532082484285b6820b004401383f70782032c1c48437086202bc8678059003214b405a802d0ca6121c08683d11566097c40c829104e10336016879503a9032e06584ef0022032c867805907820e24296802d1f460fdc75584b5019a02ae33680aa819b004480a81991cde32fc0f485b681970044867805907820e2480a836b015e14b405a802d1f460fdc0658183168e42fc08284b509ba136c0668e4d1025041600890150822035c65f8e191c9a07a42dd40d78b6a16c41649084819b106c6b78f028157009c3e7408b804e04e4066404d88363394221402d8136035c5b18fa3173200b45b28f8d1a1204143c08f67221620d41c4840f0966097c0f2402d826600b4008802707ee0f4406b8071076a3c4c0e3828f146500b6008808b0266026c06b8b63009a3e8c1fb802d081e07ba016c02700220f44343877f101a02ac08080b3052e443c581801500460e3c01681f903ee0c9c13081311b4100b60138011002a0e3c1e881fd04be0d0412e83270826171c098802d093507f6013867319de11840bf88091232257a045c1330136035c5b1804d06ce0c74109832105fa04b40f7840f011617640fa84b283ab)))) (q (q (ReplayFast.packedGroup 6 0x1e1436c87131fea030a02fc02d1d1e1cac39182fb20020eb40b28deb10a2109c63c82171d1e1cb43e0872f0f12045c2818165005a0dec63e8121158e09e41458c67049e1adc1818305059e070c0d1815b185101660188c00809b00c4600802d005e011401e804d042e016463883ad19e2336c03082430e42140c67787290f22321402f8ecb1b0a055c3208ce902922444213844b0bfa0234361881c80b301340168217005e3a3c3958723200231ba026c02d005e01140268c6f075a33c466d806104861c842818cef0e520164747805f805a00f46408f2b1909016e7478c7680b300bc0168c6f075a013466d87210e523b2c0a4804512220414063803d0f22361421380610a0633c4121864119d23a6c2fe808d02821b0c720881c80ab0f746e78de4809b0134017804500f200b46378c7718f62e7403184eb1d1e05943938deb10d61e6c2bf80511aa2442c63f404d805a00bc2e98045006200f41b6856118de31dc1d6806309d63a3c0b287270e561cb44288deb0e461d6c3e084290856140c17d8351056604640e78713009a319c2ce8c490432141c3d786450e7e1c541ae818f039101360b28e8f0e5a1f041a887270f36018c1d6816b07963d4c1ca84f119b901266e480ec808b31bc04d8031005a00f41d68063008a1c843ce807f0102045c08e8119178a085c600802d075a0314024819d110605c40638c79034a0f9463e83970f16150c6248289032d01260168063075a121402484ed185231e40a68e7310a201346f54049805a0eb4600805900c612141b6805502c2129c25285bd029205f435488511d9637ac63386630e5e1c9c3c480490f623b3c1cc882f0ad2080c3ed876b0f0a08741ad8aca80b300b42138851029a30a202ac471005a300403183ad090a30a463c814d1ce60154428804d809a1c9a02ac09b005a0a546f587990292058c39880f5095a319c77c828b03bd01363a8866307ca3efc7dd839509e61a4c70f40498cc6018c1f28397072a1d04278846d1c3d01160188c010f221ca401683ad007a01140178e731d963be478a82950292058c12184270a06319c7888e31185e1e2c6104045805a0eb404d8bc50f221ca404d802d1d963be478a829502c6090c213850318ce3c447dc84b2806331bc04d802d20d62f12016c00318d1007e1dd8132803318f475740138336136a004c0850601001627b883c8007026c5e2801f00b2002400c80131732000c0628005084e0e1421a8439005a01c408480df00922e6c6c6804503d200c2024c01f000a10e463b8013000a109c5cc804518f2004c00f80050872000c29980eb0e4e1d4433b843500b20e1401680710212194c0e58019018a043c124847b1e623b0406580a7027a02f40c58f19185100b600f8005087210d40018385084e00240098b99003200b402a853301d61c9c3cd8c7b18ee3df40268591003a31fa016c01f000a10e421a8003070a109c00482170032004c5cc80c518e631c40248591009a01ac00e8f2d02bd001600f80590716027c00480130032000c281800500aa14cc075872f0e5a1f8c3e08c7b18ee31f40b2826e800b0024009801900aa006463d80030a66148429a80131732018c00f805907160ea400480950a06031411e8ce518ce032c0b185bd000a31fc109844b00be425c39787270fc61e6c1cc856f0bba31f2002cc6702c6001463e401f9802007c016801f00b6004c5cc800901be019404f838b084e046c0ae80030a6600dc2818c75012e1cac0398587105501960098b9901aa037a00fc0df0012004c42a8b988013004c5cc80370032000c2818065029602646028c8d02ba046c419872b0e461d1c041807d0752002400f84270716016c12a8c608133052c0328013173200dc001850301761cac3918ce7106a31f4637802d013102ee032814b04b220cc603402d803200b405d42598026407c5cc4099849e0264624425584a202620a5c0030a66140c3af8c4880cb004c5cc803700b2037c12a80651d1a1cac39687230f82339c12c8c6f0296028c7838c2918f2109c2738fe080cb019463b425580ca004c5cc80370032000c12a8d1f04b21c843948e8d18963a9c641425981be01640098b99006e000c6738c6f013e01c4084867884ab019406f805900262e6401b80030a0603ac395872319ce31dc6378c7d02ca3c1c213804518f209240028c7e81d72e6401b8e8d2032320a032c0df00262e6401b8019018a2d846378ce701d61c8463e872900ca2e6411e8c671ec636fa075c0030a66031407584390a3a14bc6728dcf02b103ae00180c516c2095406584f701d610e400c88291c7e38b422c425588e21852075c439106e000c06281fd081a129206fc01918f5009e01380de802303ac008410d804e0432048c091002105860b08010814302840084041808200420b4c02702d102ee05d80108147009c0518010823f047c008406b804e01aa033c02700cd00ce0138032807300e4008417f804e05fa091c0270245094e013849e849b009c1fc4249804e152211fc5a1002108f601383a48473009c4314235804e1a7a117c027104508ae7f2801084471804008421f8f72004210dc2bf0021084e01386568203009c08041c5838a0042107c36100210816141801083ff1f54008401d803a00420fec027091907ee013836283f309fc00841f7804e113a0f7c02705d1) (q (ReplayFast.packedGroup 6 0x6640e580110c82015400180c5013618f402e804108e2028c00281d70bce179430e90770ef6031c09e829d025a022a02ec1990396004432080550c7a017409e82371e1a047a02ecec10f2a374202ac4110023004401740438d0a02a404c401b901e20645a780b2802300b400886c70036044c6f684e309da171c7b0840d00221b1c0bc80e10fbe00c40cc8117008620d4410858a8087004432c8ac2803700b40218003018a004404d83a91a7a03840188007039631e463d854d0382086c0d08c7f00ba17140d28dd91851004600d8003013600442768041038e028c69e8e2d0da2029432c81370302064c11f90bf04090046037836700aa006c344801080df015404d80c500360a6414b810100de1034068878d03ca058483b814f059234042b68c7a81a30d9c36d8d0103b901be02a809b0036045407080d100de3f02068c2990536000c0f28161094a41dc69080450649015609b821b01c2026c00d8ec7026a03c436d85230b1a3bdc34281cb02c20a6c22f80d10cb20152078c13704363b1c09a80e101e2006c29385f50b9204dc3ef821b0c5e16d406880570cb2048c07b81170331034605c8ccd06ce20d442b89f10dda27ca052c00309da38b436886591dce07540c04011818a06d40ee835706aa004436e813d0b8e0794052804e80df1e3412e401b80361b040628003022a0d9c037813701ba064c0f580b315d6071c1af406f803603847b38b750061006e03784ed092a079425086c1018a05840fe83670b9217ac00d8ce31ece0a6414b82c905b204bc09e840d1f3901be276849503ca1284062816103fa0d9c2f580bd205e006e6d68cef046a006c2508686803704dc068806f1b5a33bc36086bb01c2006c0a08e0b0165006e05e879521b2050c0fa80fb1a9a357400d80f320a20ad20a1c209017501be03780691d7a253c15d80ba828304dc67785f71b5a1b04059812f18ce0b9c0708d5d1c66209c83b80bb028d04be097818481a336b467782350d0e04dc6d681411d361aec250809b01c210345a58c6118ce09140a182e71a4a0b6c6e18e5d01a200840594143851a0a4c15e81a5156a07620a0c0a701c104de09a80c5000603840d5809b1a7a086c09b83dd0b92050424e81fd0bd612842dd82b1201e066422a8811085e183c16e81430342157407a805c82870d9c114814305ce319a0a1cd5d03da03ca0a0c135043634f4008814e826f03140fb81611dee17d209ac0e1077600c2083c107021d0196238806482671ac4272846506da0fac87d85bf079d047612581e4811b02341a4822a823704c40a9408981360222086c10d0141046649f85a71d79045e085810f85964362084c01f18f5041631085b0811f041404789b5037627d2082c117011e070c0db8a80820700c407040f181be03ae0e5803081bf166c10682c901750376207840d0d0d036613880b281ab16dc20785b2800b11c42768041000619645ba811f1c5a38a400285eb201d031e02084ed030202140e840c38586436205ec299131d01e61d483b1122a31ea02ec07900b902ee03c8232815301e411640a780f208c2034c069173102961e98448813f17cc18f40999f3e30b204bc0030975025607881e480670f54019409190260622046c29d0269021e0b280dc810b000c2ba4083819e08e203ac08700e9020600f809080ff02a439d40058bd2001203ec17b17c501de24b828080e7033c5c8406b819e0842033c0cf0c4901961f984d680c70fcc26e406187e6019a02fc0711de5012e0608142808b01c405483a68073067c7448444801f00c4038800f00521f4c63f4029800e31ea007c00718f617fc242809b006201c403c80c5005a0dec1dd8eab0c8206640e581ad0aa200a401d84bd178a04f40f18e8f04c6089c2de81030e5a091c0d187c1189230a40078fc718ce1aa41b24029813600b463c881f1789001e04d80c5000e00a45e2814d02ca05746148c77034a3002014c007005a0ec404d803100e22f14022814d02c605940ae8c2918ce31dc6008057077100360f9862d0cb9001e04d8bc5005a0ec42b0809b006204dc6f58dfb0a0600342ff8007005231f405285c7009e14f40c3821f06ce1024756910b09de1a1a014c0310bfe03140144007801a17fc01683b11bd6140c6fd8137006203140038029989231f40528e4f0b8e0362003c00d005a3b2c39387510e5e1c641d888511bd6140c6fd8137084e00b40188071007a03141bd8c4918fa42bc891800718ce00e4614400d805a0ec442884271bd6140c09b856106f63124006802900be012c63f8c77215e448c03b405f805a0ec406282350ac231fc0e68c78805300b41d88dfb18f9003601683b11bf631f401681370762312442884271bd6140c2b08031072203141bd8c7f001a012c63b90af00523cc488a80768097026c01880c5049a38b402585c90d8238a40ac400d805a31fc765872706da31e400685c51c7a389463b8171185100360168ecb0e561c8c1d88561018a20d4041823510d6003202cc3bb18f5013601880710fa601e40168221200d00d60168c8f18a2144401a4045805a31f43c58c48806300c4022802f009a01646378c7700c600b41d6803d06da3a3c0b287270e561cb44288deb0f361ea439187c1085210ac80082fb0566046402f83e509ce069c7c588a71ea613cc2ea868f0f56080c3eb81cf0f4e) (ReplayFast.packedGroup 6 0x5c070803100e204f41a38027010601ba01dc40d09860662013c00501c200c40178007005a00ec0048027081a05e47ad8c7700b6007c2dd800f0e5e31fc281803e80770064062801701c2203c00486310822103c0188081027a030c1a3806f00ba00ec028807b0081006600b8059000a018404d8003002e03841b3800903ca0064027863d209e12247a6830904ae0244017800f00f2120c7bd800c80f3001402784f50c7a079404d8003003e148c2c78dc902f22f641d6823a80c30184032c0e1000a026c0188007003e32345e58c81190e0224358808680c3005c02cc0e10062206409e40479896320c28880928083010450c8701142d010637786f5142900ee3f5807b0199005e0708017006202b401d800509dd005e6a382c3057200240208007002e01ec02380591a8e0ae4057835900c21c143808b01161a03fc57681bf02d901866a382b9069202ac0308b7f0df201540378b8480c30d9c17083590e162c3c1558d4901cd01661a480ab081e0194028c0510dde1c045ae405196b61bd45af40479a8e0ae41618007002e011c03d8b43000e01640184047800a351c15c82c3000e005c03d80af06ce0b840308b0b16822bfc07f820115d23d3404d8a5700060144018800d02520eec5f580471fb641345b440619a8e0ae41618007002e01ec37586ff00c205d43e140618dfe351c15c82c3000e005c1528349015602bc1b382e101ca07ec5848afd01fe08045738f4d06121ffc58a80d302020cfc7b684d30eea11445b34017815e018450189df13c6280407f86eb0dfe2744502801713fd01861a480ab015e018450a870b0dea284c50c806581ca07ea030c7050dde1c0450889e1142e279400b80ff13ad01066a382c3001201044e389bd0e022712020c00900ba0104032809b000a0d24004805d01ca351c16182b90156000c207816100de17342e3808904163d3412f87ff02020184439804b168e03d477487f50192345a032c00915460adc54d4041869203944078367008203044068fe9106901061d481a909a6010202ac00501c200c400f84eb1901010e11180e50165002600480e10062001c08440398b8e007c87a402981c200b4018801f1eb50026002803900520194208840d00120a5c14e809b01c203142778689016a010c0388199027a04ec25e826318760154065825f0b7a00b4007885b005d00e60028009052e00a48428411053e0384001803909de1f7c08786850cd62b24563813b215e182a01cc297018a20641a480b3002a008c81c4029801200a440c8349027a040a014c00901c200a40428078805300240708029007202161ab835500eb04f401840298012038420780eb052e0a742c987ed0ab1002607080c51b2201bc03a800900f200e420780310052066403d811701d101e6318865f02dd00a603c8b1f00522c8203cc07916861bf45af40798de2113203ac00509de104420680750d0a1a2433585b510d203140fc80ad0076040a03ac0bd020601c401d813c80df040403086e280ab01548558ad70e0e2bda032c0050822026c0708243011217f46808527001e30ca02fcc291f72300202ec7110ea9015e002911280ab1b5485586ed0df62b5201ed0ad102900e601c816f0e121bf45c1403982de2cd43778b3280531bbc58c401195b22b8437a86fd0dde2b74567827d15bd0016008800502ee05f4070809b000e00c4016803d02922f1463d8c0118523b2c00f83bb017e1cac0128d7d0e8e31e40148f8e800b038404d8007006200b40088149000a319c5e28c7d18f63b2c00f872f18fe1f8c2ef4029884e06f4716402780b20452012c54d03950076010801500da41ec86c80f2802300b4062801d099611dc0028089000603840178027004a129c213801100710096070802701720014044802f018a00742658477000610442068025075a0ec463d80290956109c01c8383003e140c60784d5194a05740714029800a031407081310062072c00f81f0804b009c0708025106a00a2012c01d08ee0014044802f1dde109c255840d09da03840138025028a2044020c1990061009620680b9062e0092013c005005e007400180e1041e38cc4418027082210340208fb91f42015403a86c5020e001c2958c7a80830014044842700823bba02ace331da63e82020c0e1076231ec20680ad000a0224213843b086612741c1850301ad009e00e820f000a022401780032152009c2138fdb02420e0a013d0a9110602b406284cb08ee009c27f822e8053038405c801d08ee0014044809b000609844e6840d0951007604d8bc5013600a4001801d0c2e03840028089006e425c3958747008200a400180050112015402b81911819015e0018c3480ab000c64c4041800603844cb8427055a300200ec029000a0224017804108e213b404b8997010a00740938065016a109c088812b1ddd01060148c79000a022477c87270ea220fa014c09b000a00a412f805704c20a2c081804118f60eec02f882d0331010600380e08053038408180290082017c02a805c80bf0eec0e5854d003e06f4368405d8776072c2a68551003e0314038810d0082000c070800500360684196833301de0a1c3ef81b1015210448084055818a01c40868041051643fc02b832d066a1afc416805f0035010604d8b79000a02241b38ccd146d004603c8eee800b03840188011081e))) (q (ReplayFast.packedGroup 6 0x1407086390062320400f800a8023031409880088017001464186351909001e00280030012001c33a8014800f000400b8ebd0012001c005801917c5002e002801d000602240628011001204c40a9803d0822140401480050022000c0448009018a04c40a9803d0822014c00380e10002005c0fa86b50066190c129800b044a3ee40b38195024a0782003c005000602240628001002e07d40088009000e04c40298153007a10441028051211631ac0e982c70026042c2174007800a0074001809b01c2031400080171d7a004401380090d6a1a545e9877d02761b8c75e813b03ea006c01082c7000e334c25f8139016500860e280bb0c32041200ec005013603840628001002e07d475e80110012000c206813100a6054c06e804104463ab400d8007058e07140418030800f31ac003832d036603046624007800a001c0c1847d0271006e0fa8ebd040e0824845823f000e0434196401984463ab200bc0050006002433880158d921a5c34c816080230014001802700121ad4000831d0642031400881691d7a07d446e80b280230014062800906420c7400180270d6a00046a382c102d207d2001c00500060024186831d0646000412b86bd0136004429985270bda14c400a80cf03ca0474046809f0846107c06d8cdf1dd202dc0cc4015800a00242f685e91ed20854062816103de027c20d84ef035e006c00a858480230024001831d0002095c35c8ebd0069000e002800104ae002436186bd0136000c2cf8527018a190467485c9004a1f1c158840d01ba01f402080230232445419486ac800701240704001802e000407080310006007c0244007800a0c640c681828007001404d80e100121aa4018800700aa013400f8c61191a32045e582511ad100060018017001200640f28077000a004400b8019000200242f986c30b8e0c5c19382f30136038400a801d0f6601ac0578021168e02540244021800a052404d80091ef603d40aa83a301ba16ec5a587d8803b00140f28149019e00240218f650c4210245e88b472042422200ac0050292026c0108015015a04fc19e40198002026c12f40118002026c00b863d04bd0006002809b000230cc0b28bc48003005c00e800100220064015803b19de171c01c877700cd00ee002803b002d00ae00280cf001218f40bf4019800a033c00480dd007a05fc208828e802300140008003002e038400486950d920794677801100560164241401183ca038426880190061000600e81490136005c00486470ce619d4334832d007e0044000880c8023037401e84110c7e00a4008403d807a2b5c57a870d15e100fe0028149019e2d1c02380a0803b00140a4809b002e002418e801d168e011401f867301ea0b0c01a80478042005407c4045800a026c00e8b4700120c740a4801701c218f40f28cef0b8e1af40398cdf01ea106c6a98048807f001401dc0cf02fe002200ec009002e000c186814900960074015ccef012a0cc43b2401d80120c340a4804b00ca005e0708009002e1af43618031004a012200bc005018a007401d80090d6a009c00b802b02fe19a406e812d101e1564018845b008900ae0028017004e002435a801d0062066403f845a802f00140138003001242f4062803b002e05fc33480d5005603741dd812d0abd00ae0028017007600740018009217a011c0154035818a013a015c005013600b401a803f00562f340998bc880a3001404d8183168e292a023c005018a00242068411023616ea00ec047003a0fcc00486bd0d8601440fe84790ca613d4018807100ae0112028c0090d86014434080090d861af402cc031004b0eec0128b7480a3005c00e829900a2012406a864119d216ec1dd815080af133c05e80b2803b0024671801d0136097c028c00905e617c42f98058804f00143248008803b0fcc00e806d053e0a8405880d8803b001404d800307e600ec00b8009004e1ad40288323061a04b46a38c3b009604f4059808921b2015c22e801d00262d1c20681d880a3002467180050006002401390bd0076005c06e8051202216dc20880dd21b2022402d819b0aa200c202dc08f03b601ec5458a950dee2a3a028c0dd0c8606e2013c03b002e002436180510bca17a46f2802719c6016601d801701ba16ec0dc4027801217941ee812d1a8e018c0ff840d19c6054407e802680a307bc1208048809f351c61d80b280930014003800f190100ee0048be300a209d200bc009002e2f8c13a813b053a0a5c0548068802f00ec16480e1014e005c00480dd008e1af43618641022a00c4012c005004a06645368652808f001404d8035007e00bc015cc7d00561f7201fc005008e00b201dc0e1014e005c00480a905420a74103820d0412031404d803b007e001400480e101520314106813102a603740754033800a00cc004403f80121b0c320803f0bd2338c06e8bc0807f031412080cb0ca211e4024403b84be17ac2f986bd0d86032c8448dc90ca611e40764017858204b405480e08013005c00482c11a8e038446e8074802f038401880e1018a00240388017007e01041118101007602040b94041846a04ec037401781be35ec0e5400981c2005c004803f00820314027823500de01461aa80b500e9013e0b980070c7e31ea020c00509de00ec018403f83ce10440ee40278b7231ea00cc071010604f200bc019018a) (q (ReplayFast.packedGroup 2 0xbc01b809d0e5a1f04004831706561aa427580871f8e30bc0258c888003001400680070486000c00080e1005e00dc04e872d0f82002400886c90ce6002c72d9065005a10b402f400b80060384017803700121aa4005400d800a000c000809b001200443648673001a3ee45f5400d800a026c006400b8d1a) (ReplayFast.packedGroup 1 0x28c77000a002400086cf001e0382000c005000600046418001001a001c121800301c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23046 : (runProg 6 (evenMask 217) (s23046,get4 s23046 0) p23046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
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
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h80 h85 h88 h102 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u89 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u59 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u123 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u16 := (R (R (R (R (R Z7427 u24 24) u44 44) u80 80) u88 88) u108 108)
  have u64 := (R (R (R (R (R Z7672 u24 24) u44 44) u88 88) u108 108) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z5039,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1999 101),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2811⟩,⟨⟨(R Z164 u8 8),Z4244,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1331 u25 25),Z5270,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u101 Z2322 101),(R (R Z7674 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R u27 Z522 27),Z4514,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1524,Z5581,Z1524,Z1524⟩,Z2537,(R u64 Z3276 64)⟩,⟨⟨(R Z718 u80 80),Z4704,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1735 u38 38),Z5870,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2663,Z3575⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1014 u24 24),Z5073,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u121 Z2106 121),(R (R Z7308 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2850⟩,⟨⟨(R Z298 u102 102),Z4312,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1390 91),Z5378,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,(R (R Z7777 u44 44) u108 108),Z2371,Z2371⟩,(R u121 Z3144 121)⟩,⟨⟨Z593,Z4546,Z593,Z593⟩,⟨Z1541,Z5716,Z1541,Z1541⟩,Z2577,Z3352⟩,⟨⟨Z768,Z4907,Z768,Z768⟩,⟨Z1813,(R (R Z6864 u44 44) u108 108),Z1813,Z1813⟩,Z2686,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4140,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5131,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2165 u108 108),(R (R Z7379 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u104 Z2897 104)⟩,⟨⟨(R u1 Z415 1),Z4388,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1425 91),Z5423,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2412,Z3201⟩,⟨⟨Z666,Z4596,Z666,Z666⟩,⟨(R u27 Z1570 27),Z5771,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2593,Z3410⟩,⟨⟨(R u16 Z793 16),Z4947,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u104 Z1856 104),Z6928,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u37 (R u21 Z2710 21) 37),Z3746⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4184,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5180,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2222 u123 123),(R (R Z7548 u44 44) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z2953 57)⟩,⟨⟨Z489,Z4448,Z489,Z489⟩,⟨Z1500,Z5472,Z1500,Z1500⟩,Z2434,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u16 Z684 16),Z4656,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5812,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2647,Z3495⟩,⟨⟨Z901,Z4976,Z901,Z901⟩,⟨(R u101 Z1903 101),Z7023,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2778 u38 38),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z5043,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R (R Z7236 u24 24) u88 88),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,Z2824⟩,⟨⟨(R u72 Z185 72),Z4256,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1347,Z5320,Z1347,Z1347⟩,⟨Z2348,(R (R Z7679 u24 24) u88 88),Z2348,Z2348⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R u91 Z546 91),Z4522,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1528,Z5634,Z1528,Z1528⟩,Z2553,(R u64 Z3280 64)⟩,⟨⟨(R Z723 u80 80),Z4716,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1759 u102 102),(R (R Z6724 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2667,Z3603⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4100,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z5079,Z1030,Z1030⟩,⟨Z2122,(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),Z2122,Z2122⟩,Z2855⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4328,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),Z5400,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u102 102),(R (R Z7818 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3158⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4556,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1545,Z5734,Z1545,Z1545⟩,Z2581,Z3373⟩,⟨⟨(R Z773 u80 80),Z4915,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1818,Z6885,Z1818,Z1818⟩,Z2690,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4150,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1102 21),Z5145,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2169 u108 108),(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z441 65),Z4404,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1429 91),Z5441,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2417,(R Z3205 u128 128)⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨(R u91 Z1585 91),Z5775,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2618 u59 59),Z3417⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4952,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1868 u108 108),(R (R Z6977 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u101 Z2732 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4198,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1164 21),Z5189,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2284 37),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z500,Z4464,Z500,Z500⟩,⟨Z1504,Z5491,Z1504,Z1504⟩,(R u64 (R u16 Z2445 16) 64),(R Z3263 u123 123)⟩,⟨⟨Z689,Z4664,Z689,Z689⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5840,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2651,Z3512⟩,⟨⟨Z914,Z4999,Z914,Z914⟩,⟨(R u37 Z1971 37),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2784,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4054,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),Z5051,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 (R u72 Z2057 72) 104),Z7259,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,Z2836⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4276,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1357 u89 89),Z5356,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R Z2355 u38 38),(R (R Z7690 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z555 91),Z4530,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1532,Z5671,Z1532,Z1532⟩,Z2560,(R u64 Z3284 64)⟩,⟨⟨(R u16 Z728 16),Z4724,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1765,Z6760,Z1765,Z1765⟩,Z2677,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1038 u88 88),Z5085,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2148,(R (R Z7346 u44 44) u108 108),Z2148,Z2148⟩,Z2859⟩,⟨⟨(R u72 Z335 72),Z4344,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1400 27),Z5404,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R (R Z7824 u44 44) u108 108),Z2388,Z2388⟩,(R u64 Z3172 64)⟩,⟨⟨(R Z639 u5 5),Z4568,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1549,Z5747,Z1549,Z1549⟩,Z2585,Z3380⟩,⟨⟨(R u16 Z778 16),Z4925,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1834,Z6911,Z1834,Z1834⟩,Z2694,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4162,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5154,Z1114,Z1114⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7510 u24 24) u88 88),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u121 Z2942 121)⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨(R u21 Z1455 21),Z5460,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2424,Z3209⟩,⟨⟨(R u16 Z675 16),Z4624,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1592 91),Z5780,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2630,Z3441⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4959,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1894 101),Z6988,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2748 u85 85),Z3776⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4216,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5198,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),(R (R Z7654 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z506,Z4480,Z506,Z506⟩,⟨Z1508,Z5505,Z1508,Z1508⟩,(R u57 Z2490 57),(R u64 Z3268 64)⟩,⟨⟨Z704,Z4672,Z704,Z704⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5850,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2655,Z3524⟩,⟨⟨Z927,Z5010,Z927,Z927⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7179,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,Z2794,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z5056,Z992,Z992⟩,⟨(R u121 Z2093 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2841⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4292,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1380 91),Z5372,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,(R (R Z7749 u44 44) u108 108),Z2362,Z2362⟩,(R u121 Z3137 121)⟩,⟨⟨(R u16 Z570 16),Z4538,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1536,Z5710,Z1536,Z1536⟩,Z2570,Z3326⟩,⟨⟨Z761,Z4732,Z761,Z761⟩,⟨Z1789,(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),Z1789,Z1789⟩,Z2681,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4120,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5092,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2161,(R (R Z7363 u44 44) u108 108),Z2161,Z2161⟩,(R u64 Z2870 64)⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4364,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1421 91),Z5412,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2404,Z3183⟩,⟨⟨Z647,Z4584,Z647,Z647⟩,⟨(R u27 Z1554 27),Z5751,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2589,Z3386⟩,⟨⟨(R u16 Z784 16),Z4937,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1848,(R (R Z6920 u24 24) u88 88),Z1848,Z1848⟩,Z2698,Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4174,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z5176,Z1140,Z1140⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7532 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u57 Z2949 57)⟩,⟨⟨Z478,Z4436,Z478,Z478⟩,⟨(R (R Z1494 u85 85) u89 89),Z5466,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2430,Z3231⟩,⟨⟨Z680,Z4644,Z680,Z680⟩,⟨Z1606,Z5785,Z1606,Z1606⟩,(R Z2642 u123 123),Z3449⟩,⟨⟨Z883,Z4964,Z883,Z883⟩,⟨(R u101 Z1898 101),Z7003,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2771,Z3789⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R u101 Z2313 101),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z510,Z4496,Z510,Z510⟩,⟨Z1514,Z5550,Z1514,Z1514⟩,(R u121 Z2523 121),(R u64 Z3272 64)⟩,⟨⟨Z714,Z4688,Z714,Z714⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5854,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2659,Z3568⟩,⟨⟨Z933,Z5019,Z933,Z933⟩,⟨(R u101 Z1995 101),Z7184,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2803 u102 102),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z5040,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z2000 101),(R (R Z7232 u24 24) u88 88),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2813⟩,⟨⟨(R Z166 u8 8),Z4246,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1332 u25 25),Z5276,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2325,(R (R Z7675 u24 24) u88 88),Z2325,Z2325⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u27 Z531 27),Z4516,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1525,Z5587,Z1525,Z1525⟩,Z2541,(R u64 Z3277 64)⟩,⟨⟨(R Z719 u80 80),Z4710,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1737 u38 38),Z5871,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2664,Z3578⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z5074,Z1018,Z1018⟩,⟨(R u121 Z2109 121),Z7311,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2852⟩,⟨⟨Z300,Z4320,Z300,Z300⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5379,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2374,(R (R Z7778 u44 44) u108 108),Z2374,Z2374⟩,(R u121 Z3149 121)⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨Z1542,Z5721,Z1542,Z1542⟩,Z2578,Z3353⟩,⟨⟨Z770,Z4909,Z770,Z770⟩,⟨Z1814,(R (R Z6865 u44 44) u108 108),Z1814,Z1814⟩,Z2687,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4144,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5135,Z1095,Z1095⟩,⟨(R Z2166 u108 108),(R (R Z7380 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R (R Z2907 u88 88) u128 128)⟩,⟨⟨(R Z429 u25 25),Z4394,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u91 Z1426 91),Z5424,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2414,Z3202⟩,⟨⟨Z668,Z4600,Z668,Z668⟩,⟨(R u27 Z1572 27),Z5772,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2594,Z3412⟩,⟨⟨(R u16 Z796 16),Z4948,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u104 Z1857 104),(R (R Z6947 u24 24) u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u37 Z2714 37),Z3747⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4186,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨Z2276,(R (R Z7549 u44 44) u108 108),Z2276,Z2276⟩,(R u57 Z2954 57)⟩,⟨⟨Z492,Z4452,Z492,Z492⟩,⟨Z1501,Z5481,Z1501,Z1501⟩,Z2435,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u16 Z685 16),Z4658,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5813,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z2648,Z3496⟩,⟨⟨Z906,Z4984,Z906,Z906⟩,⟨(R (R u101 Z1904 101) u102 102),Z7037,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2780,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z5044,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z2054 104),Z7242,(R u104 Z2054 104),(R u104 Z2054 104)⟩,Z2829⟩,⟨⟨(R u72 Z186 72),Z4264,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1350,Z5324,Z1350,Z1350⟩,⟨(R Z2350 u38 38),(R (R Z7680 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3105⟩,⟨⟨(R u91 Z548 91),Z4524,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1529,Z5635,Z1529,Z1529⟩,Z2554,(R u64 Z3281 64)⟩,⟨⟨Z724,Z4718,Z724,Z724⟩,⟨(R Z1760 u102 102),Z6755,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2674,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4106,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z5082,Z1031,Z1031⟩,⟨Z2134,(R (R Z7337 u24 24) u88 88),Z2134,Z2134⟩,Z2856⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4332,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),Z5401,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2380 u102 102),(R (R Z7819 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u64 Z3160 64)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4560,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1546,Z5735,Z1546,Z1546⟩,Z2582,Z3375⟩,⟨⟨(R Z774 u80 80),Z4917,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1821,(R (R Z6905 u24 24) u88 88),Z1821,Z1821⟩,Z2691,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4154,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1103 21),Z5147,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2170,(R (R Z7506 u24 24) u88 88),Z2170,Z2170⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z443 65),Z4408,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1430 91),Z5443,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2418,(R Z3206 u128 128)⟩,⟨⟨(R u16 Z672 16),Z4616,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1586 91),Z5776,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2621,Z3420⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4955,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 Z1879 37),(R (R Z6978 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u101 Z2734 101),Z3757⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4204,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1173 u24 24),Z5190,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z2285 37),(R (R Z7646 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z501,Z4468,Z501,Z501⟩,⟨Z1505,Z5493,Z1505,Z1505⟩,(R u64 (R u16 Z2451 16) 64),(R u64 Z3265 64)⟩,⟨⟨Z691,Z4666,Z691,Z691⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5847,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,Z2652,Z3515⟩,⟨⟨Z922,Z5002,Z922,Z922⟩,⟨(R u37 Z1972 37),(R (R Z7113 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2788,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4060,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z982 91),Z5052,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z7261,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,Z2837⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4280,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1358 u89 89),Z5366,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2356,(R (R Z7715 u44 44) u108 108),Z2356,Z2356⟩,(R u57 Z3123 57)⟩,⟨⟨(R u91 Z557 91),Z4532,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1533,Z5688,Z1533,Z1533⟩,Z2561,Z3317⟩,⟨⟨(R u16 Z729 16),Z4726,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1773,(R (R Z6767 u24 24) u88 88),Z1773,Z1773⟩,Z2678,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u88 88),Z5089,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2150,Z7349,Z2150,Z2150⟩,Z2860⟩,⟨⟨Z352,Z4348,Z352,Z352⟩,⟨(R u27 Z1402 27),Z5405,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R (R Z7827 u44 44) u108 108),Z2389,Z2389⟩,(R u64 Z3173 64)⟩,⟨⟨(R Z640 u5 5),Z4572,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1550,Z5748,Z1550,Z1550⟩,Z2586,Z3382⟩,⟨⟨(R u16 Z780 16),Z4926,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6912,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,Z2695,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4164,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z5156,Z1115,Z1115⟩,⟨Z2207,Z7513,Z2207,Z2207⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z471,Z4424,Z471,Z471⟩,⟨(R Z1470 u25 25),Z5461,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2427,(R Z3210 u128 128)⟩,⟨⟨Z676,Z4628,Z676,Z676⟩,⟨(R u91 Z1596 91),Z5782,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2632,Z3443⟩,⟨⟨(R u65 Z859 65),Z4961,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1895 101),(R (R Z6994 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2753,Z3780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4220,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5208,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),(R (R Z7656 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z507,Z4486,Z507,Z507⟩,⟨Z1511,Z5506,Z1511,Z1511⟩,(R u57 Z2493 57),(R u64 Z3269 64)⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5851,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2656,Z3539⟩,⟨⟨Z930,Z5011,Z930,Z930⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z7181 u44 44) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,Z2797,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4076,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z5061,Z1005,Z1005⟩,⟨(R u121 Z2096 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2843⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4300,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z5375,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,(R (R Z7750 u44 44) u108 108),Z2365,Z2365⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 Z576 16),Z4540,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1537,Z5713,Z1537,Z1537⟩,Z2571,Z3331⟩,⟨⟨Z764,Z4904,Z764,Z764⟩,⟨Z1799,(R (R Z6823 u24 24) u88 88),Z1799,Z1799⟩,Z2682,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5115,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2162,Z7364,Z2162,Z2162⟩,Z2886⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4378,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1422 91),Z5415,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2406,Z3192⟩,⟨⟨Z648,Z4588,Z648,Z648⟩,⟨(R u27 Z1558 27),Z5752,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2590,Z3388⟩,⟨⟨(R u16 Z787 16),Z4942,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u104 Z1850 104),Z6923,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2699,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4176,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1141,Z5177,Z1141,Z1141⟩,⟨(R (R Z2219 u108 108) u123 123),Z7537,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u57 Z2950 57)⟩,⟨⟨Z480,Z4440,Z480,Z480⟩,⟨(R (R Z1495 u85 85) u89 89),Z5469,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2431,Z3251⟩,⟨⟨Z681,Z4650,Z681,Z681⟩,⟨(R u16 Z1609 16),Z5786,(R u16 Z1609 16),(R u16 Z1609 16)⟩,(R Z2644 u123 123),Z3472⟩,⟨⟨Z894,Z4965,Z894,Z894⟩,⟨(R u101 Z1899 101),(R (R Z7016 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2774 u38 38),Z3792⟩⟩,⟨⟨⟨Z161,Z4238,Z161,Z161⟩,⟨Z1324,Z5251,Z1324,Z1324⟩,⟨(R u101 Z2316 101),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z511,Z4500,Z511,Z511⟩,⟨Z1516,Z5557,Z1516,Z1516⟩,(R u121 Z2525 121),(R u64 Z3273 64)⟩,⟨⟨Z715,Z4692,Z715,Z715⟩,⟨Z1712,Z5857,Z1712,Z1712⟩,Z2660,Z3569⟩,⟨⟨Z934,Z5020,Z934,Z934⟩,⟨(R u101 Z1996 101),(R (R Z7203 u24 24) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2804 u102 102),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z5041,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z7234 u24 24) u88 88),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,Z2815⟩,⟨⟨(R Z167 u8 8),Z4248,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1344,Z5314,Z1344,Z1344⟩,⟨Z2329,(R (R Z7676 u24 24) u88 88),Z2329,Z2329⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R u91 Z541 91),Z4518,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1526,Z5591,Z1526,Z1526⟩,Z2547,(R u64 Z3278 64)⟩,⟨⟨(R Z720 u80 80),Z4712,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1752,Z5872,Z1752,Z1752⟩,Z2665,Z3579⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z5075,Z1019,Z1019⟩,⟨Z2112,(R (R Z7313 u44 44) u108 108),Z2112,Z2112⟩,Z2853⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4324,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1394,Z5380,Z1394,Z1394⟩,⟨(R Z2376 u102 102),(R (R Z7779 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z612 u80 80),Z4550,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1543,Z5723,Z1543,Z1543⟩,Z2579,Z3359⟩,⟨⟨(R Z771 u80 80),Z4910,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1815,(R (R Z6866 u44 44) u108 108),Z1815,Z1815⟩,Z2688,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4146,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1100 21),Z5141,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2167 u108 108),(R (R Z7381 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u65 Z434 65),Z4396,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1427 91),Z5431,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2415,Z3203⟩,⟨⟨Z669,Z4604,Z669,Z669⟩,⟨(R u91 Z1580 91),Z5773,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2600,Z3413⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4949,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1860,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z1860,Z1860⟩,(R u37 (R u21 Z2716 21) 37),Z3749⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4188,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1160 21),Z5187,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2278 37),(R (R Z7550 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z496,Z4456,Z496,Z496⟩,⟨Z1502,Z5487,Z1502,Z1502⟩,(R u64 Z2438 64),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u16 Z686 16),Z4660,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5816,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2649,Z3508⟩,⟨⟨Z908,Z4988,Z908,Z908⟩,⟨(R u37 Z1969 37),(R (R Z7056 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2781,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4050,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z5047,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z7250 u44 44) u108 108),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,Z2833⟩,⟨⟨Z191,Z4268,Z191,Z191⟩,⟨(R Z1355 u89 89),Z5325,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2351 u38 38),(R (R Z7682 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),Z4526,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1530,Z5647,Z1530,Z1530⟩,Z2557,(R u64 Z3282 64)⟩,⟨⟨(R u16 Z726 16),Z4720,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1761 u102 102),(R (R Z6757 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2675,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),Z5083,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2135,(R (R Z7338 u24 24) u88 88),Z2135,Z2135⟩,Z2857⟩,⟨⟨(R u72 Z331 72),Z4336,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1398 27),Z5402,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2381 u102 102),(R (R Z7820 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u64 Z3161 64)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4562,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1547,Z5736,Z1547,Z1547⟩,Z2583,Z3376⟩,⟨⟨(R Z775 u80 80),Z4919,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1822,Z6908,Z1822,Z1822⟩,Z2692,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4156,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1104 21),Z5151,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7507 u24 24) u88 88),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z450 65),Z4412,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1446,Z5452,Z1446,Z1446⟩,Z2420,(R Z3207 u128 128)⟩,⟨⟨(R u16 Z673 16),Z4620,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1590 91),Z5778,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2623,Z3432⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4956,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1885 37),(R (R Z6979 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u101 Z2738 101),Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,Z5191,Z1194,Z1194⟩,⟨(R u37 Z2290 37),(R (R Z7649 u24 24) u88 88),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z504,Z4472,Z504,Z504⟩,⟨Z1506,Z5503,Z1506,Z1506⟩,(R u104 Z2463 104),(R u64 Z3266 64)⟩,⟨⟨Z702,Z4668,Z702,Z702⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5848,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2653,Z3517⟩,⟨⟨Z923,Z5005,Z923,Z923⟩,⟨(R u37 Z1973 37),(R (R Z7153 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2790,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z5054,Z985,Z985⟩,⟨(R u57 Z2067 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2839⟩,⟨⟨Z247,Z4286,Z247,Z247⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5370,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2358,(R (R Z7734 u44 44) u108 108),Z2358,Z2358⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z558 91),Z4534,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1534,Z5689,Z1534,Z1534⟩,Z2563,Z3319⟩,⟨⟨(R u16 Z733 16),Z4728,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1787,(R (R Z6772 u44 44) u108 108),Z1787,Z1787⟩,Z2679,Z3637⟩⟩,⟨⟨⟨Z35,Z4116,Z35,Z35⟩,⟨(R Z1041 u88 88),Z5090,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2152,(R (R Z7355 u44 44) u108 108),Z2152,Z2152⟩,(R u64 Z2861 64)⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4356,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u27 Z1403 27),Z5408,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R (R Z7830 u44 44) u108 108),Z2392,Z2392⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z642 u5 5),Z4576,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1551,Z5749,Z1551,Z1551⟩,Z2587,Z3384⟩,⟨⟨(R u16 Z781 16),Z4927,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u104 Z1845 104),Z6913,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2696,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4168,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5174,Z1138,Z1138⟩,⟨Z2211,(R (R Z7515 u44 44) u108 108),Z2211,Z2211⟩,Z2946⟩,⟨⟨Z472,Z4428,Z472,Z472⟩,⟨Z1476,Z5462,Z1476,Z1476⟩,Z2428,Z3211⟩,⟨⟨Z678,Z4636,Z678,Z678⟩,⟨(R u91 Z1597 91),Z5783,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2639,Z3446⟩,⟨⟨(R u65 Z866 65),Z4962,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1896 101),Z6995,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2758,Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4226,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5214,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2310 101),(R (R Z7657 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z508,Z4488,Z508,Z508⟩,⟨Z1512,Z5507,Z1512,Z1512⟩,(R u121 Z2516 121),(R u64 Z3270 64)⟩,⟨⟨Z706,Z4680,Z706,Z706⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5852,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2657,Z3563⟩,⟨⟨Z931,Z5014,Z931,Z931⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7182,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R Z2800 u102 102),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1011 u24 24),Z5062,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u121 Z2100 121),Z7279,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2845⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4304,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1387 91),Z5376,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,(R (R Z7751 u44 44) u108 108),Z2367,Z2367⟩,(R u121 Z3142 121)⟩,⟨⟨(R u16 Z582 16),Z4542,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1539,Z5714,Z1539,Z1539⟩,Z2573,Z3341⟩,⟨⟨Z765,Z4905,Z765,Z765⟩,⟨Z1811,(R (R Z6849 u44 44) u108 108),Z1811,Z1811⟩,Z2684,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5116,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2163,(R (R Z7377 u44 44) u108 108),Z2163,Z2163⟩,(R u104 Z2888 104)⟩,⟨⟨Z406,Z4380,Z406,Z406⟩,⟨(R u91 Z1423 91),Z5416,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2409,Z3193⟩,⟨⟨Z660,Z4592,Z660,Z660⟩,⟨(R u27 Z1559 27),Z5760,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2591,Z3390⟩,⟨⟨(R u16 Z789 16),Z4945,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u104 Z1851 104),(R (R Z6925 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2700,Z3742⟩⟩,⟨⟨⟨Z87,Z4178,Z87,Z87⟩,⟨(R (R Z1142 u85 85) u88 88),Z5178,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7546 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u57 Z2951 57)⟩,⟨⟨Z481,Z4442,Z481,Z481⟩,⟨(R (R Z1498 u85 85) u89 89),Z5470,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2432,Z3252⟩,⟨⟨(R u16 Z682 16),Z4652,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u64 (R u16 Z1616 16) 64),Z5787,(R u64 (R u16 Z1616 16) 64),(R u64 (R u16 Z1616 16) 64)⟩,(R Z2645 u123 123),Z3489⟩,⟨⟨Z896,Z4970,Z896,Z896⟩,⟨(R u101 Z1901 101),(R (R Z7017 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2776 u38 38),Z3810⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4240,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1329 u25 25),Z5258,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2317 101),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3052⟩,⟨⟨Z512,Z4504,Z512,Z512⟩,⟨Z1517,Z5568,Z1517,Z1517⟩,(R u121 Z2529 121),(R u64 Z3274 64)⟩,⟨⟨Z716,Z4696,Z716,Z716⟩,⟨Z1726,Z5863,Z1726,Z1726⟩,Z2661,Z3572⟩,⟨⟨Z935,Z5025,Z935,Z935⟩,⟨(R u101 Z1997 101),(R (R Z7208 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z2805 u102 102),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z964 91),Z5042,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R u72 Z2046 72) 104),(R (R Z7235 u24 24) u88 88),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,Z2821⟩,⟨⟨(R u72 Z184 72),Z4250,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1345,Z5318,Z1345,Z1345⟩,⟨Z2345,(R (R Z7678 u24 24) u88 88),Z2345,Z2345⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u91 Z544 91),Z4520,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1527,Z5616,Z1527,Z1527⟩,Z2551,(R u64 Z3279 64)⟩,⟨⟨(R Z721 u80 80),Z4714,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1753,(R (R Z6719 u24 24) u88 88),Z1753,Z1753⟩,Z2666,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z5078,Z1029,Z1029⟩,⟨Z2117,(R (R Z7333 u24 24) u88 88),Z2117,Z2117⟩,Z2854⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4326,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1395 27),Z5381,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),(R (R Z7780 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3155⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4552,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1544,Z5724,Z1544,Z1544⟩,Z2580,Z3372⟩,⟨⟨(R Z772 u80 80),Z4914,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1817,(R (R Z6867 u44 44) u108 108),Z1817,Z1817⟩,Z2689,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1101 21),Z5144,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2168,Z7384,Z2168,Z2168⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z437 65),Z4400,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1428 91),Z5432,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2416,Z3204⟩,⟨⟨Z670,Z4608,Z670,Z670⟩,⟨(R u91 Z1584 91),Z5774,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2616 u59 59),Z3415⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4950,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u104 Z1863 104),(R (R Z6976 u24 24) u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u101 Z2729 101),Z3750⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4194,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1162 21),Z5188,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2281 37),(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z497,Z4460,Z497,Z497⟩,⟨Z1503,Z5490,Z1503,Z1503⟩,(R u16 Z2439 16),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u16 Z687 16),Z4662,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5819,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,Z2650,Z3509⟩,⟨⟨Z913,Z4995,Z913,Z913⟩,⟨(R u37 Z1970 37),(R (R Z7061 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2783,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4052,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z5048,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 (R u72 Z2056 72) 104),(R (R Z7258 u44 44) u108 108),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,Z2834⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4272,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1356 u89 89),Z5326,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2353 u38 38),(R (R Z7685 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z554 91),Z4528,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1531,Z5648,Z1531,Z1531⟩,Z2558,(R u64 Z3283 64)⟩,⟨⟨(R u16 Z727 16),Z4722,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1763 u102 102),Z6758,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2676,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),Z5084,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2140 u44 44),(R (R Z7340 u24 24) u88 88),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2858⟩,⟨⟨(R u72 Z334 72),Z4342,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1399 27),Z5403,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R (R Z7823 u44 44) u108 108),Z2382,Z2382⟩,(R u64 Z3170 64)⟩,⟨⟨Z628,Z4564,Z628,Z628⟩,⟨Z1548,Z5737,Z1548,Z1548⟩,Z2584,Z3378⟩,⟨⟨Z776,Z4922,Z776,Z776⟩,⟨Z1828,(R (R Z6910 u44 44) u108 108),Z1828,Z1828⟩,Z2693,Z3706⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1105 21),Z5152,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7509 u24 24) u88 88),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z455 u89 89),Z4414,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1447,Z5454,Z1447,Z1447⟩,Z2421,(R Z3208 u128 128)⟩,⟨⟨(R u16 Z674 16),Z4622,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1591 91),Z5779,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2626,Z3433⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4958,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6980 u24 24) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u101 Z2740 101),Z3775⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5192,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z505,Z4476,Z505,Z505⟩,⟨Z1507,Z5504,Z1507,Z1507⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),(R u64 Z3267 64)⟩,⟨⟨Z703,Z4670,Z703,Z703⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5849,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2654,Z3519⟩,⟨⟨Z925,Z5008,Z925,Z925⟩,⟨(R u37 Z1974 37),(R (R Z7154 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2792,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4067,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z5055,Z989,Z989⟩,⟨Z2086,(R (R Z7274 u44 44) u108 108),Z2086,Z2086⟩,Z2840⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4288,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),Z5371,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,(R (R Z7748 u44 44) u108 108),Z2361,Z2361⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨Z1535,Z5690,Z1535,Z1535⟩,Z2568,Z3322⟩,⟨⟨Z739,Z4730,Z739,Z739⟩,⟨Z1788,(R (R Z6799 u44 44) u108 108),Z1788,Z1788⟩,Z2680,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4118,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1044 21),Z5091,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2160,Z7356,Z2160,Z2160⟩,(R u64 Z2864 64)⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4360,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u27 Z1404 27),Z5409,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2401,Z3178⟩,⟨⟨(R Z643 u5 5),Z4580,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1552,Z5750,Z1552,Z1552⟩,Z2588,Z3385⟩,⟨⟨(R u16 Z783 16),Z4930,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1847,Z6914,Z1847,Z1847⟩,Z2697,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4172,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,Z5175,Z1139,Z1139⟩,⟨Z2214,(R (R Z7524 u44 44) u108 108),Z2214,Z2214⟩,(R u57 Z2948 57)⟩,⟨⟨Z475,Z4432,Z475,Z475⟩,⟨Z1483,Z5463,Z1483,Z1483⟩,Z2429,(R u64 Z3219 64)⟩,⟨⟨Z679,Z4640,Z679,Z679⟩,⟨(R u91 Z1598 91),Z5784,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2641 u123 123),Z3447⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4963,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 Z1897 101),(R (R Z7002 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2764,Z3786⟩⟩,⟨⟨⟨Z139,Z4228,Z139,Z139⟩,⟨(R Z1200 u85 85),Z5215,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z509,Z4492,Z509,Z509⟩,⟨Z1513,Z5508,Z1513,Z1513⟩,(R u121 Z2519 121),(R u64 Z3271 64)⟩,⟨⟨Z707,Z4684,Z707,Z707⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5853,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2658,Z3564⟩,⟨⟨Z932,Z5017,Z932,Z932⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7183,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R Z2802 u102 102),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4080,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1013,Z5066,Z1013,Z1013⟩,⟨(R u121 Z2102 121),Z7280,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2847⟩,⟨⟨(R u72 Z287 72),Z4308,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1388 91),Z5377,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,(R (R Z7776 u44 44) u108 108),Z2368,Z2368⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z589 u44 44),Z4544,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1540,Z5715,Z1540,Z1540⟩,Z2574,Z3351⟩,⟨⟨Z766,Z4906,Z766,Z766⟩,⟨Z1812,(R (R Z6863 u44 44) u108 108),Z1812,Z1812⟩,Z2685,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4136,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5127,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2164 u108 108),(R (R Z7378 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u104 Z2891 104)⟩,⟨⟨(R u1 Z411 1),Z4384,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1424 91),Z5417,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2411,Z3194⟩,⟨⟨Z665,Z4594,Z665,Z665⟩,⟨(R u27 Z1564 27),Z5767,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2592,Z3408⟩,⟨⟨(R u16 Z790 16),Z4946,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1854,Z6927,Z1854,Z1854⟩,(R u37 Z2703 37),Z3743⟩⟩,⟨⟨⟨Z88,Z4180,Z88,Z88⟩,⟨(R (R Z1144 u85 85) u88 88),Z5179,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7547 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u57 Z2952 57)⟩,⟨⟨Z486,Z4444,Z486,Z486⟩,⟨(R (R Z1499 u85 85) u89 89),Z5471,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2433,Z3257⟩,⟨⟨(R u16 Z683 16),Z4654,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u64 (R u16 Z1622 16) 64),Z5788,(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,(R Z2646 u123 123),Z3491⟩,⟨⟨Z898,Z4972,Z898,Z898⟩,⟨(R u101 Z1902 101),(R (R Z7019 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2777 u38 38),Z3811⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4242,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1330 u25 25),Z5261,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u27 Z518 27),Z4508,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1518,Z5569,Z1518,Z1518⟩,(R u121 Z2532 121),(R u64 Z3275 64)⟩,⟨⟨Z717,Z4700,Z717,Z717⟩,⟨(R Z1734 u38 38),Z5869,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2662,Z3574⟩,⟨⟨Z936,Z5038,Z936,Z936⟩,⟨(R u101 Z1998 101),Z7209,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2806,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23046 ok23046)
