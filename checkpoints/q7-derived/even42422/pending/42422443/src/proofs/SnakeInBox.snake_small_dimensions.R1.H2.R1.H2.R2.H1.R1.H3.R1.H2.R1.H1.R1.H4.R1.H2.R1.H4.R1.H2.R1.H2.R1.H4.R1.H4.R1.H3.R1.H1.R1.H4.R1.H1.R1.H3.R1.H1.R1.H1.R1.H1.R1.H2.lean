import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 57349) (lf 57349)) (node (lf 89464347826477860678582308) (lf 1035913683048071196) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 963880284776317062) (lf 127554355527716) (lf 963880284776317062) (lf 963880284776317062)) (lf 127008828350631)) (node (node (lf 5436219407) (lf 3195229) (lf 5436219407) (lf 5436219407)) (node (lf 3288719401) (lf 1144006672785342504) (lf 3288719401) (lf 3288719401)) (node (lf 14027423944) (lf 129757942218856) (lf 14027423944) (lf 14027423944)) (lf 139104127393965)) (node (node (lf 10268893333) (lf 13087522846) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 109963645616186) (lf 1531963) (lf 1531963)) (node (lf 136353804779672) (lf 7674638258362913259556) (lf 136353804779672) (lf 136353804779672)) (lf 17249018041)) (node (node (lf 106113677910173) (lf 10201333784) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 136354743648356) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329681) (lf 9445732885811436437596) (lf 70925010329681) (lf 70925010329681)) (lf 1153061709118423230))) (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 9372080982320913285148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 107763951239216) (lf 128106595147973) (lf 128106595147973)) (lf 57731139051561)) (node (node (lf 15944596496403) (lf 3539301) (lf 15944596496403) (lf 15944596496403)) (node (lf 434227) (lf 9297969755648862617644) (lf 434227) (lf 434227)) (node (lf 51132995624981) (lf 8560226076996030562318) (lf 51132995624981) (lf 51132995624981)) (lf 131407344877742)) (node (node (lf 1286173) (lf 13087653934) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 9372080998813587701818) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057755) (lf 7231970450385677025328) (lf 68725987057755) (lf 68725987057755)) (lf 2072701)) (node (node (lf 55528357437477) (lf 756690505747988508) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421857) (lf 90169483231246) (lf 106115691421857) (lf 106115691421857)) (lf 8634112179769926238370) (lf 14167680482238152835136))) (node (node (node (lf 107763146588293) (lf 3440961) (lf 107763146588293) (lf 107763146588293)) (node (lf 130304007577765) (lf 1134993975838244894) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 130854501072956) (lf 1794243) (lf 1794243)) (lf 1049465172316979368)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675520925844) (lf 1135001672419639340) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14295802005) (lf 792721498568998944) (lf 14295802005) (lf 14295802005)) (lf 8121131109)) (node (node (lf 990895282853224596) (lf 13087801408) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 106115557187741) (lf 1135017065582428232) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053717661) (lf 7674737355146901635140) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719069)) (node (node (lf 99517145063557) (lf 9371720694350722990108) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445602264933595545760) (lf 96766955749396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 125909316706469) (lf 3318163))) (node (node (node (lf 9740205152083657146372) (lf 3195211) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 97318524477583) (lf 102265856147496) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 140750776959046) (lf 15906611405) (lf 15906611405)) (lf 16846282987)) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 7084387492795500675124) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 8117504229121800667168) (lf 118211661586583) (lf 118211661586583)) (lf 16443416757)) (node (node (lf 12819095695) (lf 15302418532) (lf 12819095695) (lf 12819095695)) (node (lf 139100905906333) (lf 138552693194836) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825364418591) (lf 9445669823322025230406) (lf 69825364418591) (lf 69825364418591)) (lf 70927023726687)) (node (node (lf 11342766243) (lf 9297996768450533867548) (lf 11342766243) (lf 11342766243)) (node (lf 97926681079912863791333380) (lf 108862389141536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9003074085041038983332) (lf 3424531)))) (node (node (node (node (lf 548871) (lf 3457321) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 1144000075715575836) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 11811553322) (lf 1646665) (lf 1646665)) (lf 1044962122311188646)) (node (node (lf 5436219425) (lf 3342685) (lf 5436219425) (lf 5436219425)) (node (lf 4362477609) (lf 126455112319016) (lf 4362477609) (lf 4362477609)) (node (lf 1712328) (lf 140753327095916) (lf 1712328) (lf 1712328)) (lf 1135037413930401964)) (node (node (lf 12416393365) (lf 900827139132686376) (lf 12416393365) (lf 12416393365)) (node (lf 12819341499) (lf 8486457139288823463994) (lf 12819341499) (lf 12819341499)) (node (lf 6241869907) (lf 9445777891021384646692) (lf 6241869907) (lf 6241869907)) (lf 8389615675)) (node (node (lf 88521290514584) (lf 126454038577176) (lf 88521290514584) (lf 88521290514584)) (node (lf 12819226783) (lf 139653412798566) (lf 12819226783) (lf 12819226783)) (node (lf 53332555735073) (lf 9445795942803289505896) (lf 53332555735073) (lf 53332555735073)) (lf 70927023841401))) (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 774706003769131038) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 122057602613296) (lf 14027399365) (lf 14027399365)) (lf 136904835916005)) (node (node (lf 46731190509587) (lf 3195245) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538661720085) (lf 7379562415175108132908) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 8191237155624174780436) (lf 64327135043605) (lf 64327135043605)) (lf 958563)) (node (node (lf 51131384569877) (lf 98962489499700) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 1116998268757999680) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057741) (lf 8707746005082144538672) (lf 68725987057741) (lf 68725987057741)) (lf 70926889492541)) (node (node (lf 88255274414894044227608610) (lf 9150341751067296202780) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197744801) (lf 107761669537806) (lf 141300197744801) (lf 141300197744801)) (lf 59930430971941) (lf 141304224751809))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 129754184655012) (lf 136350046027806) (lf 129754184655012) (lf 129754184655012)) (node (lf 1679437) (lf 120959433146436) (lf 1679437) (lf 1679437)) (lf 7449976939)) (node (node (lf 99516071190661) (lf 3506547) (lf 99516071190661) (lf 99516071190661)) (node (lf 466967) (lf 138550008840236) (lf 466967) (lf 466967)) (node (lf 134704470204565) (lf 8560081971703559094304) (lf 134704470204565) (lf 134704470204565)) (lf 8389566517)) (node (node (lf 10551960982613844549654) (lf 13423370312) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 103916399599773) (lf 9150611991234194735176) (lf 103916399599773) (lf 103916399599773)) (node (lf 1135028616763703452) (lf 8560226106682844512324) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224522429)) (node (node (lf 125906229502117) (lf 9150368772665060474908) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 114359142055956) (lf 565315) (lf 565315)) (lf 134705812644037) (lf 3383707))) (node (node (node (lf 3154370575) (lf 3342667) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221903) (lf 900812290893873192) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747535) (lf 129756331606096) (lf 7449747535) (lf 7449747535)) (lf 13429788191944845590604)) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 105565196386356) (lf 8120639529) (lf 8120639529)) (node (lf 14430150809) (lf 9445669802431304302624) (lf 14430150809) (lf 14430150809)) (lf 974951)) (node (node (lf 122608365592719) (lf 16913031292) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298010295745849426076) (lf 9298276023513268551766) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 105785658228184424395685918) (lf 8781650087062056714310) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 115457138711704186634616894)) (node (node (lf 11745419427) (lf 9150485866255372320796) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 127554087092256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 57731273252903) (lf 3277077)))) (node (node (node (node (lf 548883) (lf 3260715) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 9298185919634883772444) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 57729796874311) (lf 13959299114) (lf 57729796874311) (lf 57729796874311)) (lf 66527500755045)) (node (node (lf 10109185075051545919507) (lf 3277151) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 106114751783081) (lf 139649252048936) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 8560009904213916385294) (lf 14430150867) (lf 14430150867)) (lf 69826438291503)) (node (node (lf 12550643859) (lf 878300894926897196) (lf 12550643859) (lf 12550643859)) (node (lf 1548349) (lf 9298122885732774887482) (lf 1548349) (lf 1548349)) (node (lf 16846135515) (lf 1044931877552914474) (lf 16846135515) (lf 16846135515)) (lf 16980599003)) (node (node (lf 105563922071704) (lf 6346391615862070296604) (lf 105563922071704) (lf 105563922071704)) (node (lf 70922862567473) (lf 10737836064) (lf 70922862567473) (lf 70922862567473)) (lf 12987084341976450596896) (lf 70927023808577))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 33538124898341) (lf 9298023791147809767454) (lf 33538124898341) (lf 33538124898341)) (node (lf 630851) (lf 140749300564016) (lf 630851) (lf 630851)) (lf 136904835915945)) (node (node (lf 46731190509573) (lf 3342701) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916265447589) (lf 109962706092076) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916693) (lf 8781587009179482718228) (lf 14295916693) (lf 14295916693)) (lf 2007267)) (node (node (lf 14832378013) (lf 13087703092) (lf 14832378013) (lf 14832378013)) (node (lf 33538661785629) (lf 136352327729216) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718491165) (lf 8560226095687728234544) (lf 68725718491165) (lf 68725718491165)) (lf 114852675792889672658288700)) (node (node (lf 88255274414894044227608580) (lf 7084324429206577840156) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728433) (lf 122055320911886) (lf 141300197728433) (lf 141300197728433)) (lf 107598678076773038304280612) (lf 141304291885248))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349391) (lf 9372080983420424912926) (lf 26941189349391) (lf 26941189349391)) (node (lf 6241755205) (lf 130855037943876) (lf 6241755205) (lf 6241755205)) (lf 7449960547)) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 105564793733166) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 8191237162221244547104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114405)) (node (node (lf 14966595743) (lf 14362894422) (lf 14966595743) (lf 14966595743)) (node (lf 106115557138589) (lf 138551887888456) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 8560289157077627813956) (lf 1826911) (lf 1826911)) (lf 139104127525053)) (node (node (lf 8412490009117514285188) (lf 7379508363183486566428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 129752305074196) (lf 1630403) (lf 1630403)) (lf 134706081079461) (lf 3293449))) (node (node (node (lf 11678113926) (lf 3293521) (lf 11678113926) (lf 11678113926)) (node (lf 1071961176731410598) (lf 9150485872852442087464) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5302181903) (lf 127558113624156) (lf 5302181903) (lf 5302181903)) (lf 110016824868412175078228012)) (node (node (lf 14429708439) (lf 3309953) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 9298059832039456702516) (lf 16711622837) (lf 16711622837)) (node (lf 16711852233) (lf 9445723845626832846880) (lf 16711852233) (lf 16711852233)) (lf 13872528070710259515448)) (node (node (lf 4362346527) (lf 1144052856904466556) (lf 4362346527) (lf 4362346527)) (node (lf 4228341807) (lf 16643981408) (lf 4228341807) (lf 4228341807)) (node (lf 139652943790294) (lf 9445723872015111913552) (lf 139652943790294) (lf 139652943790294)) (lf 141304358887647)) (node (node (lf 15503515783) (lf 8486457122796149047324) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 11006197796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108203214755541699262988326) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1204357) (lf 1204357)) (node (lf 1044936280432255142) (lf 138548935098396) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436416069) (lf 15838576682) (lf 5436416069) (lf 5436416069)) (lf 66527500754985)) (node (node (lf 1237139) (lf 3490145) (lf 1237139) (lf 1237139)) (node (lf 97318457409704) (lf 6862999537914772619308) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134419) (lf 8117360104038119899150) (lf 14430134419) (lf 14430134419)) (lf 13503584176538181550126)) (node (node (lf 119857371906194) (lf 13087637548) (lf 119857371906194) (lf 119857371906194)) (node (lf 68723839311931) (lf 9298194943326812946490) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 1071971067906097194) (lf 1827035) (lf 1827035)) (lf 17114816699)) (node (node (lf 15235063971) (lf 86871887822876) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288176160) (lf 13959299123) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15772459235) (lf 70926889394241))) (node (node (node (lf 4630814725) (lf 3326269) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 9150539910550412492830) (lf 59926672416805) (lf 59926672416805)) (node (lf 99740291233317385855844362) (lf 120958896275516) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 128108474212521)) (node (node (lf 83418980840616371656237074) (lf 3260783) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915996881045) (lf 9298113870836938735660) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804037) (lf 8707854076080038838292) (lf 14832804037) (lf 14832804037)) (lf 1859795)) (node (node (lf 103914654638229) (lf 13087752250) (lf 103914654638229) (lf 103914654638229)) (node (lf 95509714816837451367415836) (lf 9298113886230101524552) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105181121517887267174711324) (lf 8560172059089269456956) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 139105067180253)) (node (node (lf 125906229436579) (lf 774704904257503260) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 140747018862606) (lf 141300197695649) (lf 141300197695649)) (lf 128108474425541) (lf 3195139))) (node (node (node (lf 335897) (lf 3260743) (lf 335897) (lf 335897)) (node (lf 34637770743823) (lf 94569274638376) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832771277) (lf 122059079008326) (lf 14832771277) (lf 14832771277)) (lf 16040960235)) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1368215) (lf 11677728814) (lf 1368215) (lf 1368215)) (node (lf 14967038151) (lf 9445615759235775758368) (lf 14967038151) (lf 14967038151)) (lf 16980549845)) (node (node (lf 122606352326799) (lf 1597536) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472861) (lf 1117009263874277460) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701911) (lf 9445795923012080205892) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513899808129212)) (node (node (lf 1368103) (lf 7379535384781250838556) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 10737762336) (lf 55531042054213) (lf 55531042054213)) (lf 9003074085041039229092) (lf 3244303))) (node (node (node (lf 401423) (lf 3359063) (lf 401423) (lf 401423)) (node (lf 1071961176664227982) (lf 1026913080728879144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 127558247841886) (lf 1712209) (lf 1712209)) (lf 139104127639725)) (node (node (lf 2214797333) (lf 1116999920173121560) (lf 2214797333) (lf 2214797333)) (node (lf 12416524441) (lf 136351522422836) (lf 12416524441) (lf 12416524441)) (node (lf 136353804878024) (lf 8781695102167609573408) (lf 136353804878024) (lf 136353804878024)) (lf 16712114409)) (node (node (lf 6509830169) (lf 9297933715856727310360) (lf 6509830169) (lf 6509830169)) (node (lf 8523341855) (lf 1144050653250650208) (lf 8523341855) (lf 8523341855)) (node (lf 1144036915530088606) (lf 8781695128555888640080) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 140204578824383)) (node (node (lf 57727649128485) (lf 963856088607408156) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217785703672605851654) (lf 108862657576996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407277777063) (lf 3277089))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 97318121824421) (lf 10469769244) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035937878814244998) (lf 129753378816036) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407143297191)) (node (node (lf 401441) (lf 3244381) (lf 401441) (lf 401441)) (node (lf 4362477615) (lf 8486529186987256873000) (lf 4362477615) (lf 4362477615)) (node (lf 14027423944) (lf 130857453863016) (lf 14027423944) (lf 14027423944)) (lf 1135037413930598604)) (node (node (lf 10805780631) (lf 1144021518340046878) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399019) (lf 9298059835337991585850) (lf 34638710399019) (lf 34638710399019)) (node (lf 136353670561944) (lf 7674728330355460833316) (lf 136353670561944) (lf 136353670561944)) (lf 16712016057)) (node (node (lf 106113677910169) (lf 1134990677303361560) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 138553766936676) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 8781713149551467921500) (lf 53332689952801) (lf 53332689952801)) (lf 1153061708313116862))) (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 7822176178857304195102) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027399367) (lf 108863462883376) (lf 14027399367) (lf 14027399367)) (lf 66527500509225)) (node (node (lf 29138736029715) (lf 3359079) (lf 29138736029715) (lf 29138736029715)) (node (lf 483379) (lf 7084387488397454164012) (lf 483379) (lf 483379)) (node (lf 64327672045637) (lf 9445453623052120358932) (lf 64327672045637) (lf 64327672045637)) (lf 139654017663150)) (node (node (lf 33537319477269) (lf 1135002771931029550) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 900825485033406528) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 7305793455477668479024) (lf 68725718605909) (lf 68725718605909)) (lf 68727731888189)) (node (node (lf 55528894308389) (lf 8412471988117571960860) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744829) (lf 9529802766) (lf 141300197744829) (lf 141300197744829)) (lf 1876069) (lf 141304359002361))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 125354929586206) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 140750105870396) (lf 1925315) (lf 1925315)) (lf 1117020816129196200)) (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296204436) (lf 1144008871808598060) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134705007206597) (lf 936836688792338464) (lf 134705007206597) (lf 134705007206597)) (lf 8121131093)) (node (node (lf 1302559) (lf 1144019866924638272) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 1144024264971386952) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053652125) (lf 8560181070686570725444) (lf 139103053652125) (lf 139103053652125)) (lf 141304224719037)) (node (node (lf 125906229469349) (lf 7822203199355556839452) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595480224) (lf 103364025614356) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 134706081112293) (lf 3326211))) (node (node (node (lf 122891) (lf 3244363) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 9297996775047603634216) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472298815684) (lf 120960238452816) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1126030764565946594)) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 7379535397975390371892) (lf 3825639449) (lf 3825639449)) (node (lf 999917328870719638) (lf 8191291205416773091360) (lf 999917328870719638) (lf 999917328870719638)) (lf 9298276040562678857908)) (node (node (lf 14966579343) (lf 15436636262) (lf 14966579343) (lf 14966579343)) (node (lf 7084401006900703232156) (lf 1135024762163822678) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105785658228184424664186958) (lf 8560280150977884684358) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023595583)) (node (node (lf 11745435815) (lf 864776896805077020) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115943859833552900) (lf 114359947362336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1892455) (lf 3490067)))) (node (node (node (node (lf 155659) (lf 3162411) (lf 155659) (lf 155659)) (node (lf 128104984289445) (lf 8486529180390187106332) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453701) (lf 12616957994) (lf 44535120453701) (lf 44535120453701)) (lf 1071984270166769830)) (node (node (lf 1204243) (lf 3162463) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681343016) (lf 9150620980841263448104) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839167571) (lf 140753461313646) (lf 5839167571) (lf 5839167571)) (lf 9298226494919463764140)) (node (node (lf 12416458905) (lf 107213658783784) (lf 12416458905) (lf 12416458905)) (node (lf 16845873339) (lf 116560715481146) (lf 16845873339) (lf 16845873339)) (node (lf 8255152219) (lf 9445795905419894161444) (lf 8255152219) (lf 8255152219)) (lf 8523833403)) (node (node (lf 864779649745649816) (lf 136349643374616) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 138555109113976) (lf 17114325167) (lf 17114325167)) (lf 70925010313249) (lf 70927023841377))) (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26941055131685) (lf 9297942726354516951070) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012101) (lf 127555160834096) (lf 15638012101) (lf 15638012101)) (lf 128108608659657)) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 864785692898099244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 9445615752638705991700) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1007699)) (node (node (lf 10478164998020239958036) (lf 107214464090164) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 68723839311925) (lf 1135012667535917120) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555702301) (lf 8781532981377116962864) (lf 53332555702301) (lf 53332555702301)) (lf 70926889361469)) (node (node (lf 88255274378863047984037892) (lf 9297915703657241051164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171377) (lf 108861181181966) (lf 106115557171377) (lf 106115557171377)) (lf 57731139018789) (lf 141304291885304))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 129754989985965) (lf 138549069316126) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448837) (lf 122058944790596) (lf 5436448837) (lf 5436448837)) (lf 7315742819)) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (node (lf 516135) (lf 139649520484396) (lf 516135) (lf 516135)) (node (lf 9003002017000365523092) (lf 8707655924293503942688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852564533)) (node (node (lf 10805829783) (lf 116561319559252) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021037) (lf 126457259802696) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135028616763637916) (lf 8707800059272789360708) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 139104664527069)) (node (node (lf 125906229436549) (lf 9297942725255005323292) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 120956211920916) (lf 581699) (lf 581699)) (lf 134705812644005) (lf 3178761))) (node (node (node (lf 81605370723245044522893318) (lf 3178833) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403384938639) (lf 8412616109902717845544) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465167) (lf 130855843250256) (lf 5436465167) (lf 5436465167)) (lf 13429788191944845590572)) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 16711868617) (lf 8191345248612301635616) (lf 16711868617) (lf 16711868617)) (lf 974935)) (node (node (lf 8191210140627843072142) (lf 17046683715) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808193998979228) (lf 9372081014206750490710) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699612375) (lf 9445777909713082318918) (lf 140202699612375) (lf 140202699612375)) (lf 141304358985967)) (node (node (lf 15503515811) (lf 9298059818845317169180) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 129753110380576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61029808365639) (lf 3293461)))) (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 9150620974244193681436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416071) (lf 14764703786) (lf 5436416071) (lf 5436416071)) (lf 57731273498697)) (node (node (lf 10134659219) (lf 3293535) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 9298275998224501112872) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698586323) (lf 882783596853936142) (lf 14698586323) (lf 14698586323)) (lf 13503584176538450182222)) (node (node (lf 12550660243) (lf 107213927219244) (lf 12550660243) (lf 12550660243)) (node (lf 35738222026805) (lf 12483035194) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810651) (lf 936856480001851434) (lf 1810651) (lf 1810651)) (lf 16980598971)) (node (node (lf 2885984291) (lf 7895918118056491204636) (lf 2885984291) (lf 2885984291)) (node (lf 70922862567457) (lf 10738393120) (lf 70922862567457) (lf 70922862567457)) (lf 12987084341976316379168) (lf 70927023611969))) (node (node (node (lf 565253) (lf 3506491) (lf 565253) (lf 565253)) (node (lf 59926403964965) (lf 8486403080700132130846) (lf 59926403964965) (lf 59926403964965)) (node (lf 876621) (lf 107764756545596) (lf 876621) (lf 876621)) (lf 128108608430249)) (node (node (lf 46732801187861) (lf 3162479) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 9150485875051465343020) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785989) (lf 9445669795834234535956) (lf 121510330785989) (lf 121510330785989)) (lf 2007251)) (node (node (lf 12684861589) (lf 1144013269854871604) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810925) (lf 138551351017536) (lf 68723570810925) (lf 68723570810925)) (node (lf 105181121531399715726983244) (lf 8781587024572645507120) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 141304224768237)) (node (node (lf 99517145063587) (lf 7379472334386467536924) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197728417) (lf 127552879132686) (lf 141300197728417) (lf 141300197728417)) (lf 107598382910851810972958756) (lf 141304291852480))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060971) (lf 6641602578033813061672) (lf 61026184060971) (lf 61026184060971)) (node (lf 7315497029) (lf 140750642741316) (lf 7315497029) (lf 7315497029)) (lf 8255299691)) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 109962840309806) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248573974) (lf 8560172043696106668064) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712114389)) (node (node (lf 88521357582479) (lf 1144031966183538774) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 139651399532616) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690034775) (lf 9445732872617296904260) (lf 53332690034775) (lf 53332690034775)) (lf 9445872513900345131228)) (node (node (lf 8412526037914533249156) (lf 810733701276532764) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 130851816718356) (lf 1728707) (lf 1728707)) (lf 130307497435301) (lf 3326217))) (node (node (node (lf 11678236815) (lf 3277139) (lf 11678236815) (lf 11678236815)) (node (lf 1071953480082833550) (lf 954855486422417448) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449862223) (lf 129757136912476) (lf 7449862223) (lf 7449862223)) (lf 13429788191944442740780)) (node (node (lf 14429642887) (lf 878296495538143256) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 116560312827956) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 8560289137286418513952) (lf 14295834777) (lf 14295834777)) (lf 13872496543863466164280)) (node (node (lf 6509830175) (lf 702645111196188696) (lf 6509830175) (lf 6509830175)) (node (lf 4228341791) (lf 16912449632) (lf 4228341791) (lf 4228341791)) (node (lf 122610177982622) (lf 8707863116264642429008) (lf 122610177982622) (lf 122610177982622)) (lf 141304358887615)) (node (node (lf 8486285992611741450374) (lf 116558702215196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 96768029491236) (lf 1630279) (lf 1630279)) (lf 131407277777123) (lf 3408159)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 1044936280432255140) (lf 139648446742556) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7047028805) (lf 15972810794) (lf 7047028805) (lf 7047028805)) (lf 57731273269289)) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 7084360466799689891884) (lf 105564995961004) (lf 105564995961004)) (node (lf 8043744303020015894674) (lf 8560081961807954444302) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140203773485287)) (node (node (lf 119859250970780) (lf 1144021519279570988) (lf 119859250970780) (lf 119859250970780)) (node (lf 33539064504365) (lf 136351925076026) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794259) (lf 1153035862406725674) (lf 1794259) (lf 1794259)) (lf 16846250171)) (node (node (lf 124255955353763) (lf 9150296715071022415900) (lf 124255955353763) (lf 124255955353763)) (node (lf 96718788228421268019740704) (lf 13959618640) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15772475619) (lf 70926620958785))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 59927477755949) (lf 9298122870339612098590) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679555) (lf 122058407919676) (lf 1679555) (lf 1679555)) (lf 136904835670185)) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 963864884700430380) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 9445723839029763080212) (lf 16443482325) (lf 16443482325)) (lf 137455329886418)) (node (node (lf 121506840682645) (lf 1144021520219095098) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899516968988) (lf 9298122893429356281928) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105181121531399715324264476) (lf 8781532987974186729532) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 139105067180221)) (node (node (lf 99517413531813) (lf 8412490002516081475612) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197630113) (lf 87970862596116) (lf 141300197630113) (lf 141300197630113)) (lf 128108474425509) (lf 3227907))) (node (node (node (lf 598041) (lf 3293511) (lf 598041) (lf 598041)) (node (lf 61027123585067) (lf 9297933724652820332584) (lf 61027123585067) (lf 61027123585067)) (node (lf 15906513101) (lf 127556637229126) (lf 15906513101) (lf 15906513101)) (lf 15906726115)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 104465954029718) (lf 1135002771931267118) (lf 104465954029718) (lf 104465954029718)) (node (lf 14967038103) (lf 7674737335355692335136) (lf 14967038103) (lf 14967038103)) (lf 16980549813)) (node (node (lf 122608365609119) (lf 138551552344160) (lf 122608365609119) (lf 122608365609119)) (node (lf 103915996946589) (lf 1135023662652194900) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690001951) (lf 8191291226307494019142) (lf 53332690001951) (lf 53332690001951)) (lf 9335178535360133824700)) (node (node (lf 3154452519) (lf 7822257242551085383708) (lf 3154452519) (lf 3154452519)) (node (lf 55531042086981) (lf 96767761055776) (lf 55531042086981) (lf 55531042086981)) (lf 8707908163813707907236) (lf 3293455))) (node (node (node (lf 663567) (lf 3408215) (lf 663567) (lf 663567)) (node (lf 1450033) (lf 11275075624) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 129757271130206) (lf 6510223437) (lf 6510223437)) (lf 139104127590605)) (node (node (lf 3825410069) (lf 1144021517937393688) (lf 3825410069) (lf 3825410069)) (node (lf 16711622825) (lf 139650057355316) (lf 16711622825) (lf 16711622825)) (node (lf 117661972889752) (lf 9445777888822361391136) (lf 117661972889752) (lf 117661972889752)) (lf 16712114361)) (node (node (lf 6510092321) (lf 9371720692151699734552) (lf 6510092321) (lf 6510092321)) (node (lf 12953575611) (lf 1144052852273938528) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 8781713142954398154832) (lf 53332690051153) (lf 53332690051153)) (lf 140203773386943)) (node (node (lf 3825541157) (lf 117658213859356) (lf 3825541157) (lf 3825541157)) (node (lf 127008023060679) (lf 114360215797796) (lf 127008023060679) (lf 127008023060679)) (lf 128108608413863) (lf 3178789))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 155653) (lf 155653)) (node (lf 128104447402149) (lf 1116978477548699676) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 130852890460196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071984270166999238)) (node (node (lf 663585) (lf 3277149) (lf 663585) (lf 663585)) (node (lf 3288703017) (lf 125355600674856) (lf 3288703017) (lf 3288703017)) (node (lf 14027423944) (lf 140753058660456) (lf 14027423944) (lf 14027423944)) (lf 1135037413930598572)) (node (node (lf 101715631349909) (lf 878296496611885096) (lf 101715631349909) (lf 101715631349909)) (node (lf 67624059232299) (lf 954865382027067450) (lf 67624059232299) (lf 67624059232299)) (node (lf 1794139) (lf 9445615761434799013924) (lf 1794139) (lf 1794139)) (lf 1153058410180968632)) (node (node (lf 106113677893785) (lf 1143997876692320280) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 139653278580836) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329633) (lf 9445795936206219739228) (lf 70925010329633) (lf 70925010329633)) (lf 1148555359906676926))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 756691605259616286) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035271) (lf 114361021104176) (lf 128107132035271) (lf 128107132035271)) (lf 13282128667113555558440)) (node (node (lf 46730922074131) (lf 3309929) (lf 46730922074131) (lf 46730922074131)) (node (lf 417811) (lf 837764095133827116) (lf 417811) (lf 417811)) (node (lf 51132995510293) (lf 7231862348601457147924) (lf 51132995510293) (lf 51132995510293)) (lf 139654017630382)) (node (node (lf 51129505521685) (lf 1144009971319988270) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860061) (lf 109964048269376) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 7674728336952530599984) (lf 68725987057749) (lf 68725987057749)) (lf 70926889558125)) (node (node (lf 55528894341157) (lf 8486258964412544385052) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691323553) (lf 96766553096206) (lf 106115691323553) (lf 106115691323553)) (lf 55531981545509) (lf 141304359002305))) (node (node (node (lf 122887) (lf 3547567) (lf 122887) (lf 122887)) (node (lf 130304812884133) (lf 9298185920734395400222) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 108864805060676) (lf 1925339) (lf 1925339)) (lf 1117020815994978472)) (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319459988) (lf 126455380754476) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 121510330671253) (lf 1044923081459843104) (lf 121510330671253) (lf 121510330671253)) (lf 8121131061)) (node (node (lf 52231030448159) (lf 13422362635) (lf 52231030448159) (lf 52231030448159)) (node (lf 103916399665309) (lf 8486529204579442917448) (lf 103916399665309) (lf 103916399665309)) (node (lf 1135028616763703500) (lf 8117504248913009967172) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304224653533)) (node (node (lf 125905424130181) (lf 783712103512260636) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933327044768) (lf 107762072190996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 130307766132933) (lf 3514795))) (node (node (node (lf 352267) (lf 3260747) (lf 352267) (lf 352267)) (node (lf 105015240155279) (lf 864783493874843688) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465223) (lf 122059750096976) (lf 5436465223) (lf 5436465223)) (lf 1941613)) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 102266661453876) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 8560226086891635212320) (lf 14430150857) (lf 14430150857)) (lf 991351)) (node (node (lf 14966841503) (lf 16644595832) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401697964) (lf 125358687682646) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105784551419033653416149022) (lf 8707854103567829532742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 69827243663455)) (node (node (lf 11342766215) (lf 900805693824106524) (lf 11342766215) (lf 11342766215)) (node (lf 125907840344261) (lf 120957017227296) (lf 125907840344261) (lf 125907840344261)) (lf 57731273482311) (lf 3195157)))) (node (node (node (node (lf 286731) (lf 3195179) (lf 286731) (lf 286731)) (node (lf 128105521160357) (lf 125354795368476) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 13153894442) (lf 57729259987013) (lf 57729259987013)) (lf 1071983720075411622)) (node (node (lf 1543675923) (lf 3211615) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 136350717116456) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839151123) (lf 6493974567954688507918) (lf 5839151123) (lf 5839151123)) (lf 1135037413527748780)) (node (node (lf 828750302635278484) (lf 1026927928699289640) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16845889723) (lf 9150539925943575281722) (lf 16845889723) (lf 16845889723)) (node (lf 14967087323) (lf 882802288551657514) (lf 14967087323) (lf 14967087323)) (lf 17114833147)) (node (node (lf 105563922088092) (lf 138548666662936) (lf 105563922088092) (lf 105563922088092)) (node (lf 17114325151) (lf 139654620758136) (lf 17114325151) (lf 17114325151)) (lf 70925010214945) (lf 70927023841345))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 33538393350187) (lf 102265185058846) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638077641) (lf 129754184122416) (lf 15638077641) (lf 15638077641)) (lf 128108608659625)) (node (node (lf 46731190542357) (lf 3260781) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 105564659515436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832804051) (lf 9445624759837960749076) (lf 14832804051) (lf 14832804051)) (lf 111830139851395718072385586)) (node (node (lf 10805813397) (lf 1026927929504596020) (lf 10805813397) (lf 10805813397)) (node (lf 35738221912093) (lf 1144019866924875840) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725987057693) (lf 8560181059691454447664) (lf 68725987057693) (lf 68725987057693)) (lf 68727329235005)) (node (node (lf 88255274414891845003001860) (lf 6641602571436743295004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557171361) (lf 114358739402766) (lf 106115557171361) (lf 106115557171361)) (lf 59930162274341) (lf 1157564759124410560))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961380) (lf 139648580960286) (lf 129754989961380) (lf 129754989961380)) (node (lf 6241787981) (lf 127556503011396) (lf 6241787981) (lf 6241787981)) (lf 8255283307)) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123072213014) (lf 9372062976718496792620) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 8781442900588476366880) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 10805829775) (lf 14228676692) (lf 10805829775) (lf 10805829775)) (node (lf 139100906021021) (lf 9150620998433449492552) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298154428528259072156) (lf 8781587035567761784900) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664527037)) (node (node (lf 6641602578041397330052) (lf 6862999529118679597084) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 122055723565076) (lf 680003) (lf 680003)) (lf 128108474179749) (lf 3211529))) (node (node (node (lf 95668115988614) (lf 3211601) (lf 95668115988614) (lf 95668115988614)) (node (lf 131404458745999) (lf 8486403086197690269736) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989319) (lf 140751448047696) (lf 6375989319) (lf 6375989319)) (lf 13429720636300764741676)) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 900818887963639860) (lf 12416622761) (lf 12416622761)) (node (lf 14430052505) (lf 8560280130087163756576) (lf 14430052505) (lf 14430052505)) (lf 13872528070710259515496)) (node (node (lf 1318945) (lf 17047249022) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 15301640288) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612319) (lf 8191345275000580702288) (lf 140202699612319) (lf 140202699612319)) (lf 141304358985951)) (node (node (lf 11745419399) (lf 954848889352650780) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 130852622024736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61029808136231) (lf 3326229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957412) (lf 9298194926834138529820) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7047028807) (lf 14898937898) (lf 7047028807) (lf 7047028807)) (lf 57731273498665)) (node (node (lf 1220755) (lf 3318163) (lf 1220755) (lf 1220755)) (node (lf 864788446912544936) (lf 9372080988917983051816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916691) (lf 7231916388498450808846) (lf 14295916691) (lf 14295916691)) (lf 13503516619794991923246)) (node (node (lf 14698373279) (lf 1026927928967725100) (lf 14698373279) (lf 14698373279)) (node (lf 35738222026797) (lf 1135009369001033786) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967070931) (lf 1044942872669356074) (lf 14967070931) (lf 14967070931)) (lf 17114816747)) (node (node (lf 2886000675) (lf 711654509474201628) (lf 2886000675) (lf 2886000675)) (node (lf 70922862534689) (lf 11811577904) (lf 70922862534689) (lf 70922862534689)) (lf 6913040483) (lf 70926889590881))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723179) (lf 9298059819944828796958) (lf 59927477723179) (lf 59927477723179)) (node (lf 745551) (lf 108864268189756) (lf 745551) (lf 745551)) (lf 136904835899593)) (node (node (lf 83417800140907063963435012) (lf 3211631) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859493557) (lf 9371846803936382615596) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330785941) (lf 8191345242015231868948) (lf 121510330785941) (lf 121510330785941)) (lf 2056419)) (node (node (lf 14832345237) (lf 1144021519816441908) (lf 14832345237) (lf 14832345237)) (node (lf 68723570810909) (lf 139650862661696) (lf 68723570810909) (lf 68723570810909)) (node (lf 105180088500219139439820828) (lf 7305793462074738245692) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 141304224768221)) (node (node (lf 125905424130211) (lf 7822194192156302082076) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115288670369) (lf 129751902421006) (lf 106115288670369) (lf 106115288670369)) (lf 107598678076773038304034852) (lf 141304157634752))) (node (node (node (lf 891803995751956615) (lf 3211591) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 61026184060943) (lf 7379472340983537303592) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315628109) (lf 114362497499206) (lf 7315628109) (lf 7315628109)) (lf 7449960491)) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 954858784957300782) (lf 1564839) (lf 1564839)) (node (lf 14967038163) (lf 8707745996286051516448) (lf 14967038163) (lf 14967038163)) (lf 16712114357)) (node (node (lf 122606352326807) (lf 786443) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557073053) (lf 9372062992111659581512) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701915) (lf 8781695121958818873412) (lf 69825498701915) (lf 69825498701915)) (lf 9445872513900345131196)) (node (node (lf 8412526040113556504708) (lf 98966515908636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1859779) (lf 140747421515796) (lf 1859779) (lf 1859779)) (lf 134705543946405) (lf 3162383))) (node (node (node (lf 95668115988614) (lf 3342675) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176731410574) (lf 9298113868637915480104) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6375989263) (lf 130856648556636) (lf 6375989263) (lf 6375989263)) (lf 139104127639781)) (node (node (lf 7895918115861830975622) (lf 107212585041944) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 12080382004) (lf 12953526425) (lf 12953526425)) (node (lf 16711852185) (lf 8781650066171335786528) (lf 16711852185) (lf 16711852185)) (lf 13872528070710259417144)) (node (node (lf 4362346525) (lf 6641584554839210524696) (lf 4362346525) (lf 4362346525)) (node (lf 8523341883) (lf 17046683744) (lf 8523341883) (lf 8523341883)) (node (lf 139652943790238) (lf 8781650092559614853200) (lf 139652943790238) (lf 139652943790238)) (lf 141304358756543)) (node (node (lf 1384489) (lf 9150539909450900865052) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 103365099356196) (lf 56630687899719) (lf 56630687899719)) (lf 128108608643271) (lf 3440927)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 9298275991627431346204) (lf 32438747504683) (lf 32438747504683)) (node (lf 7047094345) (lf 17180917802) (lf 7047094345) (lf 7047094345)) (lf 66527500738633)) (node (node (lf 1728659) (lf 3391845) (lf 1728659) (lf 1728659)) (node (lf 105564995961000) (lf 7379508371979579588652) (lf 105564995961000) (lf 105564995961000)) (node (lf 1744981) (lf 8560172033800502018062) (lf 1744981) (lf 1744981)) (lf 140203773452463)) (node (node (lf 119859250954386) (lf 107214061436974) (lf 119859250954386) (lf 119859250954386)) (node (lf 33539064504349) (lf 139650460008506) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056411) (lf 1062970465587003434) (lf 2056411) (lf 2056411)) (lf 16846119099)) (node (node (lf 1351717) (lf 9371657643955939688476) (lf 1351717) (lf 1351717)) (node (lf 96718788228420168508112928) (lf 81373390077966) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 15504007331) (lf 14167680482238421467232))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723173) (lf 1026907583170740254) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794253) (lf 127555966140476) (lf 1794253) (lf 1794253)) (lf 1117020816129425608)) (node (node (lf 83418980840616371656237060) (lf 3309935) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 846777897163456660) (lf 11543511084) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14832803989) (lf 9445732846229017837588) (lf 14832803989) (lf 14832803989)) (lf 2007157)) (node (node (lf 121508719763613) (lf 954870336271843392) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187765) (lf 13422559304) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766869) (lf 9445615774628938547260) (lf 139103053766869) (lf 139103053766869)) (lf 139105067049149)) (node (node (lf 95119098552453) (lf 9150359765465805717532) (lf 95119098552453) (lf 95119098552453)) (node (lf 7121298999747529801888) (lf 90169885884436) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 130307497681093) (lf 3260675))) (node (node (node (lf 598057) (lf 3342663) (lf 598057) (lf 598057)) (node (lf 61026049810447) (lf 9371720700947792756776) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738501) (lf 129755660517446) (lf 14832738501) (lf 14832738501)) (lf 16846266603)) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 14430036119) (lf 8560181050895361425440) (lf 14430036119) (lf 14430036119)) (lf 16443547861)) (node (node (lf 10671546511) (lf 139646433230915) (lf 10671546511) (lf 10671546511)) (node (lf 139100905971885) (lf 125358553464916) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701855) (lf 8560226107782356140102) (lf 69825498701855) (lf 69825498701855)) (lf 9445872510601273245884)) (node (node (lf 6912548903) (lf 837755299040804892) (lf 6912548903) (lf 6912548903)) (node (lf 97926681115943860034904130) (lf 103364830920736) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9003056068993060733092) (lf 3326223))) (node (node (node (lf 3288604687) (lf 3424599) (lf 3288604687) (lf 3288604687)) (node (lf 26941189365801) (lf 1116985074618466344) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510223433) (lf 130856782774366) (lf 6510223433) (lf 6510223433)) (lf 139104127590573)) (node (node (lf 10330428900450345598996) (lf 878307490923020316) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 105565599039546) (lf 16711622809) (lf 16711622809)) (node (lf 136353804877976) (lf 9445804910420125663264) (lf 136353804877976) (lf 136353804877976)) (lf 17249018089)) (node (node (lf 87046201075363972919820312) (lf 98966247473176) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575599) (lf 126459138850916) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329693) (lf 9445804936808404729936) (lf 70925010329693) (lf 70925010329693)) (lf 1153061709118554334)) (node (node (lf 7046766629) (lf 9371909845535072895004) (lf 7046766629) (lf 7046766629)) (node (lf 127007083520135) (lf 120957285662756) (lf 127007083520135) (lf 127007083520135)) (lf 131407143526599) (lf 3195173))))) (node (node (node (node (node (lf 286725) (lf 3375401) (lf 286725) (lf 286725)) (node (lf 128104984289447) (lf 1134992876326617116) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575395639430) (lf 140748495257636) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1071984270166999206)) (node (node (lf 663601) (lf 3293533) (lf 663601) (lf 663601)) (node (lf 4362477613) (lf 9150611973642008690728) (lf 4362477613) (lf 4362477613)) (node (lf 1712332) (lf 130857722298476) (lf 1712332) (lf 1712332)) (lf 1067481769849749676)) (node (node (lf 10805780629) (lf 878300894658461736) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751533025091634) (lf 8412670162993851039802) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376104027) (lf 7674737337554715590692) (lf 6376104027) (lf 6376104027)) (lf 2056315)) (node (node (lf 864779649745649816) (lf 125354526933016) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 136354877866086) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313297) (lf 9445795937305731367006) (lf 70925010313297) (lf 70925010313297)) (lf 2105473))) (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 9297915704756752678942) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638012103) (lf 120958090969136) (lf 15638012103) (lf 15638012103)) (lf 13282196222757367775272)) (node (node (lf 29139004465171) (lf 3178861) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 9297996777246626889772) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 9445471637450629873684) (lf 64327672045589) (lf 64327672045589)) (lf 1144045712696983726)) (node (node (lf 51131384602653) (lf 878307492533633076) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977645) (lf 12885688384) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555767837) (lf 8560172052492199690288) (lf 53332555767837) (lf 53332555767837)) (lf 70926889492573)) (node (node (lf 88253503491431971867082756) (lf 92369446043676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744817) (lf 103363622961166) (lf 141300197744817) (lf 141300197744817)) (lf 59930430971973) (lf 141304358969537))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (node (lf 103365905588388) (lf 9298194927933650157598) (lf 103365905588388) (lf 103365905588388)) (node (lf 128657491853506) (lf 114362363281476) (lf 128657491853506) (lf 128657491853506)) (lf 1925227)) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (node (lf 516153) (lf 136350985551916) (lf 516153) (lf 516153)) (node (lf 134705007206549) (lf 7305703374689027883040) (lf 134705007206549) (lf 134705007206549)) (lf 8389566549)) (node (node (lf 10551816850933027094542) (lf 13422362691) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139100906021045) (lf 125357748158536) (lf 139100906021045) (lf 139100906021045)) (node (lf 995415378645057692) (lf 8191291225207982391364) (lf 995415378645057692) (lf 995415378645057692)) (lf 141304224653501)) (node (node (lf 99517413499013) (lf 8412499009715336232988) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602263833815416992) (lf 108861583835156) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 130307766132901) (lf 3547567))) (node (node (node (lf 1171471) (lf 3293515) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 105564391079976) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376005711) (lf 127557308317776) (lf 6376005711) (lf 6376005711)) (lf 68726792429613)) (node (node (lf 10268893319) (lf 3506557) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 9297996781644673400884) (lf 8120705081) (lf 8120705081)) (node (lf 16711868629) (lf 8781587015776552484896) (lf 16711868629) (lf 16711868629)) (lf 1040503)) (node (node (lf 122606218043535) (lf 16912449603) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 9298185951520720978006) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105785658228184424664121374) (lf 8781641079862801956934) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 69826438225983)) (node (node (lf 15503532199) (lf 109961632350236) (lf 15503532199) (lf 15503532199)) (node (lf 125908377247941) (lf 122056528871456) (lf 125908377247941) (lf 125908377247941)) (lf 61029942616135) (lf 3227925)))) (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 128105521225897) (lf 9150611967044938924060) (lf 128105521225897) (lf 128105521225897)) (node (lf 4899528773) (lf 13288128554) (lf 4899528773) (lf 4899528773)) (lf 1908841)) (node (node (lf 5570207763) (lf 3244383) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783085) (lf 138549740404776) (lf 106114751783085) (lf 106114751783085)) (node (lf 102157552558725185994768402) (lf 7674566188674247294990) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1957999)) (node (node (lf 12550660253) (lf 13087604776) (lf 12550660253) (lf 12550660253)) (node (lf 137451705696443) (lf 117660227125306) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853203) (lf 936845484885409834) (lf 14832853203) (lf 14832853203)) (lf 16980599019)) (node (node (lf 105563922088088) (lf 139648178307096) (lf 105563922088088) (lf 105563922088088)) (node (lf 1581121) (lf 139654889193596) (lf 1581121) (lf 1581121)) (lf 12987084341976450695200) (lf 70927023808609))) (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 59926672416811) (lf 9297996769550045495326) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044949476249747652) (lf 130853695766576) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 136904835915977)) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 9298023798844391161900) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916741) (lf 8117504222524730900500) (lf 14295916741) (lf 14295916741)) (lf 2056437)) (node (node (lf 12684894365) (lf 12080144436) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311917) (lf 126456722931776) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718556701) (lf 8191291214212866113584) (lf 68725718556701) (lf 68725718556701)) (lf 68726792364093)) (node (node (lf 88255274414894044026257412) (lf 6862963500321660567580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557105825) (lf 120955809267726) (lf 106115557105825) (lf 106115557105825)) (lf 64328208785445) (lf 1157564759124410560))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 9298275992726942973982) (lf 1433647) (lf 1433647)) (node (lf 7315529805) (lf 129755526299716) (lf 7315529805) (lf 7315529805)) (lf 7315742763)) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 9297996778346138517550) (lf 1564857) (lf 1564857)) (node (lf 52232641470535) (lf 7305793446681575456800) (lf 52232641470535) (lf 52232641470535)) (lf 16980582645)) (node (node (lf 12819112095) (lf 1144030866671910996) (lf 12819112095) (lf 12819112095)) (node (lf 106115557138605) (lf 136352864600136) (lf 106115557138605) (lf 106115557138605)) (node (lf 1135028616360984732) (lf 8707854102468317904964) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 139104664395965)) (node (node (lf 8412526040113757855906) (lf 7084360458003596869660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 127553281785876) (lf 1614019) (lf 1614019)) (lf 134706081079493) (lf 3227913))) (node (node (node (lf 10604372102) (lf 3244369) (lf 10604372102) (lf 10604372102)) (node (lf 855780697969049742) (lf 109962437656616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731143) (lf 122060555403356) (lf 7449731143) (lf 7449731143)) (lf 13429788191944845393964)) (node (node (lf 10671546503) (lf 3277185) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 109963242962996) (lf 12416622745) (lf 12416622745)) (node (lf 16711868569) (lf 8707854082677108604960) (lf 16711868569) (lf 16711868569)) (lf 113643749955258445950943288)) (node (node (lf 35736342749213) (lf 1144050657881211000) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 1135032458745249888) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 8781641085360360095824) (lf 140202699579551) (lf 140202699579551)) (lf 141304358985919)) (node (node (lf 15503581351) (lf 8412670146501176623132) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 140748226822176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108203214782563847118798886) (lf 3490073)))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 136349911810076) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 15570108458) (lf 57729796874309) (lf 57729796874309)) (lf 66527500755017)) (node (node (lf 14161191059) (lf 3440993) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544936) (lf 783720899605282860) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698602707) (lf 7674638246268285353998) (lf 14698602707) (lf 14698602707)) (lf 13503584176538449985582)) (node (node (lf 102265185861778) (lf 11543273516) (lf 102265185861778) (lf 102265185861778)) (node (lf 35738222026781) (lf 9298185936127558189114) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846151899) (lf 1071964470836232234) (lf 16846151899) (lf 16846151899)) (lf 17114816731)) (node (node (lf 11208532131) (lf 8412426952121298173980) (lf 11208532131) (lf 11208532131)) (node (lf 96716463925156082222497824) (lf 11812134960) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 15504023779) (lf 70926889590849))) (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 954849988864278558) (lf 33538393350181) (lf 33538393350181)) (node (lf 876635) (lf 114361826410556) (lf 876635) (lf 876635)) (lf 136904835899561)) (node (node (lf 83418980732527781374738436) (lf 3244399) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 954857685445673004) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 8560280123490093989908) (lf 117112149942421) (lf 117112149942421)) (lf 2056403)) (node (node (lf 14832607389) (lf 954870335869190202) (lf 14832607389) (lf 14832607389)) (node (lf 68723570745373) (lf 9372081002112122585152) (lf 68723570745373) (lf 68723570745373)) (node (lf 105181121531399715726917660) (lf 8117450201319434911804) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304224768189)) (node (node (lf 99517413499043) (lf 7895981168451274506268) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197695665) (lf 130851414065166) (lf 141300197695665) (lf 141300197695665)) (lf 130307766132963) (lf 3162371))) (node (node (node (lf 204807) (lf 3227975) (lf 204807) (lf 204807)) (node (lf 61026049810471) (lf 774711501327269928) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432133) (lf 120959567364166) (lf 14027432133) (lf 14027432133)) (lf 8255266859)) (node (node (lf 7822230218758660702340) (lf 3473785) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 9298113871936450363438) (lf 1564823) (lf 1564823)) (node (lf 14430134471) (lf 8781532972581023940640) (lf 14430134471) (lf 14430134471)) (lf 16980549861)) (node (node (lf 105014166282383) (lf 786499) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472877) (lf 1026937269984690260) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690034719) (lf 9445777908613570691140) (lf 53332690034719) (lf 53332690034719)) (lf 9445872513900345000124)) (node (node (lf 8412526040113757855876) (lf 7084387479601361141788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 90170691190816) (lf 1613893) (lf 1613893)) (lf 9003074085041039229124) (lf 3211535))) (node (node (node (lf 270351) (lf 3490133) (lf 270351) (lf 270351)) (node (lf 8781505959783715618958) (lf 963862685677174824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731087) (lf 140752253354076) (lf 7449731087) (lf 7449731087)) (lf 130307900350637)) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 1144013269855109172) (lf 16711688377) (lf 16711688377)) (node (lf 16711753881) (lf 9445732852826087604256) (lf 16711753881) (lf 16711753881)) (lf 141303956283625)) (node (node (lf 6509830173) (lf 92369177608216) (lf 6509830173) (lf 6509830173)) (node (lf 4228243487) (lf 1135043453861691488) (lf 4228243487) (lf 4228243487)) (node (lf 139652943757470) (lf 9445732879214366670928) (lf 139652943757470) (lf 139652943757470)) (lf 140204578824415)) (node (node (lf 3288670245) (lf 9298113862040845713436) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 107763145932836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407277777095) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 9372062967922403770396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 103365904662576) (lf 13490512069) (lf 13490512069)) (lf 66527500738601)) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (node (lf 105564995944616) (lf 98967589650476) (lf 105564995944616) (lf 105564995944616)) (node (lf 51132995625029) (lf 8781532962685419290638) (lf 51132995625029) (lf 51132995625029)) (lf 139654017663206)) (node (node (lf 119859250970770) (lf 11677491246) (lf 119859250970770) (lf 119859250970770)) (node (lf 68723570860085) (lf 9298276008120105762874) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 1153049056546455594) (lf 1810525) (lf 1810525)) (lf 9372081034554964132026)) (node (node (lf 29140078370853) (lf 7822176177757792567324) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691421873) (lf 87970459942926) (lf 106115691421873) (lf 106115691421873)) (lf 15772442787) (lf 14167680482238421270592))) (node (node (node (lf 13221798021) (lf 3408193) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 10603986974) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925325) (lf 129754989428796) (lf 1925325) (lf 1925325)) (lf 1117020816129425576)) (node (node (lf 99516071190675) (lf 3342703) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675520925860) (lf 1116987273641721900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416773) (lf 9445804903823055896596) (lf 16443416773) (lf 16443416773)) (lf 8389599349)) (node (node (lf 121508719730837) (lf 12885450816) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187757) (lf 1117002666804510792) (lf 106115557187757) (lf 106115557187757)) (node (lf 121510330736797) (lf 8560181066288524214332) (lf 121510330736797) (lf 121510330736797)) (lf 141304224719085)) (node (node (lf 125905692598437) (lf 9297933718055750565916) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595545776) (lf 9932455956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 130307497681061) (lf 3293443))) (node (node (node (lf 4899282969) (lf 3162443) (lf 4899282969) (lf 4899282969)) (node (lf 91277957943850287122137102) (lf 7822257249148155150376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480325) (lf 130855172161606) (lf 15906480325) (lf 15906480325)) (lf 16040943843)) (node (node (lf 5838659603) (lf 3375485) (lf 5838659603) (lf 5838659603)) (node (lf 4362543157) (lf 139649654702126) (lf 4362543157) (lf 4362543157)) (node (lf 122609976631495) (lf 9445624766435030515744) (lf 122609976631495) (lf 122609976631495)) (lf 16443547829)) (node (node (lf 14966579351) (lf 139651063988320) (lf 14966579351) (lf 14966579351)) (node (lf 139100905971869) (lf 9298185950421209350228) (lf 139100905971869) (lf 139100905971869)) (node (lf 52232909938719) (lf 8781587036667273412678) (lf 52232909938719) (lf 52232909938719)) (lf 2089087)) (node (node (lf 6912598055) (lf 102265050841116) (lf 6912598055) (lf 6912598055)) (node (lf 97926090784102505085681668) (lf 107762877497376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9003074083391570215076) (lf 3391763))) (node (node (node (lf 5436088335) (lf 3178845) (lf 5436088335) (lf 5436088335)) (node (lf 3288719405) (lf 1134999473396383784) (lf 3288719405) (lf 3288719405)) (node (lf 12396644407632502292552) (lf 140752387571806) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 130307497500845)) (node (node (lf 88520954929301) (lf 13087506460) (lf 88520954929301) (lf 88520954929301)) (node (lf 9150449853405299277976) (lf 9298023806540972556346) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117010369560772760) (lf 936838887815594020) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141303956185273)) (node (node (lf 88521357631641) (lf 864774697781821464) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575583) (lf 9150621013826612281444) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051105) (lf 8707863122861712195676) (lf 53332690051105) (lf 53332690051105)) (lf 1153061709118554302)) (node (node (lf 7046832169) (lf 1026906483659112476) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575462789314) (lf 122056797306916) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 131407143526567) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p31883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfae1e783ea880b0f44202440187a210022d0c3d50b410fa61e783e887e30f3c1f843ef879e0fba1f6c3cf07d93bf61e78efc9c7f0f3c71f4f058d2e159c781c8b9112322ec4484f0185b6041415b80d09dff17d435d4efd807e117426185d507e13b462888ed09df70f4420f8e3e9cdf11747374ef9809a0984038406d829a1d740c6801f01320e941da806d1def098416d48bd912a22f277ac5b90b921aea779c45d079e12e41f84ef18ec21a5a777c50d1c813bb613486a09dd7093c34a4ee980760742773c3a504ce0a72772c6490d2d3b8e1f08ee19b9e19b276fcc330b4e30f23e9c83b0fa53b7636b87549db70f3c22e84b9007e0faa76cc72f0a6d075e10682da839f075c00d81ce9daf013413580709dab0bac17a80d09da7057416d4ed18a1e1aea747ce8f08da11bc6ba4ecf9b2a18fa766c8870ce120ae166884510553a1e3d88e870f653b2e37e85029d93191432185970c193b1e31f84eb0c811bde37b87b49d8b0f3c22b83ea9d7714640b18eba9d8706fc10a4ec187a6111a69ec3cf007e0fb269bcd370e4e34f275fc22f1815221644288bb10993af617981909d773a9c08c4eb98e2e1e0274ec72f0cdd2a56216848895272a4c53f878f1529202e74e880a9d6f10f42434eb58ee609b435146a78d6a198430486a69d67162c29b4eb1845a3062757c2a701ad399e037804b009a391c039826d00de012c0268e669d5b06340c482f5077d3aae24886ba918b23143564ea980420742753c01f00dd1fde44d87f69d4b14d4751c88110d922a645488dd10d93a8622e8ea08fcb23743f24ea1879e151426184b31d2d3a7e3d887ab05ee0ef23f3c8cd0fcd225e46988969d3b236c423487d91aa21f274dc6fd0f553a66286854a9d2f111c74ac6610cbe1aea749c1591cad3a4672382db0dfe1ed2747cd691abe11cc6ad4d6988d2119c6b44e8d88b2120a745c77b0ae93a2635886b50eb53a1e367875a9d0b1c4c1874e8387aa1aea740c10b031d39fe2be85369cfb11642434e7b8e320c3a73cc38b04e139de15b80d69ceb391c0c74e739b8a229a738c49d0a7120de45d88369cdf12e42a34e6d897a151a735c76b0d451fe645d87f8910323744404e698dfa1eca733c18f02160b6a732c50d0ae9398e2868e569cc302543ae4e5f812a146408c4dfb8e0237ea72ec5f70d41396e01985ab03fa229645283e09cb304f40c84e578ee215d272ac7370e861aea729c7010a01394608384c101a5393e11f82949c9b041c2608095007a034a725c6fd0f6939263378887915e221a723c3a907720b6a722c5f70842100a721c70109f9206e44a881a9c8305642b94e3f807a117426283ea9c7b054c0ab82da915f22544574e3b807e0fba71cc4450ae537de1c38df69c6f0bec10c4e35818a38ce17782c09c63041c0c8486990d210e2717c84910d9382e1c083be8f9f23343e748eb9c1623aa716c8dd11510c1e15183069c570bec382484991ba2122714c853114d20b6476882c9c4f0e24137483f83ce18221cbc83f072d38761be8e1c9c4b0f0416b810c9c4716dc35d4e219c0a0ab270fc2fb1be938760f1829104dd386e31b87049c3313642b94e17895a1aea70ac38b0d41208e36d82c28f8f1f1c41142ad85420ab2709c70d0ef9384603d8bae9c1f0d4c1758e0d8db60b02705c8ed119d2026460880890832104469c8d511a5382636b87568f8b1f1446c48d79012230446b4e0785d60b02702c81d11a1380e25e80d89c031b6c3ab48438f8e210a6ffc09f01f937f63688df905a21c12461c6d505e21c123e4c7c911861ab26fdc2d1059e1dfc35a86069bf3165c304481d91c620726fbc7190f0120963e488250599228e47688a29beb1b3c3824df38dbe0b0a6f8c38b0f06098c16d47ef885a12123e2c7c50fdd37be38c86ba84eb1ba42ca82749bdb2fcc6f5cc091bd308cc6164dd19ba2379e03d8de580f230926f1cba11bc301ec5fd487991da21e26d2c70d0efd09d61fa85f084e709cc16a8274992f041c09d8190991b065c0f947e991761fa23aec51302311d663ae86af0eb120f636c875a87372e7c0428bac86db0db41cd82cd1b4a20f22f0c1eb0b3a181a2edc5db0d6217821e3c3c7191e021c64643c78106021464b43c3878e0b3c1e14ddf859e0b5410b4ddd96622e2c3c68b8c9bb71b742eb4dd985f208626ebc3b7074e0b6a6eac4d90801374e6e185a7114b213c31287c18f8222926e8cbad010e2e926e7c8ab109723344254dcd85e608646e5c2d5077d134e37584d29033097c166881911aa20a2201c3d10805086e0f3860a842b0854168821a9b9307bc6e3c5970c0d088603282209b8b236c4054dc38792114c2d3803307c1370622985a70cd936fe45d88849b7b0f242d683e09b770f2422985ad00720f82409c7c1102536e632c84469b6f00e41e483e1035e36d64278803912a200a6d9c5150d7536c632c8686901b23744064d9f9b3e20326d7c519088d36b632a8253044136ae3fd885391b6214a6d4c7fd11ba1f326d3c64f0cd9369647688249b47116c2424da184821a1a3eac8db0fa9367e46e87d68fff23343ff4899913622626cec48b09a1366e0f382da9b3306d40e2802a9b2f1a746cac1ef0c19364e5c38615151936463098b4e9b1f079c3034d8d89c603a42814d8b841e081c16d45ef8b2a17ba376c6e50dd9) (ReplayFast.packedGroup 6 0x114c6de502d8fae21241ef4fdf9fbe111a815c6590d45397e0b18e5ea01f1b7c807502983260f844058220a04f3e6c2b25025898210ac1f550239b6a06aa40cc37110313e762378f9ca0433d641f0501f9dee059e0b3806ea03b145c28a8ff0a03722bc41350198a2e111a80bc0390b5a0f8a80ac64f0fc5404e42b885ea0231374200500f83920afa806c64f10513fb62608feca017193c1178220a013193c110500588a240141ef500788a212947b99005910a3f8a801c7270b1614ea800c2e50ddd3b8e2d38ee29fff114c1ef4ffd8a96151c36c870f0d753fee21388da9ff30f442138dd4870f1c641c3877e9fef0e1408e4f73806e3dca6cfc25d1b3d3fd6029860707fd3fce28e851b1fe13f760b1851900de01cc223801f04ca3f7408f4ff18b7a173c35d47db917a1f6a7f7c4b91fdb107c1f54feb8dae17626e0c64f1b813fa623987e29def01bc77b80709fcf01d47f2c16702d20b6a77bc3891ded3f8e2bf8f5c9fc304d404a811c9fbf04747eec71b061d3f6e28685449fb30fac1f685b91ebd3f5e16d87030c893f560dc802a9cef042473b4fd38caa08827e8c04b009a0b6a7d9c45f1f653f3e01f843d0a3a146c78883f09d1f11bc7474ed382c23b4a7e6c0951bf615347e5c11d02c23a127e4c241039d3f1e08f8e7b870e39ea7e2c45f09820faa7e1c02103a53f06084810105b53efe01d82be9f7b0f446dc48e1826a23827ddc05305b53ee626a849a9f6f192433644c788c21d2c263854c9f6b19646d74fb38ba636827d8c1e304e13ebe2be85329f5b204c3df4fab8bee1902202c5fb08093ea625e80d49f4f19747d2c65b0d753e8e06880d30dc20afa7d0c24f0bc61a82791c65503263c8a7cfced10d7619742234f9d8caa20a27cdc82911193e661e7845f088d3d4e2378f529f2f37e43504f958076034a774c45f1dd13e4e32c8e5c9f2313d40c84f8f833217d42d04f8d804a0742774c5d31a79036e77482c081ab036c00c80d49f171ce435d4f898a361aea7c3c8ef04d23b5c0ab81531c7a362c1da829c9f0b11843418ec18e961ce47688ec10d753e0e0a68f249f0311842e185b71da2152c2a387391c2d3dfe0a688ee9b4319646d04e51807a39423f5c8130fd53dce2288f729efb0fb41f584470b7a173c24985170d753dee39f86ba9ef311847bbc7450d053dd62d583e09ee712941ef4f71807e174c1f84f6f88560fb27b6c7b50f66388e3868784913f0e1c38c878490c7170c71145b18b62227c4314f6b8f461d5a7b4c06f00960b6a7b3c4c107e13d2622f8f489ecb082414f4f638cba3d8632d8f5f895e12fc35d4f5d8a0e14d27adc3f71eb20f7a7a9c5ab081a3d4a7acc853108d3d5e26e80f49eab16ac20d83e09ea70f842f3884710a60fe27a8c1d11e9f0e940cb82789e9b171c3434f4b8e260eec09887569e93174c3434f478db21d5a3e5c8530f953d1622f85c50d0d3d0e3b885709e83041c7654f3f829e047479ece850a95367e0358d9f04413cee36e84ca9e73115439386729e6f064c1104f358bee0ffa799c0a3034d3cc626c83fe9e5f193c0c987c310d13cb620783de9e57088440a88689e53109c20148f1833223c2793c3bb031d3c960968dfa9e4709741104f218e3a01cc132830e9e3f141c4344f1d832e00aa78dc4b70d753c661dd829c9e2f00f41f84f158bf21a82789c12d11c13c462e085d50d753c3e28c8e569e1b12941f1448f8942133c047848e9087210c3564f0b8ee21ec2780c03b1e013c2645e86949d1f179c1fc4e8187f239ae34a8e5b917a216a6fdc095023137a622e803d098a0fc26e9c26900e136b66c5829c9b3b055416d4d91884238fa6b4c0ff020a0b6a478c5bb0be61682477c26900e523b61dd818c91c7013c03a48e1812a034a46ec5f903e5236e2fb840291ab013c72248cd809e01ba465c2db11930ed474048c784160a7a452c3c91149231620d8e5a9183106c6e948bb8e0637ea44dc6611cd51ba61158de8843f019410f422580ca08922f7c6e90bdd17c637485f087bf0f241ef422780ca089a111c065044521160328dac87c70f241f143dd87920f721f0c3c907c1134637584d08ed31bac6ce46f18dca1bc237ac6e50de91bbe37286ee8de71b9437946e78dce1da21fcc3cb07f10aae3088d9085430a8415542af85420aba035c06300d50fde1e583f690773a3c2328d68906b211441a47f1908a1fc2166c8d50599024646a80908f8720ec3e14839907620e240ac83b1029201641d88048fdb20ec3f647dd90761f72414c8dd10511ee646e87b88ffb23743fe47df91361f7a43bc89b10ed227e460889e9167238c46247bd91c61ef244ec8e311c12256471889c905f238c417481791da205a445c89511e1218645d886090eb22ec47747bb919a1eea42bc8cd10ad1f8e46d87e28f6f236c3db487391b622ca433c8db11151ab646586ac90cb23243564863918e1ab2247c875091d2186439848e8873219421c485f90c610e2414c8610871209e43384388fc7217c21c42cd90520b323f0c827059902463f080908fbf1f8c04847bd8fbe024200ac7bd00291ee63dc80148f871f0c00a47bf8f7e00523ddc7bb00291ede3db80149e0f0f2420d85a700663b8e2298ee29c370bec70d4e3b879e38ea6fec6291bf9370e20d8dc2880f0f4420343ff87a20ffa24dc3d30935)) (q (ReplayFast.packedGroup 6 0x46362118488a3171dd40ad85748d331a647818562a3130d541e14845832621128c3c74f0d7546160a6812f022e01cc1848270a307152c2a384470e9e1cf425a8e82a3030ac410681cca2ff137430182daa18b0f4486242238caa088a8bec6551cd545ee39a86baa2f3050c0395177809e23342008143099a15928bac2ef057933560448cd4a2a7013c4389153117a10dc349511b89b2446a806c44d201945ce0248e8e9d473a8c29b517184d22d12826d04d08fd45be13290649d53005c754516d80421784201516b88de4512735c46f1cd645128b4c69522cf205445f51658b2e18123e5c7cb00c1458e07b81869cb30ebc72c5161902608928afc099029604628aec2b90399456e02788daa2b304cc72f515782720ecc1b5511d8caa44728aac5d10b7e1aea782c06f00e2050c1278f04a2a721c443588bd10ce159c2b18143099a01d4203824f0bc61a62838c43d20e14546234844b0be33dcc2cace2f210107760ee85950be1453e02785fd080545363278f069a7b115c69e45b18c92194c2d8514b8cb211848478eb9088d36f601c8dbd109e204c45785ad08a6064c119864f1b6e429433882a706021c841b44ed9824e15fc28384551db1452601984192151451e21584b92205431e26690c6a28b011c1fc51438b7a173c7688544a2830f7c4428532a27f01bc0c7804b009a391a89ed065031d44ee2e38684a273053446651378d721ac489b8457099544de35c86b10b2e0fb42655135887a120a899c09d093544c62118482a25f0564466512d87a2107c6ea512b87560a5a894c7470d093d961d58f64a24f1434821481990320892892c4211a79410e23090428ed303843b4512385ca1bc2202c0530809448637e85009f7701447dd4fbf81aa025436a82f11f7e034a88fc38d023d44763b08692a23714342b851158846445288ccd8d09f1445e012801b01ad235e10088d70de5445626c84f889571874379448b891612aa889c04f0801444617a83c0a21f06840d1833a9f87005c7e14e2585ea3892886ce05055d442e22e83f0a213047408c8385061d441e01281d2a20b11c41fb510388ba0fa2880c7510e9e175a87fc6c30de143f61c6878293633c444d7c03f07e10c86196833106422b824d6c9af153626b418989b0953726bc18b831d15352a8e12090929533114c2258c68935f26bc54c8329154543ee60f8235181143e655e847d15611bde3a086f6955f08c460c4aa7a1f22abc5508313154d43e687c8aa3063e2a6a87cc31906562a62872c0cb21c919ce0a1818c81c7039c071802a8cd719ac21986729a8310746a050f7827a43d63a48548a1e716b42d48c4ca1e3114c2d3841707c143be40181a6a1db311c0408ba8a1d70f846dacdb5036143a62db8ed0a1cf03b401548c587922312872c6e10585438e6168bb5010231a2870cc010b5a320286fced10e8212ec2a450dd89763b4286dc04908e201aa6a0c41b082a3502867c335063a2c0a503c9d313ba0c7c50350cda19e433286cc445087a1a0a800c6c52001435e41688dea1ab014420150d380760342049c09301a143463158df8a19f433c54686211701433e311861d150943365378b470c3e2d3a865c4e307f6140a864c64908d21f8a2b4c143099a15a2863c1430ae543160278dd4a18721247b9500d8a0e119c414481780ca4032403c817100d153e02483f88a93152421e854e9fbb058c7ee802300dd430608e9079023142fe3b08566a17b0be410b50bb875e0a6a85cc1310eb90fde02483f6a16f14640a88572a16b1cbc29c50b3910a14e2858c3b3032142be08283b5032142b61ef88850a6942ae0a6806e9e7f3cfc08c50a988960f7a853c2b301a142963278224a147011c1fb468d8d821bb2342c685087e1a32850c519023507a601581e905b5427e3878711088d3f1601e841f1f89427600b802103a9426e136909982ae01ca111c2530445425e1e7845d088d2d3636286f296931c2c1834b45809e01c2538c0e10ab6134a536c35f1c6929ae5a28a7114da18445354b459692187c30c8b4496932d3430a8b48a12b1bf427e50938cb21a22848c70d0f0139fe2838e7ea11f14342235041807e4102823c3cb208d42362bd847ea117179c84350898ee21a92843c625210b1f0442d5083871a1e12840c58708fd41fe39085449ebb15ec7ae452188fe1484334507d8fc641ee453866e903f38e42b8838d0efd06560ca81df04412026404881e9fef3fdc6fd5079870a3a1283bc159031d41d60b1857280db04c403650738a1a15ca838c4450d0d41be09885130a8d41b61dd86fd0e8a1ed2835c4450a8d41a60258dd69e3712b425d8fa68993132478d50678a260472832c10b02060b6a831c4391b7e14ca830c12d02a237ea82fc14d03113e9634686870e1e3e9282ec20b04820a7a82ac13120a9416e2e28db0a0b305640375057849e01ca82ac1510319414e1dd81908967197432d84c309661aea828c1930f71413e1dd829ea09b1f8c435504b8466113c32785a90cda40ec824c8051161411e7478649202541160428bdc9d5f1ff43dc81ad01163aba821c7450a893f262e98fc8a083174c779503f9d0a047a81ec5d304820fc47b18686a077064c0d55039826239ba81bc85710dd40d60ac88eea06705642ba4e9787a23a5a818c039101636f2771c3c91dc540be28c816a9b7b) (ReplayFast.packedGroup 6 0x4b6e6e78670a5b3003c05a52d78c9211bc3f148b184761cbc4585281a5824a0296ac42722ed4b4e1c08782a5a3093c35252cf8c06101a966c6fd0c7d05160a28566a597193c117866e9fd301947f452c989aa3d0a963c2e9257e1bca962c6490cdd4b0e06c802503a94b06043808517b54afe3e488ce914b11bc4525031a0624a9a784c163119922962f385a70c92114c1f08ee1114a213c13e8f08a57b213c457866aa577193c6d38ee1114e001c6e2900aa5730cac7aa52b78b5a4a821adc1bb05da0d6c15e52b58ee21eca959c0391ee94ac61808226a55f0e3c1b352ad82660472955c0e505b54aa63af8ee4a54f193c1198f36a54b3b4c73052a39c0a448a950c6491dc1160e233858308fd4a7e1c18270a4f7195493d529d804a073294dc26d11c54a661c5837d0f5d4a5e11d8e9c9d4f058c753811e9b4f08bc6d3507d8c9e40ec82486709163192483e4839907222c294ace7b0ae94a4e032864f03261f8c3fd81aea52321fc44191c90fce002c05b528f881e31520d5c2390c9e06aa946d1d710fe3b62945c13721e94a2615380bc83af08140eb527f8132047a0d5c1ab24fd39ce289854c991b17e464641ab9ce63cda006c7ff001a06aa942c12525094a1e04a813321a54a162528fe2a507144c08d50278a0e15fc813528197c6020c61252278a32489a93fc5ad047219b28f7c8cd23de2d1293ec24f168949ee1298694a4f31064633840d18a949de43988a68e9f43742a3874f1da143762a590dd0a913f862898fe0a4eb0994039837f05353f560e58fd4a4df427436d926ea4e7073c707829e9f1b00647c6527184120adc0e7526fa13a3aa410482c082cf012c0b3526d80ea007c08f526b857204e4934c3af06d5499e21e84450d11499616c8ef7809a3bda931c26500e5054e02788cd02a63bda930c14d0235495e12092569e7b053428981310eba046c00f8f3d24bf09940ab8074a4af495c92ec26104ca496e7b49259876a083c14f525780e201cc14c804b02ae362a92ac24324a71d4434252518ade13f267accfd0b0233d267bc57b0b0e33da927c5ab249b064c811524b8486464a7e9c1931fa53e7e2308f9ea493118434184450a89491e234847ea48b11bc8514fcb812a3f2c6fd4fe98a0e19547f45243808e4842920c2092451359e23484651acd03ae07580e521a548fe2c1858d1b0148f6037815d1ded48ee0b1806ea47304c40a68ea70eb948de09e875108c2144c2a55235812a04cc01d82b901b13e2628e8f88a46710f4222868a9f2b041c7ca523189ae1aea917c15900e548b62f38e6aa457007401481cca4530ac40e75227812a047a912c6df057d488e35786b50bb93da671e8f6881df09a432c8eed1ba61a8c14c829b00e603bc1c682f31b35488607882daa43f0d94087836aa43b1d1c848521b82ba362a90cc29905360bcc10b521788c21d4409e8e989de311cc7785209a3f20f825c4c5e70ec22e228e2c3b5053d470e36b85dca3770ae40e750238072408a7ecc42b1fb1447670991ba953711cc88e432186422a6a864c44f21913e760328f9ca29b11a48404f5380723d4a7a5c3af1e95123e1e5848e87ef11c41fb4f5585ca470a255c6c109553d36117914c90c300c47aa42a584823d32048c2a501211f7e15287de8f7b0a943de43cd879a2182786c0371e19167e2cf9208a3630dfc8e246e785ca46c22a7c4710a9d0dd61ba86e683bb18540ee5025807a409280bc453202d2d361728b4c96930dd45a44fb98a2a3ee27f6c03d1fd93c3e0a88f0e9dc3114c77083e0a3330d448cc51af86a646ba872c2ef21c929b636d8a6c91e3197c4784e1b8da2386a90ac8b50d2d089632a8224a32711848c940db81b6073a909c409091148462068e8ea41f38bc1f0520d8a2604c42a5520b914e19c22b2c5070ac9482638d8662a17f15f485f52078212429a902c12d029e47041bd818a9bab0f446ea4e159c2a1a7a901c14f074a0632900c5970c5a363a8aec03b22b947fe2e68e3a802b1fa400a4e61826a39828fec465082645128fdc513026e15328fcce2f08fd401e0929006a3ef04bc184814f022d47d60a88519025e04628f9c459226147c6127806aa3df0e2413851ed8b8e07428f5c40b1b7547a63ff880ea3cf116c24351e5817e00aa8f1c4d9084e3cd28f0c04f1ff5477e2838536a3bb013c7fc51db888e3a0e1e98e82a09700c482551d9809e44b28ebc3cb0a0e11b43f151d5882a411a825c1fd20953d9e01e8f66a0c3146483051d38b8a451a81cc51320713dc622f8f709fdf11747f75023a0460f821fbc40f07ed474608d91cf823e02540a051cd89b213ea8e5c457085212128e4c5071fd1471e20a8e8ea38b060c88851c3a362381480051c1812a045a78ec3d100a63c728dfc5dd08be17628dec4db0ae50f9e1f385d708c2132a8ddc7831bee0e041b347318e121cc23b4c55b0ed138ce37080cb1c6546e6360861f0ddf0ba437751b791a61bc23dfc8030f7d46d60ed8200a3671b2415651b18d8a0a828d7c2eb235b1b6c15f51ab97b246a61198beaa34f01ec5d351238d8a448a8d2c38b0f051c2e16c82788dcf1c2c37351a385da1b7c0e182c2a3430dfc1e0519f85e20b028cec2f10daa0afa8cdc193034d466637080cf1c0d465e3a38688a32b22a433751938ea21a228c8c84b10bd463e17b87a71c15))) (q (q (ReplayFast.packedGroup 6 0xe492592550c8e168c81451db88d2119c63e458388fe476c2c1858d18fd476e5f7937b17cd36d695985ab1b6919e639c874b0cf2476a9c7c14d271d4fa61548db6a67b118499e44c7848604fc26353e7a44a46b434253ad84864eb29f2c8bd0d254f8e08f8119025e0c3a9c4d38925654cf63a8933ca30f0d2c08e473d8e7a461a9f0c11f02320d041a4829ea47f162491f4d6d8b1635b24dbc6fd222126464dc89910ab626da9efc4b5012e034a961c2b9258529be5a78b4b0c3229ba961c03b25854f769eb8f8ca05f40bc08e4e31827238c29edc4ad09354f662868e18a7af082410182daa5870f841ef85a3093a4b0a87ac4bd21e94f560a8818ea4e7090493953d383d207b416d52738416171c939913aa7a30b441678278a79f0254096811ca76b1184121813f0ea2495492584c724ce19749da9154a79b090c342874d1f494f2e09c83af03214f263958e7ea78f49541878e850cba1a0a9e2c24322514f0e9d586a0a78311142a653bf8e5614ea263c75124aa492c933865b098e17729dec095025a034240ec13910390d1e1a380d8a777171c8dd53b9a0e2146c43153b7820e03529dac4b50a992106420839ca7670a6414f837d1bae4442745c1651d154b462f192d0a7630e0435153ab84c64eaa9d7c1331bf54eb61d8829e918f0ec446353ab84ce0b6a9d4c163252a3a9a9cec04b06fe4e729d3c3e107be168c24e93a6a66b127499a53a7807608fc15c813f25854e961d58ed2a747362c14c53a183fa40ea9cfc3ab05393f5e6c58fd6a0f311643f74e739cc23f8483c8e72a73b4c440e9539b8096362a9ccc03b057246ec8ae80250332376c06c475d847e04dc7c6875ca72f375c7b6436d86da0cea646c04d19194e561d88296a7271ca41c9833aa7230394086538f825e061a9c6c85321454e2e3248ee2a713202c7e953878c124e1635a8780a6c304b49b053838e524b12920c23f248141de917826520b2013483b4f95825a02547ca48d785d2235a83bd0651ed20ed483b538190fe39fa9bfc5ad25b94df61d78e4ea6f7160423f4d098b5a169c684537982a2386240ec3af1c610e5e40e8396a6ef11d43f153758e4e4b129b9c20b26954dc642687e9017910e621c8dbf0a714dbe35b8752a6db093c86d53698e424da29b5c13b26554da622c854aa6cf192433453658a0e14ca9b1c5ad0b4e30029b0c0951e014af62d692bd1b754d7e84886a29f57109c7d551bb847e46ea9aec49d1e254d2e1d7934aa6b71ed43d887010ee645fe7dd840122fe100a9abd35703214d667dd8dd4a6af03940c653558e421ed2935c155090e063c21e80e90ae5435611f926a91b717dc46d90d5268e362a9a2d3450f694d4e7c4811ea6a31bf47b6534f9d0a39ec3d8534d8286436a9a5c23f053d4d169a286d70c894d262e586db039d236e2fb88db0c86435402986ff05b64d1e13387730d494d1632286430b2e177a9a1cd8b0c854d0607b8060a67f10ec2434e178976385a759c7271d654cf628981370a954cee37e8644a50f0ae4943533987461dd43d95337826a144c7e64e73826a39ca99ac4591fb54cce872836aa66305340c651df8afe477a87ac13f21e94cbe0989282a16b129428390b4a65b12f4865532b897a1522994c18d264f0dec1a18e84a64b1f7c4325323802e035a990c107027615240c591af01a94c7e38182fe9cef00ec73b531d9da6238a98dc3d5033200aa98cc513023d4c262349308a62f1bf495a53158bc647f2989c13d0a9116c632885b0a6230bac16d530d899613fa97ac5ab20454aee3818500a51f013c2018b4503de47ba0d5c1ab25ea4a040a688cd251d458e8b18060a30b143474541aba50206ac777c017215539d60ac807483574bd46128c6915324a040d58c6b0c923bbc988824f029a4c3400f804b009a42e48c28c63186e4a5c95d88a7179221cc0838ef11cea31b2986d0ab25014bb67f48c109ddf31940ac912f20b248bc62a801f049e3bbc9768c629ddf11bc777850d099a15d4922875f10b622f477252eda0c247d45e48c37257719247b98dcf252d06ae97a928118d23094986909b1dae3da454c90ab00424c441278c11045e4aec0d585a317f608349765311a5024c3e0a68072a5db074c97681d0a61b4bd46128c6918ce3d34608530b8d3a18fa984c6490d29221e443866aa60f050c4665305899a215c922530389e60642290c86f0a414c06037801f01a20bac0c352ff84761cbc33552fd8e4212742a452fb84a619540c98f2a85670acc17f524d8b5608ac92652f588324bd297cc82911694bd60438c2d250248e461392f908d211942338c2f184630a402792f4a5f3112c1e492fb0a0e4be297dc44b079230a40ac92fb185e192497e914d186241640b3804d1c8e063c08390651782462c7b98c090a0a212c032885ea5fb21b44248f7320c22f0297dcc2902b2112c0b3912f21363b5c7b48c2320ca4bec0c7847f1c8e161c618501580ca405297dc86d10d6212442991491b86428c24e8c2b099a1c0c27e52f9a11a21b440b8c08a5ef179c31252f589b205642bb84070d3a01d2979c70305b54236233908ca5e31e946d252ef829a42e2976c2b104954bae71982c10db61522974c7490f694b9e09c92e5875a0642971cf73179d4b861be83bea5bf0df413852d9806603e4154812325b236da96ec45307c2) (ReplayFast.packedGroup 6 0x25f233cc461093a40a47ed850d0cf140a65f78bbb17ce160c2c0886d28261ee4052897c8c73090c92990291562093c31c8298a21f3d1488785a327d22f728efd2b717d6112c01c9151094a3dcc5f7884f109a200c3f4910f17ba0aa409480bd238f01640d3510fa78a4eb42d181f520453f960c98bd89e8b1d1423092491e361a0a420c3b125d102ae05587df97f602145eb46258bda3d8c7a240ab828a02ac209808510821f7c5f485e703fa421c3b38beb10b6215c22f88bd0f8221bc31285a31fca2fbc7f18be509722f641188a9b17ba2f9c3a88fda9fcb4f14799cbdd04622f623efc08510820fcc34787df2355210604284130062011c1e58bbb10822fa40fe87cb0ece215442e87fd17b201940c98f330f853f8e226914c90830f3c23783f30d1e10ac3ef8beb089e21045f788a917ca117425c914707d6168c2e485b900323edc45788710b063ee47ed909f0d7521065dd884117ba0af472fc2a915dd22a6227914d11524dd2420c3110c1e09ec3c386fd07622d3c59286f585ce210437a47df977617b43b284b917ba05045f282a902521f7a4eac42b0c8125d637e863c90f71d1434248658b8a4f12055c0ab17c51d9e02391c6815700c4023814507e62f2407c87cb18ce1f8463188650eca31a49fc876518d2115409280ab18da4dd439388a7115a37146df8eb323be14146328163091a3042055c76518d2115421583b10dfa02ac24e84af10f616e43b3487b8dfa1914103820f10f6319499c8fe5273601ba43dc12507963f8c976887e81571bf41d8876518d210ac43d85a30b7202ac63287bd0f6a13e424c8e54815730442838455024a11bc1e580651fd24a4c797887f01563f8a43dc3ef0c8a005c103820f1da601ba432cbc9186e0aa40a08c63024a319c34782bd13a91f862158bc90d1e117425c91470bda0fac2d185c90b7231a400c8ed10fc231b441c8c37026e39ba41cc123055208f439488388fc33b4437e85450a0613e439a80e90d7604347dc82cf05ea3db215ec2c50dbe0af23efc5c513aa0af68ce82c5057a0bb431f86b105a218323decfb90ecf39543da476588be17142f684af279917b622f842b0b5f17141f444c7917a2a6a246c193254e4294127830124d90e560428bde828b2f7c0428c46802b311c8798015098e31a43918c11032619540328243008e4fac6318b9b17322f8c207809f007211bc1e5868f012a04cc72f8c650afe141c7f48f9d10be211c42a888d0f760f848a2924501be12343ef85a30b5e16942f693c50d0a41c44328145223a31b49568765072a0d0c5964145891a1ef443d87e109a21d9c2bf850702891c8e61b8c6327d62f8c04f8c1127ea22cc423840f00720f7c24f83e10b4a16bc0c9865500ca2e6c5cc846f07961c8c407885f280e14142838c6506023a9a391c065024e011c1e588570f76491406f87bd0fbe21ec43284d10e46506a459cc110caa01949fa8c6308de0f2c6e28fe90fc6501c63285050fd70c040b191cf1cbd131e00a90f3095231a418284c6895331a423083db897a39ca182c751027e090c23092532496499c2db85c30886153425a8f9e802b311c879801518d20c141218047081e4fac9f68f5318ce14640b192751d76059c75381111b164f82182cbe3186e103c01c8bc918c603e409182a9094a4dc47b943038a32058c08c4015988e43cc634801517c6090c01c8bc901f21f2c6339253249616dc2e184431f3e1d442308257895a47ea00acbe3186e011c207803908de0f2c6088065032608c45e48b99173603e409182a90f96319c00a8513221e0f6c0d787fb1002371442987e9280e3f4c8a280bd06020c0c18282570bd612a445943db855200e42d785a507b625d43f580bca21f30445e483cb0072011c61b8065032603e400a85130f96319c154812317362e641188461081e36dc2d785a512ea203c40887cf0fce20dc03080bd093a410c636854507261c848874975855208c4a038fd306020c0c18282571165005600a940c9167022c047808d023e22cc0ae81610fc2362c16e81fb057a04344ba532581be4c9290dc29b053201d41bf921aa8470c04a0fc163244d43ce879941f28462feaa0fd0f3284e103ca12941ea85302549565427a1e6103c9fc92b6a3ab011c23791d4a6eb11549ba54259b863d649215423808e2a5460092111eb2370aa10c72726cd507e95b823328172a5460b539387621ed2843c5e7082a07f42d4908722d543ce8798c468f97105402381fd0f963a3a41cd393107219aa879cbf71cfa502c023864918921154a0f8a95189a43cc7478e290cd9507e20a8a9518994b666dd884d0fd216b4229823d25b1507611a9382a8373fa443f91dea8330134834541790620c1a313c7c10c4d3bae45e8eeaa82b113c62345d98b32198c35785d8a82745d457a51698caa45a47e952f788224bdaa08d40b17ed245650689a703462752488c91103462452a07c6b70ea9503601a8123055202d2a05c233181950269c188392725501e0c98224a80b0aa40d75403978a00d45fb5401846640ea291c52307b94ffe13281e8a7fb193c60d53fba062306a95bc039256d4fe61198c10a3870f5421d84430d12470c34353f7981e08c461a53f5982208c461b53f397ce141c5f253f180722fea9f7c5890af62f9a9f6cbe3179231948038c62a7d7112c2288c62a053)) (q (ReplayFast.packedGroup 6 0x311c6348de9046a17348b28c6702fa179c5624015810a304404284a907ae02ac2f5801517f517ae2f5872327d61c9411f8033081e319c3b38855109204cc961472584164eea391ca9918c631a411f8033081e5094633820b118e46ec63685a307c2373ca1045eb847e0f5c2f5875122764ed22f5c033081e2a649d3884710a6490c09f82b9047e00ec633820b22ba0094701459f82ce17aa254c0ab0952167c042872317f5167e0428c37015612a49f58c63024e1c942cf879f0fbf31940b187a18a324a54913479f8796141ca0d8f9d0e42215489d924318cd167e631812727d600ec32a8033081e0f5c1e5868f18d2118ca1282350e5e319ca0d92dd041631942d181630a32074491380290b3e111a392cc3718c6049c9f583d70796090463484630e5e506c7ee8c648953021425445eb807649c40e88ea91f1a065c9ff8fe6895317ac1eb80ab21e612a22f5c5eb015519ae2f192cc8bd700ec04a8e61026a057425e80d9056e3bdc95245838b464f1229dc44d201a21b48464393876e1ed21a2c4b90a8905de00a8d0282eb4dc41ef40ab8156160c5f18bc901f2011c017817518ce10543b3885510ba1f9442487d300c207d40bb8c63024a3dcc623839318d20d1460843939ee21f7c7e443458caa019420a85e7008e11bc22a90471cd6141c1278a9f18c905de2c1817518ce10545e48be301f200bc023876710ba1f4c03081f50156319c20a85e707e61a3c0bb9165068a31a42e9842f16950d16633817d082a179c3248e6b049e0a620bec5a30ece21547168229048231a4a128c470cd6117477e84b90b8240a20bbcc67082a0fcc3478ef3085e311ca128c6904823d140e788c324aa3ccc53541758b062f24017804717c603e45cd8b99015611bc1f9868f0c1e0d147678c690cf2311c2078a990726168c2dd85cb07c23b44427884710a222bc44588530fa6451492280610bd613340be8121024605d40bb8c37047e231c75d884118da319435d876126ce1e8426787070e4a4b1a0bec40f005e0f844238853248a13340be8c6502c641ca0bec0f9005e103c1f0884710a614ec92284cd109a1fe476883cb10821aec60880650f3e4b5c61b85530abe04dc39e830b255e05f2420c09d27b51e7e1f0884f115e08d47db453b87c2213c45782291f6d0e4e2c180ab068a2f245f18393024630dc11f853a872702ac1a28841047e0e4c28693a88727160c0558841047e30dc114868f07e60d147678679188e2a64634820b17c631949288c6d0b0a1d841c9872927061e7c43a88aca4a31a3c37e9251053a5064038525184ca0a3c7b648418d1e0fcc05583451d9e160c33c8c471532103c4208be2a4370bbc97548418416073c1538ea90d1e0fcc7678c690c922f2407c8c110a7630dc11a8841281231b2420c02f259a178c8b588550fca203405a800f0442093c90d453b8a26082c7c681cf026e443c08e8261067a0a5a1a4ce0f052d0d16055820b0b0614ec623840f27da146475d923b1d4e050400b8021068a0d240e6453b8b06318c055927318d22f8c5e4842b18221734105853b23be31b229dc03f07de127422a8125005e03e41e587270b16506c29d8c6511061f9c4204ef3807e3bca420c03f1c76127405e82a71081207e26a881e9d9f082c12085c72276118492981cf0d0e1b6c70782c10cb60a5c1788ecea3bf10ac99d51c7807e11741f6484183a6008491d47df893a4a222c1c0ab0fbe210404280330816112c2378bbb17d2179c921942510aa215c5f5884910de09048a483e11ee62f6424e85a317ca19547a284611cd6160c92a8fdb049e49bc038510fa4823b4c3ae4841810a1f7c01980ab0416102c225846f221e49cc5f586491082168c2dd85cb25420f847688229109e211c42588af117a214c4378669248a11fc26691c717de160c3c5872902ce15cc7728bdd02d2093c0388295009a0eac16d51c78452231c80fcbdd046a2f62420c20b17b20194205844b08de0f2c4208bef238e3aa40e791df17ba08d49c188a7115622bc42990c9109621c492285052292160c266849d203e15c42b9870305de49428efcea9248248f28e3cbef00ca11bc1e58229047e2f749c188a7115e214c8648871248a14142c19075899a41d2420c64908de1bf4420863f17ba178c11a91fd10aa216c71688bd0cde1a4c8d5c7210ebe1eaa887cbbb0fbe102c225846f17ca3dcc423884b10a621bc92284cd08fe4fbc83fc51920e93cce30586050bc20b4435880da8fbf02140558bdf08261f7c5f485e70ece215442d88571c5a22f4437897d17d619242279309248e093c7998be5097240f622e8efd007e442c2d185c10cd240a6768907e9e674fbc54fc16300e525f601f845f20791f7e5ef927317d6113c5ec865500ca17341058413007e11bc1e5842b0cf20fbc5f2849d26762fbc45487270b0e08a48318ea924764fca33cc5cd228d095e2e6842b0c8902ae3ef80ab07ae095c00a46398fd202d212bc08504ad0af637e884084af02ac15e91ab057a08a422580471ea62fa431c846117b208c45ee92530ea2492c2e182571f4d18e615e844b008e3d4c5f48bbb08162f948a88bef0dfa3ccc3a39392857b112c0238f5317d22eec205803908de0f2c1f9868f256e2fac7f291df17ca2f64032910f0c722f7415e82a9153e2bbc33c914915e6213c2798803238e) (q (ReplayFast.packedGroup 6 0x4840928c6308ba144c84b86630d6e3ff2112c17701563154027912d015631540bb84210d1e013c20185e318ca172c631879f18da013c21084030bf6444c26e82248f3f141c23984550c921d8475986930cf321cc43f45cb8cf21f845fd459f9ae215fc6bb45798b9a471a112c04f1bae12d437f8f6d0f6609941c688e282ef0214055817718aa0894623803317f6319c20d93f9271508960bb8bc9188e319c017841b271608a42bc8c37009e3d9491e4177815631540bb804f0b0619245e48c4701f200bc1128c630f3e48ec632422597f6311c2c18225186e16b402786491e5247742f18c650b3e4fe4336459f88e6192445388ab10e6212c34990170ec212749458c6c844b311c5fd85ad009e199496c84092226100c26e85fb096a083c381883918da375c9a24177844a160c32480ab1792311c62a80f9005e05dc631879f0b3d05de027820b0d1e3ca421385fb222613740bb84b509ce13a415883ab05fd05de02784030bf6082c09b8513221e172c2fa823f23ba05dc290911d0e7a1aec8fd830b087e1c7a3cfc4a5024a0f2494892848b3f477463242258b0608920bbc04f080617d42fd911323ba137426b81768b07114ca0a4225986e08942bcc2351821148626b88408403201c1004225986e02ac62a8427044912d676982db04ca01d2112c04f080617d42fd85e322261a3c60891dd09ba135c632817718da4e0c93b8a9a82ef082c6eb933b0dfa172c3d98f6d0ede1aea055c22502ee00540558be317d2104c3b3885710de14845f5844f210e12d49238bd70af22f948ac93ee8a432fa43b3885b0f822f8c22f897d1ece2f5c2d181fd25ed12d600a8bdd044a2fa43b388551c5a2f8c05581770c92113c80f866d0cde168c3978de917c9089600a8be3082605dc055846f07962f64032830517d6113c112872309522f5c5f28521006208cc454881721922fbc42a87fb23fa178c3f2430588be4092112cbdd17b2019420983cb089e407c1128be50e5e4b1445388531fd24b5c9228be70a0a41d2112c4c508ba4cda0bbc01501560fcc3de8177085e104c1f9868f17d22f7c2f39425089623145f58bd7007609043cf8b4a82ef1ef400a80ab02ee0c14112841317d62f7c5f280330a4212d45ec4521a2b24fca25ac65500ca112c23783cb1f3a1f8c4368847229a0f842c18bee844b089400a8bdd17b21ef400a8bdf08960c145f2817717d608a405583cb04622f5c01d85c70416074429080291f3a167c9f94225802a2f640bb801501561ef45f583f3060a2f9425a8bd71fca2f7c22580330826011c1e5822522920f843f5849d0b4602543ef87cd0a4207d4103820f00c23b4c9f380f7264601ba112c84f108e204c7f4822528462f9a3f5c177002a02ac3de8beb07e60c145f284b517ae3f945ef844b0066104c1f085a30fbe1484103820f051a3b4c03947df879620347ce82250a0a1fac9f9452197be112c209885510da47f48a685e3259a2fba25ac68f007609042e3820b03a206640cb860d259a2fbc2c38abc860b05dc00a80ab096a0c145f544b582ee1ef400a80ab07e61a3c2908bdd17d62f6425a823117ad14861f9868f17d62f7c5ec8461096a2f5c7f08e7306021274a03880b229105de3de8015015605dc3ef841310ba113c324846f07962f7c5ec8be5006601941198bd7041646ec2d183e1109e211c42588af0a424b5a3efd01f089e19242098bdd17be2f943978033256e22a496292dd17ae2fbc45385a30416214c98a92cc82ef1ef4209801501561f7c42e813f17b208cc0bb8bd690bb19245ef8033256e3b845eb85a3041646ea3fcd02121451f7e05581350a263f2c99547bd802a2f8a3dcc5c321d112d6230803b0416090415285c72276110c222865b03a23e349a48f9f032e12d424d860d1d8d05de25e81768f3f086c8b285e103a1005604280148a1300f4260842b07dd12de1188f3684b74e344354177807608fc10582b90fbd02469f2885a802b304404880150156096c0bb845f007a019402383cb17f600c40c98509096e319c7b381fd0ece1f2c2d1885501ee130475744b788be00f42e283f1096e4f32284c0ab002a024412d8bfb02ee117c9fa8f670062168c2e28c670ece36ac9d0425b988e05f62e9845f1ecd024600a80ab02fa1e7c0bb8c6917f6421c63384a918c611548438c670466064c018803d00ca011c1e580910812017426083ef0b4616e4a00907d0ff61c9c7f487b718da319404583b10dfa1ef2048c047006208cc22a87b910aa064c188865500ca027c23783cb248a1fe46e287e30f6e3f4ca0385090a16037c048825b282d1fe60238031046611543dc885508de0fe42f1908718ce229c3fd937518da1f9601e84c108561bf41f786430b4607d4a0047b9832601941e5880d1f3a1ee4a03850501160c04956479f80ca1e7a3efc0d9004a45723cfcc4718d215e463184550e46319c8ea850722b23192391c20b0b9a46ea2bcc13f098a37a422e85c10e9d05f6055801502fa05dc01e8c370caa31a45fd82350af2102471f8c6309821cbc22a83ef1166168c9054579a10e319c61b823501560f2c3918c63024e1cbc22a941b18ca058c28c9227091a39ec40793050af11c8e05584a9885638fa0bec015015605f425445eb8416173499d44a9986e0f2c6348c6308aa1cbc093941b0fbd05f661b83f30d1e) (ReplayFast.packedGroup 6 0x110421e8fde9327264c4ca89f90ac228224cac55d0ab627f24c9c995132615644ce5321809a01ba98bc04d04c201d298ac2ef06f60b04983c6af061d4c166138081175d4bee610807917514bb68768c20a5d7013403a52e988aa312296bcc4f047630ca4fbc72f025212944fb49b5937226fc29289b4a58f13b420184e2a5870bbc08652bb86f64ae40c1816b02260134015803b02194ae60cb82daa56f3f5491251e5819247920f0c1e503c14abe90d81889467155c51947bf83261efc81d52ad90de4232801c45520054a963308446a52f1c9c73f52958b5607f4811529384521c84926440589b2375470c815b080a3eec948d0652575402e406881704a6004c80550f187764c5a822cc33186e30f49488c3508ca113c822803321e2211c425885310de11fc217807b174e1d9c8518c41099a40d484d8ed71ed230ec08585810a021c046215045a08a30da948c411082e34d26abc1bb1aad07860f0802aa2c31c543be4eeb8c9e45822cdd12d083e3bac029859b1e6141ae1e484511fd1367e22d868884ef078c13b41b18e8a15220d4c43f20d5001e0d8800703512cae32a8d9e9463097472d417b82f62cac0b88a4082f705ec0b98a30a51300c49d04add80724dfa525cadd00d2292a542d289150a184454452898c3e18645be52778c3e49da103c2070c194a1616a82cf042e0a72318c631107d16760f5859d033549de0d18c009fbf0c3c04a851d1fbd431e32a90c69b4f50048248da6a4e319647cc480b807a202a937c37f077d46b628c8e18a1af14649bc50198bea39827edc4bb1fb5400621e83cf20323f627f2c05b1ee5388e24a84930239362686b83069aaf0bb48d64d099b1234246ab4e2185da0b6a1cec38b1c450e661ce82c707312b86199832315c11b163628e2120012b9e18a832f064e2b9a6eecfe71bba3f9459a5255987e2fd41198c0a8c4f189c42d525383ee07fc6004fe78ebe3f9a7f0c7911fc1494622a9420802b05b400a51c3879e470a646c2051919493622792c4a30b12f4990508d889a423267bc58919ed3d9611f8f649f3b0f2c7ce448f8a0e123a422c22b108945262df91489fef02547fb48418a1e2102290c51b0a41460e0ad91849e53013c794513b848244ea786c4511e1904fe09f91829e0b11cc7824f2f80ca3cba795c0651e551a662398698a2a711cc8a9504788de411a809c65520261d9a921c7670bce131c42d52278e2a111a8d5d1ab0ac548062148eda8f9700c43e54e578a32058c72b51fb807a041c2608f12a38f156c61d51bb887a15ca8b9c4250911293656f80691499459676b909b1ed145361dd87b0856716dc1595149833217f4730510f8dfa10ac32148db884e236a881cdd3009609a493a93a2a0d3374c76b9068a1e7106495b50e99c8a005c40550e18c92406c7db50c983f2114492650c78bce094c735508f8b823d7a6d4c0611b524e82762c03d1d89148e2d3864908a60f2471688491052148c9b350758e4e1cbc621482390460d9a72dd1731cb640a2839c43d21b6431c88250298bce19242378694a03f0e2c3bf4ffd86fa0e240c74ff99fca37727f3cddd1fc23f963c88797171d3f863c4878f16553f7614882f325c13f2e7e590e09fa716a45fb4fcb8b4e16ac6014ec5885213047624fc988a24a127d6c4bd1f53144c09a85468af314742bc4347868e47ea7bec4e309f93cce64b813b153646bc9954ef384d23c62775c3cf002e3df2767d1cf214112ce25990969d9b48ec0b185651d8f013494f80729d67192422a92969d5f054485c4ea782c615d24ebc1eb0b3a18221a3c13f012a0d1c7f049cf84564bea4e6c797257126b650d8a170f1e280a190c9ad0642275c4e68315139d275e193831b13ad039e01d82b903a9039607280e700dd398632d85a09c7f139c27884009c0701c41c4806e9b572fa46388125179d340e230874521252b161bd871e953f127471d4a9d809e100a54dc13b020e3ea24eac0171ba5231e120820b0b8e073a459c427116523163a89312916717dc321485d83f2493241cc65908c2423a405c45f0b8a10841f648078b8a27523f5c45f0b8a1a0a3f2c9310fc30c4c49c47df8cfa177a3e0cfad21491ef60c9803528091e7e1548231153916be22f84210b5d1c8e2308fbc8b9709a432c86a08acb146475344b588c23e943a586848567170c7cf4177810a02ac62a8177056600f402783d10c921a3c7f68efb225a130420f844918c631941f784030b46165c04a802b22da07ac2e6856517f612d461b4579812a0c2c95644b59db21cbc11e8ecc856705dc62383c90b06013c34782b318ce370c2d3884f108e22bc9b38721096a318c3978c3725da319426c84070bc617844628bfb007615e225ac4bd026a1522159c04f1ff23ca42138c650bf6444c26e84b50b960424107870318c61c8c61b83ab05651c8e62383c90b06049c397941b1821172e213911309ae13740278f290bf63fe495281090e064cb22bcc23f0572457490081d48acb1c8c0cd4225884215e20bbc085179202ac62a8177009e08948968c6302ee3194324841f260e013c20185e3222613342bf84730aca224c7758b44844b03e411281770d1e319c0278fef0972107c01f91032226100c5fd920109ba371c0fe82d1021a25da2cdc59b0c0d08965e481770cca02ac3478c550842013c20185f5044a))))) (q (q (q (ReplayFast.packedGroup 6 0x225c2c849978c3e28444e3899713de14940348a0a933727d450e89c9133626a42928a0b850232624d2c9a51426283a4d2ca0b134618444d24a0b8c32187c5054b8797b6021c5f149ed93da1e544fa4b8388be3c5a1bac78f06e92e0636186c714392d7e17490fe943f1e543c58a1e9337266c03489c88b3b4c441bf81130b3a10f465e811a80ff30fc7588c2c80fb01fc5af807d010233925afcca1011232422ceccbd0b392d6e2528b5a80ff332464d807f1a6123ae289854486eb1bb44758374968f28144ff861f134116762ce811326220dfc08b801f00ea01542438dd085570aac5a34b5796ae149c2968b5e96af2d5c2978b6e950f4c146314a4d94e614bc53f49ad887a15d22cec37d26210afe037826e83db060c0f641b780a64b3a02ac2bf022638cc1778055017e03148e0811d2362060c1bf81ed088210f428d851d09da06dc243859d1bae362c02681eb256e4b322cec42f1e2e26c491241b7809e2e04203405585de01540864115822a2fa202ac2ef05821b543578055057e044c1d28183030a0eec850878109da264c4d68c7e80ab015408982ef024229342ce8b8322ea0b040db921b1b561b7c1d293d72382045c7c691749487065c0e84621887611042a3459d85de167431086df058202fc526812102260bbc14c837d148516760908113041645d42ce8d8a8c430afc31084f70c7d18863108a4d82260afc204828f170e0e940c183bb04520484997811b2382428421e84451d7245d424380730d4609045438a4d025230dc6218c3f11523102526cbaf18ea31bc63b876114992a1e5e18bcb150e2f525c3c2ef021a2e0e090811305de02fc2ce8a4394864c425c0c1eb1bad2d965458b4516ba02145458c6902ee31aa5aecbed01562f82545c39b151301ec03b8be294df01ec5d14a43a38228360c18ef703d927a64f289e90f2a27aa4fcc43f2781190e7e58c4c857f190c8ba8107057d27de6c58644857f190c8ba80c5017e0afc36a86db0d5e044c4fb83a70f5647044fc941f20d2420a4fbc59d2221190e15f86db0daa1b7c15d82ef1486190c5068e331c76015408683a527ae29bc7c68241190231346388c3d13ee2f3a537c2ef02260afc15d810d0306290c08b4a0d85de290c90d42bf85de0b0408382be839307241f746438416191432181c90c41188e20c8c668c43361c14c461b8c3634dc61f461b8e561ca46a742bf822638d415f911105de1674160461784820a621fed2791a86104c6a442bf85de375c1d382c1017e38d408982be80ab044c177860f00aa1b5446182c11c6a0e9c1dd8dd7017e0afe77b89f883e3186c53786170c462a220f6c37f13f1071e1c09310836f060c961405583da2a2c31082bf05de0a640db81c9038e4334542805503e225848f28a0d07fa290e0c2810c941b060c08643fd8c422a2c5c082bf03da0a640e48a0d05de2a140db81c7219a01540f8896123ca383c0898e332142046c2768513021a0eec5ae8b6514862db45c1855b0a4e1e546c04055857e183c9888dd706fe0e9402a8e25017e4c6c8f283d10c1101561fe807300a907b65c08a8b057e0bbc1be8d87150a1b7c16080bf03da2e1c4878fd4970f18644b192b697032a2c5c08d87170e2a126c3c37d03de4c425c3c2bf17020df417786df058202fc5c381ed83da4c425c3c9651fa9186e5378b870c362a325c0ca8b0532188415f81c9170132f61778185018a0432545c2bf04062a2c6eb91b095170bbc545810d018a044c8e04a8b857e080c65e4621857e18841018a8b197b0e947104b4b820e0b02545c62102260afc10182ef021a0314710859d86fe4702155c2ab0b3a2d2a310ca8b0b460afc65e81b7051e2a146a9862123ca07ac1fe931100aa0dfc0394d539b262592310c621258532f631082bf197a00ec9614cbd857e168c0e881970c424eca5bfd31902812df6619823518192a2e2d190cc8c43044c0c181850c4210f408d4a838f122a02535d1a7186d184e3098a6a8c430afc2d18a85074a4c440f78299048208a40c190cd081238cc4d781850776183c1778487020e18841608e0f24361abc358877f0c0a0fec85b8a8b1506264c4d68d531b0e36044fb8cbc9517310c61f8c371876169c2c08d3716e52a0e5418a8718e6169c6244a8782522f4c5e488a917a12a0e5ea8c77191227dc62946218c0610ba15fce9b057d184e54186130c4218745454a839506185c30d8a8695072a0c3118b7e968f2d1c5be86171701167630e8b86857f0bbc307821722ea0bbc15f86b1233a48943078a850c120f4486683fd0b3a479274dc2ef22ea031405f80c9233a48940898e9b03c207ac5424a13942618544d449f9a05e045a0f5c1eb13f13a6e220811c9b27187c487411385de0dec0899307057d2a165428d93170127f6297852d129527e60f891e4936f01dc5ef499580ee2fa208ac07f18cd044e1bd82ef13f244444fe8995022a3a1473d82db0226008c4db92ba9bf7021463349b78f5613bc2b841139bf60bbc1bd830f05b627e41de89fd132a044c35782c101923c749eb871b0d6a39ec74292b903e644443518605136e1eaa6fdc2ef06f60c3c16d86af058227e41de93d70e361ad473d8e8522224ae414781ed01b647941e7843b0d123a6c2eb49fda60e38d24cac2ef06f60c3c3578995058127e60839314933b01e461449959bf6) (ReplayFast.packedGroup 6 0x786618872718590706370828504ea34f426583d3092a0b1c0e081e0858f289453b8561150109d66e892eb03c629ea0eec1dd15822dbc5a08b770d821874988819d03b209d461588d703ae29fa13ac28504fe29fc0f18ada83bb0b24163827506e60de41bb8b03163e2c4458b8b21159e12ac0e38d87119e078c58c88a314c60fd40ee427585960b1c5228a4f146a28bc51d84ab0c3a0dc44678a2b1146361c13a8a4685930ff45228a4f146a28bc51d82c910622d241838a510e0e1342164c61d11a621f4255868d05920ba42be8a2709a6366c1fa8a4687fb0ff45818b1f16222c5c070855b02921fd4469887d095629c417483f514c6366c58c43fd87fa2da45b38b3b0c3a190c418883311a61fdc255868d059215f40a446438d7a2d243838b6b09a342843c043fd81c2156c0a487f50fe621f441784d10d561af20f6c055017e032c2c982ef184e04340c183a103c907a66a083fc822716b45eb40c998f61c9c63f40bf8226032402a80bf06a20cf417791c1285207b4769844103d1115e0428be487df31cc62485ad17f9044e177810d08ae044c1f88055069e0d441a982ef075e0e8441683ef0c3e04ac33386c7106a30845e085a7094a30ac59c81d70c8520d6117828504fe2efc60682db0d7e12940f18ad68d8f37b411c86c6905b01541d08183075e164c412c1e5184d115e2c983f100aa0d3c1a8835325860ebc1f784570c3e31ca22bc3a1075e0d441a98c73189e2f446169311094a0a1413f86bf03c614bc4e143ef82260bbc1f783e9002e032422b810d1ba21da60c1806e8c87017435f458f875e0432089c4f707e201541a8835305de044c1d7858f0256043415c86ef085a10a47e586431fa6313a377c055075e0bbc08680bf073e0d4419e8a8b2622283498b458f822601541a8839f075e164c19e82ef021a02fc9888a0d262e2f9403b8bae82271da42c98055069e0d4419e835305de163c0c183a10766044c0f2d31100f24c845d741138c3e0a1435f8d9b04fe07940eb8dd903c6044c297c52f15b6149c56b452f8a5e14b456a41e5842a084421681e303ca01d46e8458f8ed2164c02a834f06a20d4c177858f021a02fc15c87f10c3e09fc14286bf0422078c37747f181062f923b4c59307e201543b48c270fe20bbc08682b917e51fc602a8351069e0d4c6f5861e8b1f0bbc2c747698b260fc402a835106a60ecc6138c31185a1c9c5b98a190a4e2d82398c1ab1ba104ae5ab812a8ddf24840f0461f936a1bbc30f8ac08ddf14bc2968ab68d7f1bbc35f852d0a4a267a377ca7514fe149c4d546e58f2a1e2c56646c7845e2fc235fca4d1341187e2938ab88b3b46a45eb459380aa0d4419e835305de1524065810d03064cba2c7c0c902190fc602a8353069e1a120f4c04d03d10dd661581fd17e5044e4da8113025507a616a81e900e107ae22f83f0825728444f7852513fd044e09581eb0a4a28144ee89c5022628020f5c9db13ea27b44e189f1043a184468f412b939628544f08a1d02270874308827f1a210156089805505de167416a83bd03060614095810722ea0b0436a86b3040a38cc0f381e5023642847e792c709f2101c75b842e82570bbc02a859d05aa0ef44cd82ef00aa167416a83bd134a0bbc02a859d05aa0ef41ba83bf0f0e060c0b6811303d604ac30f8b15163e28bc531852716be233c46c887911321da42c785928c3f044c58d8375022629840898b1302260154177859d05aa0efc1de816d030614bc516878716be233c46c887911321da42c981130b1f11f458084ed161d04ae0f582ef00aa167416a83bd06ea0efc3c381830b1e14bc36383250e121cc460f88e511be23a447388d3105a1fc444c812b05821b7c35e86bf0c3e28948dc8a3c8d7f0154177859d05aa0ef40c18a488d7b0dcc183461f82da021c2c9412b82da027c095458f85460bbc02a859d05aa0efc3c383bd030607642c78b7714fe29041b9810705d21b9417782c10dbe2dbc8dc88cf104a03845b1805d09da2d022c7c37503d6044c02a82ef0b3a0b541de8183030a38cc2a48527022e046c00f843d00de121c54341eb9c662d8417780550b3a0b541de8e3306ea0efc3c38183022607ac5398b59146e2c1435f8373064a1c241838c1f106220d414288d311d22adc8dc8731201e2d5a0f5c37505de01542ce82d5077e1e1c1de81850306044c719852d03d628e45868373064a1c241838835238223a416086bd0e6107ae1ba852d05de01542ce82d5077e1e1c1de8183022638cc35f858f05d21bbc30f861903d61cc48db88e483d738cc1778937160e2c2436f81eb05811bbe3c3852d0d7e1bbc468889d16161cc619287308b1f288c52f8373064a1c246c4873086eb0bbc02a859d05aa0ef40c28e3313e60bbc02a859d05aa0ef40c283750e42271c4cb83bf0f0e060c0b68b811406163c50b85250dda236444c859308fa26644f3855b09da27ea2c7c72117021e1c0b68525142e1bb444b858e86eb271c4cb82ef00aa167416a83bd030a060c1df81131c6628643d289f3142e277c4cc8a0314361b0c2ae8374938f0bbc02a859d05aa26941de499785de01542ce82d5077a265c4d2c6d51695265e4e382ef00aa167416a83bd030a060c71989a51b0e4bac4cb899b820e383a4cbcb470a92266c4cb89a6938f0bbc02a859d05aa0ef436f8b4a8b23)) (q (ReplayFast.packedGroup 6 0x29de8358c1694eb0b5c3d88e4706fe2fa42ba8fc918f1059625287210e8e30f40948a450a0e31e426a81650eea15da539c09d22a929c60a5927e94c701e46174a6180f2309a52fc0492421294663a8b8918ad293e22885070afa4502526d3eb18ca318c5e485070afa12948a04a4988ce4dea50cccbb0b0232d24f6c4512281048e50c89ed024e048c5e54a4793de37e434f4a4588a242cc7864a41802e135c2004a3d8f521c1a51dc51522a928e628b9154946f385c7dc4a3598ce28be03d8bb2945b103c62d4a2b9a56094464f47f998b61fe46264a29958e2b2c3c78abc944f0a7c6e84a2585aa182470a4a239376117c1f64a218bba09042eb4a1f805e1294228841b215928762378e808d7f0be435f47c58e1a1b3c3d18754872f15047a342ad815e1f120b7c2ad02de0e5a50cc9ed177604a45f2475b8e261d6a50acbd9045e2f6a4f6cbdd13da30e2509c5191d4d20261bf837d00e50a861be8291078909f6364819f0542202413e4a1186a2381a472c29111c9283e0b98069191d28362838a0b9f36159a502c35d1aad280e1798293077d28061798293077927fe70d868484fb09f48da49fb9f76101a4fcc6d30e0d27d67e880748f8b0b8c8d940fd969a1f1407e49f385d60d3c1df49f181fe01524f7c69f03de1a8a18ccb2516a20c6458049ed824a049c5e149e98ee23d0c27587b2911f275c30483d500551ba622c8e6c8d531ccc34145b58e8a11841208f450d12499c2e88fa7095a410a2d9c5b30d5216d2128c25104aa345a363c6c718321ba460143f98af6141c233826907f245e42b343f988ce223c42b83f90086374a4f3c9bd1b7127863a382b9048a455a35fc1e30d7d277e12286848a9b144484f854c86f3041c260837893bb2dc45b98797164d276e25c931293973da483292e493931d8423980918bce02443b3474fa1ba1d3c256873c938f0ecc3a38e4a938b3bd48a344c388ba143c2888ef507d2130c4e244058a1a10124e2c4451da217d42d080210805270e5bc8b7b0f2e2cb20b5c2d3059e05aa156c0b3055919d633a867b088d26fe768846127be3e2c2a641dd8ea207721a3c03d08ba13141a349bd8a1e0aca4ddd01d24e126e617582f303a526d632782330cd90cae195893093670a9c00349ab848a039a362c2e50d8926a64198688934b1ccc39f8e8290671cec3a68e828fef141c3938fae8bdf21cc772437385aa0b3c10c43078b5640ea0efc1df0d2217ba062c0c522e905261b9830702921fdc41949a1a5de053400f8074933f141c23990629337105c77149998a0e1fca4cbc44d132715ec283904c910f11543938887252d264674a8eec926f4f5c14e48e98472307a473c7a70efd239617981e30421237e5c38085184923661aa83c08b3b16745ec48d78b9a10ac71d48d38a2a111a44ece0304e1226622d8db0912f3de48a5487d80a6180c201447f889a3a9423f48798aa611fa41ac64f046a3a72418c0471ea520be04c93dc905b09a4646820b1ba601cc14e801700424e72412d1f91b851fd6038804b053249d49eb47f380c64dda3f8c7c522451c263d190908e0f0bdc38246ef87023ae2375c3c123420dec08d46bf87124aaa35ec6c906560a82355c5170ae11a3602a82f50206051a321c6d5233d0b0e36a82f10585164e07990e681c7038c02a4591852646222c7d1611c261a222b7c72f249915ae11682228ac311ac2348bb68a5f0eec78544d38d0609042ee44d1881e4512255c0650caa11bc43444958cb21a7a1fec64908ee21a21fac235032616b432784531b762b746db884f063e3baa1f8c23d21e50de62158eca86ef13c43da43719fce3fe459b42e982b23992166c5a91b4d09fe2118a9c83cb127483140cb8ade0e3407887810d6e138a064ce45002e108479a843f0cc20fac1f684911de902fe2b58eb880ab015405f82ef03ca043415c80c90dde3b148f38a950bb5032602a834f06a20bbc0f2810d0572032c2c983530596187c166828504fe1afc10881e301910b365ed8ded010a479c61242cb8fe2309a0f2c2cb017e041c17780550306164c8d18df307660e841d7834f06a20cf41a982cd03ca30c463b82850c3d079617482850c3e0792174cbc1184e045c850811b013a30a428e8fcf0afa455461081e116b50b3635f8824859702fc17781071be601540c185930dbe0d4419e8e230236132c28e908e859330841178c0c858f0f5422181ec85470f4c1e7843b0a96132a13ac71f1d0507b61e7843b0d12177a0eec9f9232507662ee91bf07d5032629780c8838f1a843bf41c187021e020a3c3810f4e0f12064c9f31406149450c40bf817e13d405f80cb00aa0bbc2c780bf21ca032c2c983f100aa0d3c1a8833d06a60c4417781ed021a13cc274816d03060e841d980c9028e07040ec8a0313d2077402e81c7049e30a49178dd12376120a0eec28504fe071e0ee8795143e26a44e481e3038d077650e89ab13961e3c0f181c7144107666188c89045e30720e0c351069e1b842a88993223a1e040e38ed70d6e374469e84ca828f26444dc89bb137e26cc4de87950c3a11f42c8868c819305b40ee852d262207640648a29154a2aec55f837305461c2437580e10d7a20c441982cd0fee0ba40a38a5700d2078c54b40c98a5a1b840f0828504ea34f406484cb0d6e124c2b98780819307842bb81c10191) (ReplayFast.packedGroup 6 0x25041df883316012b3602c88f6838f2c3458f8b210c1e2c3458f8b110bc60cac4b0896512820bcc5668a75088610ec1e7868912d206fc3c49223042625b416a81e3038d2b3633e89190dae110c1e783d110663a0c5668fdd0e26291c4b68921161224e2588cb1112c92c7e3078b0b05ee2502586c60f14ea2c6c4618b0b163e1bec5868b3712c219f459dc96916731e644ac4b378c2a243a590c61112c92c6e58d8964963f0bec5854b1b94ea2c663cd8958962f1c3474146bd85be1af258ac0af19492c4e6198c21046e2fda484c3cf07a234d42f38d3a8ad71b442ee44d3885e2422195c32b088610ec2b5868309a628844b086110c2a259470f890e94430f3c62644d38656134c1ea83d10c0a258a2b5c443087629d419584d314421a248e189a907a64554566832b14ea134c51091c30ad600a400e88c3161f386c0e6456b94ea0cac2698a211232110c21d86890e26470c1e883d50c0a0f3c4b2896312da24e43c8894116122484148922b121e383c30c856a961308743488d1694430f441ea8605079e288433e86d1160e2c3c1498b0512422c244b28963162318644874b099aaa345412e8c9c89a70cac1e784d316123132587c44308761a241478b0689a7110c21d83d5079e0f444618b0b05a20bec37d86091d062c3434f870d09a52c3621d83d5079e0f4c91585dd1f492c2e221843b1bea1c14368868296132c242f189a908861a7c350843b12ca184430c8961121e0a34566909296130cac4d4844314ea0f541e88963107e18246a989ef12c22c04566c44308760f54760870d1c110cae4d4832a8fc325943c7895886570f3c5668c47088610ec1528a75079e2c2461987e1161625a45838941233a0caa3f0c3cf161230cc221843b054a2fdc1ea8ec10cfa1f82585cb050fcb01ec5d447e194ea258458589410fc225943c8896d0e1a39ec70087e48fc3467436789311d061c4c3f04b0b852646bc48781a312612c26221843b054a0f4c343868910c61c4c584891912720c5418d8941235e24c2584c3cf18652c1e4b489650f2e2502582c023051e01c2580cb0112b12c0e220802702fe047a580c9690f2a259256ec70d12da1e444b24adb92da1e344b44ad7888215d253ad33f14e92b560f3860c94eb29d46368acf810a2fba566c43b0fdd2a9637082c494eb2a9453a8abb80f62ee255cd065263d2a9601190aa94eb4cfc63649a9888610ec12189a88ddb021c63646c38d861bb251bc51725492656119907c9297300411e8c3c8ff3117425c841f07d11c8e28987228c471acca07456b8c46488a0b2c5c70ff231e42e98c4d0792168c3118bcf129631c4786884708a2059460b8fe9190612944268dbf132a3f245f485070ba216fc2b58245212610f422d8c670af614d40908a730232053451749958a0e1c843a385330afa32124a5c5d302ca16fc2e391010ba23b4423085a30c4615ac469ce170a891fe62e385a30ba617442df862302ca15ac8aa8a730ff228dc63847f98b8e05942d185d30ba216fc311856b14e647d47419155182e2fa44a58c4d02c637ec22d88d31f6a26546418c5b081e1fe24cac4df1c71252e4ca8bb28ad709146268bcf006e1adc32e873b182e0c2c2b58c71099612947868847109a1fa46df8a7518f2145c38f876d190a2a5c5f48dab0b16252c9a9808b01f202da4a5c1631766252c223845b02292a5e0978151214129d6433865d20d6320c53a871f087a424a53acfc917d2141c25284510ebe1c5c3b58c850afa14d4090926102362ecc0a184750acd15ae32e8245232505962e38623179e174c62685d10b4630f453a8a9718e23c3442381650d6e197428e856b1cf6305c33a8c7920d62a94641867f1d2e291a33ac1510ae915ae2e385a30ba631343118bcf187a2a5c63881650a3a1974786884d1b7e04a4252845114ea16fc2e8856b18f205449a980270cea1c7c3b68c85156e319c22d84468ad7171c60b85a30ba631343118bcf187a2a5c63881650a3a1974786884d1b7e211c094845120d64f245528c83190a19f43b5871e82cb171c2d185d3189a188c5e78c3d152e31c45398f0d109a36fc09484a508a229d42df85d123ce319c0b2935302a23d7463c41658b8e30f454b8c710ba631342288623179e129409485a31e1a21346df91e718ce2adc6428c1722aa0c041878e7b070605948158c8282cb0b542d185c70c462f3c2e98c4d152e31c4786884f102630f42b58c2b0482059255bc587277d2a96786884d1b7e04a425284510a0e14d4522857b0e42367c6334a9794ea16fc2e88ed102622a1c23087390a952a1e539910894eb171c53a40cf8a8a033c2a546238b8e188c53acbe923ce37ea3fccc5b08de019432a8c5b189a00cc22883e10ff2211c26691d720fe31e24f0c45b226126fe0438c2a8c47174c2e38c4d0ba216fc01d89bf020e00cc4f08c850c462a1c6158a75093a12c48aa8a970e76435254bcc71187a1cac527906118f129d601d8f12937f041c25e813b137d188e311840f08b644c462d49e1820e171c01d89e1152e455404b84b101ae39dc80781c3209e29d46154a978b8e418463c85d3189a00cc1e485a30e664dac6388451150e30ac8f3914d0c461dac1f08c83108e3fa460b4a878b8e29d604391e718cd1dd63bc902a82cb168c786884d1b7e211c0b2926714ea1dd43b98c791906))) (q (q (ReplayFast.packedGroup 6 0x230a4adc3af1cf524b6221843b0d120b7407a8a75088200a41e8855d11861b54160820b152a036c0678635129224ae495872b0e52103c6b2492b883230da48dc44308761a241d782dd09ce1104013919d123639ec4958181023d24ae1d784e7088610ec34482dd233a246c73d890a9237246c49a833324a9242e2208027023922860dd82108f1724b447b4275888611041bd827489cf29d44b4878b12b1017e02f890a87b325841ec894c84a327f45e54119929a02cc49840f594ea03d427382510232048422080270d9e2284741491d96b62502450c7130239139e56d84e681eb03d445088dd8e7a2502450c2510d9e2c5a3e2c4410876152a39ecb3b14e9177e327901b25951576014801d161e075208cc11904a32c6c27341c78f36259208cc251038e04643e284e716b629d208cc11907aa0f4c39e425192d2094427341198232139e07a894082330464128cb3914e9046647f81c714ea00a400e825109ce1d641af83610232075436b8add0ea504660e3875906c20462273c25101ea2c1c53a42af87aa0f3c157425184a225a2157c6d10bbd094647f81c70eb20d7c1b08029003a1b3c07e81d5023324641e788a081fb0f541e785d70bbe18dc91540f594ea247407e80f5023209444ac896d0a821e2c4b441198232071c53a83cf0eb22372128c251123a060422080fd01ea15d40c28119079e04ec3218959120223dc4a6893112da02bc2ae8ca881fb094448e8185030204640b682af0c1e071c53a8b010eb204ec2a08e0f120223dc4b2894d1262037417280af01f903d621d8251123a060408c81c714ea11041e787c501ea4b4c4b485730c36139c2a240f584a204648c781c70f8a0bdc1c0843b123a06140c082af14ea11041e780f509ce151446ec61b12d103d622080290046009c2b980f51be20b6c6c588dc923b247408c81c714ea0074013895912b6034406c889509ea1b643aa870d1255256e48e811904a20abc00e802705d627c47d1818911ee0dfc1df820b125b0164487492b92da1e3c4b2491d8882247408c81c708761d642a386d90eaa1c4c1e78e0f11fe24c449c831d1865247608c8a751602190c1e788ff12d224c419a8c329067110436982a285930b24627411984a20ebc0e38833023210ec1e780230302121c58f43438686047208cc919075e110421d83cf004e04640a682c9090e438a419c441004e20ca44aca75003a009c06880d909ea2c02128c2af038e10ec1288895123a2c14495491d92320f3c48e8441004e0cf41a8811c912b071c1e7889504a22c14157843b12571fbc54546678cce1a8a48ec8a1041648aa489c44312230df49d8466784d22a2a1e1c133026a0f048d0837b239d09462208027078609448c4866684a3110c1e7802312220f141be838106fe1a8c03a825092230f0c15781c7005200748c089098d8e246247cc91312162474495827d12b516ce0388a8a855f0abc22080270b6623461a18359023916ce53a85b316012286a088c4e8b670abc22080270b6620ce1aa8667867e04722d9c7070da20bdc6fa81c7123225a44b083cf0cce313a157c3cf186616cc468828f0526071c53a83cf14420abc4508968855f110c1ea83d11066258c30286a30e1a1f143aa86d7055d23460e383cf112b1f1c48c45b3838e0f3c44a85b3123122560e383cf07aa0f44586860912c629d444a88d112d21d6473e92ed16423f744198c4c91a30f3c450c729189d22561e783d507a22c3430489631a7220cc4848a25140520ce59b8b1112c21b4438347c796fa313a2d9d2d718410cae4b0866712d10abe6a98960838f071c1e78c4d088610ec15786830b8616cc48882f70c6a1a24584832b08820f3c0118e8310660d3c1aa833f0e3e051c6d1889503061f1a44ac441003a009c1e880d1054613ec065818890670bdc2218441231e2b141df47c780de43b22d9c2af05bb2c0453a42af945607d419583cf055e24b44198b1312310abe488832b08860f3c1ab82af05ee463c9708b210d4609461288920855f0cac4888357161a28ac0fa867d038e1994221843b07aa0f4431f8b150c1a40ac1be92e113e60b7417a8ec1126225841e783d303461b2c2d988a1112a1f1c46882af013e23e44a68b418db2132a47cc0af0de623e258aca2b03ea19f448883570656110c21d83d5079e007401383810e1a27cc1df8b4105ea3b047a380d712c224c447b894d03462c52496c029003a47b2488cb4712810686488819f034224b25a3c1c7065629d41e7838f168e2d7c6938b4d16c20f3c2048b631b4634925b1c3cf07a2104c6914b61960e18d44a44b4d968e2d325afc28914552d1e53a832b14560f3c4198b47051234825a3c39118412d06014801d0b8e074a515ca7514562d045a386cf1d061c345adc96d0f2625625a3cb1b16812c6658c896496832d1c4a04a2b968e2d0453a890f14562c1a5acc38d1b4928ae221843b0c6e1a0a128ca2b16b2094412e8d0c96b3324c1298c9496af2c846e84b4d888610ec3414b4b80e237425a3cb41121e2d1c53a844308761a0c31b8b00968f243c179832b168e0cac011837d06fe01d45a4d33f1ba12d1e41983be9683071c5104b21804601c2044c08919a52c7e03792ec961b0b446e54a2588860f541e88a2496130f3c1958c20838f29d430781c706560f541e889630c120b4416a8b0b1636) (ReplayFast.packedGroup 6 0x243a067c37b04e5017e09f832b12d2190430786c912ca07b439e805f0f0e24c47aa819d019e243c14282471231033e02f87870d8a3d540ce847d067e0d0406782c711fe1b7408c447d80be1e1c7aa819d088610ec48583550d122422139ce7b021e01bc15f89ef04e50cae09f832b121d0cce23c8dd0865701643648b0114ea1ed447b933f0e7a008c6e8876911bd0b961bd830e8427110c00e8023004e0f444f7888f0d3d07b64878289128104fe39e84430da2078c4b4805f03da084c0ce847d06fa0b940df8333065604fc3d3869f04e10cce0118931066a0c7c47f8939021e0afa195c05f0f0e0f541e8893112ca3d54307883f11290b9610981ed0c6e25a4195856b065606741728919066624c2172c05f0f0e0b944988f5512c90b96332805f0f0e0f541e7860f1bb624c44b2894d05ca1b9c70290fe88fb084c0ce81ed0c6e25a402f878708fa0cac2b589411262259495186bc88fb084c31b89690da2078c39e8443037e1fbc09f881f0d3e1b4431b838b0cca4cfc0f1873d079e09bc0d5883308fa311a419c6d112d218dc10987ef03c61cf431d8e36903f008c41947ef80be0f541e887ad1b2e2412109c6d111ca25a402f86d103c61cf43f782fb0dfa084a0f6c6370da2078c39e82ed1142110c1ea832b03861b7c0f646378da225a402f8637088610ec40f86830ad61eb41c586890e7a3ec43b583d310c63b0a31bc63711ca1b4231bc43b088618dc0df8689103f4cfc39e90e30356207a31bc969121a110c21d8683033a4cfc36881e30e7a24ac48d81bb0c6e04fc17d8e15120e09ba31bc05f07aa0f443d68d970c6d24ae1ea83d11b2a06740f1891b037609cc48382fb0c6d246e014801d03aa438c1768906921b0bcc221843b0d064cfc36881e30e7a3874483c3cf004601bc0d58e3d1a5233546a54905833a0cac0dd863691f3259444ac9630c22258231bc963128225944b08895126115ae31b856a88fb256423e894891eb4cfc5ab48e787aa0f4456a46d1804601c499f86d0913b0b4c44e43a38746092a46ec2e5221a448a46cc3d307a203c4271489d85b2086244ac611139921de0f18070906b1cc407a4833913a09ca410c0711c063ec2368c73d1ba1139e02f84e712e115ae221843b07aa0f3c2b586d1037e1a242eb46a9879e0f44354481f879e313a3fbcb5d010a31a23f7cb070f6a29d2195c32b12311f161dd8e4a8e7b10ec4b486410da61fbc02f83bb0dab0edc011923d15151b4e4b4805f0f6a1b264b4805f0dfa1902269d33f079e0f440f484d28d534cfc2174641a67e1902346cc330e5e3122320c3cf07a207a421789488c6b2ed403d8c688ad70f541e7856a8543143c150425182520942318c65d0d5116ee22a87f68abb115441a45258486465a255c3cb0955123611d8ebe89171054863448188aa4a5a1f7c32f15c10f9e2dd8f8e87b31734892435188a64ba216ec45f20b50b0e3678a3c85830e04978405f8e42017a157c06520250ab6119848c820b041498042a380ca273a150c6b7103d05d601b817484fb00e46da427588a242b2128c455216905de0b6817683e711849e341a5820e4b9a0d0c6dd07cd051e03d8bb4827f0f541e8863080bf29d402f8b0081fb01dc5f540cf8342243448381a51209017e46e82f7019e10ec01181f30902017c15085b280bf237412886d30e0e183c27a81f3019e0bdc53a84e712da051c1c083c113520c441ea83d100be24c409f883311b2246407e86411b2e23dc487892105c609f209fca75019e2374273896d05ee0e041e08147135207cc12884f50da61c1c02f89310c1e0f5421d83110886110400e802707a204fc06888d91232157407e859d0c8209d46cb88f505c623e202fc6d3087625242208351069e152c151891905721674157827500be23d213ac3cf0b160fbc4b0425183e6252406788dd05ee139c4b6814707020f044d4802904a20abc11f8e1b22ba1574368844107aa0f4c0138def14220472128c3d901e907ce27b88dd05ee13c406784e712da0e041e08029003a009c0f9893111860d441a7863b0c6a034c0e882c283e7033c46e82f709ce25b41c083c106222564364894d11ee149415680af104221dc275848b12a1033e39e894105ba139c22083d307a2033c16b838106fe0dec13a83a112be24ec48185750daa138c49a8953063e471a067c0cf05ba0bdc1df81f31232110c21d868909ce25b4363855d05720d4434687c5106623fc4a688f7015a09420f9c0cf05ba0bdc1df844108760d544f9854b112a20cc0f982f701ea1c1c58586d111fe04644b089fd196e169c65c41f38876121c06782dd05ee0efc1aa89f3112a20cc220843b0a96139c4b681f30df23a0c3bb895911fe04644fe8a19195d07ce273896d019e008c3c190591ba1033e273896d075e0e9416e82f7087624b447387830d5e1c1c3f78a211b160b6c48d8a250e0e0bdc07a8a75088210ec014801d00460f44147824d03e637f431781d312920b04067892a944b110c21d802900460f443448683051e37f40f94a21888205548de492d85ba110c21d83d1125a0a3c3508dfd0d060b741e88443125a0a3c3508dfd00520a4c1d782f7088210ec00e824d03a61b5416080cf144124b61d782dd05ee246e496891a944303d453a8443005200741e8828f05261a8499f824d1bfa24ac0e989490c5e)) (q (ReplayFast.packedGroup 6 0x14641368781029a23bc28d8445087a218c24a8db10d0617cc03786bb00961b6c3a6824703ae3f0a0e3c46d0796019432a82531de222d44068829108a11445fd8c47007e3f620cfc1e70c5a37e205ec6dd1d5502e626783cc800b02f400280b882f34704792851d05c905ce17681c3244905be1be82d105d60bcc7e182be827f00741c593d28233007475c92270f01043e8668df903e103d6211911281cb0ecc3da40dd81b213cc06840c7847a23a2057c76d10c502260f186a080fb10642078d5a80bf1144a0d405597a22efc1178bc08053114c9624027865205ba00ec089003a017c1ea83d314ea1d048bd40238e1a1b3c7b5401d8052250400e808914ea00a409f83d300be0f5472a8e870e2624e402a801d079e4cfc0448a75005204fc1e9805f07aa39543d983d1004630fc37e90448047017c18b8313062a23fc06e8918803b01f400e83d3267e022453a805f07aa00a472a8023031e39ec5814023804605ca00ec05f162e1b6c1e9808914ea0f540148e55027e1c3441e801d004e03640c680e480fb017c02a933f07a6022453a83d51caa04fc386883d0f46008c1c6807d0f0a374c06380ae81cb048c47f40af80be0f4c0448a7507aa395405740c791b22a2c0bf84fc80fb4cfc0a8807c80ab031c0448a7500be269402a40dd926229b4502878a80ab017c02a80dd06c2092a06ec08914ea017c1ea83d301ba39544d280e50db61d6c48c8c1f062a24e2072c08901ba0f4c53a805f07aa395460f8919064e24c2044c02901122c644a0408980be1b3c014808881bb0a1c48c40c78052250202ac02900be007401380c700aa1b643a186cf0db629d406c8959038e23f449e89270a4e02cc5e540558052017c02a8a7501132c5c48e405581ba031a014c023011200a47018b48805300a402f8441004e0d0c02a40dd80be0f541e98e5480ab01544a680e501ba017c044802901ea0efc4d28089267e0f3c0d582c90496246206ed33f01b903d600e80271da903960448b49079e0f4c02f86d909964cfc02f86d9011210ec22183d501ca03d476081aa81cb0f541e9917a81bb3744044c02901120ec4063c05f015f110401390c0811329d404487e1023213d427880e511ed022602f81190db22c5c4b6407d82c62a2a014c95900be0154057808900be046403e933f0daa017c044811906b2150403e819f0e66110408791cf06fe0374014933f2332031c00e83bd05e6073436388f302f22e1a0cfc05f023215041ac808900fa269441e410f81124cfc011810f02e701bc545407d8db201f42208a7507861e3c17b8964823301544a640c780be015406340dd80be015408c80c7929a031c06e411980be02243c583590b220a4c50089a5074502be1ac896d0f4a02ba06ec6d900f902264ac8181030a0154044894d01ba29d43c788f712ca13c4072c05b12910376011806f267e0eec6e8408980aa017c04491990db62c5c4a7408980be06040c2816d00aa03743c387a50f5224d404487f112dd037602f805506b202be4a6896d0e1a0e5a044c94f120623ec36c807d01ba0b8c6ff407d879e0f4c2a084ca80ab01f4044805f00aa29b4566405580be0224707849d003a009c069805513e203940ef4089803a1274013808901b2188447f811912b2149c5e5408980fa017c0cf8173011224c402f80af11ee061417a835902821cd49c880af11ee061402f8359004e0b945bf417380fa05cc566419f80be01f404f81ed01130f541e787870f5224c44b286cd11ba06740cf81a3011225820f6c01d004e127406b8173830a0bd402f835923620f041c08ad707020df416a802300de0f541e889211202244c4b68959267e05cc30681ed19ea283a0cfc931033e2462044c6d70fbd01f602f844308760f5401183d100fa1e1c48782f30112244c10982911ba61a8c3508d9b212220fc319848514422a2a109c91305e6017c220802711a20efa044c08911ce017c16082930522246499389210426306c10e89388307060c620421392da07b63488962830730141188c1a811323d41be8fb080fb01f4487805f14ea1ea43d2844307aa0f4c179808903da079c473863312261a8c0c18e550779060e011826f00de41640c188d90a0107b653a8089267e12740f68dd1004601bc82c818311b242520f6c05f14ea1e94221869f0112077c011882083bf4cfc5454089a67e008c1dd808880fb29d499f802300fa0eec4878089852216ca03ec05f14ea1ea43d2807d07720ea426983d107aa084c3028a75011223e44b6896512c6258436188cf1146077c490827703c63da209fc9a500bd022602f83d5079e1b5c4d285d680fb0f441ea805f0f4a084c30287a9079e0f4c03e88f90dae175c2ee873322a901f602f933f079e008c03e8e03011206ac3a383bd05e6134a044cd2701123522067c5ef114d017e369933f0876110c02f813f069e1a24067873d076620d2067c73d019e237a09fc05f05d6033c09f873d07aa0f4c60f81ed121e25a402e89490d521bf43d582730dbe403c6f78919064624e2139c13f00be1cf417581ed267e243c02e89490d520f4437e87ab07aa008c31f8d97169507b670584e6819f04fc487805f027e07b4175873d088610ec1428919069e403c341824a80bf04fc39e844300460cac0f689691262017c1888335063e23fc13982811272033c4904273827e) (q (ReplayFast.packedGroup 6 0x16441d148fd8dde1a8a073c245103e009407341ed829a07b247dc1e70421111e00e844691f317e497948f78a0e09d42ad910491eb15f463648f38cb2117c46c402380462a1213bc9d704ed23a635b86af099520f641e8f471ee1239e04a813301b1239604a802a91bf1a8470a826e91bb225c75c48d99fe60d3a468ce370f6509ae22892f4812f025c7f840bf872e38047a387570d621b3c4688373107e1a8434f826b017e376427e48d183a6275c54241df803e045a0ccc6591f323dc4249803f0ba6117c34581df072e22741b981991ebd08de116823719fd231e9298d3103fa3402451d25306e922861e7801d147522661ac810e8bff196422f82290bfe22648498a47112e228411b822b181626ec90e48a197e226ec116921d17e917fe5fd822b182106660cc85a10bfe38840ea489785aa37e470a489598d244a463643d58276041c01f845d098a4f7c1ea89b0911f09a44d0483d8cb209147a448398a0a3e0a2f5c42b0bd520d632e8e169067041c943482d87a627d2410c23f2731207e15c813921a51bfe39a85448d4f1d444ef44ad895a449a160c7770d4d05568c183bb0582398c95a81550dfe4eac91085f921111b9e5d886e718f120665d1903518291fd676b88ef1de6082471e46ab9ebe1ddc355459188c216423f8c44d0af64d923f7c51d1f051f861ce829c8fbf04bc185811a8f7b112c2268c488f73006488347a9a186215228bc65d0a2d1e9e2158ee88f47112c43044cf8a16133a3c5cff107d11da62d181ea8eb74f1461c474f8f362ba239ec58716791bc63788ba88d8b113c2268c728d53196436284610262144c8378f810a9612b425d86a88e4b384c92446f19f0e3142373cf8718f91b867c38c8a8dbf41845e746dd907a13e236ac13d0e9d1b4e12190ba8da30eec9a846c98d36425a362c4610ea204f47c086828d87027485c46bd9ebe17b2354c73921821aec012847c8d234afc378464189c64482063ce2d018d18de32f874e8c673a541a745898b12037a316c03520a1188654d835d26d518363b3908525ed18168af93608bdf041c9ae45178a2e0d3a2efc09526a639ec6f7923509264eba2eec5191e8516ce7fb82da8b2709148944441a6424a7a191c6b309764462150c4610cb20a041e783230f721102057c4610a6e02bc15045918cb23dda2b7cf450f72410a2b5c4e309f51536286834e8a833c6c2a245378e963f6a150c2a11f4d02be3a291270dfa1eac25680af1e89139e1b087b489a708f42b740c7818e15bc60f44cf8cae20a2242c2a9000911f62f98e60888f36cc1a74443882e3dd2220c7510d050cd602483348877090c39d909287f320b4545401d803a28da1eac01d0a990f4e00e93d281c7007407143d1803a164a1e7c01d1b710f3600e8fde878700747da43c1803a20e2159c01d05650ef600e8fd4875300747cf43a3803a452a1cbc01d213d0dfe00e8dae86b300746cc434f803a111a015c01d0055077e00e868b213e077a1a4ccf719e10d0e04d9154866b097432a8a1c865741c4860432984623c8a191c01d08c236e44de824720e10c5e6e288531e6e4b442a742e38a0e11fa15fd0dd21be1cd470b8546818b0b148ce80c50976140a142c5070af614da136c8b524f5037e23c82e30cca2e1c5458b5d1dae09a46e98073002e012c06f826d17ae2f648258be92206093414282db06fe0e3414e86a50d4618b4319843f07d90a16107939e84db037c23c8b8715162d746e9801f04d201cc171844f17c2119420983cb17b2193c1368be508ba3bf425c89af0b823b4484b8e95093613348518e29207909b63278065132e0c5a0cac5cd1059037e23c8b8715162d741368b9117260b8c332807b010e2f84023846508260f2c5ef828506462f5c8f585ad109e211c401881310a647f48518bd90b3a01943278193280206543db81fb01be0afa191c28517be11e45c38a8b04d20c8c5ee823f0fe90c8e5ec864f04d208d44cd8be9041620b414e85a320d24b743948ace85c700745f0841308f20c8c5c38a8b17d62fa45ae85cb1dae09a432c85e31bf201cc81591fd071a2154424832917ae225c134902b0ebe172c2f1865905c62f9495983f917be2f9c2b68f98865309043fa432397c2104c23c8b8715162fac5ae82810b9609a45f285e3205601cc3af83f9062f058c5f342818b9617cc14042e584621ef2171c44d17c90b1e1c087a52121087612088c72276082c10e826906910b062868f42857f064c119864f10324a9a142c03317bd0a0600e865908c2279c7c242779356067c8ae42738e663dea05ec503017a1402136c68f08f22d7210ec659118e09a4120820b0d460a5c38687250f4a38020efc1d1039e066437086ba838f05340398519029a077c0e3851d087a4c8403780170096391c7ec8c47035623bc13287851cd1077e0e3851d0a361464222843d029a218c341873f0d7601bc01085a103be084e34e839c83db04b48e041df838e012c0268e471cd1071e0a6851318c61464632851d0a361414222843d18da44e462a846d03be31ac3b0930f03da4c84037804b042630940e38c108427218c1328687279a1a0c6c582db051e380455c41ed849e31ac63484551dca22d47ce8c1083bf0534039814d11de309428c8c652272315423683cb18da144c6318505182201940ef8c6908aa1c9c2ef41df8a3a) (ReplayFast.packedGroup 6 0x340c0fd83f31f6607a403d8ba91772112c01983e10782212c5d8886f14910c5e0fd83f3005a37447d981e9062e3d941d786d32696099c13181f500f62ea45d793ab06ea0db45ce43758066011c0a5cf7310a21f4c097814b22c50db601d82b9027235a40494317805a37447d987bd03f60fcc0f4824100f62ecc5d48baf174e00cc18b8b9d00762ebc5d487bd20c20bbc5d88bb90af6141c39585ef22810c5e2528f73025221346df8ab717723c3c5d8857b0a0e287a177c12d0776413c14d820304ce35a4829428b8afa141c034424791ee47c211bce2f149102962f88c3080d3129401b8274805b01a4016909b1dae1f247b44069814a01a40fd83f3085e07a410a8247051630dc4638a55046e3092145c087048e0bbc10a8bf306ea30241188a54814b02940168ed7213619640a6806f002e117c7b488d9075a0fb40f584f3271d029622f802d2136029409683cd03d909f61c8828a814b01a40fd827d17f630dc0fd88c7048e085432c8f9907e630942ff8bc90552029213ec27d05df021c60f427d900e091c10a86591f32021c5f9837518120aa411880a594a63fcc16286db246501a67bf802d9ba207ec1f9865900d207a405282ef2496090c1d786d30272289c1278263042e42f4176818701aa09640a1849d277a00b413e8bad188e436c9f5902c84fb0fcc0f4827d1bc50bbe052806903f60bbc61b8de307e607a46238c67182216ac0fe82310326408c79993ea85df07ec03480a51e660fcc0f4807b1bc62ea45d98ba3174e1ef40fe83f8814b07ec0348659014a492c12183af0da6289c1278263042e42f4176825907e607a46f1827d175a319c62393eb256604bc42381870faa4d3213ec4650f7a01ec0188ba917662ebc5dc859508850966121874701f704bc93440a583f60fcc03481e90796029461b8bad00c601246238bc9006e378c6338c11055216ac0fe823121d61efc22493eb01160bba052c1fb07e601a421781e9014a11ec59e40a59bc601ec5d48ba7173a2ecc5d182a903fa08c413e4069a3f6117c32c806904861b4c292843b1b62099c0fd83f30cb226ec3c08a4680d3117c0fd827b0cb211f4034808d882a319a034cc3702da0f2c6f18b9b1732319c5e48c11175a011c0fe803105520194118819308e20dfc81c81a718ca318c3fd880110062014283848f0252371442988670f6e20dc6df87d12146451404680610bca17a407d80a504b210cc18b84b70ebe01a42b385290afa0db212cc7d50a0e11c403291d70a6a14e432b855b0e5a01ac3568259105511f620981fb08be0f2c32c8de300f62e9c5ce8bb31746011c0fe8031055201941188193034e1fec400880306fe40e43db8dbf0fa22ec45d780610a0e15ec2268129014a14d21fcc231249d0dc623082ef8262127a175c44d0e563a8c8404281a19230420fdc1fb0b8e0a041fc9280850307ec140925721363b5c2e38f69041a0534039806f02de3f0c177818e85bb0914914428183f6171c2d28dd083f707ec16e83f30c562a2c134807320560e3476b8dd300960b6c6c5829d05ea0bdc17590692206090c73d8017003e0a0432c88f30dde046408e8f990cfe04840a0864501ae102424e8c6317c6311c63293f1200907ee16e84cf05ba1aa423e86a90e260b747c381fb0c1e1a3c2098de30f7a2e9c3788baf00622e8c0c9823102ea2e74830812d0dce15ec283863f22820dc424e925927ce4eda31fc7210e561e7a1b8c6591f0e2ebc347860f20c21b9c2838095025a2e9c5d182310326450424e810720a603547df8bb9054e36dc2d187e90d0610f48af8ff7023a362c73d863f0d46361c1b847e98d020e5c700417580620aa40ba479f8f8a2ee2389c2dd1f0e07ec5d642dd85ba4a02315c08501bd0b7616e8dd121363b5c6b48f6925ce374484d82dd0fde0c3c0f642dd9ba2426c76b8f690f92374484d814d00de007c3f482471cf60c3c38984950d5e18ac16282dd100e021c60f841317e61e7c6044807810e2f023f4c117023e04bc28e851b048e218c38942dd9ba2053476b909b1ed20b743e4c3ad02164e3a16ecbc91ba201bc00f8247186e0b7438985c30b6e0b149a98e7b092a18ac5fd8c11188e103c3cf47138d0a41c481f4175825212940ba46f388c2144c1e741fb80ce07ec2e38dd11516169612092732276082c9a590711f1a04b486041fb80f62a240fd8de7099f090c92c86d3025e4eac8af851d2771128e402888882eb3dcc0ba884f00b243ba24fc5131e7d07ee0338a8b0e26379c0fd847d188d07ee3898c63186e379c9f587e917f641846328507025a103c04f803917322e6c23880630c1e0f2c0838c11032608c48298c6d0e56293c24e84a3093e3efc06a82a71b6e168c2d288070ff6069c0fa805903f618fc2f1914510aa133c3e488cf0de6262a403c04908e2018c1e588530fc61edc1fb865726491fa65fd8039179204a425282a9081e3dcc0ba884f109a016440187e90176003c0d3823118211c4e03386a915150876140821c88fb19643f585c5085611f4389814b029e362c4fb88f9100d11f632c87eb0b8a117c81285ed085605041f680190036430423e851d1ebd23ce13481630a3240ac73d91d08e27171422f85ed08560fb400c801b08fa1b647af871326a51646134902b08c20f3c32c88f30b221a0c08c853d071a07ac00b80748747)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f64f589d9063e27422d2c18924de06422cacac1157e1e5c555459195262a0c53e456d871a04622b3c48f099d158e3768c308a6b00ec04a8f1d26c1074e4e18fe116ee1e34594419785a2065c04481d28a5f0c6c57e45299dae3da2193c1591ba109be4f7826f0d450c56193831515c914963da876b1ef5022644e808904310e261c683890d4502266cd808889cb318c0948bc8899f318c47a8c648993070c14f448f8b02161c63743ef96ea2dc43c88b268657008c120848e861b132455383ef15d60c6c57f40d980460aec06c830d06560904167849f1c1a070c342432b899e090434290711c1e073414f430d8576008c8a4809909ca17447c4832b00460aec2728099061a0d661048fbb06b10c3601182bb01320c34120829f05320ed40c0818504c63eec7ab82da89cb0264120868520e2073c0e6832b84ce053c7e3902a839b4f5c7428a708133090400c8025013202740e681d522aa08249eb93ab0ee90c3615d80230cb209048a4832b0ba23e24543915f023a39ec18689ef05b64f5c8e240d9804609048a48095025a03641958267029e17442ef902a899f09042e881c31c0e0a7a195c32b0d09127e133849e89930e3c5738aa6857745c454540d9812a00ec12082bb01b2034406e84e90802008402893d70399127e8158381052d123e133902b07020a6a1ded2211f76100215dc09505760adc7c48ff721823eec1de8684869348fc1a4447d908e11ee20d8f728877139420343a38e9a1a2a18bc71d061d0a8632c8eb51d3d0a160ad877b0aed0a061408a6480d304a40344175832608c40ba421f889a0a12051c38d2121008e0118bfb0146008c0168c5481470a846e880a30cb2087a183ce1503d50a868f080a2850329fc3c68a808297374489c92808147028c0118c47083e117c32c88d91f321a0c1f683e9002e1b6420185fd1f11028e391802318c6319c20d80a305023092051d3eb0046319c43088510fa6211c4278803083607f42d5803907ae0f248b88bad00c601140308a8b01ee30440a58193186e06b43db80a327962f22011c02d00460c5c5fc4023804600b418b8307054209f2183c317005a09f418b802d0046316c1838c45078216441e3430783fa1074018844b0f46213c425880310de0f0462c8a4918c2340c1148307181d0d6e03d8bb0862f1c8c0114259810e30a2011c0231bc6008c0168bf922e2021c5f9402380463844011831722e2021c61341d9899a158a011c3170046013c6e9808522722e1a011cdd1004601ec5d88a8b21ae0c5a011c31700461f9432c8a8b00f607645d9821f9cba099c0f5cffb00a2087a0ecc5510062183c0fe87a30b5605bc427884d1006204c6df8ba3032607ac0d68ba7054e0962011c317004601ec18e8bb080470c5c8748023083a28ba011ca8b08ce0c5c22f844d00f6008c5dc908110da220420f8fed03b22e745d3809782524f22011d0e900f62ecc0fe857b08be19642928ba7174608c40118b9d055204a420f90f914d22bb41ad89e48047117c32c90e91766025c46c8022863b44b420f80171445087e7dd8d8b0e0622ca0f5c193089a08c481d81af03ea3c64127821f063e0c7414241d9a1d2117c121843b1b623fc42de85cf095e29040ec402388be19642928db10d062e0c1468733099217f40118494812f00f487486590d421a8c78c86030bfa1dac10b90bd05da132406b809703d50c5e016831707460f1e0438c22874709a4042837580e6053406f4317805a09f603d8baa84d74ab460a4247a7ee2fe20fdc4a5148905be5d98ba117522ec45dc80390b56112c20b920f1491048e0db82da812714bc5dc408d9bf21a92040cc5517560204611402d805a024c046837f250102360169281011a024c76b81fb07e609a42e58dd300e640ac6fc804b071a0b6c09181e9048e0e8c0b7424784860eac14d416f986e052e5fd8c671822318c62381fd032608c4135412383f6024c76b83f30b96182435c8dd3002e37e4134902b00e61964046802d08be3e647b383ed03d61a0c9e6856d0a7a13cc091814117c62f246328c6301f215fc4b9408d805a0232052cde5078d024e0168a8a811b0fcc315402d8de6024c016837f1dae426c7b482d3014a07ec0468c2518ce07fc0a5816f075a091c9b08bc8848f311c019804718c63dcc428938f0fa64d020b7c0a5005a052c62381fb18ce024c1bf8c251822023476b909b1ed20b4c61b822d26c230dc0ff8c6317923dcc427881b029a01cc127836d04fa31b20a5c02d01260dfc76b909b02dd024e0168dd10cb2024c92584611546368407fc73914e60dc2049c1fb07e600b46e88fb303d202945d68049048e3d941d786d326964eac0fa814b179200ec15c813901fe024a0a5cc470066052c63142ef875e4f140e18432848f02940168fb3188e00cc631824103f60fcc0f48c37048e00ec1778c6d0e56418463285ef149d0bbe12082ee848f318c5e48f730252129442387d510a64414266824718da1cac85b8a4c848f012423883bb1e1e0a6c1238c64814b1bcc0fd802d062e0fcc1ba81e9014910ce122874707f304bc1b540a59dae426c7b482d326c20dfc1e687bd08ca201c1b68087014a309a1e6c08718410dfe12080ee86eb0c5c76b909b005a3ecc0b7c5d31ed24194987814d02de063a1b6c14d1ccd0c5e18b802d1ba211846d085a30482) (ReplayFast.packedGroup 6 0xbbc0168099011209bc0118c6103720c9c70f81b7085e0dcc5598aa921221e4455a41b981120bbc1378659113a0dcc84885bd05f20264217802301121d3470f86590d3e20fc13b86b903710bbe04c826f004610bc0df8241005a022470f8c5b055620fc35c86b10d6a1d5c13b84cb223109be137808900460a8622f8f71079e0e5c29e883c84df06fc016809904de10bc8668c5a84df06fc04c80890046230c6fa86cf039e0b4c16e82fd0d020f3c1cb842f0eae143c29e856a837f022401186590b7e174433d8447037d072e6fb83830d4903b65a980ed07dd06fe04c808901df19ec32c83cf11ba291a076c7931649022604c80230cb203b404480ef0ee2244452390d90b2606fc1378e93054106fe12086848377098c14c40ef81da196407786831142008a077c0890132008c0df81bb0132117c2178461004606dc04480ed005a196448880ef0d0a090412283bf067a0bdc86640ef8cb2026421e8023148e19fc3bb915509aa03bc7209280837f19642f882410522080c7cb868483770264011802d05de03b432c80990046291c3bb91551516135485b408981da3c2c0768099011210bc22f83c2832f037c66d4089804619640e580ed037e0f0404c81b7005a1a141208245067a0d0c1b981bb011206f40cb82fb0556182435a830f063230d21a1c02d0132008c0db83c10d0a0904122833d250243344618fc320b10cf66b58d3f1ac61cac5a841cb804617442df80ed037e1964223867f067a4a040df8659004603b404c8a470eee072c44b815900de007c9f1433d8132172c0cf829e837f008c04c802d05de196419e8023013200b40df81c3148e02041a180fb15150d0e73d830d18690bbe1778684867b008c04c802d05de289a046c2d507020df404642ef84820202076c0ed005a0264011824103ad03b617780990cb2008c7a4802d036e10bc0768327156103b617780ed067a0ecc940433d85de4a040768023005a0264177833d05624594040433d8866008a177c0ed0d0a0bbc19e829f20d22a2a19ec099033e172c54542ef804602640768685057600b41bf83bb05de39ec5138c350657070c18642ef804603b41bf83bb05de289a193cc35184608b460743258e2e1aec24b849309fd0b6624c81a08577196452340ed81da02640f8c02d03af0f1c62a41b989c64c320dbc4091dd207a2079cd5d010e34b2076c0231f66026412086590d0a291c44b85d1005a03bc0f4842f0f021adc6fb8c5b01ba06dc54583af01da03cc0dc81c3021e07c40f7829883730c9461a40f3830a1402076c4e301e603b416c8898836f07a42178319053e070c1b28c3481bb1c1c06e41a187a2138a04cc023013206848f186590bee385424a85c71f26452484887090f4a4c2c292820d03ae13844fd41a18132196401185c7227617dc8f088df040a3eaa04cc7230131038e0dc80e3034235b467140d996e217bc5b94099804603641228659036e1a1c01181b7114202620e5c515147106de0db9281004603640e581b7013210f412291490d0a1d3439d86bb09be0aea0e5c1b72502008c04c81b703961ddc8aa84df087a0aee1938572839710f432c89ef135a1a8c8198e26836f026401181b70cae36820dbc0230132036415d843d048a45240e5868524821d3439d86bb09be06dc2b982851b39072e54b91f5061629ca0dcc3490b3e33a204cc0990046036412291490cb23ef428d851d1f1245541d141a18b0a15f467040e38b1a33dc2c08cea81bb386c14f409980460364122865901321cec33d874701ba0d4c0e081cf13de1a8c17982910431037606c80990e8e196406e909107120cac6e840dd81ba038c9404123918638ac0e740e381b202643a686590e76008c8a480dd0d7619ec21e824501c616f40e78f8d1d520d7c26b84012606126a071c0d90132008c06e87470cf60b7470f860307de158a06ec65901321a8c06c87470cf6008c9208df504d2008c122866501ba159c1f740dd9576225204dc57b18fd026606e843d0046036412291490cb21a142e88099056206e40e58123067a24440718fbb00560d0c0d0809b0a520f120d0c3b10e0e070435b81a109fa03b486593c2868719644f7871f06860b6a091c02301b209143428099039606e4158836906b2026c1de928081371dac3b991551f7600ac04d849902450ef606c8023048a02641b483591bee04bc1b343598f62230c1ac4369804603641228685099202621acc7ad1bba158a04cc0992502036404c835907420eb4294435981b2008c12283f882d72dd45b9878d164d026601180d9048a1a140b5832b01320d620b5c02301b20914342865901ba117c0b58f3b0d6e03ec14f83b10382199a0b5c02301b209142ff849f0d0a174432c914902d61a2c14f83ab07621c1c1fd83bd06d237dc33343fb87f606dc95584fc87f703c41fd93c28d17008c9a580d8877b0d049a9416b90fa008c06c8245093e3d94075cfbb20220b6a06ec02301b210f415c803b250e025409993af246a3fdc78e80dd01d613a41de8f01222605aa32bc5d1229219642234321864230da31fc37726b5180e2b385628bff006494e45f186e60bcc04445ef8f122dd22f4c4e5186d052e4f782da81b303640a545bd93de0862294c5291ba10ef643e83bc864b16f48678ae3064a2bc21c4c3892535179657c874f15e9177e5c787931665)) (q (ReplayFast.packedGroup 6 0x1e1c00e8b750f06469484c41878b1e2b2a01cc0d9010e007401c8c6a81b300746354039839a036401c9239039900e600e81bd18a200e420c8c7518821cac52784a517a6041c0a68179825a05e40c341bd803a314420c803318ea3014620872b149e12742528f9517a5036600e80d9041230ba06cc1cd003a00b406c8c51007206f4617801d04861b4c130826524b6320a06cc1cd005a00741558c2f003a0abc20b8a4910da212463a8c0500663dcc1f08bd30b460362157cc0524ae320a155c01d18a10a8656f92d315a1078e32a81e3108908765ba92d3164d07366e8878700460734104821d175a01145fd8c4700720f24031801d18d630dc608819304623c8c407837101161eea10ec1cd043a1f941ad801d046e1d842c0803908961e1c20c8a4910da212485483e1093a168c3928b74846f01ec5db421d8f0e008c6f1420988c21d4409e824324ce152a0f1d1670d2d06f620b8237037907360168787004600740e68c470792378c6318bad18d6319428381e3186e073c60841e3975a01146238039003a0f2412183af0da6289c0f18c6b175a11dc0318c1104f2064c32a88690f86022c8fb41cd8fca38441ad801d039907ce8069214839b01ec20c8bb71fc6073443541cf88ee064c32a825d04623caa0e6d06b14dd03ee22f8243075e163c6ee88c301f5070e3c48ac8836f3dc47a4870f1e8d05ce56387911559048e1f781230f361e4c5c6412387de2cd43c78b3081ff08a409140238046374206dc13b1536041c15b85a4811b109c0754023803a008c06d81c3011a00ec09d824101fe12d408393de811b008c00e80db03861d4453590410e961ce423082411c2607140e686870246196c0f981731c1e073c84e8fdd0406363c0db808d05562b4c60b8c8304ba2eca046c08d085d05ce14f8173041238320e6c01d0046036c07f81c281b709042e3820b24b241749a4934b05323d3c06d41c38482008c0e18f711e921c3c7b041c38386008c0e6824120e2087499393ce843b090400e829f0536080c0fdc1071ffa09e20e6c023003a1c840e281cd0541046e097811a839b1f9403d8419176e2ebc8a88b9c8387174401181c3264e0ebc3ab8711279e008c2e881c3075e1d5c388801d0ba609040e283a5076a4c9c01685a30e4238340e682af188e087421a8c6303f62f220e6c121023a07342ff42afa3b60aba0e1c5d10cf6070c1cb8756843b174c0e2802d0e420abc6238033043a0592157c5d30b46123c0b287e50066105c90441c3803a090414d829f040609e41c181c3025e0d8a150cc4718ce00cc10ec41b149906de20481b7043a0ffa0f9c74b03e60e1436183a8843b135c1d4417382e628a207fc75101fd05ce2f283150a5d039e50b878f1435036608380e6811b181c91884068047008c89d8dd0805b4fac3de8c4680473744011846104821a2432e86850b7e499c46940239ba20714011802d04821a1400e85d10e0e4b4c12086850ba610bc0db8b4f16a61e245a8402d82e63744016801d053646946ee81c4805b1a142e880dd1ba1008e011801d005a023496980d9038b2aec63640d98ace0362046c8c30e0e1ac42e8868504822c346e686071f8602320dac317069d008e01181738482374204cc7830efa0b3c35787048047374434285d10b7e00b400e829f041238ac0b9802305ae02646ee8df105350266621830d07060a6a046c40709d6100a016cdd1048a1a141d7802d03860fe2016c3af144d008e0da82091b1e4f5c0e283d113f50076011801d011a0264016821d03ad0a46226908084ef111447e426f80ca18b20bcc12d02f1024623780908333112c0cc410f88de043a0f8c01905b106fe28886fe837b112c22141bb88c214da0dcc31d0b35067e21384048333106c412410f87960aba079c7870c3503be21084c281db018c1fe40c188364a5205fc4771655007604c801d03e102263dc80c10c85007601182410132022400e873f0e8e196405f87a5076e03b434f902b13ae0a4406d40ed803a02fc04c80890f4a0aea05fc02304820234134829a811b00b404c808184fa315200ec08900460a8404c802d0112020400e83c101d9020600e83c101190076011802d0132022404080ef017e0072077c099005a022404080ed81de008c00ec01d06fe0b0c32c842f01e617c48664081805a0264040808d005a0264044801d0586008c2178c5b017e43341558291040620fc16086b115160ebc3ab40bf8cb216fc2e8867b088d023601680990102008c120801d005a02640448659085e316c046819912220a449af408d803a0264044808d212202fc0cf82910d4902fe04c802d011200740118c5b085e090416181bb021d007605f8089004603b422f801d078220f2076c0bf078203b40168099085e02040798023013202240df80bf03724334155889d06e6079c41f8e210d621ad43ab824520e242749408e750d3a40ca0dcc8c31bea387c36782dd039e1d5c340801c81db02640168c610132008c0df8241085e00b40db8c5b0332022470f82ab01da1a7414d4199839e230c86640bf804602fc8208023017e3dc422f8089033209147a38711079d066605f80231f66066205fc02d0132022413781bf004602fc2308da118c2387c0db842f06e6424407640bf805a0264044826f037e008c32c82ef0372091434081bd18b6020405f83ce8373) (ReplayFast.packedGroup 6 0x8ee20f8b3c84273fdc3024007810e001a106c1391ca1039609e83b301ca3e4487b4007800e31a20bfc3d9087e0f9c2e684211c76013c54e8e3f040212fc25785fb04ae08340bf4007a50240e40db8007250209ec12c8c6718da37440ff841f22262a7426e804f186e318c397823b0496296456481e700e2084c72388d084b3068c20f8c631ba2141c8898a9d09ae178c6368c11076609b412c8c6a84db11cc805826c84f706dc003928118ce09ec62a8c6d1ba2318c61b82a106da31aa150c767052738a4759427b98ce068c6318dd10a0e31b462a83b318220194327810f23ae31ac453916525961c049aa40e58e920392102c14d25d5046e0a783090235068e22a8c62817b013c8898a9d1c7e13a42cb81a3017900361b18320800f0034003417f8d760a4c075400d8842374446a928e800f4a0400383790dd9001e2159281000e173446b84af1ba21bb437e81cd04ae18f41028e3d1ed201cc4049299042639a2003c42b250206dc6e886ed0dfa001c22e84b9228e0c8c1f58ecb0b72005c0858ed1057e45942a2817f030a01d41ce8e68800f1bb437e8bc90856003424e84af039a318c28380070c7a23ec32241cd85a6042c320400d8dfa374413d8ecb09f2042c6c691650d7220ec631802f0a0e11545fd8c5518d607dc1e5800d0b4618f456a8644801b3edc870800d1155001e2d185b908aa09ec5fd8c6d179207340fb8c370bd21cbc15485390946001a149ce470ede1eca0f8c02503e109ee11c8bfa84bf168c54f4259a6b6453c72a4245883e2d143fc8dc9153906de0db8c28839b0ecc0e6421d884e3d02100c4270206137489041d987660d8472541cd9caa392a0dbc08718c9068e1cb87ab0e2a0c941a741878b4e4bfc07dc8ab1096370a073c65b0cba1af206cc17101ce474c3c380dd099e03740738171003a1e1c0e680d90ec22dd2073c0dd02e21e1c00e80e7040203ec3b081871c26410410a88c71521061e00e8787013205c422f81b70efa1c5c1a240fb840200743c380e701ba05c46998d7901f6161467384b91ee2231410e81ff042a30dc7098a9107221e3c53382c3151903ee00e8d791a661e1c0b881870ea230dc1c88b271b9a07fc53d40e781ba05c43c3801d040209143b082591c261d443a580fb0b0a039c120867d1bd20b146338afb170a07640d18a911c3e0a4c09141d999fe1fe49218d0681cf05c407d8751186e1d2c00e87871c2607641618a29208246bc57d83310636039c58e8f4b17c50966100817109720872100c0dd0f0e133c100824581ba03620ecc78703b2048a0dbc787171e1e643ca8b35036e2e3210ec45f228649220f1c0ef096616ba06ec0dd02e21e1c00e81e3039a16045ba876103b9078e2c081e304031d8407d41e381ba00740eec087185d070e9908f68830f1e1c5b98099030e1e240db8b7081bb16040b88787003a03740e181cd16ea1d840e341c38b0200740e187610131076e5a2862a838703740ee41b793f21c1c2e7924881bb16040b88787003a03743b081b7039a2dd20dbc0dd0ec2160407dc01d01331e1c5ba92d31c26026206ec17101f61e1c00e80dd039a08dc92b818300ce17143078581157a2dd45b68763036e076c0e183ee83b709ec1478293235e2b6453d8af503b6097c17081a30401070e2c085ed085613d459e805b80b626020dbc16b076a0e940f140dd81f616043c3801d01ba06dc709867d04821e1c5b681c31c3e37d453d810b00b226020e1cb7102460a4c8d78a7b24ee2bd20dbc581003a061c1da83a503c608da0c3c787043903763c38171003a03740c381831579061e82081b681bb117c3c386850ba6173c06e8183158e070c0c3421d82d6026604c89dc83c749947b441cda2c2384c3f540fb8b02007412181cd01f6077600e81c683b3387c14f40fb803a090c2c080fb039b1d840ec40fb82e2007407d860f039903ee1d78243053e05c400e845f0f0e163c07d8e1f024507363b28c82837b11843a882432496499c2a0417182e23194042803917ce05c60de81cd0f0e007406c87610b0a05c20ecc787043a2dd41c78e13234a27744ff8296839b00e45f181bd807207340ec8085089600740de8bec83b300e454541cd80720e520b8cb75043a1e0c1c68171147d071e0428bec837b037c03e8419149101f6027876108ce160443581d922a6219c12785e311c615a420340398072319403e8039039a48dc12c84611e7901f601c8c65039a00b401c8c4b18de007463e858723b60f2489c8c1500fa019432a9151209a20e45e640398f0e007401c876108e606f40e382b703ba30dc1c882a11821077609e8c1104a6078c5fd82450d4e464c0ee85bf10690a8613d82530542469459a8b0d055d0aee12981e2856f071c0de8039005a318c623850707923044104c06504110abe13d825325be2b7a104c4730caa094c15b41c7837a30940e38461039a082479e41c7837a309415781bd00721d840e68787003a311c1e482bb186e0b046088c3700ca19540e3802d18aa318c7c191d70e5613949c042c1885e07a45a9889f25a6384c18c42bb88e61b4c0168c1118c6093c03286550a0e0ade97c8ef0855f06f401c81cd009e1d843c384cf1822318c32a85071e090aae121925d0da50766027858108e61d84438886b22a622f443385e31de2101c21b81d8837b073401c85810ec2))) (q (q (ReplayFast.packedGroup 6 0x1446e381d503a2388418d83ec80bb051c04d8a6f00ca1924234868f08f203ac03d8bb10af601746f1820b0bd64df45dc824f234a1d844ae81f280bb01ec5d8868f006208cc0c98205173a046c5dc88a900ba4dd445588ad0ffe36fc0d38481016616ea0a3c1db013629bc20f80650caa051c22f807b176606e420e8bb1041b251c29d4205812a083208dc7c502361b42075c421225a1364029830702b64a4407541db8eca051a04dc21708f2076c04d817701be08141a2907706da104c1e5864900ca14ec63c8c3b0ece38a42ae434588f205dc06f8c5b186a10741a2907718b10d16846886d1c5a1574607420588f2076c102809a842f085c20981db08f202ac1e5809b068a0d8c324842b20ee25141a4436388f202ac1e5864900ca14ec83b8c3b0aba08d445388a91b8a053463f827d0bd62ffa1a2c217068a076a1a4c53b18290d1623c83590155085e0ed809b181e11e40bb80df20ee31642158217186a1cbc2ae8235114e22b46e28dbf029a1fc413e849d23fe2fe210bc479040b05dc1ac80de81370d241a2836308f202ac83b836d008e104c23c80ab089a19541b283530bce024404d8a1d0ebe0eec12787b312fa081414e8701042d0d9632a806508260f2c1b2436d8826113460b8c1506d315ec1a943658a7631e21b1c41308f202ac2268c8106a615ec83b8c7a86930d143158c5b083a41dc6078c59211a21ac2bd844d12ae3fa21a2c34906890d7e28c85651cf640ca1a4c479015610ac1a4845f0b8a3bbc1f6434988f202ac83b8c7b1832104c1e580650caa14ea1a2c51f068a037c2c4835f0692317461a83050bda1e9c5e38141097e2fe415482c513a50d16215868f08f241dc62e8c5908be17141f680dd002e0d14630435f8eca317213ec65520ae3cda0edc1db0c5611e413e8081082601ec2268bb306a61d9c2c3857b10aa2aec5d88e2d07760b0c5d3855d174509f623c8081082609f41af807b08f22e9c6f185eb059a22a455d435f8856104c03d866508d2147c5d3823d09a622a445388af1576214c43883bb0f8a1bf4851908d1cd213345d8876d0db909f603d83af08f2020420983cb17461924032853b05862ec20edc62b03b6113423c827d082601ec5da8bb306a6161c2bd8abb17620eec4be8de30f9603dc9ea41db885611e413e841300f62ed418285ed0f4e1d946f18b9d097e2e9c1628e5e82f33e9c46c40c9855e03240bc81c7055e076c0644349824e30d20edc26903b605e67bf817922720bac1a48c5e86b7019429d4359875e0b060a682c08693104c1e58c1b06870194327853a82f344e40bc433d883e444a0bcc17912fa321a0bcc17905d741dc63e42918e8e45320bccc5f190e104c0a693170a0e15ec2338291067a3104987826502f22f4c09482eb20ca3c9c64541799ad205e219ec14d262e0ebc121938f217a45bc14a429188be05342a884790b8a0374370863105220994368429188be01d400b8fd8819301ec064411b8e6e046c8fb843d05210c1e89684d91c32005c71c9000852300647ec425b84b61cdc3a185c11e223e247af84d72265096e20f803f24820fb48bf843d0235095e3ef809d1e2208fc28c811b105e47d2064c2af060e08dc12d8257176603242158bab08260f2c5d885070af60c6423c801d176a11344a2904d0c9e2e8a12dc2571766032421590f117562aec209873c84af11e400e8bb5083a113412d83191762141c846886d05222eac1e582568523107420f8bb1211a21ac283831908f200745da844d1746251c80a425b850a2eac232841d1e1e42dc55d84cd04b60a42049c7210e4e024a142c41f10fa136479882850bfa419435591cc860f11e454540c98bee032418342cd846a2e8a0e5d1e3039507ae41b8338839717dc7fd81eb11b6007c13381cb1c2a1a94222911e855f0cf43f2808517be0d0c22685070692311420982cd089a0aba1a9c767206e491a1a4c08522722f7a19ecc510fca02145ef833d18190d1692f86d0868741dc625433d80ca113423c801d22e240d47c38c4f188a312c0f4864f079611944c9432780a214d2192c7e11cd10c8e26c85dc8643146476742e38af60b8a18ec72f06190c6e21e918a859b21b47ce8c0c8137161c04d42bb8ec20aea0fcc1f905990c66235846717610c5e3ac8b72862b113c232840b23f247aa06dc0db1e650c3680a88a725950bbe3ac85790ea50b865a086d926dd0b767bd868285b30eb41d082da85870544160c12f03190afe22292c91d290abe2bd9246818f15ec2838068800f001c0638c2c8543405442340c7a502031c0dbd1391ba1031e15081b7018e001c61184130e6237446108c3107660c447188bc101ca30c45ca8b9702da309c2bd82b7055e30ac21586fd16461bd459f42af8af6255415742b782424cc2157c57b0a0e0f2c2338411164e14ec23f83990c9a192c25384a110850a860038c24818f001c61881b70e624a0406390391841031e063928082ff405460440c7984a119c1508c271842141c2bd8dd1055e075c210917711aa05fc44681dd018e2fca157cc270af6104c2158b3c8543309460f8c2718561074846886d1c5a1574604427b882a428a0d0c50303421402128c251110a3dca12cc7b507021eaa0d0c4910341095e40b8ba2800f095c00387310799095e0038731188d06fe2108fef148212e422e81bf1389) (ReplayFast.packedGroup 6 0x2f32063cc0b182a031c5df41538832112c1eb847917ca06bc63881e318de304c89c814d18ae10bc98b83530bce043c3058a3281bb054c92f80dc83c744bc9178c57049e179c8be8c12835f0f5c23c925717fa41dc0b88c7706b244e462b8c13032600cc61c814703c608c45e5880f05521ffc42b81af034e47f42d181f50cd5075e6398beb190e106460c907718f641ac4238f7306b2051c5e8416594ee31e206ec2d105a6034e38093968103031402880330832112c23c807b073608dc7088bb501a6020455d91511fc62e74436803b020e21249ae83de810301ec11b84790736059412084190776413c14d820303f62e747b988471096214c4378767211a0374040416584822ecc0b2820b24e6417414c803b1ea1034e708823708f201ec1cd84190896378c0698bb310622184040884b10de423406ed0d71761034e70884791bc601ec11b839b08320f5c0698abb22a205c48308b9c81a7158423c89c707761f14535873f01a62e7416284a502520aa41718af315de2ec427993d481a7041c0969052818b014420c80c503ae034c04280df01ba31d41758359188209440a38bd281bb037c02884190792192406e820d0a764234032886d10923dcc1ac8147177d083683b8359182a30ec0a3855d179a22ac4258f7281bb11a406f80510832112c1e48c57284a304c638907718de0d6461c8235041a229c457885301ba4052106d24d27061c843e28c7681a700cc20c84791c2201ec1cd8237010250945d9820b041a2e7401d812d20c202540838bb101a6207c829857b0a0e127483a89ec841b45447b98bb9109e413c3e288af2525075e02881d7010a083489c81c6841b10641e48649041a3c2489c8be706b62f620f9d12f23ba2fa20ebc05108320f2423c807b073608dc708864921ae2ec429d80651745031602881d7018a021406f81f318ea301462f82eb0af60c520f9c419079219240f98bfd20ee08920f9d0f3047a08cc1ac8c0a83af014420c81d7010a2d1412781f327f630120f9cb45049e10641e4864903e6085c5fe822597e20d6c5ff42179b7640c4425826b182507ce89791dd0449075e02880c588f2378c03d823721e608cc5d1405180a2075c062847924724a02028c0c500a2309a0ebc0c5066502f62b785c3017906a6098815121424ca474c40b38caa02ca06ec87110f2428a062c0c500a2037462481a9111e0e520d4c0c500a21f9406ec1d701ba45c43158479003a374c00b8ed71f0e117425c910b1bf23bb422286610cbe06a42a2813d1fd61b5c3fa875481df131422e8513026a0d1c7e640dd9efe115a062c051018a03bc06e411b88c214340dd93d92236145c1a78fa702d212b43bf40ef989201b41ca40dd8fca031602881f3018a18ac81c80dd18ae31d463880ef023625f45fe411b98ae31c43b38855101a11e405581fd0c1a168c83b8c6f1826490c0f1875b18ed03be3b3885b117a11e405584130d8a31cc1a9864920520244127922f18de15540878c1281bb046c2e2847918ae31d460980ab24ae2ff40778c6f01ba31dc4328c3903c6203c42b91fd0bc610ac4ba41e38462053413e411b8d8a31cc0778d6708f2315c63a8c6f082602ac08d8bfd0bd631dc524876110e222f4772814d20ad046e63a8479015631bc08d8a4918ee0eec3e28e690da20e7484c411b90da20341ac814d187208f413e8c1281df11e462b8c7520ee02aa062c1f300a2085c077824503c6031408d40ef842e03bc122422597ae2f648258be881df19940628421044a071c54e85e30cca11e4234817717ae16745ec927d22d103162108a9d0bea17ec07790971b22089422e804f02a6497c1da820f0cc60e5c4ed854b018a2ae210bd13908ad083689c8be4840b054499741f380a2075e23c8e1120722a2a0e8c89f223a1d1c1b341b5898a3ea2028c05103a206d40eb8479078e0f2c209928108f20074616814d00de007c60480650c9e076c29d8c2883b747d41af41d780a230840da81d100a2077423c81d7250205340f98c2d0c92076c20983cb089a15ec29d8353185610ac4a241f3829a07cc0edc1db185107ce22f814d082611342bd8353185610ac2e283ed002e01ba0edd22f088215920e8c05103a206d20eac3b31caa0d9a0e8d139258106e622f865d1ec61e2a0dac051066505e64b58e1312cd051e0a68f831e4207b2064c3af058502ce12e8ef081370a140594051855e0324028809b08d21a3c23c8147083e476454e85e3227205e4332817716ca4fbc5f3824f0a0e45dc781930882f344e420f911309ae02145f5845f01d64f320a3c469010a2d14127841f23b22a742f1913917ba2f649f78be70caa141c8bb888d1126203445e84b726122f5c7748bea823702145f540eb88be173c0bc405d861e1c6c0da405188f22a2c028809b02360172059c0eb0165046e03d8ba70e5e2e8c2ae88ad1b7e435c5d8821f024204a47268b9c80bb014404d868f00ba01ec5d9841d01662ec42bd823a80bb01ec5da8ba300ca19544058b9d174e10847748ba1055216bc24e844d01d6039c25f8bb10fd60b142bd87211252267a028c479151601740a3809b00a229ba059c41f225a1364798801700a6371c30383ed0d6a10f470c857102b61dfc9ac90651ca5014620f86490d1e019403d8bb3083a412c5d0803f047e1cf45dc820d176244b4798916d00a6)) (q (ReplayFast.packedGroup 6 0xd9601c85e8814b00e40524363807235ea1afc039186d0d6e01c8b9886a700e4635434980722e6a1a3c03918d10d1601c8ce6868700e45f1433380723042192c03918d90c6e01c8d72863300e469943158072318a183c0391ae10bae01c8c6485d300e46bb42e58072352a171c0391a890b3601c8d46858b00e465842c380722f2215fc03919650ade01c8d4c855f00e46ba42ab807235ba150c0391af90a6601c8d2e850b00e4674427d8072339213ac0391a1d09ae01c8d12848b00e468d423b8072330a11bc0391a31089601c8d5e843f00e46ad421780723152106c0391ac1082601c8bfa840700e462341fb807230920f2c03918cd078e01c8bac83bb152c7098b42838f169c1e4864908a6071c6e141d780f230b20e3c84f108e22bc3f193670a0a4da20e1c61500c106de5ac8570835f1c0c764407d88c201f2028c3bb00a106a60998820833f0afc3a187b08333193c0f2416f9b8a40220b2c2351b81056633492fd07c5054e16b870a829f0eec4f4411b86c2461a089d0491369041607b8f2681bf0ca48f482e481bb235c4788f5e818f141c10440c5897a041c799803b11c1021e0378017020900e60438038817b1d243e240938fb63b92042d06b10fd0206835887f1f9101ee09883bb0dfa1b443d9814f113e4a0a036c64f202a482a028d04f20a60a6c35f818c807301ec042806d00a20f5c23c8bdb0e62020401c8c30810301b423c80510e620204230808501262f6a03dc07b010a0204036805108f22f6c5d2873102b20ba4917801d264239e2040c06d08f24a04036805108f2020405e8c270e6201b46148c3100a2106423c801d185e3f8c435906b181102f60368081186201440198419089611e461387311ba248bc00e8159225e30bc61184691fc64544436886b100e2124429810707be428c7fe818f093a13340e182f709f90206036805108f202046e88c27017a30a42bd8507018a0ecc4e38e31137e201c15b8a1e818b01b423c801d03ba141c2bd84691ba2014420c844b183e01a44038107018a308c1a989bf018e048482f40c78dfa141c2bd8033083209d424e9095099a428c42a8859110222448d5821e818b01b423c81b6817b01b423c8dd102b244fc99090650a32462a040c06d00a211e4398407d8e8a21ec34492670a8a166441a406d818e020402880df010a01f403640938e8a483203ec09308f2007420c844b017a031489c807c818b11e400e844b01ba2fb45ec8be9168a16d40de824f17ae03145ee40dd809e007406e407d97ce2fb45f7807d149102f6049847907ae05c40898461084e02f47a24113a2722fba049c085012611e400e811a81bf031c04080510226021406f40e5821e306206fc0e500db01b406f4147908e370a072c0e524722faa072c44b079203940a3923917ce2fa42338dc3033245c45a2884f108e071c5ec824f117a40542aa8ee4828f00cc20c844b041645c45a291db049e44e45f38bed0c923ca421385e30d2a22d445e884910e20f8452485a326762b3a072d23901c904761508c1a8227021406390771e12037a072c0330832037c5f5917102262fb42ce92a0818f051c040805108f201ec5458bb10066106422580c7176a118407285b5177229240b2886c81cb0f5c0728bb308962e840b792b30b560eec0de884f192e2e9c4018b9d05ca2e8a072c47902e241b45dc40c797620c6401980c7176606642c08bb901ca2e9c5d182cd0c9e266a063cbb1018e2edc20c844b08f22e8c32781531bc6082c478934b174e08d408e8abb14921ca48ca411d9dce0eec78c934f0dee098c768813122be0474748809d22f5054e3278033083216b41198ee0818f2ec420c844b0d1e1924063820b1746054c55d8a4910da21c471688bd1de2093c9be941d174d054e1dd83250f89051e0a3808108f201ec0a98a8a82cb21241ef849d20dd055628b877e82a72ed423081a8828f11e4545815300a2020423c807b02aa2ecc5d1864f1e0e08d40a34155846e01ec2a88419089611e40aa8abb02ca378c1058ba32696193c53582cd0e5219bc4538853033e2eac23290a302eb133485b41658832112c2d68dbb109e22bc4da881882a711e45458051010201ec06390d7175650945d9820b2696014404080c700f611e486b8bab284a2ecc10590610066106453582cd2542168c757813102a24abc3dc4147819229aa063c6490832112c23c8de30b5a36ec87983f1109e08a453588af027a0ebc72c86690e424ccc2a440c584624e22049d07701bd0206040809304d202148b88374812711e45458479010200740288419079201ec7088bb501262ec41a18ba2812711e400e807b176a38442258551012603145d98dc30b4e213c45786690c9e2062062ce1108f200745da809323c643c45d58abb0b0e0c545b98ba126e61d62040c05108320314040808503ae031c0e38c7520ee31f42bd850706b231040a3806917a5031e04284190792054c063816501be013c5ec80650caa14ec91d8be682cb106422583c920ee44e40ba80650caa06bc0b288471ee6078c0f9c147020e0ebc9c7416590a61d9c0b241e3979e0da45e641af8a7631620bac36d181d031e042815308d20f2406380df17b2019432a817527de2f9c283900d111a4b520bac0df0c1e07ca063d25720ee0aac20c844b0792051c06380650caa14ec5ff8c3b02ea) (q (ReplayFast.packedGroup 6 0x3c4c0cc833281830254096801d068e2a64083881f04120ccc119864f032603040f281cb042e103c6de8dbb0c42211c8eb8314832f26dc1d4819715120b1c8c6807717d62fa45f08dc30836211c424885304f90b1e54a8a88832f0ea403b8beb06862f9c1638be9032e370c423847508a60f24283844a858f2a541a1427588ae0d1a133c3c908a23c7a131cc2d1b8630aa11dc999086d045612083d081fb0ea407e8c4f01fa04544db806704064bec54a8487189a10f4244918d029e311460682031cfa31246298727091210241a88487079a2fdc1338c330eb215740a88a4b1c5a100a08ac0fd1896045407e81a2822b045413a823b01fa39f4244918d090e1024224843f189a31141e58c490a0e11d40228c0d102e1f5c42a827b228a178c70a86a10d3e093c131806b20ca050c2ad818f075e0a3c16387c70d1a2b0213ac0fd040508ee07e8a95040504564db80fd822a2f4413a80fd047604541ca8e7d18e63dcc423884910a6121c20283e7a31a31721cac41b190103f608a8bd104ea08ec08a80fd190231ec0eb84750836011473e8c73231a121c2838f7318ba10fc42387d510a60fdc26885e30d423854127826320ca01ac0a1855b0312048450f4275952a08ee1a38115847609d408a8395090e46342448bcf178e10242278dc2872b2a5411dc115058507a6229841d07bd045608a83e704ea07a411d90d7072a370c423885300f2110c0ba8c228887370c4238853109e22bc424841b0b4e114c243843d091210140a78c6107f6193c6074395945a3dcc4238853109209f462d423ba31a08ec6e1884710a6212420d8e7d090e101462b423b9cfa31c20f4c275022a0f9c0f4918d04763dcc4238853109201dc5f0827d880a121a11dc41b081e01dc66e41e980ee065e73e8be4822b0f9c13a8395032e435c26c811500ee08ec13e419784ea0f9c1ca81e9032e110c10b41979ee6211c4298077032e09f41fb84cd0477114c7b9884f115e169c2ee828507f6193c11d439595120c541ca873088af370c0f2415f82be46f21f3ca950e622a541f3444f908e2124429840487cf0f9c13a8a8923c6085c20784439ee61106423885302eb05d41fb43e7952a0c5413a8395151109d613a8bcd04ea0f9c2278bcb0a0e11d422983c9179e370c4239015177d09d6221899d07ce09d4221844f18de11042298489090e4634204843f18b23dcc63c8471109e211c2d388af0faa214c26885e30d42385460a824f04c6419432790db07f6050c7938c7e889b00cc6158c3103c2106c527444384ea113c1f38443089a05fe03c850708ea114c1e48c2b1b8605fc423444d889a141c252847508a60f242448487231a102421f8f7304a2211c4268853202a36fc2dd84570bc6451460744578d42385460e8c0b04c641940979052889b01dc283847508a60f245f4844d1b85110e6388dc3108e121c8c68c570886304a227ca9504e90f6603b83d8889b211c225d01517b110be03b8be484eb0b0c175807907ce09d423a8453079207946e18847062a141c223427587ce11d422983c900c610bc6138419094a141c61887270afa418c3278274885f11d4217845307920c542838f73088e211a217c40f0396085a1f3c0791cfa0f9a1f7d1f318450f9e21781fb07ce0baa08ac41b02290f9e10b8a890896072c0f283331b86213c40185a707ce08246e1884708ea114c1e490150a0a04c48af85a70262193c019920327ae4d2c1af823507de4b741928721077618fc2a4444b8836072c0f2442f9cfa10ba220c07717cd10be20783f303f60bac22081e5085e370c423885307ee0ccc2388453079240542a98b3c888f40541994441866601dc1a1844705d6103c238845300660f24098920d0a2611048af92030faa214c80a84d107ee178c2af90db049e36b416386a4888f00cc20782eb00ee0d0c21e8443088304c48af92031b161102221c43f08e2114c1e487d510a6405426883f70bc6157c9b686a0888304c43278453114e211c6dd83df041212749a5854906be1c8411a866e886f229c1fd44358ee21a8c4f793ab1bae1c0495a443387f204dc31b44218c9e0fba20ec885200510663c38006882f1ca439783068743095c8fa8a970412022c180819304660e82209c6b326dd095e0a882568823377c773440b8b5207f41198da8880b10fc238837f1f421342133c3af047e49ac1334403849e0dfa1ffc5a725b90ff611f835e87f71c9c33443f98a260d3a133c29b053e099c9eb43db88b20f6a1f8c22f06650fbe11a872925b90fae2d483e784664a221f1ced906bd0f86018802f17790f7628f8039068d0f6603c8bda87a3146c28e915520e10f3e2d69017047a4b6a1e6c5a9006207f44ca42df881a2292013c2df004d03662a880d8878f16dc80c41b588ba06d21e1c03328050f0628d913286e70dcc1e743bd86e60f0a1d4d1e700390e8e22a88b0874301943e0439b8c924ff2109c12d04250dbe22a928c804f0dbc0134399a8160cca1cac20502a241544ad8e6481db115407643918a3a1f7a12bc51904ae47d21c4c5e70c4d0e163d9839d0f690dfe3eb885520e50df62288f5286eb0d94242835e86e7116c00e4371870e0c821b6c5a708a638b4424936707ba1c8499a436984620da212ac25504ba30221b4c193017d06de0db8572834701e461040398072068a006c0390019) (ReplayFast.packedGroup 6 0xf740fe81e500b217b424e837480230aa401a8149065220446df880f0fce0674044819301c20bac2838067039e025c0048011064a02fc05a8143020a37420a8c5a726cd0526036835281c3014c54440c9812a04cc90385b280a70324070834700a6418486b81510586085c2078f73109e211c45e885307ee13342bb83330ebe01b41a9847704ba3b92070c0c900ce3744064805300da0d4c83082c321ae085c02480b103ca11dc22883c902da1544031840f1ee6213c423884b10261f5442983f724e60824199825d0caa064c194806b10be089c070850b0291032602980c900f2435c611840f20c242dc5e084cd1ee63d641fb40cf80da298a064c05300da479c54a918d0192317c6418c870882370a064d18d152a479c02280530192317464080b120c22f42064d18d152a014c0289425081e032442a88491ee61b7a028c03308a2316c6e1841b0b4e213c9c588af04524d9c928872f18c230d40978050819305d4029409b8a462152029c0532396014c0338dd102fe115406482090136085c036835302a2095c1af80cf03ca10540ddca310665033e01f806d06a611dc21585cd0bd60ccc1f6832504ba08d44d693830ebe033a064c09b042e01b41a9817f0062421c0f2815120c2146404d80c90586115428f835f06ca1cbc11e82a9037622b441b833906760c041c7811f031e022c07b863883770d7c21583530c9219949c18671064a168c37e87c523be18f4744820682ff01b41a981bb068e079422f842b0b8a0fb400c87a704120c1416180e70a3e14640a891f5023e0d7c1b283010552379c312822902fe1a0c408872103d506ee1a3809b00f207ec06482170ece01e40fd8855101a0d7c199832912fa08220bfc24104120ca4199405380a6080a049c477012601aa029ca950426116c627821f00da314421e851f189a096c62284d91c3205fc2b8815b0d6a014c0dd425b8c9202443af81511359087e0368c51081210b42118c4d188a28c4606421380da018c1018c51008a479c62784550c92087c204842d0846313462290470426024210fc4830405084e282875f0ce9076628c81d880a7108c6ea805309b238642b8838d0efe4d647e08e5283b34ebc3d041d78a0e42fa0e9c03b240a0c9c47241c9a6524cba0e1c4591f5906ee2118dd5002e3cc426c817f26b244dc45d911482ff3fd4200415f8b16074a09ccdf509ea11642a2410188523a3206ec1bb1f4d030632489c88163484420687a8815b0d0c1a3817706a502a61a980ab042d00565f382af002a087a044c231041101b606091cb1bce040403690b7099a054486b80c1207200741a38315042e0114044840909da441442a8e2d031e0ebc1af855d0665022686b8217079614640a8813923f615d43bb90b709aa057c81c80890666082400e8347062a3c3c1928727058600bc01c83a104660f341af8759049a07941548aa11dea190c4fb408982a214642ba8777216e135409c815f04ae037478893d71cf64f8c0f290a101124332036c01d068e379c05480c10202085c20f80b107764d6c390806d0412072c0f2903900720f34199406d81520404060821701620eec20f935b0e4240e418a82eb0a0e11d401c91fb007e0ccc0bf835f06ca08d40368013127e02b42ae88a7115a37146df90a50a720c4c24e81c9125d01b680a806d10fe168c54f8538833f414c901906482ff0eec20f825b26b502c608080c10152085c0e581e5064a0bac81c83150afa1c9c20f80390666193c1e6820912ae15f4393850708ea018c11d825f20c502b648b8196815300741a38de702fe030408082eb0a0e02a4056842b03ca0ccc23883cb0162115480a88a70c9e0eec0cb866d0aba1c842d4835f06ee0824097823f0c3d02b60bf82eb0152141c0808333015a02c61148235033e0142056c47108aa0f2c031810101820ccc32788271026405445380ad03ca105433680b10b5208220cfc12f06bd02c62ae83fd156102b619983bb003a1f1473485eb0dfa1c843b9820900da4a9c2d1824f13ee0a6c9ab81d9049902a628380c1020247ec1618455009211c41e58063064a15f439383330c9e205c80a80a920c61f3442a887f081210ac240854f03ca02b405881c3047502a6393857d0a0e115402484710796018c327901520c621fc24e8481015202c479782091c76168c11d41978c9e405483d417f8182040481c8314829718743ce41398a323a2a07ec7710762067c07e85dc82032a248e580c081b72a6c79982b901b503f626d843481e304040848fc127563c52060c0c104fa065a060c0c102960ea40eb40c18182052c0d140c181e2052c06080fd058e0f6c4ce817f14c103c60a581a3032e03f409c8665029603040838213058e176c0788a610cca3f2c10a899d1146268c53c852700f242c422640f18272041c54d84bd0dd2461487a88c30a1e13f428180f10846138a163ca950181084e0cb883301f9052e07e819701822a542438eb7020e4f2c1098411087e04b49e7915f215e39ec0a54213832e0304243843f1d6e03f408393cb04264f3c73d89ee8183065c060827da0c203f2060cde70182080a0ccc64f079d03061758475003a0d1c54c83c901fa065c0838063025a03041af80c5062a141c3979053064a15f40cc8209047a09f40f2841b257909f600e83470396085c20783f50665066600e83470076))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1204dc2c3013600245e5409ba402026c5de40df80a601b45e982c300122f2c54a91f3179e50945e3409b80a601b40048bcb05862f4c54a8bcf23e6421c5e34053813600246398e7d00a502be8e58c4e814f28b4626409ba3ce014e02983471bce029c192809b01b20baa04dc09b0286029c004831500ee0d0c230806d026248348378205070e4c9c2bb84e90315026e0538009062a01dc1a1806d06a6026c90b835f008a0da419940a780ee0d0c036835300120c543a28f45037a0ccc9b585a306be037c161409b85d6024606c832480a7014c048834700ce37441998009062a4104101846100da0d4c120807d064a026c0f28a8900be085c02280a70a1a386488d815b02a9029e004831500da0d4c199865504ba11dc23082eb1de222fc09887dd00d6050c0e4920c8137410423082a5015e05c204bca95190102468f380091cfa31ca045c00914c1017e2f3840d0669014e6f091e7180501461e4805e804719240484013881a026c908400980da01dc045800917da014c63e400981c2029c03b808b023a008c0768dc3108e214c0048013231a025a009c0e1004601dc04580ed014e0474a12801300124634028411d97d2014c63c40fb81f60542076cbdf00a6312a045c0a701c21154011806d0012018c283808b18a231348ea918d1889022e2838475014e038422a806d0792022c641811d1b85022e1e4850708ea01dc05380450026038422a800900c6192407687e310521f7442388b51b862fa4097808b00d632140a1848907760634204812d25c504be05380e10792115423a80630a0e19243f188471b86097460b40bf8a3e1e1c2c58316802702fc05380e10046068c22a801300da267423a850714c60f24031864900f2217c4258262820b0b4c16b808c81cb31442f38c4c81c3008c0098c4f0012004c1f38451002601b4643800900ee2fac0298a9518f6320428380e4817f014c1ec40b58c7a12bc0f381cd0421029e54a8008814301dc5f6409797c21d9c5f44023a3960022009d1e700130024544400d81660cca004c0e105d605240368009041200341278023068e0f7400981e5012e080c46b849d1bce009c19285bb0cf2022a04bc1490c92093c07082eb0a0e11dc03680630792209c45e808b064a009c6f3408b8c923bc2013c6fd07760e12009c14900460d1c32483dd01c20bac031860f004e1e1c003801304060f248e4884704e9004e01f80230c1e009c0a4834707ba003412780e105d6141c23b806d00ce0ccc9e8815300260d7c097823f011609e49eb83d3148602742e08f1106160752045c12f05aa067a009c72f046a15740cb88a7002605ba011cde712fa008a044c47700c6195497c80b28047147c016820300ce01b4070800d1bce008c0f282eb029200cc20d833320d6211c7b983df058612747ca4023a2760e740088022801b379c0448333001a079407082eb029225f4101906b108e022c419847b0585022e070808912fa080c1e4851f005a01b41af808b04821c84395832507761a148a68297113e0caa045c14901120ccc32a80e105d6141c03191c910fe022c1018097093a12947ca82c2812f018c0a4847701120ccc32a80e105d6141c42f8857001a07948e4887f0116080c52f82170482147c83185390afa04841b28325020e025486981d3077606cc14b408b8a3e47ec7b883651ce1022619980e105d6141c031814908ee0f741a386490112209c45780ed0fba01e40fd800d004e0eec12e855d06be04bc022867300d502260a48035123d009e0a481e5068e0384175806d064a1d843938179068e1c9c07082eb0afa05243b0864907ba141c23b8063104e08ec45e888b0d2618443ce400d8292009c006803584ba0cca006c34700f207ec10581490c920f7407082eb0a0e11dc28f806326fa0d7c397800d064a1d64778892325f1009e6f3820b0c2d00260048332801b11dc00692a900230eec734400d8dfa01b40318067116a20a46e883bb070a247a004c19d01c20bac283814908ee01b4031806704ba19540c9801106be04bc01a8009045208ac119800d03f60d1c1d781d105220c943b080b3116a22e440688291122089c492893303ae0c049e881432382208a004c65504ba11dc79580090111003615381930292195412e80e105d6141c23b806d00c608a4115823303f60d1c1d7926903a20034390874706020c9411387610afa20444098dbf1122209c2998e7f03ae250c3668026811304bc044403580220d7c09781930292195412e80e105d601b428f806300ce10c41ee802d23f60b0c01a8045012e028411080bf101e050c3dd83910116029c8fb8dd10f0a090c14889c10ec20c92050c2a7008a00d40c9865504ba01b40318229045602d40fd80a7075e1eec006880f2561025e28f802d008a47ec161803507ba10c4008835f025e064c07082eb029201b404b852b0a620414114822b03f60ebc3b281d103ca0a440fe83250ec202cc45a88b711721ff413787cf10ea06b4050814b00c104168fd82c3006a064c32a825d00ce088440787ff034e37443b281fd03c9025e022812f00da025c05ac2eb045208ac0fd83af03a20a4419287611435025e09781930113019c05f81431ba20ebc0c640118326052432a819d01c20bac23b851f00c60c440448329101e20543f387ff04ce080c8fd82c306ca00d415481a70022) (ReplayFast.packedGroup 6 0x26c2d38dc3109e211c45780830126022c032864f07f6475c04c80770ee2053c96e823501fa02ea0a7c13900f204bc05e87210e5e1ec41d880ba829701b4211811c8293484c036413580da04d4216811c826b04bc05e813900f21154036809b027a01ec6e188470292047421180b3026a024c0458eb700ca193c0a791d700ed04d609c813500f1052604d813900f204f403d8dc3109e22bc2d3812f017a115404c83fb0c9e022a09ed1cb00d904e68f3806c818f11441e480c6826b3d34045412f9cfa01b208ec48900d90406380839281ef2a641a3833304120c94394819881db08c48cd40df8a0e0a8c19940d1824e0c52067c0cf003a0d1a067c0a92501029615989f704e1002e005808f0d9616c48e44037a5020b0c01b80ab028a085c05290071e120baa052c409218a0bac0408332806f0b0c0a2803706a601b400e81ab04d201cc0b1821705d6103c803403786a6051400e80cf003a18d40a284a5006e04940528a350836401c0f4807706460712052c1cb0149033e8b881aa818b085c466806c818309a46e9807320d2012c0b08936801300245cf40bd80122eba05dc009174d02ce0048baa814300245db409b80122eca04cc0091771024e0048ba4811700245d1407b80122ea203cc009176901de0048bb080db00240f1406b826a0b0a033c4730575018e2ea83e50c65017e0fd83f1068d014e1a1857f05d5003e2f38b2e801b11bc1298655045a019425584391e561fb440a800f001a02ea024c177044901165f38177055d00d61c180728053007c00b80d0802326343c4898a801b0c7c111400980f2002400881fb07de004400481fb001a30a40808c2100a600a4024805f20f230aa008c035151200d400480112072080a008c053006a0ccc022835f046a00a40318067042e103c12e90310412082c01984530012003417586491cd63b842f185a3259a0c943949383002238b424e837f20dd01160148035066609740318217001200341758045027a0ebc339840f00a60024286802908ee01ac04987d90ebe215c92284cd0ae1019e029821703ca49e40dd40638012003401a82eb008a014c014911b27b21d7c0a180ce80bf1034747836d10a900d673e8008805300240368e7d06a50026036800918ea00240298c1304ba00a463880350132315a01ac009231a0c52014c0090069003603c800d00a60024014805f00c60c541018efb09522a2410b83d503ca421c1044063801a00a40048ec5189203144db405f80da0d4c7628c50805300340368009005231d406280a0805300a4004842f1512070c0064029801a002401480c5062900a6006810700a6114c0148009018a2a5440e8c71187204b407d90530e5231da01aca95062900a60068009184e03141ec40118052373c7ff400d80ee03040048315013604c481c820300a6160c01b805f06be0f2403683530c9211d40318011001a019c41388bd006a1a5a006c0770182002418a809b026240e410180530b0600dc02f835f0022379c03683530aa2022c39080fb03ca01ec1928e13141202cc96288a710e60032059c32d06622cb47078af68117014c00483152072160c101813100da0d4c324808b07761f140f28f0701f60cdc19789e28117002418a805300da0c943948b7b113e43f4997406780120c5409890390406014c2c1803700be0d7c008804500da0d4c2ab80ce8023379c1e4805300da0d4c32486650ebe1d8419283bb0022079413a8f0701f6211c19b832f0fe615544f1405f80ce37440048315008a40e410183330166014c036835304ba002418a85510b4616b42d3820903ca082c02f875d064a050c04540b380a601b41a98009062a0ccc12e90390b06080c098864901be079405e83251de202cc45a884f1c5a056206fc009062a40e410180531b86213c059c05300120c5481c858300da0d4c3248551115e22f4409866d06660fc412e80b3254e07ec192805f0411033e01a8092818301dc544405f80120c54289806d06a60ec409b82bd25161d2411f836b1cde07941b382b10406227c184805f0f5e085c7dd8e3e81171d840494077811601dc067825500f2014c6118a951856026620a8e5a811701dc8f9808a8113123487d407780a601b4004807718ea463462b8a9518e250948e58c4880ef022403b83bb09121164098930320dd01de0448a95013247cc244842900ee03b204cc06d08b201dc5f68489018204c4829408988b2026c029806d011200bc54a8c832396314420d8dc300ee213c423885117da22bc42987d323e6317c882854f0132030472c8c4102ca306a060c06d00ee2fb4279906e8133178c26680450aa2014c0368665226a026407b810b0272018427c81f50c32184c59f8ddb0ab21ad43be8b54813313ec28084bb0e0e04c40c84089813601dc54a80df0ec2014c32484590aa201b4022802f239604bc204842301da03046268c5b0792114c044849d023a0262044c1310a8e14140448c16823b014c22983c908ea018c08e412f81be472c8f9802f008a1d84029864908b211d42a8806d00c603b489a80c1189a316c1e48453081e04c42a381dd093a04767ad8fff0aa64642060c47500a6018c0608c4508a603ec0e38729027a30d2076c05317be2fa4070d42517c1037e0178a9523e6037c8e58c5281bf014c2298c61190a012490885a7081a408204dc09b01be)) (q (ReplayFast.packedGroup 6 0x10420a8216805300a40044043801202fc8b8808480533b5c00480c904d203ec1db80ff053a0024020801d05da42f46e980430052033c020834303ca082416183e101f2102c19940ff801209a490c40fb80123b4c4fa40e5801202fc06080848193002416a8eb502924d1a05fc009016b05341dd9317031e498c83240858012010404280ac8167010405440858012010422f80850142107c19e8a9d09ba135c0dc80eb1f320fa4466851d1ebe058430080d2814302a40044085801247640048041017602a203dc7f7001101b60048265074e4a12020c0411cfa0402020c489085a108c020814f021202843c180091df2182c73e8c7702aa31ba02bc46d202901460728c44808300240b28ef9029e0b6c08d8a950a3e0404084918d0c16122420481110f06472c02891e700821adc35786b509c6175c02b875905de0eac7b282e100f60a7c036836106ba30046d5891480f70be417d84fc80db1d647b283c307561c8414f8229010a3f2c9c593fd25b9015e00491cb23ce01043578a950d6a175c0b28ef9029e0b6c08d851f020204248c6860b09121024243843f087a04443c180510e3e0c2c83a80b300ae4f5c03680ff1509010600481651df2053c16d811b152a147c0808109231a182c244840902221e0c8e5805108aa479c0209075016601b43e3807b01f608d460d40b3a0ea321405f8be880db02141cd803307fd015e1268ac90f8e060c0af9425048d010600491e702ca147c088810123962a540a781090f0646342448ef90c160b6c08d80b5090e10fc21e805107563d942ed812d0082321428f872702460bec17882fd09e213ac1e086bb0b42445c6d5815100d9010602087270bbe05aa020c5db0c16147c05980c9025604cc020812705f60bf40ba805702b1049e305851f150a0be427e81f109c61ae40cd81268193182c28f80c90d720274258819b0082049e093802a81931aec26585a100360322096c00923962a548f38f650bb60eac244918d0a3e04440a7810102121e0c15a86fb0dc6377427982ff190a04b490f828d024e01c2096c00900de049e021815a816b104c3ac8753016a138c1d586d90dae048c27e8c8505f22a12084c00922e20422080c009022205940a78ef90202034a088c00902c6159450980730e3209a4088901e823700240a688c8812f0b6c6c581ae80a301448f3809682130024243843f152a053c77c82690d4604b4039860902c64e12028c009029e3be4307805122e209a42438073087e04040b1810880a339f4004814f23ce01440b28ef90236361408880d28237479c0a780512396353c20d8d831a3a1e1c06b80a10f0633bc6bf85850ec2490c5a184231ac904060048487087a05948f3814f1df2374c134801f05b6375c080829b023605e2088c00902ca02ec0b1856524763aec509813900e604441a68017020204fa069c0d305b504263519387025901468f3805117d6035e0048165029e3be40a688ca8143028400440518012059477c81091bae00240a58109239605948f3814f1df2322460c8c4f05b64c44019841b200e0eac17a8bd1187e05a404a8127149e014424e8c8713aa035a0a5c51f02da04240bd80090aca3aec1a08138821300240b6851f02ca479c0a78ef90212062c63d814b05b5062e004817b02ff058c0398269014105ee8f38c7a82130024283816523ce053c77c8489239610242118487189e317460c844905b6401c0878bd1190e04246e9826902f2005c00f8133214d05e614e829b27ae09320bac98912ee18544c3416f882a48b20b4c72b0e4e30fa0b3c05914f50596004804b02ba01ba0afcc0112962abc92a415394ba01644bd408582a6312a036c06d19da33cc6628cf908a2021473f415b98ee31846458c5306fa301a0acc15901f232ac65d8cbf194e0df4656415999e233646518cfb19fa02c466f406d80da33420a9c15318a505565288c7082a731146288b891899053e004826502c201ca059cd09029e02cc685414fa6c616a4682409b8012053c04d816701763be416d81630aca3aec509807302820c2c1a6826902021dfa0a7c009029e3aea0a8c58b02be13dc1408059130a260c3c6897e829f002405d81630aca0224165814f02820d341a083bd1cae020c0f0817a829f02ec28c91cb17be02241b980bb17b62fac54a8bd91e9a2fa2096ceed00110226766800880ff022403f4113942a2faa01ac0090aca3aec0888009060604dc0b18519023e00d473d89ac810f16a408983ea8007000c0a6812d010e4592009c1a522c9000e0f690ab029a3b1a000c46f05be00040018012805300a4099824c829704e475d8565069a04020a4c65f0c1104f66eb93d7053d04e60b18a131cf60c8209acac3050e2cb2097c63105b900d602e81610069047601990b31e5902ee05d800880470d4c10b83470046079207ec727032d02f68328e428177416400f81da816b1b3c3a940b38b5216ac6ac40a18aca0e1c509409b82d2498a04cc16303b1024e2e6803f1edd022e37e842b0bda171405a864480f730f461f8c41186a5094619407987160462036ccd319b2333c5c48cd6802301b402c8011131d01b65488a8d0f122a3a004c11d029602cc00480a1027201e40368429085a01eca12809a80ef1c841864009801204f403d400980da2a540a580b3029200cc09a8009025e02f409c807908aa) (ReplayFast.packedGroup 6 0x242138041002a148479485fb008a02343818019020a02940564025968a002200cc00923c2002400a8269004e144c02b8019004a1a942f986a30cc2010470b80b500d6016c2fc8ed30052007402483ab05ea188c7be406b80324c9c024c009004e005402b851304d2006401280290246010a014c00904d2009c00a851300ae006401286a30cc210fc020801d0d9e10cc3aa40259bee028c02d40198012015c13480b5002a144c01380430032009421f86a31dda37dc2fc86290c5e016c0b08fd6804b009400a4019802a0064012c3f90cbe198470b88ea8033002402b8029008209a400a801d0a26009c21f845d0d463bb40a28df7038217e402d804901960eac17a80190a7e13f200cc35f05ea419c2a48019004a127428090d1137203da02dd26d0011015e01a80148053277401487990f2a2cc2014cb330f362e2a00ac009002a058c47780288087009c020832480530054004804123ba02a200ac027008200a402180910029010e0048041005202b201bc043001100a600480290082009c00e8269016a09dc01b86a50bf2015c1d582f305ea0bdc3ac80110649015e00480271da60b6c1cf837b239e1baa01bc009008209a400e802703820e0402481190756118c0049103032a0932014c041006e0baa00ac0090082009c174801500523ca4213911309ba05c42fd85c5008a3f5a01bc0090082009c01b91e11e52109c88984dd0bf601143c182db0e06048c192404580120b3c132931c806f00240208027006e083405582a104d201aa01bc041006e009c07180d9008a048c4ee8e1308264244386805705ae1b647be404980121c5477687790bf203ea022c027008200dc0718981008a2cf431d8166808b009c02080e300b600de004802700820114134826504c246947e08049006e0a841558345046e0b1409180d900ca049427784f706c6120488984550c9e21fc8eb8224806f00240138041008a09a48d28049015600dc00480270082011413491a5009209941308fc1084e444c26e84ef1fae048c1838285048a0afc04081450b8a05dc64440498012009c02082e9002a048c21384ef2225011600480270082012403684ef008a13dc88980a880db002407189dd0246028c8488e130e1a01d416b82cf003a1d4c00b810d0eb21b6436d88e680930024020802700920a84035c0b511de05846d640498012010401380ab168a083201bc00900822d74013820d01b200da022c4f509de0f0417e80b5021a1be474a80570d461de407840378012012403d40298012011418d40278012009c014814d026223b2014c0090052009c2898041006e1d0403681451cde06d403e8343068e02b403581e501f200bc84b83331d2a148410b8047082a102c042407d897206fc37e842b09f2140c074810d05a20b3c1db820f012e1ecc364910e80db002401380370e821cd40148041015a395c175806d04ea0794423885300fa085c29086bb1d2a17f4776407d801211b413d84d1099a178c420899080db00240208029015a395c1758347004e00dc3a0873500fa015c03682171082102423684cd214621544248dbb010b0304104407d8012148477f8f2880db002437e80270e821cd43a4851304d202d402b809d00da17e46eb87b30d360fe42a190c080db4d1c9a1405780121aec74a85f31dd900de0048041005200dc8b880ac806f0104013851300ae051401b834280af12e422e8544806f0024014802700820d1c0568217081e00dc02b820925b236ec1af884f057a200c04281e480af0304004403780d64cac1614029804e118403e8f450cee0fe2013c009005200dc01384270dfa3ca42fd81050bea444c26b82730bf6375c3da4027808200dc01480270012014e33280ce806f00240208029004e02fc0208315008200a4013834300120104014802700ae09a405a806d0072072c37e805305d6085c01b814302c2362c199800908da0f2c283826900820194327836f204e282c1af84cd0ebe0ec49ca86a50f5a17cc1a58e5506c2388c1e040378012010401480270396085c23683cb0a0e09a405a8039113601d40268dd701923b641af833300ca193c4348815006e082c6c582091d6a11141564037801201d400b801f00820a5c7278229006e0822064c0410396085c23683cb088e21fa01bc193055a429421e83011fb2045c0998036816b002416982d702ba27d2036c00900ae00a402080270396033a02bc0090052009c021c0410159009e00480bb029a3e1c013807280530024020804300ae00a40b191ad019d00a600480410052015c0a280330792010c016831506860d1c0f282eb003a106c1a9900701560b0c10b809506663fa4423886107be082424e803b00da39dc78e931c80db00241208041022a0074132826100da181c6e486b5278a0c3c09e800902ba49fa036c00904c20994027840709ba034a02bc009008601040a683bb00da4c5c0c7906504ca0a6c1208346808700240148043019202d400480410cca051402b815d02c24f5c18a834305d609d401b884d035236fc1f14057828a00b400483c90cca0c5405682eb04ea09a4283884711c60ccc02b8216819300243328041017602fe72b80ac808700a40368041017e010a036c009029a0eec98b806d227902fe0a28dc30412213c401808587d60cca021c04103c900a602080bf010a0394021802903ca))) (q (q (ReplayFast.packedGroup 6 0xc621280d08057044c08a802b01c60d4c015842701ca00ec03880ed099a178c044804f0a0e00c2038c0db062900ee038802b01b60254376803a80e301c404a403b884e03b426e84d7099a03942fa85fb0152028c01d80fe814702ec0518507015a178c02780318afa1d840188698812b00ac04a80e9084e039408382030a1218a4281409581d2036c01580e50bc602ec26080d501560b3415b82e308aa141c136826a80e300ac072821d040212c42fd85f50077391c1398e4a8063093c038402b805603a410191fb022900ae06f80310056085c02d81e51f8a00b40a2803b0836030a01dc03b003a038404a8f1c805700c40158fc5042d00ae06f802d0406016c0f2841b0056030e104885d066500ae7ca801d025600c406680c3042e013c09685e1005504b6027843b01f104ae083807b0311037e02d808301be044e018821681bf0d0c06dcefb097a080c074813b0362036a018c115022600c406f817d0405037e05d800706660d1c06f8315025647ec11780aa825702ec1e591fb059a11b428380188227041c018803b1e2603a406f83d7005a02ec00e840f006612741ef884705d60c541a9906b0665037e018813b07aa080c07480df097a06c206fc3d701d202ec0b88324811302ec17540319e66016c01880bb07960fcc04480d5003a20ec1a9802d05d6082406f831481ab03a417240898062199401ec0e9040500c605d805b05d6082418a81f700620c141a38239098214241bc81070b460c9479c8887115604843ff89b301a900c6104831503ca00c402d803d098202241a9801d07ba0d1c0fc83328113105402d9087068e1da4025404983fe012200ac015011101fe00a807e80130054089400380120054001412785820022092c27f0011004e00980088117005404540998132002202fc01500bd036e00a80da82470054131411b905a002208cc0150831001e00a8006822b005494040f581ea0022088c0150591015600a8054821b0054363410993960022082c8090011040e85580088203005460f40ff802a30c207ed165001103ee72b800881f32a7400440f7a18a0022078d159001103be9c7800881db444c00440eb802a4a3c00440e9801200540d540e59e520022071d1e10011038600a91ef0011035e7b4800881a7238c00440d1a2b60022067d09b0011032e76b800881933ad400440c1802a3ab2026c04d001102fe00a8c2c816b005466540b3802a3322056c015063102ae00a8c208153005461340a5802a3332051c0150531028600a83c4813b00541df4097802a092a048c0151981021e00a8cc6810b005410c407d802a0852039c073001101be037800880e301c4004407b829a002203cc157001101d600a8c2880db0054604406b802a30ba030c0151781017600a8c2280b700540fd4057802a2f6a029c0151855013e0278008809707fc845876680930e243b340458012013443b4041801215b403c8072807300541244037a3ce321a014cc8318be306c62883cb08da40540a3402797d22fb40708bde8033115407e40158082035c00a801d0142010c0048041002a009c01b8324802b010400c8203006600540f2841b004e0c94014835f068e169c2108332806f00640b181708033035c01480270072117400c80450096012477e803707f219843aa85131d41012602080490685012e22e84c11ce5012602082c3002a010401780f903ca0d1c10b82090666011c20a840a808b002400c804100a5006601c845d0a26010401480151df60fe4323801909663dc4161802f00120d7c0f28209066607f415480ed0ff6371493e84b6803300248b880390a26005400c40398012015c0b08027008200a4022801d0092117c1af803900963fb420f833d00ba050477484d701d606e41f4834f154a12fc28e8757140d015e00488cd0097002402080530089012600480e31426058c1b8404580820124022834680930024013804102fe038a022c041004e00a41af8417062d00e6068834280530024022802904d2010400e80d7002a079410b8343068e0ccc02384150c9e00e40a2803304ea3c1c42882290fa6012416180f900c207d477c8073274a0a52024c009008200a400e83470072160c00a81e501ae05142d383330c9e009c1928275109e22bc1fd8315026e144c043820904d202d47fb93d7035100e60048041002a0794014801d068e011410b8415008e0ccc06b8343009208240188087081600e407c80ef05850126004823f005209a405a8049009a01cc0b08ed327ae44aa024c0091ba600a2022c00922e200a6004804502c6050c014804101ae009c192834306a602b417585850ec211cc19980650caa01240a283c9267a0c540168a0c809300241a982eb08e60c9499e8315083e075c54e88930bc6131a022c009119a00a2021c8cd001100a606b8041014100667f787f9212e00fc2ec4015801200541ac80090032010c020801506ca0d7c0148f870176009c18a832506a60824175872b008a0f741a393c90c9208f47244045802a02ec02082eb004e0242021c00903e60052014c009041600540148265074a0a72014c009002a053498b802924b2059416d4029801200540a680290096040c03a828f031d00a6004801501763e1c01387830032495c105934b0eb2053498b82db076a1c0c6ee80428033002491c8015801200640598009168a) (ReplayFast.packedGroup 6 0x31200bc0230e421d1c015853880270004038400981760bac011801700421bf405d838f0026271c18a808700563db41c28e4b0a0e01e439080d3042e0044004820280270e3c0118017068e00a410b83cb06a611cc18a805b024e0d7c0098332805301ec021402180020c9200bc0010176026419240118f4e022a001c057004e0d0a000c0390006479c0004003807a000c01c805f005200e43c380bb0032004401a803f002e008201ac011024d0086011803923963124625857d02d50046014801100420cfc01a402180221e1c082807b0181005e05d804108b6025a008c023007200648e58c49007202ec0c0806f004206143c3810500520d5404e82f70086005c0d0842d007e280c00c91cb002215f461d8d510e5601845474011804600e405d818100de00840c28787020a00a41aa809d05ee010c00b81a1085a0b4c01f8a030032472c00884fd11d207042c8806100b234e4395898280231e1c27186b70382004201fc02323ce1d62014c03900be00fc05d80290f0e011406780731595011601c8019009e02ec0148787008a04d4555807321220a2407e859505f6295a022c0450f322ab2022c0bb00521e1c5659091159100fe05d80290f0e041401f83ad05ee0bcc17a8abd008a011c8488152808f296c02c8978808b008c01c80190176472c3c386e501e6116c020403f804600e400c80bb0052472c3c38c49189603f42be8073158500f602f8038805300a43af8a28805300f43c382f70052041406b804d020500f601e8a59155a0a2402b403d82e60bec01f863b007900fe24480398072007408a835301760bac018805b0f0e01ec02383330086031c10b8203012a1e9c0f2403980460c541a381150e4e016c1ee80890666019432792cb114e01ec8eb80c4806b01ec0ef810280630c54011ce7d008a03a401a803900621e1c1758353008e080c3b0803f08ba024c7f780228073019c73e804500ba080c02b8069007212e422e89af0b823b6c77e80310f0e011476886d51d42188c0314039808a0004929807d00722962034c45d00621e1c02291470b72172436a8ed11d420e5c76e40318062019c02291cb00e1019e01891cb0229017e013805680630114018405d803203a2013c083004d014e04a8332808f016c19282eb06a60ccc0338208808b01148f3803a808b1184243804508c248341a1404588c2121c0224027a396009c5ef40458e8a016c37680d9003a1d1423082eb0a9a14340db84d501b900de02b80338032020c0134029820a028200fc03d05f23af200cc16d00d6472c0138a9500321a3c00f805323ce305c32a868f0066000464080451dc1007e00f80190066106c8f380012716317404a8c18803f006434780468033007c00c8a951cfa0ea46388c730122304a00fc0191cfa31d200cd18d152a017c2078019006e0ea463d805d000630fc2838bd100d215f400f8c8880332a5402f84512396006463e85070051006606580cf0cca103c2288a9500660f2407e9065000201b403280910c9e31e48eb846d0a0e211c42f80191ffe215c642849d2146133405e406d81fa0b4c0658c170146302c16c80ee80bf316c62f83a918ba02446074027804e479c5f5402780be472c0368a95004d01b65ec917317d202444f08bea80d702ec02f8a9501762fb48c68be117d202545ec405f87522a545f58be901222f6202ac1050772035a029c40901d6029a022c0570cca169c1eb83c901062fa46418c17017600c40328c7918e2031c2398507074632140298ede807b011404240319cfa00f2009c4550a0e0c72004c4a50155000600080bf001202ec056400980be472c08880010062320420d80b118e6306405f807f18f601ac64480c7190e01b400480cf0026032c084805502420a2a036c001016901ae00080bf015a01fc029c3b3024d00c654a805e8003017c029940b0062002402f91cb022202c4029806d182601fc04d85e3024a303c0008c1b00bb03f41d6812680a708bc02b4031816608bc05880a900be472c088807f021a014c00a842d01ee03d4018807500d6020402e8054816b020c05f40b3810601b2029c22f0122014a058ce7d00bd02b60418008803f03ec3c381650196001c0568103003e121c03d843d087e032408f8e47269d02b602b808317d50036094800c813f027c1ba40ab88a20472052c08300ad028e0c38056813701844604099803a0462015c02b06c90256245805681233d3402b408780560b0a030c1ff00ad017691a84e9250d015e00a918d00b5011e21180ea802b011c1d48091010e02a4027805d002a01d4283846d08a20f2405f812300c2211a023c05b152a01ac04380a9002a01d4283804f08a2017402b8052802b011c00a4057821e01b2023c0910176021c023804f077a03c402b812281232a5402d4061a02a01b2023c04700c1015e05f810100ae02a44268dbf1db2026403a4047808e02a4043ce7d00b501ce87e91a500e5011e0278047081e0172023c51f00b6027c04d809500ea013c7b9884d1b7e211c228805b07923f242838087008e11b454a80b3016202941d48091202a02d204ac10300f6059400f8017009a01cc04a81210252045c080838305b2046c08580ee812b016c28f809f013601d402d8103009a0594027828b01fe479c05f8e4704a2049c08040718176001a027c0ab2396016a01dc16d0229)) (q (ReplayFast.packedGroup 4 0x2fa003d1cb000b00ec00280bb068500160528001000e003c002842b0b8a117c1f6801b0bda12bc192834301ce04bc1e38010800b00c404382030012220c002884b1fc900260118001000e003c00e8325022a271c1af86fd010e00c410184a507920bac283802f06a600b4307805b002e392c12c83b90012085c0068398800b00040118007001e00741928115138e00ac0438031040612941e4802f06a60bac1ad8349005a183c43f88830fce212c00280b7013e002c786400f8006004c003801d03ca0d4c08a80610032299c014821b001e085a00cc00103ca00741a983250032014c10b4019883e009402a81ef01f1004e003801d0062079404382eb04060d4c199906b08f9001e0008006801303942fd808c80070294004918d0012472c0018019188a0e3c00980010046006405d91cb189611b41e58c4918a6479c05784550a0e013c54a8c4d0ece09ec62884cd0912032c06780fd017a303403b83768027008c0018009003202ec8e58c4b188a11b41e58c4923ce02bc22a850710aa205c60640098046000400180bb00b60024009801d06920d6c18a808705d60d4c0f282830042080c01482170ece05bc42c8653006a1054024804b0ca21b041738690806b141c250808f017100a620f80ea8043008c043831508f6211c429807b0ece) (q (ReplayFast.packedGroup 3 0x5400280230036003403080090cca008400580170006009407e801f0e02139a00bc027002a001c1d98024801729ec52c801906ae0d54547852d134d001e011800b002e009c01180110036003420a801500120014003800f052645aa00bc0050cca008c00e8027002a009407e83b9012e000a004c023002d001600280088003008c0004005a3ce0012013d18d000900960138004804700dc0024007800e0142010c0070221007600387c680372a54002400380062ab200cc00314cd005e01180071891004e0038c0c8023001c622400f800e3142006c0071899002e0038c328003001c0008c528013001c0028c4f0066) (ReplayFast.packedGroup 0 0x2009c011801100360034001800f012a004a001c007004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31883 : (runProg 6 (evenMask 217) (s31883,get4 s31883 0) p31883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h56 h68 h70 h77 h85 h89 h103 h108 h112 h120 h123
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s31883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1011,(R Z5173 u112 112),Z1011,Z1011⟩,⟨(R Z1813 u103 103),(R (R Z6955 u6 6) u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2636⟩,⟨⟨(R u8 Z363 8),Z3743,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1207 8),(R Z5402 u112 112),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R Z7031 u6 6) u70 70),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120)⟩,Z2799⟩,⟨⟨(R u108 Z595 108),(R (R Z4240 u56 56) u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1447,(R (R Z5668 u56 56) u120 120),Z1447,Z1447⟩,⟨(R (R u108 Z2274 108) u112 112),Z7504,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R u108 Z3097 108)⟩,⟨⟨Z806,(R (R (R Z5038 u56 56) u112 112) u120 120),Z806,Z806⟩,⟨(R u91 Z1586 91),(R (R Z5857 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2443,Z7836,Z2443,Z2443⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1065,Z5192,Z1065,Z1065⟩,⟨Z1847,(R (R Z6972 u6 6) u70 70),Z1847,Z1847⟩,Z2663⟩,⟨⟨Z460,Z3783,Z460,Z460⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5441,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2124,Z7148,Z2124,Z2124⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z671,(R (R Z4408 u56 56) u120 120),Z671,Z671⟩,⟨Z1508,Z5707,Z1508,Z1508⟩,⟨Z2332,Z7633,Z2332,Z2332⟩,Z3158⟩,⟨⟨Z896,(R Z5081 u112 112),Z896,Z896⟩,⟨Z1635,(R (R Z6887 u6 6) u70 70),Z1635,Z1635⟩,Z2537,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3616,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1134,(R Z5296 u112 112),Z1134,Z1134⟩,⟨(R u101 Z1898 101),(R (R Z6990 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2696 u120 120)⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨(R Z1356 u89 89),(R Z5492 u112 112),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2158 108),(R Z7411 u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z723 u70 70),(R (R Z4540 u56 56) u120 120),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1529,(R Z5772 u112 112),Z1529,Z1529⟩,⟨Z2374,Z7733,Z2374,Z2374⟩,Z3196⟩,⟨⟨Z923,Z5101,Z923,Z923⟩,⟨Z1655,(R (R Z6905 u6 6) u70 70),Z1655,Z1655⟩,Z2577,Z3326⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3663,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1180,(R (R Z5359 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u101 Z1939 101),(R (R Z7008 u6 6) u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z5587,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2211,Z7462,Z2211,Z2211⟩,(R u121 Z2982 121)⟩,⟨⟨(R u77 Z764 77),(R (R Z4680 u56 56) u120 120),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1546,(R (R Z5812 u56 56) u120 120),Z1546,Z1546⟩,⟨Z2401,Z7775,Z2401,Z2401⟩,Z3219⟩,⟨⟨(R u91 Z964 91),Z5136,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1735,(R (R Z6937 u6 6) u70 70),Z1735,Z1735⟩,Z2593,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3512,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,(R Z5177 u112 112),Z1026,Z1026⟩,⟨Z1818,(R (R (R Z6959 u6 6) u70 70) u85 85),Z1818,Z1818⟩,(R Z2644 u123 123)⟩,⟨⟨(R u8 Z373 8),Z3749,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1218 8),(R (R Z5408 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R Z7035 u6 6) u70 70),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩,(R Z2803 u120 120)⟩,⟨⟨(R u108 Z607 108),Z4276,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u77 Z1476 77),Z5675,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u37 Z2281 37),Z7563,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z825 u72 72) u112 112),(R (R Z5047 u56 56) u120 120),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u91 Z1596 91),(R (R Z5865 u56 56) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2450,Z7850,Z2450,Z2450⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1095,(R Z5215 u112 112),Z1095,Z1095⟩,⟨(R u108 Z1855 108),(R (R Z6977 u6 6) u70 70),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2675⟩,⟨⟨Z466,Z3811,Z466,Z466⟩,⟨Z1324,Z5454,Z1324,Z1324⟩,⟨Z2137,Z7252,Z2137,Z2137⟩,(R u57 Z2916 57)⟩,⟨⟨Z690,(R Z4443 u112 112),Z690,Z690⟩,⟨Z1512,(R Z5735 u112 112),Z1512,Z1512⟩,⟨Z2343,Z7649,Z2343,Z2343⟩,Z3173⟩,⟨⟨Z905,Z5085,Z905,Z905⟩,⟨Z1642,(R (R Z6891 u6 6) u70 70),Z1642,Z1642⟩,Z2554,Z3303⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R Z5307 u56 56) u120 120),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1905,(R (R Z6995 u6 6) u70 70),Z1905,Z1905⟩,(R u37 Z2703 37)⟩,⟨⟨Z499,Z3840,Z499,Z499⟩,⟨(R u27 Z1365 27),(R (R Z5504 u56 56) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2163,Z7430,Z2163,Z2163⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z747 u13 13),(R (R Z4576 u56 56) u120 120),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1534,Z5776,Z1534,Z1534⟩,⟨(R Z2378 u112 112),Z7744,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3200⟩,⟨⟨Z927,Z5112,Z927,Z927⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6909 u6 6) u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2581,Z3341⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3670,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1184,(R Z5375 u112 112),Z1184,Z1184⟩,⟨(R u37 Z1961 37),(R (R Z7013 u6 6) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2774 u56 56)⟩,⟨⟨(R u91 Z548 91),Z3879,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),(R (R Z5604 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2253 108),Z7467,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z770,(R (R Z4716 u56 56) u120 120),Z770,Z770⟩,⟨Z1551,Z5835,Z1551,Z1551⟩,⟨Z2407,Z7789,Z2407,Z2407⟩,Z3234⟩,⟨⟨(R u91 Z973 91),Z5154,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1759,(R (R Z6942 u6 6) u70 70),Z1759,Z1759⟩,Z2604,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1036 u68 68),Z5181,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1824,(R (R (R Z6963 u6 6) u70 70) u85 85),Z1824,Z1824⟩,Z2649⟩,⟨⟨(R Z429 u13 13),Z3754,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1232,(R (R Z5414 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u121 Z2093 121),Z7078,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2824⟩,⟨⟨(R u77 Z650 77),Z4320,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1500,Z5685,Z1500,Z1500⟩,⟨(R u101 Z2310 101),(R Z7574 u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z5058,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1621,(R (R Z6041 u6 6) u70 70),Z1621,Z1621⟩,(R Z2460 u44 44),Z3271⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,Z5266,Z1100,Z1100⟩,⟨(R u37 Z1874 37),(R (R Z6981 u6 6) u70 70),(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2682⟩,⟨⟨Z477,Z3817,Z477,Z477⟩,⟨Z1344,(R (R Z5469 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u108 Z2147 108),Z7270,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u77 Z701 77),(R (R Z4456 u56 56) u120 120),(R u77 Z701 77),(R u77 Z701 77)⟩,⟨Z1517,(R (R Z5747 u56 56) u120 120),Z1517,Z1517⟩,⟨Z2349,Z7663,Z2349,Z2349⟩,Z3181⟩,⟨⟨Z909,Z5091,Z909,Z909⟩,⟨Z1647,(R (R Z6896 u6 6) u70 70),Z1647,Z1647⟩,Z2563,(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1151,Z5312,Z1151,Z1151⟩,⟨(R u37 Z1910 37),(R (R Z6999 u6 6) u70 70),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u37 Z2712 37)⟩,⟨⟨Z506,Z3859,Z506,Z506⟩,⟨(R u91 Z1380 91),(R (R Z5538 u56 56) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),Z7448,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u77 Z754 77),(R (R Z4636 u56 56) u120 120),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1538,(R (R Z5784 u56 56) u120 120),Z1538,Z1538⟩,⟨Z2382,Z7759,Z2382,Z2382⟩,Z3204⟩,⟨⟨Z932,Z5117,Z932,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6914 u6 6) u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2585,Z3357⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3694,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1196 u85 85),Z5379,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1971 37),(R (R Z7023 u6 6) u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2778⟩,⟨⟨(R u91 Z557 91),Z3891,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z5615,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2263 108),Z7478,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u8 Z785 8),Z4732,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1564 27),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2429 u103 103) u112 112),Z7807,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3245⟩,⟨⟨(R u91 Z982 91),Z5160,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1763,(R (R (R Z6946 u6 6) u70 70) u85 85),Z1763,Z1763⟩,Z2618,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u68 68),(R (R Z5188 u56 56) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2656⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3762,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5431,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u121 Z2106 121),Z7112,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z4356 u56 56) u120 120),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1504,Z5700,Z1504,Z1504⟩,⟨(R u101 (R u77 Z2317 77) 101),(R Z7610 u85 85),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z866 65),(R (R Z5069 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1630,(R (R Z6069 u6 6) u70 70),Z1630,Z1630⟩,(R u121 Z2519 121),Z3280⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3604,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5282,Z1108,Z1108⟩,⟨(R u37 Z1888 37),(R (R Z6986 u6 6) u70 70),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2689⟩,⟨⟨Z482,Z3822,Z482,Z482⟩,⟨Z1350,Z5479,Z1350,Z1350⟩,⟨(R u108 Z2154 108),Z7280,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z709,(R (R Z4500 u56 56) u120 120),Z709,Z709⟩,⟨Z1525,Z5759,Z1525,Z1525⟩,⟨Z2354,Z7693,Z2354,Z2354⟩,Z3192⟩,⟨⟨Z918,(R Z5095 u112 112),Z918,Z918⟩,⟨Z1651,(R (R Z6900 u6 6) u70 70),Z1651,Z1651⟩,Z2570,Z3319⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3647,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1162,(R (R Z5323 u56 56) u120 120),Z1162,Z1162⟩,⟨(R u101 Z1933 101),(R (R Z7004 u6 6) u70 70),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u101 Z2729 101)⟩,⟨⟨Z510,Z3863,Z510,Z510⟩,⟨(R u91 Z1390 91),(R (R (R Z5568 u56 56) u112 112) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2201 108),Z7452,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z759,(R (R (R Z4660 u56 56) u112 112) u120 120),Z759,Z759⟩,⟨Z1542,(R Z5799 u112 112),Z1542,Z1542⟩,⟨Z2388,Z7767,Z2388,Z2388⟩,Z3208⟩,⟨⟨Z936,Z5128,Z936,Z936⟩,⟨Z1726,(R (R (R Z6933 u6 6) u70 70) u85 85),Z1726,Z1726⟩,Z2589,Z3385⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),Z3716,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R Z1200 u85 85),(R Z5397 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2011,(R (R Z7027 u6 6) u70 70),Z2011,Z2011⟩,Z2788⟩,⟨⟨(R u4 Z576 4),Z4112,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1428 91),(R (R Z5647 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2270 108) u112 112),Z7484,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u8 Z795 8),Z4964,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1572 27),(R Z5851 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2434 u103 103),Z7813,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3252⟩,⟨⟨Z1002,(R Z5165 u112 112),Z1002,Z1002⟩,⟨Z1788,(R (R Z6950 u6 6) u70 70),Z1788,Z1788⟩,Z2627,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,(R (R (R Z5174 u56 56) u112 112) u120 120),Z1016,Z1016⟩,⟨(R Z1814 u103 103),(R (R Z6956 u6 6) u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2639⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3745,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u8 Z1209 8),Z5403,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R Z7032 u6 6) u70 70),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,(R Z2800 u120 120)⟩,⟨⟨(R u108 Z598 108),Z4252,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1449,Z5670,Z1449,Z1449⟩,⟨(R (R u108 Z2275 108) u112 112),Z7523,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R u108 Z3098 108)⟩,⟨⟨Z809,(R Z5040 u112 112),Z809,Z809⟩,⟨(R u91 Z1590 91),(R (R Z5858 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2444,Z7840,Z2444,Z2444⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1066,Z5199,Z1066,Z1066⟩,⟨(R u108 Z1849 108),(R (R Z6973 u6 6) u70 70),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2667⟩,⟨⟨Z462,Z3784,Z462,Z462⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5443,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2134,Z7201,Z2134,Z2134⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z683,Z4415,Z683,Z683⟩,⟨Z1509,(R Z5710 u112 112),Z1509,Z1509⟩,⟨Z2335,Z7643,Z2335,Z2335⟩,Z3168⟩,⟨⟨Z898,Z5082,Z898,Z898⟩,⟨Z1636,(R (R (R Z6888 u6 6) u70 70) u85 85),Z1636,Z1636⟩,Z2541,Z3291⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨Z1136,(R (R Z5299 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u101 Z1899 101),(R (R Z6991 u6 6) u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2698 u120 120)⟩,⟨⟨Z492,Z3833,Z492,Z492⟩,⟨(R Z1357 u89 89),(R Z5493 u112 112),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2160,(R Z7415 u85 85),Z2160,Z2160⟩,(R u57 Z2949 57)⟩,⟨⟨Z724,Z4551,Z724,Z724⟩,⟨Z1530,(R Z5773 u112 112),Z1530,Z1530⟩,⟨Z2375,Z7737,Z2375,Z2375⟩,Z3197⟩,⟨⟨Z924,Z5106,Z924,Z924⟩,⟨Z1656,(R (R Z6906 u6 6) u70 70),Z1656,Z1656⟩,Z2578,Z3327⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3665,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,Z5361,Z1181,Z1181⟩,⟨(R Z1957 u70 70),(R (R Z7010 u6 6) u70 70),(R Z1957 u70 70),(R Z1957 u70 70)⟩,(R Z2748 u85 85)⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1397 27),Z5588,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2222 u123 123),Z7463,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z2998⟩,⟨⟨(R u77 Z765 77),(R (R Z4696 u56 56) u120 120),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1547,(R Z5821 u112 112),Z1547,Z1547⟩,⟨Z2403,Z7783,Z2403,Z2403⟩,Z3221⟩,⟨⟨(R u91 Z967 91),(R Z5141 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1737,(R (R Z6938 u6 6) u70 70),Z1737,Z1737⟩,Z2594,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1028,Z5178,Z1028,Z1028⟩,⟨Z1819,(R (R (R Z6960 u6 6) u70 70) u85 85),Z1819,Z1819⟩,(R Z2645 u123 123)⟩,⟨⟨Z406,Z3750,Z406,Z406⟩,⟨(R Z1223 u56 56),Z5409,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u57 Z2067 57),(R (R Z7036 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2804⟩,⟨⟨(R u108 Z610 108),(R Z4288 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u77 Z1483 77),(R (R Z5676 u56 56) u120 120),(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u37 Z2284 37),Z7565,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z826 u112 112),(R (R Z5051 u56 56) u120 120),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1597 91),(R (R Z5869 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2451,Z3267⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1096,Z5233,Z1096,Z1096⟩,⟨(R u108 Z1858 108),(R (R Z6978 u6 6) u70 70),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2676⟩,⟨⟨Z469,Z3813,Z469,Z469⟩,⟨Z1329,(R Z5457 u112 112),Z1329,Z1329⟩,⟨(R Z2140 u44 44),Z7256,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z697 u6 6),(R Z4444 u112 112),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1513,(R Z5736 u112 112),Z1513,Z1513⟩,⟨Z2344,Z7650,Z2344,Z2344⟩,Z3174⟩,⟨⟨Z906,Z5086,Z906,Z906⟩,⟨Z1643,(R (R Z6892 u6 6) u70 70),Z1643,Z1643⟩,Z2557,(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z5308 u56 56) u120 120),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1906 37),(R (R Z6996 u6 6) u70 70),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u37 Z2706 37)⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,⟨(R u27 Z1371 27),(R (R Z5505 u56 56) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2168,Z7431,Z2168,Z2168⟩,(R u57 Z2955 57)⟩,⟨⟨(R u77 Z751 77),(R Z4596 u112 112),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1535,(R (R Z5779 u56 56) u120 120),Z1535,Z1535⟩,⟨(R Z2379 u112 112),Z7745,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3201⟩,⟨⟨Z929,Z5113,Z929,Z929⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6911 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2582,Z3351⟩⟩,⟨⟨⟨Z326,Z3689,Z326,Z326⟩,⟨Z1193,Z5376,Z1193,Z1193⟩,⟨(R u37 Z1962 37),(R (R Z7014 u6 6) u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2775 u56 56)⟩,⟨⟨(R u91 Z550 91),Z3880,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z5606,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2257 108),Z7474,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z775,(R (R Z4719 u56 56) u120 120),Z775,Z775⟩,⟨Z1552,Z5837,Z1552,Z1552⟩,⟨Z2420,Z7793,Z2420,Z2420⟩,Z3239⟩,⟨⟨(R u91 Z977 91),Z5155,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,(R (R Z6943 u6 6) u70 70),Z1760,Z1760⟩,Z2606,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1037,Z5184,Z1037,Z1037⟩,⟨(R u4 Z1825 4),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2650⟩,⟨⟨(R u65 Z434 65),Z3755,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1238,Z5415,Z1238,Z1238⟩,⟨(R u121 Z2096 121),(R Z7097 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u77 Z656 77),(R Z4344 u112 112),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1501,(R (R (R Z5689 u56 56) u112 112) u120 120),Z1501,Z1501⟩,⟨(R u101 (R u77 Z2311 77) 101),(R Z7589 u85 85),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z836 1),Z5065,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1622,(R (R Z6043 u6 6) u70 70),Z1622,Z1622⟩,(R Z2461 u44 44),Z3274⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1102,Z5272,Z1102,Z1102⟩,⟨(R u37 Z1876 37),(R (R Z6982 u6 6) u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2683⟩,⟨⟨Z478,Z3818,Z478,Z478⟩,⟨Z1345,Z5470,Z1345,Z1345⟩,⟨Z2148,Z7271,Z2148,Z2148⟩,(R u121 Z2933 121)⟩,⟨⟨(R u77 Z703 77),Z4467,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1518,(R (R Z5748 u56 56) u120 120),Z1518,Z1518⟩,⟨Z2350,Z7665,Z2350,Z2350⟩,Z3186⟩,⟨⟨Z911,Z5092,Z911,Z911⟩,⟨Z1648,(R (R Z6897 u6 6) u70 70),Z1648,Z1648⟩,Z2564,(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1152,Z5314,Z1152,Z1152⟩,⟨(R u37 Z1911 37),(R (R Z7000 u6 6) u70 70),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u37 Z2714 37)⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,⟨(R u91 Z1381 91),(R (R Z5547 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2195 u44 44),Z7449,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z755,Z4648,Z755,Z755⟩,⟨Z1539,(R (R Z5785 u56 56) u120 120),Z1539,Z1539⟩,⟨Z2383,Z7762,Z2383,Z2383⟩,Z3205⟩,⟨⟨Z933,(R Z5120 u112 112),Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6915 u6 6) u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2586,Z3359⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3703,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1197 u85 85),(R Z5383 u112 112),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1972 37),(R (R Z7024 u6 6) u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2779 u56 56)⟩,⟨⟨(R u91 Z558 91),Z4064,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),(R (R Z5621 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),Z7479,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u8 Z786 8),(R Z4914 u112 112),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1565 27),(R (R (R Z5848 u56 56) u112 112) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2430 u103 103) u112 112),Z7809,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3246⟩,⟨⟨Z985,(R (R Z5161 u56 56) u120 120),Z985,Z985⟩,⟨Z1765,(R (R Z6947 u6 6) u70 70),Z1765,Z1765⟩,Z2621,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u68 68),(R (R Z5189 u56 56) u120 120),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u4 Z1834 4),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2657⟩,⟨⟨(R u65 Z447 65),Z3763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5432,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2112,Z7114,Z2112,Z2112⟩,Z2843⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4368,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1505,(R (R Z5702 u56 56) u120 120),Z1505,Z1505⟩,⟨(R u101 (R u77 Z2320 77) 101),(R Z7611 u85 85),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5070,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1631,(R (R Z6071 u6 6) u70 70),Z1631,Z1631⟩,(R u121 Z2525 121),Z3283⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,Z5290,Z1110,Z1110⟩,⟨(R u101 Z1890 101),(R (R Z6987 u6 6) u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2693⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨Z1353,(R Z5481 u112 112),Z1353,Z1353⟩,⟨(R u108 Z2155 108),Z7282,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z710,Z4512,Z710,Z710⟩,⟨Z1526,Z5766,Z1526,Z1526⟩,⟨Z2355,Z7695,Z2355,Z2355⟩,Z3193⟩,⟨⟨Z920,Z5096,Z920,Z920⟩,⟨Z1652,(R (R Z6902 u6 6) u70 70),Z1652,Z1652⟩,Z2571,Z3321⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3649,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1163,Z5325,Z1163,Z1163⟩,⟨(R u101 Z1934 101),(R (R Z7005 u6 6) u70 70),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u101 Z2732 101)⟩,⟨⟨Z511,Z3866,Z511,Z511⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5570 u112 112),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2203 108),Z7453,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z760,(R Z4668 u112 112),Z760,Z760⟩,⟨Z1543,(R Z5800 u112 112),Z1543,Z1543⟩,⟨Z2389,Z7771,Z2389,Z2389⟩,Z3209⟩,⟨⟨(R u27 Z941 27),Z5129,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1729,(R (R Z6934 u6 6) u70 70),Z1729,Z1729⟩,Z2590,Z3388⟩⟩,⟨⟨⟨(R u8 (R u4 Z360 4) 8),Z3718,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1201,(R (R (R Z5399 u56 56) u112 112) u120 120),Z1201,Z1201⟩,⟨(R u8 Z2026 8),(R (R Z7028 u6 6) u70 70),(R u8 Z2026 8),(R u8 Z2026 8)⟩,Z2796⟩,⟨⟨(R u4 Z579 4),Z4120,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u91 Z1429 91),(R (R Z5649 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7485,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u8 Z797 8),Z4965,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1580 91),(R Z5852 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,Z7815,Z2437,Z2437⟩,Z3257⟩,⟨⟨(R u4 Z1003 4),(R (R Z5168 u56 56) u120 120),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1799,(R (R Z6951 u6 6) u70 70),Z1799,Z1799⟩,Z2630,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1019,(R Z5175 u112 112),Z1019,Z1019⟩,⟨Z1815,(R (R Z6957 u6 6) u70 70),Z1815,Z1815⟩,(R Z2641 u123 123)⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3746,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u8 Z1213 8),(R (R Z5404 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R Z7033 u6 6) u70 70),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,(R Z2801 u120 120)⟩,⟨⟨Z603,Z4256,Z603,Z603⟩,⟨Z1456,(R Z5673 u112 112),Z1456,Z1456⟩,⟨Z2276,Z7530,Z2276,Z2276⟩,(R Z3100 u123 123)⟩,⟨⟨Z815,(R Z5041 u112 112),Z815,Z815⟩,⟨(R u91 Z1591 91),(R (R Z5859 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2445,Z7841,Z2445,Z2445⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,(R Z5201 u112 112),Z1067,Z1067⟩,⟨Z1850,(R (R Z6974 u6 6) u70 70),Z1850,Z1850⟩,(R Z2670 u56 56)⟩,⟨⟨Z463,Z3799,Z463,Z463⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5447 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2135,Z7205,Z2135,Z2135⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z684,Z4419,Z684,Z684⟩,⟨Z1510,(R (R Z5713 u56 56) u120 120),Z1510,Z1510⟩,⟨Z2341,Z7644,Z2341,Z2341⟩,Z3169⟩,⟨⟨Z901,Z5083,Z901,Z901⟩,⟨Z1640,(R (R Z6889 u6 6) u70 70),Z1640,Z1640⟩,Z2551,Z3294⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3620,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1139,Z5301,Z1139,Z1139⟩,⟨(R u101 Z1901 101),(R (R Z6992 u6 6) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2699 u120 120)⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,⟨(R Z1358 u89 89),(R (R Z5499 u56 56) u120 120),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2161,(R Z7419 u85 85),Z2161,Z2161⟩,(R u57 Z2950 57)⟩,⟨⟨Z734,(R (R Z4573 u56 56) u120 120),Z734,Z734⟩,⟨Z1532,Z5774,Z1532,Z1532⟩,⟨(R Z2376 u112 112),Z7742,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3198⟩,⟨⟨Z925,(R Z5108 u112 112),Z925,Z925⟩,⟨Z1657,(R (R Z6907 u6 6) u70 70),Z1657,Z1657⟩,Z2579,Z3337⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3666,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1182,(R Z5366 u112 112),Z1182,Z1182⟩,⟨(R u37 Z1959 37),(R (R Z7011 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2753⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),(R (R Z5594 u56 56) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),Z7464,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u77 Z766 77),(R (R Z4712 u56 56) u120 120),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1548,(R (R Z5824 u56 56) u120 120),Z1548,Z1548⟩,⟨Z2404,Z7784,Z2404,Z2404⟩,Z3225⟩,⟨⟨(R u91 Z970 91),(R Z5150 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1750,(R (R Z6940 u6 6) u70 70),Z1750,Z1750⟩,Z2597,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1030,(R (R Z5179 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1821,(R (R (R Z6961 u6 6) u70 70) u85 85),Z1821,Z1821⟩,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z408 1),Z3752,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1228,(R (R Z5412 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u57 Z2080 57),Z7070,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R Z2805 u120 120)⟩,⟨⟨(R Z612 u68 68),Z4292,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u77 Z1489 77),Z5677,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u101 Z2304 101),(R Z7568 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z827 u72 72) u112 112),(R (R Z5052 u56 56) u120 120),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u91 Z1598 91),(R (R Z5870 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2455,Z3268⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z1097,(R (R Z5254 u56 56) u120 120),Z1097,Z1097⟩,⟨(R u108 Z1861 108),(R (R Z6979 u6 6) u70 70),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2677⟩,⟨⟨Z472,Z3814,Z472,Z472⟩,⟨Z1330,(R (R Z5460 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u108 Z2144 108),Z7264,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u77 Z698 77),Z4448,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1514,(R Z5737 u112 112),Z1514,Z1514⟩,⟨Z2345,Z7656,Z2345,Z2345⟩,Z3177⟩,⟨⟨Z907,Z5089,Z907,Z907⟩,⟨Z1644,(R (R Z6893 u6 6) u70 70),Z1644,Z1644⟩,Z2560,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1146 u70 70) u85 85),(R (R Z5309 u56 56) u120 120),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1907 37),(R (R Z6997 u6 6) u70 70),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u37 Z2708 37)⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,⟨(R u27 Z1377 27),Z5507,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,Z7432,Z2170,Z2170⟩,(R u57 Z2956 57)⟩,⟨⟨(R u77 Z752 77),(R (R Z4608 u56 56) u120 120),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1536,Z5780,Z1536,Z1536⟩,⟨Z2380,Z7746,Z2380,Z2380⟩,Z3202⟩,⟨⟨Z930,Z5115,Z930,Z930⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6912 u6 6) u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2583,Z3352⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3690,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1194,Z5377,Z1194,Z1194⟩,⟨(R u37 Z1969 37),(R (R Z7015 u6 6) u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2776 u56 56)⟩,⟨⟨(R u91 Z554 91),Z3881,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),(R Z5610 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2258 108),Z7475,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3073 u44 44)⟩,⟨⟨Z777,(R (R Z4720 u56 56) u120 120),Z777,Z777⟩,⟨(R u27 Z1558 27),(R (R (R Z5839 u56 56) u112 112) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2424,Z7803,Z2424,Z2424⟩,Z3240⟩,⟨⟨(R u91 Z979 91),(R Z5158 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1761,(R (R Z6944 u6 6) u70 70),Z1761,Z1761⟩,Z2613,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u68 68),Z5185,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2651⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3756,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1248 u72 72),Z5417,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2100 121),Z7108,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2829 u56 56)⟩,⟨⟨(R u77 Z660 77),Z4348,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1502,(R Z5691 u112 112),Z1502,Z1502⟩,⟨(R u101 Z2313 101),(R Z7593 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z842 1),(R Z5066 u112 112),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1625,(R (R Z6053 u6 6) u70 70),Z1625,Z1625⟩,(R u57 Z2490 57),Z3276⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1104,Z5275,Z1104,Z1104⟩,⟨(R u37 Z1879 37),(R (R Z6983 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2687⟩,⟨⟨Z480,Z3820,Z480,Z480⟩,⟨Z1346,Z5472,Z1346,Z1346⟩,⟨Z2150,Z7278,Z2150,Z2150⟩,(R u121 Z2939 121)⟩,⟨⟨(R u77 Z704 77),Z4468,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1519,(R (R Z5749 u56 56) u120 120),Z1519,Z1519⟩,⟨Z2351,Z7688,Z2351,Z2351⟩,Z3187⟩,⟨⟨Z913,Z5093,Z913,Z913⟩,⟨Z1649,(R (R Z6898 u6 6) u70 70),Z1649,Z1649⟩,Z2567,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3644,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1158,Z5317,Z1158,Z1158⟩,⟨(R u37 Z1913 37),(R (R Z7001 u6 6) u70 70),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u37 Z2716 37)⟩,⟨⟨Z508,Z3861,Z508,Z508⟩,⟨(R u91 Z1387 91),(R Z5552 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2197 108),Z7450,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z757,(R (R (R Z4657 u56 56) u112 112) u120 120),Z757,Z757⟩,⟨Z1540,Z5787,Z1540,Z1540⟩,⟨Z2385,Z7764,Z2385,Z2385⟩,Z3206⟩,⟨⟨Z934,(R (R Z5123 u56 56) u120 120),Z934,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6916 u6 6) u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2587,Z3382⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z3706,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1198 u85 85),Z5388,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z7025 u6 6) u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2784⟩,⟨⟨Z560,(R Z4096 u112 112),Z560,Z560⟩,⟨(R u91 Z1426 91),(R (R (R Z5634 u56 56) u112 112) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2265 108),Z7481,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3077 u44 44)⟩,⟨⟨(R u8 Z791 8),Z4939,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1566 27),(R (R (R Z5849 u56 56) u112 112) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2432 u103 103) u112 112),Z7810,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3247⟩,⟨⟨Z989,Z5162,Z989,Z989⟩,⟨Z1773,(R (R Z6948 u6 6) u70 70),Z1773,Z1773⟩,Z2623,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z5190,Z1044,Z1044⟩,⟨(R u4 Z1837 4),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2661⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3776,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5433,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2117,Z7133,Z2117,Z2117⟩,Z2850⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R Z4396 u112 112),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1506,(R (R Z5704 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z7620 u85 85),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z883,Z5072,Z883,Z883⟩,⟨Z1632,(R (R Z6884 u6 6) u70 70),Z1632,Z1632⟩,(R u121 Z2529 121),(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,(R Z5292 u112 112),Z1113,Z1113⟩,⟨(R u101 Z1891 101),(R (R Z6988 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2694 u120 120)⟩,⟨⟨Z485,Z3824,Z485,Z485⟩,⟨(R Z1354 u89 89),(R (R (R Z5490 u56 56) u112 112) u120 120),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u108 Z2156 108),Z7286,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z2946⟩,⟨⟨Z713,Z4520,Z713,Z713⟩,⟨Z1527,(R (R (R Z5770 u56 56) u112 112) u120 120),Z1527,Z1527⟩,⟨Z2361,Z7696,Z2361,Z2361⟩,Z3194⟩,⟨⟨Z921,Z5099,Z921,Z921⟩,⟨Z1653,(R (R Z6903 u6 6) u70 70),Z1653,Z1653⟩,Z2573,Z3323⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3651,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1164,Z5326,Z1164,Z1164⟩,⟨(R u101 Z1936 101),(R (R Z7006 u6 6) u70 70),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u27 Z518 27),Z3868,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1394,(R (R Z5582 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u108 Z2205 108),Z7457,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u77 Z761 77),(R Z4671 u112 112),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1544,(R (R Z5803 u56 56) u120 120),Z1544,Z1544⟩,⟨Z2392,Z7772,Z2392,Z2392⟩,Z3210⟩,⟨⟨(R u27 Z945 27),(R Z5131 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1733,(R (R Z6935 u6 6) u70 70),Z1733,Z1733⟩,Z2591,Z3390⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3719,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1202,(R Z5400 u112 112),Z1202,Z1202⟩,⟨(R u8 Z2029 8),(R (R Z7029 u6 6) u70 70),(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z2797⟩,⟨⟨(R Z588 u44 44),Z4148,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1430 91),(R (R Z5659 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7488,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u108 Z3095 108)⟩,⟨⟨Z800,(R (R Z4987 u56 56) u120 120),Z800,Z800⟩,⟨(R u91 Z1584 91),(R (R Z5853 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2438,Z7817,Z2438,Z2438⟩,(R Z3258 u123 123)⟩,⟨⟨(R u4 Z1005 4),Z5171,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1801,(R (R Z6953 u6 6) u70 70),Z1801,Z1801⟩,Z2632,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1022,(R Z5176 u112 112),Z1022,Z1022⟩,⟨(R Z1817 u103 103),(R (R Z6958 u6 6) u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2642 u123 123)⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3747,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u8 Z1215 8),Z5405,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R Z7034 u6 6) u70 70),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩,(R Z2802 u120 120)⟩,⟨⟨(R u108 Z604 108),Z4264,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1470 u13 13),Z5674,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u37 Z2278 37),Z7531,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3105⟩,⟨⟨(R Z824 u72 72),(R (R Z5043 u56 56) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1592 91),(R (R Z5863 u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2449,Z7847,Z2449,Z2449⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1068,Z5206,Z1068,Z1068⟩,⟨(R u108 Z1852 108),(R (R Z6976 u6 6) u70 70),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2672 u56 56)⟩,⟨⟨Z465,Z3810,Z465,Z465⟩,⟨Z1307,Z5452,Z1307,Z1307⟩,⟨Z2136,Z7214,Z2136,Z2136⟩,(R Z2858 u103 103)⟩,⟨⟨Z687,Z4428,Z687,Z687⟩,⟨Z1511,(R (R (R Z5734 u56 56) u112 112) u120 120),Z1511,Z1511⟩,⟨Z2342,Z7648,Z2342,Z2342⟩,Z3172⟩,⟨⟨Z904,(R (R Z5084 u56 56) u120 120),Z904,Z904⟩,⟨Z1641,(R (R Z6890 u6 6) u70 70),Z1641,Z1641⟩,Z2553,Z3297⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5305,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R Z6993 u6 6) u70 70),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,Z2700⟩,⟨⟨Z498,Z3839,Z498,Z498⟩,⟨(R u27 Z1363 27),(R (R Z5503 u56 56) u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2162,Z7425,Z2162,Z2162⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z745 u13 13),(R (R Z4575 u56 56) u120 120),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1533,(R (R Z5775 u56 56) u120 120),Z1533,Z1533⟩,⟨(R Z2377 u112 112),Z7743,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3199⟩,⟨⟨Z926,Z5109,Z926,Z926⟩,⟨Z1658,(R (R Z6908 u6 6) u70 70),Z1658,Z1658⟩,Z2580,Z3339⟩⟩,⟨⟨⟨Z300,Z3668,Z300,Z300⟩,⟨Z1183,(R (R Z5369 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u37 Z1960 37),(R (R Z7012 u6 6) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2771⟩,⟨⟨(R u91 Z546 91),Z3878,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),Z5596,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2252 108),Z7466,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z768,(R (R Z4715 u56 56) u120 120),Z768,Z768⟩,⟨Z1550,Z5826,Z1550,Z1550⟩,⟨Z2406,Z7785,Z2406,Z2406⟩,Z3231⟩,⟨⟨(R u91 Z971 91),(R (R Z5153 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1755,(R (R Z6941 u6 6) u70 70),Z1755,Z1755⟩,Z2600,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1033,Z5180,Z1033,Z1033⟩,⟨(R u4 Z1822 4),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2647⟩,⟨⟨(R u1 Z415 1),Z3753,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1229,(R (R Z5413 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2086,Z7074,Z2086,Z2086⟩,Z2806⟩,⟨⟨(R u77 Z647 77),(R (R Z4300 u56 56) u120 120),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z5683 u56 56) u120 120),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2307 101),(R Z7570 u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R Z5053 u56 56) u120 120),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1606,(R (R Z5871 u56 56) u120 120),Z1606,Z1606⟩,(R Z2458 u44 44),Z3270⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1099,Z5256,Z1099,Z1099⟩,⟨(R Z1867 u68 68),(R (R Z6980 u6 6) u70 70),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2681⟩,⟨⟨Z475,Z3816,Z475,Z475⟩,⟨Z1331,Z5462,Z1331,Z1331⟩,⟨(R u108 Z2145 108),Z7266,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u77 Z700 77),(R (R Z4455 u56 56) u120 120),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1515,(R (R Z5743 u56 56) u120 120),Z1515,Z1515⟩,⟨Z2348,Z7662,Z2348,Z2348⟩,Z3178⟩,⟨⟨Z908,Z5090,Z908,Z908⟩,⟨Z1646,(R (R Z6895 u6 6) u70 70),Z1646,Z1646⟩,Z2561,(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5310,Z1148,Z1148⟩,⟨(R u37 Z1908 37),(R (R Z6998 u6 6) u70 70),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u37 Z2710 37)⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,⟨(R u91 Z1379 91),Z5530,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2181,Z7444,Z2181,Z2181⟩,(R u121 Z2973 121)⟩,⟨⟨(R u77 Z753 77),Z4620,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1537,(R (R Z5783 u56 56) u120 120),Z1537,Z1537⟩,⟨(R Z2381 u112 112),Z7756,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3203⟩,⟨⟨Z931,Z5116,Z931,Z931⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6913 u6 6) u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2584,Z3353⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3691,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1195 u85 85),(R (R Z5378 u56 56) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1970 37),(R (R Z7022 u6 6) u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2777 u56 56)⟩,⟨⟨(R u91 Z555 91),Z3890,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),(R (R Z5613 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2259 108),Z7476,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3074⟩,⟨⟨Z780,Z4728,Z780,Z780⟩,⟨(R u27 Z1559 27),(R Z5841 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,Z7806,Z2427,Z2427⟩,Z3241⟩,⟨⟨(R u91 Z980 91),Z5159,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,(R (R Z6945 u6 6) u70 70),Z1762,Z1762⟩,Z2616,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u68 68),(R (R Z5187 u56 56) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1830,(R (R (R Z6967 u6 6) u70 70) u85 85),Z1830,Z1830⟩,Z2655⟩,⟨⟨(R u65 Z441 65),Z3760,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1249 u120 120),(R Z5424 u112 112),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2102 121),Z7110,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2830 u56 56)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z4355 u56 56) u120 120),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1503,Z5696,Z1503,Z1503⟩,⟨(R u101 Z2316 101),(R Z7595 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z859 65),Z5067,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1627,(R (R Z6055 u6 6) u70 70),Z1627,Z1627⟩,(R u121 Z2516 121),Z3277⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,(R Z5278 u112 112),Z1106,Z1106⟩,⟨(R u37 Z1885 37),(R (R Z6984 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2688⟩,⟨⟨Z481,Z3821,Z481,Z481⟩,⟨Z1347,(R Z5474 u112 112),Z1347,Z1347⟩,⟨Z2152,Z7279,Z2152,Z2152⟩,(R u121 Z2940 121)⟩,⟨⟨(R u77 Z707 77),Z4480,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1520,Z5752,Z1520,Z1520⟩,⟨Z2353,Z7691,Z2353,Z2353⟩,Z3188⟩,⟨⟨Z914,Z5094,Z914,Z914⟩,⟨Z1650,(R (R Z6899 u6 6) u70 70),Z1650,Z1650⟩,Z2568,Z3317⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3645,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,⟨Z1161,(R Z5320 u112 112),Z1161,Z1161⟩,⟨(R u101 Z1932 101),(R (R Z7003 u6 6) u70 70),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u37 Z2720 37)⟩,⟨⟨Z509,Z3862,Z509,Z509⟩,⟨(R u91 Z1388 91),Z5557,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2198 108),Z7451,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z758,(R (R (R Z4659 u56 56) u112 112) u120 120),Z758,Z758⟩,⟨Z1541,(R Z5796 u112 112),Z1541,Z1541⟩,⟨Z2386,Z7765,Z2386,Z2386⟩,Z3207⟩,⟨⟨Z935,Z5127,Z935,Z935⟩,⟨Z1712,(R (R Z6932 u6 6) u70 70),Z1712,Z1712⟩,Z2588,Z3384⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z3713,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1199,(R Z5390 u112 112),Z1199,Z1199⟩,⟨(R u37 Z1974 37),(R (R Z7026 u6 6) u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2786⟩,⟨⟨Z565,(R (R Z4108 u56 56) u120 120),Z565,Z565⟩,⟨(R u91 Z1427 91),(R Z5637 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2269 108),Z7482,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3089⟩,⟨⟨(R u8 Z792 8),(R (R Z4948 u56 56) u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1570 27),(R Z5850 u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2433 u103 103) u112 112),Z7811,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3251⟩,⟨⟨(R u4 Z1001 4),Z5163,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1787,(R (R Z6949 u6 6) u70 70),Z1787,Z1787⟩,Z2626,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,Z5191,Z1063,Z1063⟩,⟨(R u108 Z1846 108),(R (R Z6971 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2662⟩,⟨⟨Z459,Z3780,Z459,Z459⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5439 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2122,Z7135,Z2122,Z2122⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R (R Z4407 u56 56) u120 120),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1507,Z5705,Z1507,Z1507⟩,⟨Z2329,(R Z7629 u85 85),Z2329,Z2329⟩,Z3155⟩,⟨⟨Z894,Z5079,Z894,Z894⟩,⟨Z1634,(R (R Z6886 u6 6) u70 70),Z1634,Z1634⟩,(R u121 Z2532 121),(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1132,(R (R (R Z5294 u56 56) u112 112) u120 120),Z1132,Z1132⟩,⟨(R u101 Z1892 101),(R (R Z6989 u6 6) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2695 u120 120)⟩,⟨⟨Z488,Z3825,Z488,Z488⟩,⟨(R Z1355 u89 89),(R Z5491 u112 112),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2157 108),Z7292,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z716,(R (R Z4539 u56 56) u120 120),Z716,Z716⟩,⟨Z1528,(R Z5771 u112 112),Z1528,Z1528⟩,⟨Z2373,Z7701,Z2373,Z2373⟩,Z3195⟩,⟨⟨Z922,Z5100,Z922,Z922⟩,⟨Z1654,(R (R (R Z6904 u6 6) u70 70) u85 85),Z1654,Z1654⟩,Z2574,Z3325⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3661,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1173,Z5354,Z1173,Z1173⟩,⟨(R u101 Z1937 101),(R (R Z7007 u6 6) u70 70),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u27 Z528 27),Z3873,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1395 27),(R (R Z5583 u56 56) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2207,Z7460,Z2207,Z2207⟩,(R u121 Z2981 121)⟩,⟨⟨(R u77 Z763 77),(R Z4672 u112 112),(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1545,Z5805,Z1545,Z1545⟩,⟨Z2395,Z7774,Z2395,Z2395⟩,Z3211⟩,⟨⟨(R u27 Z954 27),(R (R Z5134 u56 56) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1734,(R (R Z6936 u6 6) u70 70),Z1734,Z1734⟩,Z2592,Z3403⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3742,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u8 Z1204 8),(R Z5401 u112 112),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2032 u56 56),(R (R Z7030 u6 6) u70 70),(R Z2032 u56 56),(R Z2032 u56 56)⟩,Z2798⟩,⟨⟨Z592,(R (R Z4176 u56 56) u120 120),Z592,Z592⟩,⟨Z1446,Z5661,Z1446,Z1446⟩,⟨(R u108 Z2273 108),(R Z7493 u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3096⟩,⟨⟨Z804,(R Z5005 u112 112),Z804,Z804⟩,⟨(R u91 Z1585 91),Z5854,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2439,Z7834,Z2439,Z2439⟩,(R Z3259 u123 123)⟩,⟨⟨(R u4 Z1008 4),(R Z5172 u112 112),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R Z1812 u103 103),(R (R Z6954 u6 6) u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2633,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31883 ok31883)
