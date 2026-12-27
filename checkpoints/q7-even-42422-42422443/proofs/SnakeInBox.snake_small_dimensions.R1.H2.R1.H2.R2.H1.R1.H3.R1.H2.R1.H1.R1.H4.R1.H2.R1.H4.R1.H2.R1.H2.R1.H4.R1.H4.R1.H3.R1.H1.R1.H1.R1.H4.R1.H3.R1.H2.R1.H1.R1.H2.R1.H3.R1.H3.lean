import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s34607 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 7895909108658213191704) (lf 12416589993) (lf 12416589993)) (node (lf 1794253) (lf 78073915924494) (lf 1794253) (lf 1794253)) (node (lf 140203907735727) (lf 882793493264105504) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812127763) (lf 107214867136570) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 8264925057125391384604) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868629) (lf 96765614153776) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 990899676335702084) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384602653) (lf 878307492130979886) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416524441) (lf 9150395795362336374814) (lf 12416524441) (lf 12416524441)) (node (lf 17114603727) (lf 8117288045344570212364) (lf 17114603727) (lf 17114603727)) (lf 70926889394241)) (node (node (lf 106113677893785) (lf 1135030264486920288) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 8412724213885960978504) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 8707655914397899292686) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3359079) (lf 10134610055) (lf 10134610055)) (node (lf 1941645) (lf 8486258962213521129496) (lf 1941645) (lf 1941645)) (node (lf 1695823) (lf 792721503333777440) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 792723702961012772) (lf 1007715) (lf 1007715))) (node (node (lf 1243039680132513816) (lf 900827138058944536) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 417811) (lf 9150395794262824747036) (lf 417811) (lf 417811)) (node (lf 16711753881) (lf 135802840023108) (lf 16711753881) (lf 16711753881)) (lf 16980599019)) (node (node (lf 846764701413228684) (lf 1116999922052169780) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026781) (lf 9150395800859894513704) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010214945) (lf 8781442889593360089100) (lf 70925010214945) (lf 70925010214945)) (lf 3326217)) (node (node (lf 6644080675) (lf 1144052856904466556) (lf 6644080675) (lf 6644080675)) (node (lf 96718788228421268288241696) (lf 1144052859924365436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16174882985) (lf 6493974574551758274586) (lf 16174882985) (lf 16174882985)) (lf 3391803))) (node (node (node (lf 147336437276682) (lf 3359091) (lf 147336437276682) (lf 147336437276682)) (node (lf 61026184060943) (lf 8265042148516679974936) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107603027) (lf 98417297195044) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 8707854084876131860516) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 900827138327379996) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 8265042150715703230492) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 12013535312) (lf 14832853147) (lf 14832853147)) (lf 68726792364093)) (node (node (lf 10805829783) (lf 1035935129564659776) (lf 10805829783) (lf 10805829783)) (node (lf 139101174472891) (lf 6862999539014284247086) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 76974404534284) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 125906229436579) (lf 1134992877669023772) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 846775145632071692) (lf 1613893) (lf 1613893)) (node (lf 15906726115) (lf 792718205402873882) (lf 15906726115) (lf 15906726115)) (lf 3178821))) (node (node (node (lf 927837190414786694) (lf 3416479) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131403384938639) (lf 8486213928416270598172) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879364) (lf 882802291974373424) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549845) (lf 1071953475720052784) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 1116999920575774750) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 9371972895929856196636) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 8117206980551277395980) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2089087)) (node (node (lf 53330676293663) (lf 1026937276360065108) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 8265042163909842763828) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 7231844330904412749838) (lf 16443613413) (lf 16443613413)) (lf 3244321)) (node (node (lf 15503581351) (lf 1135012668878323776) (lf 15503581351) (lf 15503581351)) (node (lf 179227241136200) (lf 76974404853772) (lf 179227241136200) (lf 179227241136200)) (node (lf 139104396091621) (lf 7231862355198526914592) (lf 139104396091621) (lf 139104396091621)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 1335429) (lf 1335429)) (node (lf 1925307) (lf 9150287705672744402968) (lf 1925307) (lf 1925307)) (node (lf 1925327) (lf 806241100657721370) (lf 1925327) (lf 1925327)) (node (lf 140203773255855) (lf 882793496485330976) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161240211) (lf 123158389719136) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 9150368772665060474908) (lf 12953460881) (lf 12953460881)) (node (lf 15101255833) (lf 882808889044140092) (lf 15101255833) (lf 15101255833)) (node (lf 16712114361) (lf 8707854102468317904964) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569869) (lf 1116999921649516590) (lf 51131384569869) (lf 51131384569869)) (node (lf 67624059232283) (lf 8486511167091189219358) (lf 67624059232283) (lf 67624059232283)) (node (lf 17114521759) (lf 6493992581253686394892) (lf 17114521759) (lf 17114521759)) (lf 3162371)) (node (node (lf 123708011454621) (lf 1117018065000661092) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356260913) (lf 9372081006510169096264) (lf 35738356260913) (lf 35738356260913)) (node (lf 16712081639) (lf 846754800640425998) (lf 16712081639) (lf 16712081639)) (lf 3375413))) (node (node (node (lf 17717067800) (lf 3506535) (lf 17717067800) (lf 17717067800)) (node (lf 12685025421) (lf 7896017195049270280216) (lf 12685025421) (lf 12685025421)) (node (lf 909391) (lf 98417028759584) (lf 909391) (lf 909391)) (node (lf 111830139851395718072385586) (lf 8707709969688055742500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080563219) (lf 1035935126880305176) (lf 2080563219) (lf 2080563219)) (node (lf 1466515) (lf 7822257242551085383708) (lf 1466515) (lf 1466515)) (node (lf 1117010369560772760) (lf 120952453726259) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114816731)) (node (node (lf 990895282853224588) (lf 900827140340645946) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570860061) (lf 9150422822457658785832) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976316379168) (lf 8117414146134136815628) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3260685)) (node (node (lf 15235063971) (lf 711654512695427100) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171361) (lf 720652909616037900) (lf 106115557171361) (lf 106115557171361)) (node (lf 1080990369708572840) (lf 6493992588950267789338) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3178813))) (node (node (node (lf 918820095555379332) (lf 3506547) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11142328850567594819598) (lf 8486511163792654336024) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698586323) (lf 1112510065246175268) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 846773492338098224) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673615379) (lf 1026927927893983260) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515671) (lf 8265096193911231774748) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 120954869743667) (lf 14698569883) (lf 14698569883)) (lf 139105067180221)) (node (node (lf 87421577519247) (lf 1144021520621748288) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021021) (lf 8486511175887282241582) (lf 139100906021021) (lf 139100906021021)) (node (lf 64328745918501) (lf 8781713105571002810380) (lf 64328745918501) (lf 64328745918501)) (lf 3195163)) (node (node (lf 125906229436549) (lf 864783497096069160) (lf 125906229436549) (lf 125906229436549)) (node (lf 178127595274309) (lf 98415686582284) (lf 178127595274309) (lf 178127595274309)) (node (lf 16846282987) (lf 8707709964190497603610) (lf 16846282987) (lf 16846282987)) (lf 3293509))) (node (node (node (lf 97316511015053) (lf 3383707) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416622121) (lf 6641584557038233780252) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804037) (lf 96765009854512) (lf 14832804037) (lf 14832804037)) (node (lf 16443416757) (lf 990888683635441712) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521691) (lf 878304193193394216) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543129) (lf 1135039057962696732) (lf 4362543129) (lf 4362543129)) (node (lf 123709890928797) (lf 5903651734897633214476) (lf 123709890928797) (lf 123709890928797)) (lf 17114816751)) (node (node (lf 10625756950164884652056) (lf 1135023667417153620) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 9298276004821570879540) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 720654014295048206) (lf 16443547813) (lf 16443547813)) (lf 3457315)) (node (node (lf 3288670247) (lf 1144024266179592264) (lf 3288670247) (lf 3288670247)) (node (lf 598085) (lf 806234502782550030) (lf 598085) (lf 598085)) (node (lf 16980484325) (lf 8781388857392947822624) (lf 16980484325) (lf 16980484325)) (lf 3293521)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 1548465) (lf 7379409281792660979736) (lf 1548465) (lf 1548465)) (node (lf 1053962173398220994) (lf 98416626106394) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9372026984762365821102) (lf 87969520812064) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704687635) (lf 136352529252472) (lf 5704687635) (lf 5704687635)) (node (lf 132504104607913) (lf 7084360458003596869660) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950549) (lf 103362079621180) (lf 16711950549) (lf 16711950549)) (node (lf 8523849851) (lf 1071964472044535876) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682651) (lf 878307492533633076) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819341499) (lf 9298194927933650157598) (lf 12819341499) (lf 12819341499)) (node (lf 1144037465285902494) (lf 8707601870102859120652) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3260675)) (node (node (lf 123708011454609) (lf 1117019164512288870) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738222010417) (lf 1135039062526099552) (lf 35738222010417) (lf 35738222010417)) (node (lf 16711999657) (lf 8707745986390446866446) (lf 16711999657) (lf 16711999657)) (lf 3522869))) (node (node (node (lf 145140367032344) (lf 3195245) (lf 145140367032344) (lf 145140367032344)) (node (lf 15906349221) (lf 7379535382582227583000) (lf 15906349221) (lf 15906349221)) (node (lf 1695887) (lf 1062947929088426016) (lf 1695887) (lf 1695887)) (node (lf 2007219) (lf 8117450188125295378468) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1144021517937393688) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 8486340029205837201436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869907) (lf 129749620490291) (lf 6241869907) (lf 6241869907)) (lf 2072701)) (node (node (lf 17044242358287) (lf 1116999922454822970) (lf 17044242358287) (lf 17044242358287)) (node (lf 11658630518499585720348) (lf 9371846801737359360040) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101304993) (lf 882782498147827724) (lf 15101304993) (lf 15101304993)) (lf 3211535)) (node (node (lf 29139809902627) (lf 837755302262030364) (lf 29139809902627) (lf 29139809902627)) (node (lf 869299194305118384) (lf 738667308125552652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925227) (lf 8117306067439661121562) (lf 1925227) (lf 1925227)) (lf 3309885))) (node (node (node (lf 1216014783430647818) (lf 3408249) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 16040468655) (lf 9298194924635115274264) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1071955128611618852) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 846773495559323696) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590957989897477251082) (lf 1135014318951071772) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 8412724189696705167388) (lf 1466519) (lf 1466519)) (node (lf 68725987057755) (lf 130853897240686) (lf 68725987057755) (lf 68725987057755)) (lf 139104664395965)) (node (node (lf 10671546511) (lf 1026930679290298440) (lf 10671546511) (lf 10671546511)) (node (lf 12953559197) (lf 7822257255745224917044) (lf 12953559197) (lf 12953559197)) (node (lf 13134568224772871192612) (lf 6051225688587089690638) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3326235)) (node (node (lf 3154452519) (lf 864790094165835828) (lf 3154452519) (lf 3154452519)) (node (lf 7822338331541218279556) (lf 990890333708189708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 8707745992987516633114) (lf 1941613) (lf 1941613)) (lf 3227975))) (node (node (node (lf 96766755192972) (lf 3309953) (lf 96766755192972) (lf 96766755192972)) (node (lf 167130062790696) (lf 8412471988117571960860) (lf 167130062790696) (lf 167130062790696)) (node (lf 1098999269653364932) (lf 990888683031461936) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974951) (lf 8117450201319434911804) (lf 974951) (lf 974951))) (node (node (lf 33537051025421) (lf 963877533915988008) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639513) (lf 6641584558137745408030) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344076) (lf 693631313797922828) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841401)) (node (node (lf 88521357631633) (lf 131955758227542) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228243487) (lf 9150593969139103825978) (lf 4228243487) (lf 4228243487)) (node (lf 134705543946405) (lf 8117306060842591354894) (lf 134705543946405) (lf 134705543946405)) (lf 3227941)) (node (node (lf 3825606697) (lf 1135030261064368224) (lf 3825606697) (lf 3825606697)) (node (lf 745551) (lf 1112485874513608718) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 792721500716531744) (lf 69826438291503) (lf 69826438291503)) (lf 3391829)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351821) (lf 9297870665461944008728) (lf 1351821) (lf 1351821)) (node (lf 15906611405) (lf 738678307805233184) (lf 15906611405) (lf 15906611405)) (node (lf 16175194289) (lf 792723699739787300) (lf 16175194289) (lf 16175194289))) (node (node (lf 5704687645) (lf 878294296514854936) (lf 5704687645) (lf 5704687645)) (node (lf 1466419) (lf 8264952078723155656732) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 1112510066856788028) (lf 16711852185) (lf 16711852185)) (node (lf 8523833403) (lf 1071986461069115472) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914654638221) (lf 1008913530995081268) (lf 103914654638221) (lf 103914654638221)) (node (lf 16845856923) (lf 6862999535715749363752) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 7231916387398939181068) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 8265006124671624773776) (lf 138554572824700) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862534705) (lf 9372063007504822370404) (lf 70922862534705) (lf 70922862534705)) (node (lf 16711983305) (lf 1071934784022380558) (lf 16711983305) (lf 16711983305)) (lf 3473719))) (node (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8412553050711841521688) (lf 1433647) (lf 1433647)) (node (lf 184723389923400) (lf 846775147242684452) (lf 184723389923400) (lf 184723389923400)) (node (lf 2056371) (lf 990882084149657636) (lf 2056371) (lf 2056371))) (node (node (lf 2214797335) (lf 878300893853155356) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 7379562406379015110684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255135771) (lf 130853897093200) (lf 8255135771) (lf 8255135771)) (lf 70926889492573)) (node (node (lf 10551816850382935736334) (lf 954870336271843392) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11658900736126696718364) (lf 9150620980841263448104) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6913024035) (lf 882782501369053196) (lf 6913024035) (lf 6913024035)) (lf 3326223)) (node (node (lf 1315079681179164706) (lf 1008892088102420508) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 869298094524989600) (lf 792710503654096908) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7449960547) (lf 792718202181648410) (lf 7449960547) (lf 7449960547)) (lf 3408193))) (node (node (node (lf 113810124972175) (lf 3539321) (lf 113810124972175) (lf 113810124972175)) (node (lf 11745419407) (lf 6862900449926877265948) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045637) (lf 846773494955343920) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114405) (lf 8781532981377116962864) (lf 16712114405) (lf 16712114405))) (node (node (lf 981871590655615122) (lf 878307491057238046) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023591) (lf 9298167905236374257692) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 6493893502061884063756) (lf 68725987057693) (lf 68725987057693)) (lf 1139548161054572732)) (node (node (lf 18144022470681) (lf 1135017070347386952) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980091061) (lf 1080966177230372916) (lf 16980091061) (lf 16980091061)) (node (lf 15369789637) (lf 8707556835206096961550) (lf 15369789637) (lf 15369789637)) (lf 3490079)) (node (node (lf 6912598055) (lf 1135006071808557108) (lf 6912598055) (lf 6912598055)) (node (lf 6912860233) (lf 1071933684510515212) (lf 6912860233) (lf 6912860233)) (node (lf 200119438647402) (lf 84670985928730) (lf 200119438647402) (lf 200119438647402)) (lf 3195211))) (node (node (node (lf 1204243) (lf 107212988088350) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 9297915703657241051164) (lf 16174686383) (lf 16174686383)) (node (lf 1761491) (lf 1071953475719815216) (lf 1761491) (lf 1761491)) (node (lf 2023655) (lf 1062952873400860732) (lf 2023655) (lf 2023655))) (node (node (lf 4093911069) (lf 131954482937896) (lf 4093911069) (lf 4093911069)) (node (lf 16711622837) (lf 6862999530218191224862) (lf 16711622837) (lf 16711622837)) (node (lf 9298154428528259072156) (lf 6493974566855176880140) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023808577)) (node (node (lf 106113677910161) (lf 1026943873429831776) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 1135039060378615872) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 6936768483318561112078) (lf 7449927719) (lf 7449927719)) (lf 3408169)) (node (node (lf 11879653543) (lf 6862891440528599253016) (lf 11879653543) (lf 11879653543)) (node (lf 745483) (lf 98415820800014) (lf 745483) (lf 745483)) (node (lf 140203907735787) (lf 792721503937757216) (lf 140203907735787) (lf 140203907735787)) (lf 3408215))))) (node (node (node (node (node (lf 141839281831946) (lf 3178845) (lf 141839281831946) (lf 141839281831946)) (node (lf 828759099802173604) (lf 8264843990133075312664) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925325) (lf 806232304564568090) (lf 1925325) (lf 1925325)) (node (lf 140203773485287) (lf 8117450185926272122912) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5570224147) (lf 107215269789760) (lf 5570224147) (lf 5570224147)) (node (lf 12953460905) (lf 8412499009715336232988) (lf 12953460905) (lf 12953460905)) (node (lf 14430150809) (lf 135801498239024) (lf 14430150809) (lf 14430150809)) (node (lf 1693419988264583224) (lf 1062957271447371844) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 4093878285) (lf 900827139535339566) (lf 4093878285) (lf 4093878285)) (node (lf 16711622825) (lf 9297969747952281223198) (lf 16711622825) (lf 16711622825)) (node (lf 17114603679) (lf 8707583855704349605900) (lf 17114603679) (lf 17114603679)) (lf 70926620958785)) (node (node (lf 123705863938201) (lf 1144037463741677664) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325167) (lf 1080987069293789256) (lf 17114325167) (lf 17114325167)) (node (lf 16175128805) (lf 8781442890692871716878) (lf 16175128805) (lf 16175128805)) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3408231) (lf 11208351879) (lf 11208351879)) (node (lf 12685025445) (lf 9150341748868272947224) (lf 12685025445) (lf 12685025445)) (node (lf 663631) (lf 1112485875721568288) (lf 663631) (lf 663631)) (node (lf 1007699) (lf 7231970443788607258660) (lf 1007699) (lf 1007699))) (node (node (lf 1677910035) (lf 954870333587488792) (lf 1677910035) (lf 1677910035)) (node (lf 1482931) (lf 9297969746852769595420) (lf 1482931) (lf 1482931)) (node (lf 1117015867253227720) (lf 990899682174271556) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980599003)) (node (node (lf 990879889489084556) (lf 1135014320561684532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311931) (lf 9297969753449839362088) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585320401323032608) (lf 792710508821479436) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3178765)) (node (node (lf 10699552943005363372067) (lf 702645114417414168) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 96718788228421268019740704) (lf 98415686901772) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16711753897) (lf 7231844337501482516506) (lf 16711753897) (lf 16711753897)) (lf 3440955))) (node (node (node (lf 10537279629) (lf 3391859) (lf 10537279629) (lf 10537279629)) (node (lf 61026049777679) (lf 9371846792941266337816) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107619411) (lf 90167940087844) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 8781641061171104284708) (lf 8389599349) (lf 8389599349))) (node (node (lf 101165808427158) (lf 954870333855924252) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515699) (lf 1080973872201269276) (lf 1515699) (lf 1515699)) (node (lf 1794259) (lf 8590909520) (lf 1794259) (lf 1794259)) (lf 114852675792889672658288700)) (node (node (lf 105014166282383) (lf 131954483134528) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 8486313017503677579310) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520133) (lf 8707854071681992327180) (lf 59930162520133) (lf 59930162520133)) (lf 3293461)) (node (node (lf 12148088997) (lf 1144000076923781148) (lf 12148088997) (lf 12148088997)) (node (lf 55531042054213) (lf 882803942651101196) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846266603) (lf 7231970438291049119770) (lf 16846266603) (lf 16846266603)) (lf 3195205))) (node (node (node (lf 927837191354318991) (lf 3473789) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131404458745999) (lf 9150296715071022415900) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804051) (lf 1112496871911751728) (lf 14832804051) (lf 14832804051)) (node (lf 16980549813) (lf 96765613834288) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214830107) (lf 1135014319085289502) (lf 2214830107) (lf 2214830107)) (node (lf 3825639465) (lf 9150620974244193681436) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 8707502790911056789516) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 115457138711704186634747966)) (node (node (lf 53328528777241) (lf 1035944475614822484) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 1080973873811882036) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 720654011073822734) (lf 15906676933) (lf 15906676933)) (lf 3277089)) (node (node (lf 8486285992611741450374) (lf 1144019868133081152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 179227241136206) (lf 135799082319884) (lf 179227241136206) (lf 179227241136206)) (node (lf 16175177957) (lf 738678305187987488) (lf 16175177957) (lf 16175177957)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3342685) (lf 1597573) (lf 1597573)) (node (lf 15772115119) (lf 9297861658262689251352) (lf 15772115119) (lf 15772115119)) (node (lf 1794243) (lf 1112485875318915098) (lf 1794243) (lf 1794243)) (node (lf 9372026984762366017742) (lf 990879885126402080) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 945853788618670227) (lf 125357412974692) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16174817457) (lf 9297942725255005323292) (lf 16174817457) (lf 16174817457)) (node (lf 14430052505) (lf 1112496872717058108) (lf 14430052505) (lf 14430052505)) (node (lf 16712114361) (lf 990899678751719492) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736280076) (lf 1135014320159031342) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11585104751533025091634) (lf 9150593953745941037086) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17114456223) (lf 7231862344203410636812) (lf 17114456223) (lf 17114456223)) (lf 3195139)) (node (node (lf 106113677861009) (lf 1135032463510175844) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356260897) (lf 9150621006130030886998) (lf 35738356260897) (lf 35738356260897)) (node (lf 16175128777) (lf 8707709957593427836942) (lf 16175128777) (lf 16175128777)) (lf 3391797))) (node (node (node (lf 17717329944) (lf 3539303) (lf 17717329944) (lf 17717329944)) (node (lf 15906349233) (lf 8412526029114077249560) (lf 15906349233) (lf 15906349233)) (node (lf 647183) (lf 87968916832288) (lf 647183) (lf 647183)) (node (lf 2023669) (lf 8781496945983028166692) (lf 2023669) (lf 2023669))) (node (node (lf 5838725143) (lf 131954482806808) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 7896044218846057807900) (lf 1482805) (lf 1482805)) (node (lf 1117015867253129368) (lf 120958292295760) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17114816699)) (node (node (lf 1302559) (lf 954870335869190202) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 1080969474959999016) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843421) (lf 8707709956493916209164) (lf 1843421) (lf 1843421)) (lf 3293453)) (node (node (lf 1368227) (lf 756690508969213980) (lf 1368227) (lf 1368227)) (node (lf 106115557105825) (lf 806232303625043980) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117019166727536808) (lf 6936714446720102334490) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3195197))) (node (node (node (lf 1171471) (lf 3539315) (lf 1171471) (lf 1171471)) (node (lf 11879702695) (lf 9150593950447406153752) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1062947929356861476) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 8117414165925346115632) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738740763) (lf 1035935127148740636) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023609) (lf 8412670146501176623132) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 120958292590684) (lf 16846119067) (lf 16846119067)) (lf 139105067049149)) (node (node (lf 10671579287) (lf 954873085252239432) (lf 10671579287) (lf 10671579287)) (node (lf 12953559221) (lf 8486529190285791756334) (lf 12953559221) (lf 12953559221)) (node (lf 59930162274341) (lf 1062926486464200716) (lf 59930162274341) (lf 59930162274341)) (lf 3244315)) (node (node (lf 8412526037914533249156) (lf 1134999474738790440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 76973800554508) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958123) (lf 8781496940485470027802) (lf 1958123) (lf 1958123)) (lf 3342661))) (node (node (node (lf 97317584773263) (lf 3441023) (lf 97317584773263) (lf 97317584773263)) (node (lf 1369129474381430824) (lf 6862945485923151052828) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16443482325) (lf 135801497845808) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040562678857908) (lf 1062946277673500720) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1946378253) (lf 878307491728326696) (lf 1946378253) (lf 1946378253)) (node (lf 8120705081) (lf 9298275991627431346204) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 6051225687487578062860) (lf 139103322218653) (lf 139103322218653)) (lf 17114816703)) (node (node (lf 10625756967207516225564) (lf 1144030866671910996) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 8265006138411358617658) (lf 4228341807) (lf 4228341807)) (node (lf 15369543845) (lf 6493992582353198022670) (lf 15369543845) (lf 15369543845)) (lf 3522851)) (node (node (lf 31339370061861) (lf 1008922874427998292) (lf 31339370061861) (lf 31339370061861)) (node (lf 663625) (lf 1112479277443743758) (lf 663625) (lf 663625)) (node (lf 9298240007368016167116) (lf 738678308409212960) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1450125) (lf 8264852997332330070040) (lf 1450125) (lf 1450125)) (node (lf 14832738501) (lf 135800021450778) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762097385646) (lf 8707854082677108604960) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3557007385) (lf 138551552508028) (lf 3557007385) (lf 3557007385)) (node (lf 132503030800529) (lf 7379508363183486566428) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101239449) (lf 135802303152188) (lf 15101239449) (lf 15101239449)) (node (lf 8389615707) (lf 1062970465587003472) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186381) (lf 900827139937992756) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107355) (lf 6641611585233067819048) (lf 12685107355) (lf 12685107355)) (node (lf 1144037465285836958) (lf 8781388846397831544844) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3326211)) (node (node (lf 7084274890716363292816) (lf 1135033563021803622) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221944865) (lf 1144046261780856928) (lf 35738221944865) (lf 35738221944865)) (node (lf 16712081637) (lf 882783600880680974) (lf 16712081637) (lf 16712081637)) (lf 3359031))) (node (node (node (lf 106507) (lf 3244397) (lf 106507) (lf 106507)) (node (lf 15906152589) (lf 7822257240352062128152) (lf 15906152589) (lf 15906152589)) (node (lf 16040714383) (lf 1071955128343183392) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 8707745998485074772004) (lf 2056439) (lf 2056439))) (node (node (lf 7895918115861830975622) (lf 878288799225069596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 9150422815860589019164) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255152219) (lf 129754385449040) (lf 8255152219) (lf 8255152219)) (lf 70926889607277)) (node (node (lf 34636696870927) (lf 1135014320964337722) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658900736126696767540) (lf 8486511172588747358248) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6913040483) (lf 8117450174931155845132) (lf 6913040483) (lf 6913040483)) (lf 3244303)) (node (node (lf 55528088969251) (lf 864776900026302492) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194305118368) (lf 806234502648332300) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449976939) (lf 8707601877799440515098) (lf 7449976939) (lf 7449976939)) (lf 3326269))) (node (node (node (lf 87420906365063) (lf 3424633) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524477583) (lf 6198817663272125448220) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 98417297588260) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564533) (lf 882802289357127728) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590957988797898440714) (lf 1144021518205829148) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 8486511165991677591580) (lf 1564839) (lf 1564839)) (node (lf 68725718605909) (lf 5682236762817187397644) (lf 68725718605909) (lf 68725718605909)) (lf 139104127525053)) (node (node (lf 12819095695) (lf 1035937878545055816) (lf 12819095695) (lf 12819095695)) (node (lf 16980123837) (lf 8264979113515059462196) (lf 16980123837) (lf 16980123837)) (node (lf 13134604253569890156580) (lf 6493947546356924235790) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490077)) (node (node (lf 6912548903) (lf 900818891184865332) (lf 6912548903) (lf 6912548903)) (node (lf 8412634141899923931268) (lf 1112510063635562508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792478821) (lf 990876586591518746) (lf 68726792478821) (lf 68726792478821)) (lf 3293511))) (node (node (node (lf 792721505079378060) (lf 107215269134347) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879702697) (lf 8486258964412544385052) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 1112510066051481648) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 8707746011679214305340) (lf 974935) (lf 974935))) (node (node (lf 51129237069837) (lf 1008913530189774888) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526453) (lf 6862945487022662680606) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 8117261023746805940236) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841377)) (node (node (lf 106113677910173) (lf 1117010368419266646) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 9150611983537613340730) (lf 8523341855) (lf 8523341855)) (node (lf 9003074083391570215076) (lf 8707601871202370748430) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861)) (node (node (lf 10920724719606218145828) (lf 139654084034686) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876623) (lf 846754799298174990) (lf 876623) (lf 876623)) (node (lf 13503584176538450182222) (lf 8117360113933724549152) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3490133)))) (node (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (node (lf 1941669) (lf 6641584554839210524696) (lf 1941669) (lf 1941669)) (node (lf 14832738445) (lf 1112479278651703328) (lf 14832738445) (lf 14832738445)) (node (lf 16175177905) (lf 8117360116132747804708) (lf 16175177905) (lf 16175177905))) (node (node (lf 1243022086335823890) (lf 878300893584719896) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 434227) (lf 8412526031313100505116) (lf 434227) (lf 434227)) (node (lf 16711950537) (lf 1062952878165819452) (lf 16711950537) (lf 16711950537)) (node (lf 8255266875) (lf 129750962896976) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682637) (lf 1026927929504596020) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029082) (lf 7084360464600666636328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313297) (lf 792710505600253964) (lf 70925010313297) (lf 70925010313297)) (lf 3211529)) (node (node (lf 8265006124671624741008) (lf 139654084452478) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 70922862469153) (lf 9372081021903331885156) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711983273) (lf 78073916162062) (lf 16711983273) (lf 16711983273)) (lf 3506487))) (node (node (node (lf 147336437276682) (lf 3285391) (lf 147336437276682) (lf 147336437276682)) (node (lf 26941189316623) (lf 8486340027006813945880) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580942) (lf 882803944261713956) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859795) (lf 1062939679261327396) (lf 1859795) (lf 1859795))) (node (node (lf 270361) (lf 837755296490422283) (lf 270361) (lf 270361)) (node (lf 1098981675520925874) (lf 8265006121918684200988) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1810651) (lf 130849870561360) (lf 1810651) (lf 1810651)) (lf 70926889492541)) (node (node (lf 88521357615247) (lf 963877535526600768) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 1117024660258488360) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 990868890010124300) (lf 15504023779) (lf 15504023779)) (lf 3178773)) (node (node (lf 1315106069458231330) (lf 1026906486611935260) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1614019) (lf 806241099718197260) (lf 1614019) (lf 1614019)) (node (lf 8255299691) (lf 8117360110635189665818) (lf 8255299691) (lf 8255299691)) (lf 3440961))) (node (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819226767) (lf 7084261378811794538524) (lf 12819226767) (lf 12819226767)) (node (lf 6241820741) (lf 1112492473865175088) (lf 6241820741) (lf 6241820741)) (node (lf 16712114389) (lf 882802292578353200) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983952629915) (lf 954870333990141982) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023575) (lf 9371954881531346681884) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 6936615359831718608908) (lf 68725718556701) (lf 68725718556701)) (lf 1139548160517701820)) (node (node (lf 53328528793629) (lf 1144024269602144328) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905971869) (lf 9150422829054728552500) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789605) (lf 6051252710184853962766) (lf 15369789605) (lf 15369789605)) (lf 3522847)) (node (node (lf 11745435815) (lf 864793392700719162) (lf 11745435815) (lf 11745435815)) (node (lf 6912925769) (lf 1071955127001006092) (lf 6912925769) (lf 6912925769)) (node (lf 1639378441399517284) (lf 8707854079378573721626) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244363))) (node (node (node (lf 188435) (lf 107213659177000) (lf 188435) (lf 188435)) (node (lf 106114751783081) (lf 6862972507520915324956) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761431) (lf 1071955129416925232) (lf 1761431) (lf 1761431)) (node (lf 2023639) (lf 1071960072789819452) (lf 2023639) (lf 2023639))) (node (node (lf 6241394717) (lf 1116999921246863400) (lf 6241394717) (lf 6241394717)) (node (lf 12953526441) (lf 8264952079822667284510) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976408625308) (lf 6936696424625011425292) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023611969)) (node (node (lf 123705863954577) (lf 1035951072684589152) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 1144046259633373248) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219110) (lf 7231916388498450808846) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457321)) (node (node (lf 101716705222821) (lf 7084252369413516525592) (lf 101716705222821) (lf 101716705222821)) (node (lf 1486246157188972554) (lf 78073312182286) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203907735783) (lf 7231970441589584003104) (lf 140203907735783) (lf 140203907735783)) (lf 3424599))))) (node (node (node (node (node (lf 1106053) (lf 3195229) (lf 1106053) (lf 1106053)) (node (lf 1532079) (lf 8412417942723020161048) (lf 1532079) (lf 1532079)) (node (lf 1695939) (lf 806234503587856410) (lf 1695939) (lf 1695939)) (node (lf 140203773485231) (lf 8707745996286051516448) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570256915) (lf 109964250185800) (lf 5570256915) (lf 5570256915)) (node (lf 11879653521) (lf 8486285986010308657180) (lf 11879653521) (lf 11879653521)) (node (lf 15101255881) (lf 882808885621522483) (lf 15101255881) (lf 15101255881)) (node (lf 1693423836756623416) (lf 1071964470836330564) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 6241361933) (lf 1008913530592428078) (lf 6241361933) (lf 6241361933)) (node (lf 9150449853405299277976) (lf 1080969474288910366) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 17114554583) (lf 8781370831999322030092) (lf 17114554583) (lf 17114554583)) (lf 14167680482238421467200)) (node (node (lf 106113677893777) (lf 1035953271707844708) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325151) (lf 9371972920119112007752) (lf 17114325151) (lf 17114325151)) (node (lf 16711999717) (lf 792711608333107214) (lf 16711999717) (lf 16711999717)) (lf 3309873))) (node (node (node (lf 91269532598407) (lf 3424615) (lf 91269532598407) (lf 91269532598407)) (node (lf 11879620749) (lf 6862972505321892069400) (lf 11879620749) (lf 11879620749)) (node (lf 7449747535) (lf 846775146974248992) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 846766895268331556) (lf 1007667) (lf 1007667))) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 7084387479601361141788) (lf 1532083) (lf 1532083)) (node (lf 1008923978503880856) (lf 1062957276212330564) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980598971)) (node (node (lf 990895282853224602) (lf 1144021519816441908) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064504349) (lf 7084387486198430908456) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337444088905760) (lf 7231970430594467725324) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3195149)) (node (node (lf 11208532131) (lf 810731505474502680) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 98418102820912) (lf 106115691421857) (lf 106115691421857)) (node (lf 1117024664420122824) (lf 720660608143589402) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3506491))) (node (node (node (lf 13758505101) (lf 3424627) (lf 13758505101) (lf 13758505101)) (node (lf 61027123585039) (lf 7896161310237346398232) (lf 61027123585039) (lf 61027123585039)) (node (lf 6107586579) (lf 135800692539428) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 8781713118765142343716) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 963877533110681628) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 9298059818845317169180) (lf 1564857) (lf 1564857)) (node (lf 2056411) (lf 16576938064) (lf 2056411) (lf 2056411)) (lf 114852565098911132447113276)) (node (node (lf 10805829775) (lf 1116999922857476160) (lf 10805829775) (lf 10805829775)) (node (lf 12685107357) (lf 8412553062806469427246) (lf 12685107357) (lf 12685107357)) (node (lf 59930162520101) (lf 8781641047976964751372) (lf 59930162520101) (lf 59930162520101)) (lf 3326229)) (node (node (lf 15369314469) (lf 810740301567524904) (lf 15369314469) (lf 15369314469)) (node (lf 178126521434181) (lf 1112496869495832588) (lf 178126521434181) (lf 178126521434181)) (node (lf 1941739) (lf 846761397710192666) (lf 1941739) (lf 1941739)) (lf 3227973))) (node (node (node (lf 927837191354310790) (lf 3539325) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8781505959783715618958) (lf 9297870667660967264284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 96762392371248) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 8707854091473201627184) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888236557) (lf 1144021518340046878) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 9298194926834138529820) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 8781289767206029213708) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 14093889002893577470014)) (node (node (lf 53330676293657) (lf 131955624009812) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 9371846808334429126708) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 8707583856803861233678) (lf 15906676901) (lf 15906676901)) (lf 3326241)) (node (node (lf 1384489) (lf 131954818285640) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 806232303759261710) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 8117306070738196004896) (lf 16980517101) (lf 16980517101)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 128655344124066) (lf 6198817661073102192664) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925315) (lf 882803943590625306) (lf 1925315) (lf 1925315)) (node (lf 9372026984762366017710) (lf 1062937480238071840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3556974611) (lf 126456924602470) (lf 3556974611) (lf 3556974611)) (node (lf 16174686353) (lf 9371729701549977747484) (lf 16174686353) (lf 16174686353)) (node (lf 16711868569) (lf 103359462211635) (lf 16711868569) (lf 16711868569)) (node (lf 2039993) (lf 8781713136357328388164) (lf 2039993) (lf 2039993))) (node (node (lf 88521223397517) (lf 1144021519413788718) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178124558541550665754) (lf 8486529181489698734110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465285902542) (lf 738667310071709708) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3227907)) (node (node (lf 123705863905425) (lf 1144039662764933220) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862583857) (lf 9150612004428334268512) (lf 70922862583857) (lf 70922862583857)) (node (lf 16175128745) (lf 882783597659455502) (lf 16175128745) (lf 16175128745)) (lf 3473717))) (node (node (node (lf 17717329960) (lf 3441003) (lf 17717329960) (lf 17717329960)) (node (lf 15906250893) (lf 8486313005409049673752) (lf 15906250893) (lf 15906250893)) (node (lf 7449731087) (lf 135800424103968) (lf 7449731087) (lf 7449731087)) (node (lf 2056437) (lf 846766898489557028) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 1116999920173121560) (lf 10671562903) (lf 10671562903)) (node (lf 3825639461) (lf 8264979100320919928860) (lf 3825639461) (lf 3825639461)) (node (lf 1117015867118911640) (lf 120954265763920) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16846119099)) (node (node (lf 18144022454287) (lf 1008913531397734458) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311901) (lf 9298023796645367906344) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 8781496932788888633356) (lf 15101304993) (lf 15101304993)) (lf 3326221)) (node (node (lf 1859747) (lf 783712106733486108) (lf 1859747) (lf 1859747)) (node (lf 106115288670369) (lf 720652914179440652) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117024664419893416) (lf 7231862351899992031258) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3244349))) (node (node (node (lf 1215997190170861578) (lf 3252619) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12819243183) (lf 8486529178191163850776) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 1112518861339328548) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 8707709976285125509168) (lf 8389566549) (lf 8389566549))) (node (node (lf 85231410240267290920763402) (lf 131954482839580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564851) (lf 9150539909450900865052) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1071986465699643500) (lf 1810525) (lf 1810525)) (lf 139104664527069)) (node (node (lf 10671579279) (lf 963880284506996808) (lf 10671579279) (lf 10671579279)) (node (lf 106115557138589) (lf 9298194936729743179822) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604257418382426180) (lf 1071933685718958092) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3277083)) (node (node (lf 1368103) (lf 810743600102408238) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 135799081926668) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925347) (lf 882790194729222170) (lf 1925347) (lf 1925347)) (lf 3162439))) (node (node (node (lf 97317584773261) (lf 3473791) (lf 97317584773261) (lf 97317584773261)) (node (lf 167129056133160) (lf 7084306414808068325404) (lf 167129056133160) (lf 167129056133160)) (node (lf 16443416773) (lf 990888681219186736) (lf 16443416773) (lf 16443416773)) (node (lf 991351) (lf 1071953476928258096) (lf 991351) (lf 991351))) (node (node (lf 4093878299) (lf 900827139132686376) (lf 4093878299) (lf 4093878299)) (node (lf 3825541145) (lf 9372062967922403770396) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 6936669403027247153164) (lf 139103053717661) (lf 139103053717661)) (lf 17114718399)) (node (node (lf 10625756967207516209176) (lf 1008923977362178134) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 9150485882748046737466) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079493) (lf 7231862345302922264590) (lf 134706081079493) (lf 134706081079493)) (lf 3178789)) (node (node (lf 3288670245) (lf 1135023663994601556) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 792711603165724686) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 6936768493214165762080) (lf 1957999) (lf 1957999)) (lf 3195219)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 1941681) (lf 8412426949922274918424) (lf 1941681) (lf 1941681)) (node (lf 15906480325) (lf 738678303241830432) (lf 15906480325) (lf 15906480325)) (node (lf 9372022478413690945710) (lf 1062937481580478496) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704491033) (lf 139651064135806) (lf 5704491033) (lf 5704491033)) (node (lf 132504104607889) (lf 7822230220953321111580) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711852233) (lf 990895278289027123) (lf 16711852233) (lf 16711852233)) (node (lf 8389615675) (lf 1071977664975962192) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 954870335466537012) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 6862972514117985091624) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144037465017401502) (lf 738667313292935180) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3547567)) (node (node (lf 8264866511433774596240) (lf 1144040762276560998) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862567473) (lf 9150621013826612281444) (lf 70922862567473) (lf 70922862567473)) (node (lf 16175112393) (lf 990869989521752078) (lf 16175112393) (lf 16175112393)) (lf 3408183))) (node (node (node (lf 122891) (lf 3260781) (lf 122891) (lf 122891)) (node (lf 15906349197) (lf 7896044216647034552344) (lf 15906349197) (lf 15906349197)) (node (lf 1513262256791076936) (lf 806241101328810020) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056419) (lf 8781532974780047196196) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 878294296783290396) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 9297996768450533867548) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869851) (lf 129750358917200) (lf 6241869851) (lf 6241869851)) (lf 68727732019293)) (node (node (lf 10551816850933027127318) (lf 1144021520219095098) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 11658900736126696767516) (lf 1080987067146305576) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6778806307) (lf 8707745985290935238668) (lf 6778806307) (lf 6778806307)) (lf 3260687)) (node (node (lf 55528894275619) (lf 900805697045331996) (lf 55528894275619) (lf 55528894275619)) (node (lf 869299194305052832) (lf 738667312688955404) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315742819) (lf 8781388854094412939290) (lf 7315742819) (lf 7315742819)) (lf 3350935))) (node (node (node (lf 113809185431687) (lf 3449251) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015240155279) (lf 6420178592157042720796) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241820755) (lf 846773490995847216) (lf 6241820755) (lf 6241820755)) (node (lf 7852433461) (lf 8117450194722365145136) (lf 7852433461) (lf 7852433461))) (node (node (lf 120409073901723) (lf 878294296917508126) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 1080987066340999196) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 5903597691702104670220) (lf 68725987057749) (lf 68725987057749)) (lf 1139548161054703836)) (node (node (lf 7010483411371519295630) (lf 131954818703432) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472861) (lf 8412553066105004310580) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604257418382180388) (lf 6936669404126758780942) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3408159)) (node (node (lf 3154436131) (lf 1008905282241953844) (lf 3154436131) (lf 3154436131)) (node (lf 8412670170696942895236) (lf 1062947927746248716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1639378441399517284) (lf 1062934181703188506) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342663))) (node (node (node (lf 96767761850510) (lf 107212585435160) (lf 96767761850510) (lf 96767761850510)) (node (lf 12953460911) (lf 1080956280014962716) (lf 12953460911) (lf 12953460911)) (node (lf 5839151127) (lf 1062947930162167856) (lf 5839151127) (lf 5839151127)) (node (lf 2040055) (lf 882808889648119868) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569883) (lf 1026927928699289640) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622761) (lf 8486258965512056012830) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344028) (lf 693631317019148300) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841345)) (node (node (lf 88521357598865) (lf 1135024766928781398) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575611) (lf 1080987068756918336) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 8781388847497343172622) (lf 1892455) (lf 1892455)) (lf 3326245)) (node (node (lf 97318121824421) (lf 6198808653873847435288) (lf 97318121824421) (lf 97318121824421)) (node (lf 647179) (lf 882803942785318926) (lf 647179) (lf 647179)) (node (lf 13503516619794991923246) (lf 8707655924293503942688) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539285)))) (node (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 1548429) (lf 6862945483724127797272) (lf 1548429) (lf 1548429)) (node (lf 15906480269) (lf 792721498770374688) (lf 15906480269) (lf 15906480269)) (node (lf 132507124990128) (lf 8707655926492527198244) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1243039678521868306) (lf 878304192119652376) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 483379) (lf 8486313007608072929308) (lf 483379) (lf 483379)) (node (lf 15101141145) (lf 1071960077420576828) (lf 15101141145) (lf 15101141145)) (node (lf 8255135803) (lf 130850474541136) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719763613) (lf 1035935128759353396) (lf 121508719763613) (lf 121508719763613)) (node (lf 1548349) (lf 8486313014205142695976) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 8117360102938608271372) (lf 53332555735073) (lf 53332555735073)) (lf 3227913)) (node (node (lf 8265006124671490523280) (lf 1135043458626453624) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96716463925156082222497824) (lf 1135043461646352504) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16712081609) (lf 8707854072781503954958) (lf 16712081609) (lf 16712081609)) (lf 3522871))) (node (node (node (lf 17985282058) (lf 3309935) (lf 17985282058) (lf 17985282058)) (node (lf 34637904994319) (lf 9150422813661565763608) (lf 34637904994319) (lf 34637904994319)) (node (lf 184724396580936) (lf 1112496871106445348) (lf 184724396580936) (lf 184724396580936)) (node (lf 1859763) (lf 1071946878650286116) (lf 1859763) (lf 1859763))) (node (node (lf 466969) (lf 878304192388087836) (lf 466969) (lf 466969)) (node (lf 1098979476296319140) (lf 1080969474154692636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853203) (lf 135805658841168) (lf 14832853203) (lf 14832853203)) (lf 70926889361469)) (node (node (lf 10805829787) (lf 1008913531800387648) (lf 10805829787) (lf 10805829787)) (node (lf 12953559227) (lf 1135039058768003112) (lf 12953559227) (lf 12953559227)) (node (lf 15772459235) (lf 1062926485121794060) (lf 15772459235) (lf 15772459235)) (lf 3195157)) (node (node (lf 1315106070263537698) (lf 131951865495580) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1728707) (lf 792710508217499660) (lf 1728707) (lf 1728707)) (node (lf 13355992209000642732130) (lf 8707655920994969059354) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3522881))) (node (node (node (lf 783713206245908614) (lf 3219847) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040583343) (lf 8264852999531353325596) (lf 16040583343) (lf 16040583343)) (node (lf 7852499029) (lf 882802288551682096) (lf 7852499029) (lf 7852499029)) (node (lf 16712114357) (lf 990888681219424304) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983818403986) (lf 1008913529518686238) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361316282518) (lf 8486529180390187106332) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 7231763265011608305676) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9335178535360133824700)) (node (node (lf 35736342749209) (lf 963886881576763476) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980091037) (lf 9297996781644673400884) (lf 16980091037) (lf 16980091037)) (node (lf 130307497681093) (lf 6493974567954688507918) (lf 130307497681093) (lf 130307497681093)) (lf 3178785)) (node (node (lf 11745419427) (lf 1135009370343440442) (lf 11745419427) (lf 11745419427)) (node (lf 179226167328840) (lf 76974404296716) (lf 179226167328840) (lf 179226167328840)) (node (lf 200119438647396) (lf 6493992592248802672672) (lf 200119438647396) (lf 200119438647396)) (lf 3260747))) (node (node (node (lf 221203) (lf 107214061830190) (lf 221203) (lf 221203)) (node (lf 132503030849705) (lf 7822203199355556839452) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255893) (lf 96765613596720) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 103362683600956) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 1135014319756378152) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 8412526032412612132894) (lf 12953526425) (lf 12953526425)) (node (lf 17114603739) (lf 7231844329804901122060) (lf 17114603739) (lf 17114603739)) (lf 70926889590881)) (node (node (lf 123708011454623) (lf 131956429316192) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 9371900862525073948744) (lf 12819325087) (lf 12819325087)) (node (lf 16040911075) (lf 792711605111881742) (lf 16040911075) (lf 16040911075)) (lf 3522857)) (node (node (lf 11879653541) (lf 7379400274593406222360) (lf 11879653541) (lf 11879653541)) (node (lf 1695949) (lf 135799216144398) (lf 1695949) (lf 1695949)) (node (lf 132507192058031) (lf 846764696245076000) (lf 132507192058031) (lf 132507192058031)) (lf 3473751))))) (node (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 1925295) (lf 8486204919017992585240) (lf 1925295) (lf 1925295)) (node (lf 1794255) (lf 792718200235491354) (lf 1794255) (lf 1794255)) (node (lf 140203773452463) (lf 8781532972581023940640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 116561319952468) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 1080959578549895196) (lf 16174686377) (lf 16174686377)) (node (lf 16711950551) (lf 882808893070671932) (lf 16711950551) (lf 16711950551)) (node (lf 2040053) (lf 107760730112068) (lf 2040053) (lf 2040053))) (node (node (lf 6241624093) (lf 131954482987054) (lf 6241624093) (lf 6241624093)) (node (lf 1531963) (lf 9371846796239801221150) (lf 1531963) (lf 1531963)) (node (lf 17114554527) (lf 720652914783420428) (lf 17114554527) (lf 17114554527)) (lf 14167680482238421270592)) (node (node (lf 123705863938193) (lf 131956697751652) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 1144046260170244168) (lf 1581121) (lf 1581121)) (node (lf 15504023721) (lf 7231970431693979353102) (lf 15504023721) (lf 15504023721)) (lf 3326257))) (node (node (node (lf 4899282969) (lf 3457383) (lf 4899282969) (lf 4899282969)) (node (lf 15906250917) (lf 6862999526919656341528) (lf 15906250917) (lf 15906250917)) (node (lf 5436465167) (lf 882803943993278496) (lf 5436465167) (lf 5436465167)) (node (lf 811091) (lf 8117414159328276348964) (lf 811091) (lf 811091))) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 7379535384781250838556) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227672) (lf 107764153057348) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816747)) (node (node (lf 990895282651873420) (lf 878307492936286266) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860085) (lf 1080966176425066536) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337444088807456) (lf 846753701128798220) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3244301)) (node (node (lf 1351843) (lf 1008889889079164952) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 806222408020246540) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664420122792) (lf 8117288053041151606810) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3522875))) (node (node (node (lf 13758603405) (lf 3473779) (lf 13758603405) (lf 13758603405)) (node (lf 11142328850567662002214) (lf 8412679151501408124952) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12470404365078758055954) (lf 990890335318802468) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8121131093) (lf 7231970450385677025328) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 1008913529384468508) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 9371846795140289593372) (lf 1515687) (lf 1515687)) (node (lf 1794203) (lf 1062970470351863900) (lf 1794203) (lf 1794203)) (lf 139105067180253)) (node (node (lf 12819112095) (lf 1135014321366990912) (lf 12819112095) (lf 12819112095)) (node (lf 16980091067) (lf 9150422825756193669166) (lf 16980091067) (lf 16980091067)) (node (lf 64328745918533) (lf 990868892426141708) (lf 64328745918533) (lf 64328745918533)) (lf 3162395)) (node (node (lf 15369412773) (lf 837761899331797032) (lf 15369412773) (lf 15369412773)) (node (lf 178127595176005) (lf 76971183071244) (lf 178127595176005) (lf 178127595176005)) (node (lf 16040943843) (lf 8117414153830718210074) (lf 16040943843) (lf 16040943843)) (lf 3260741))) (node (node (node (lf 88520417992845) (lf 3359103) (lf 88520417992845) (lf 88520417992845)) (node (lf 1450033) (lf 6420223628153316507676) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 98418102501424) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547829) (lf 8781641067768174051376) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 878300894658461736) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543145) (lf 1117024659453181980) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 639588121490604044) (lf 139103322218709) (lf 139103322218709)) (lf 14093884496544902529086)) (node (node (lf 10625612834976808796184) (lf 1117009268907638868) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592287) (lf 9150620987438333214772) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 8781370833098833657870) (lf 16443547845) (lf 16443547845)) (lf 3391779)) (node (node (lf 2751782949) (lf 1135017066924834888) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1112477078420455438) (lf 5436416069) (lf 5436416069)) (node (lf 16175177933) (lf 8707601881097975398432) (lf 16175177933) (lf 16175177933)) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 1450149) (lf 6862900447727854010392) (lf 1450149) (lf 1450149)) (node (lf 1925339) (lf 1112496870435356698) (lf 1925339) (lf 1925339)) (node (lf 8855513644349823500462) (lf 1071944679627030560) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704458259) (lf 16107724944) (lf 5704458259) (lf 5704458259)) (node (lf 106114751733905) (lf 6862999529118679597084) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101239497) (lf 103366106153020) (lf 15101239497) (lf 15101239497)) (node (lf 2056315) (lf 1062957272789778500) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638235) (lf 878304193998700596) (lf 103914654638235) (lf 103914654638235)) (node (lf 11585104751532957909018) (lf 9150620975343705309214) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008926177661403294) (lf 8117306059743079727116) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3252619)) (node (node (lf 123708011454617) (lf 131956831969382) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862583841) (lf 1117024664016584800) (lf 70922862583841) (lf 70922862583841)) (node (lf 16711999689) (lf 8117450176030667472910) (lf 16711999689) (lf 16711999689)) (lf 3506485))) (node (node (node (lf 145140367032344) (lf 3178861) (lf 145140367032344) (lf 145140367032344)) (node (lf 12684927117) (lf 9297969744653746339864) (lf 12684927117) (lf 12684927117)) (node (lf 1958095) (lf 990890335050367008) (lf 1958095) (lf 1958095)) (node (lf 2007267) (lf 882795692287361060) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 1135014318682636312) (lf 14429659287) (lf 14429659287)) (node (lf 4094074917) (lf 8412553052910864777244) (lf 4094074917) (lf 4094074917)) (node (lf 1794139) (lf 135804450734160) (lf 1794139) (lf 1794139)) (lf 9372081034554964132026)) (node (node (lf 18144022421519) (lf 131954483085370) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 1080973873006575656) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843361) (lf 846753704350023692) (lf 1843361) (lf 1843361)) (lf 3162383)) (node (node (lf 1351717) (lf 810733704497758236) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 1112477078286237708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1117024664285675688) (lf 738675006653104154) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3277117))) (node (node (node (lf 1216014782356905994) (lf 3375481) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 11879702671) (lf 9150620972045170425880) (lf 11879702671) (lf 11879702671)) (node (lf 8043744303020015894674) (lf 1071946878650048548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 8781496952580097933360) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590831888008332066826) (lf 1116999920441557020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 9298113862040845713436) (lf 1466535) (lf 1466535)) (node (lf 53332555817045) (lf 129754385612908) (lf 53332555817045) (lf 53332555817045)) (lf 139104664527037)) (node (node (lf 12819095707) (lf 1008916280780783688) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472885) (lf 7379535397975390371892) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418382426148) (lf 5903651735997144842254) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293467)) (node (node (lf 2751782947) (lf 864786795630952494) (lf 2751782947) (lf 2751782947)) (node (lf 8412670172896167502018) (lf 990868890009886732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056427) (lf 8117450182627737239578) (lf 2056427) (lf 2056427)) (lf 3211591))) (node (node (node (lf 87970662170764) (lf 3211649) (lf 87970662170764) (lf 87970662170764)) (node (lf 167130062790702) (lf 8264898035527627112476) (lf 167130062790702) (lf 167130062790702)) (node (lf 134705007206597) (lf 990890336124108848) (lf 134705007206597) (lf 134705007206597)) (node (lf 1040503) (lf 882808886426894396) (lf 1040503) (lf 1040503))) (node (node (lf 6241361947) (lf 954870334661230632) (lf 6241361947) (lf 6241361947)) (node (lf 8120639529) (lf 9372080982320913285148) (lf 8120639529) (lf 8120639529)) (node (lf 139103053652125) (lf 7231817308207136849932) (lf 139103053652125) (lf 139103053652125)) (lf 1148555360443678910)) (node (node (lf 88521357631641) (lf 1026938375871692886) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 9371846811632964010042) (lf 8523341883) (lf 8523341883)) (node (lf 130307497435301) (lf 738668409583337486) (lf 130307497435301) (lf 130307497435301)) (lf 3195173)) (node (node (lf 3825541157) (lf 131956428898400) (lf 3825541157) (lf 3825541157)) (node (lf 1646789) (lf 806241099852414990) (lf 1646789) (lf 1646789)) (node (lf 61030076833839) (lf 7231916398394055458848) (lf 61030076833839) (lf 61030076833839)) (lf 3375445)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 1548453) (lf 9150296712871999160344) (lf 1548453) (lf 1548453)) (node (lf 13758931085) (lf 806234503990509600) (lf 13758931085) (lf 13758931085)) (node (lf 16175194349) (lf 7231916400593078714404) (lf 16175194349) (lf 16175194349))) (node (node (lf 5704687641) (lf 878287699444989976) (lf 5704687641) (lf 5704687641)) (node (lf 8855301943827497287824) (lf 7896017197248293535772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14295834777) (lf 990895284127760444) (lf 14295834777) (lf 14295834777)) (node (lf 8523833435) (lf 120954869743696) (lf 8523833435) (lf 8523833435))) (node (node (lf 121508719730843) (lf 963877534721294388) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325083) (lf 8264925063722461151272) (lf 12819325083) (lf 12819325083)) (node (lf 1144034166482518174) (lf 6936768482219049484300) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3383707)) (node (node (lf 8265006124671624773784) (lf 136355549569144) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 9298276031209849946212) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175112361) (lf 1062927584633421838) (lf 16175112361) (lf 16175112361)) (lf 3424567))) (node (node (node (lf 221195) (lf 3309933) (lf 221195) (lf 221195)) (node (lf 1062952877964951692) (lf 8264979098121896673304) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1513262256791076936) (lf 1112485875990003748) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056403) (lf 882795695508586532) (lf 2056403) (lf 2056403))) (node (node (lf 204823) (lf 878297595318222876) (lf 204823) (lf 204823)) (node (lf 846777897163571364) (lf 9371783744745506291740) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107586587) (lf 135805524607056) (lf 6107586587) (lf 6107586587)) (lf 70926889558125)) (node (node (lf 10551816850933027094542) (lf 900827140743299136) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 11658900734477227950108) (lf 9298185926231953539112) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7181492323) (lf 8781532961585907662860) (lf 7181492323) (lf 7181492323)) (lf 3293455)) (node (node (lf 55528894308389) (lf 954848892573876252) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194036617376) (lf 1112479277309526028) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8255283307) (lf 7231916395095520575514) (lf 8255283307) (lf 8255283307)) (lf 3375425))) (node (node (node (lf 96217938927759) (lf 3473785) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 6641539521041959993372) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 846775148047990832) (lf 5704933445) (lf 5704933445)) (node (lf 16980582645) (lf 8707746005082144538672) (lf 16980582645) (lf 16980582645))) (node (node (lf 837756402579759250) (lf 878300893987373086) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 9150593952646429409308) (lf 2023615) (lf 2023615)) (node (lf 53332555767837) (lf 6051171644292049518604) (lf 53332555767837) (lf 53332555767837)) (lf 1139548161054703804)) (node (node (lf 1318945) (lf 1117002671837872200) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 8486340042399976734772) (lf 12685058205) (lf 12685058205)) (node (lf 15906676963) (lf 693632413309550606) (lf 15906676963) (lf 15906676963)) (lf 3440927)) (node (node (lf 6912532515) (lf 131953476108340) (lf 6912532515) (lf 6912532515)) (node (lf 8412670172895966150788) (lf 1112518859728715788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 200118431989860) (lf 1071941381092147226) (lf 200118431989860) (lf 200118431989860)) (lf 3162443))) (node (node (node (lf 96767761850508) (lf 107212853870620) (lf 96767761850508) (lf 96767761850508)) (node (lf 11879702673) (lf 9150341751067296202780) (lf 11879702673) (lf 11879702673)) (node (lf 1540295949585891350) (lf 1112518862144634928) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2089207) (lf 990895278289190972) (lf 2089207) (lf 2089207))) (node (node (lf 2214830093) (lf 1035935127954047016) (lf 2214830093) (lf 2214830093)) (node (lf 12416622745) (lf 1080956280149180446) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811278492) (lf 6051252709085342334988) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023808609)) (node (node (lf 106113677910169) (lf 1144031966183538774) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 1117024661869101120) (lf 12953575599) (lf 12953575599)) (node (lf 7449927779) (lf 738668412804562958) (lf 7449927779) (lf 7449927779)) (lf 3375401)) (node (node (lf 11342766245) (lf 6641530511643681980440) (lf 11342766245) (lf 11342766245)) (node (lf 876635) (lf 78070694699022) (lf 876635) (lf 876635)) (node (lf 13503584176538449985582) (lf 8781442900588476366880) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359063)))) (node (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 1941693) (lf 8264898033328603856920) (lf 1941693) (lf 1941693)) (node (lf 1062970472097415308) (lf 806241101060374560) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 958563) (lf 8781442902787499622436) (lf 958563) (lf 958563))) (node (node (lf 1243039680132513810) (lf 878307490654584856) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 417827) (lf 1080962877084827676) (lf 417827) (lf 417827)) (node (lf 16711950489) (lf 107764152664132) (lf 16711950489) (lf 16711950489)) (lf 17114833147)) (node (node (lf 121508719730829) (lf 131954483036212) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026805) (lf 1080962877890134056) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313249) (lf 8707655913298387664908) (lf 70925010313249) (lf 70925010313249)) (lf 3260681)) (node (node (lf 1335331) (lf 1144050657881211000) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 1144050660901109880) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16712081577) (lf 6051252716781923729434) (lf 16712081577) (lf 16712081577)) (lf 3359035))) (node (node (node (lf 147336437276682) (lf 3482023) (lf 147336437276682) (lf 147336437276682)) (node (lf 61027123601455) (lf 9297996766251510611992) (lf 61027123601455) (lf 61027123601455)) (node (lf 5839167571) (lf 90165322604580) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 90168544067620) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 878307490923020316) (lf 10805780631) (lf 10805780631)) (node (lf 1098981675319574692) (lf 9298023790048298139676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846135515) (lf 8590590003) (lf 16846135515) (lf 16846135515)) (lf 68727329366109)) (node (node (lf 88521357582479) (lf 1026927930309902400) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187741) (lf 1144046258022760488) (lf 106115557187741) (lf 106115557187741)) (node (lf 8634112179769926238370) (lf 1071933684510752780) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227925)) (node (node (lf 1315106070263562277) (lf 1116978479159509020) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 1859779) (lf 1112485874379390988) (lf 1859779) (lf 1859779)) (node (lf 16040960235) (lf 8781442897289941483546) (lf 16040960235) (lf 16040960235)) (lf 3547567))) (node (node (node (lf 927828394321764486) (lf 3391869) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16040452239) (lf 8412426952121298173980) (lf 16040452239) (lf 16040452239)) (node (lf 7852433477) (lf 882803945067020336) (lf 7852433477) (lf 7852433477)) (node (lf 16980549861) (lf 1062946276331094064) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952621714) (lf 131954482855966) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 9150611967044938924060) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 639588118269378572) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1139544861982818492)) (node (node (lf 53328528793625) (lf 1008922877850550356) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697948) (lf 8265006135112823734324) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 125909316706469) (lf 6936696425724523053070) (lf 125909316706469) (lf 125909316706469)) (lf 3211553)) (node (node (lf 11745419399) (lf 131954281414720) (lf 11745419399) (lf 11745419399)) (node (lf 179227241070664) (lf 98415686975500) (lf 179227241070664) (lf 179227241070664)) (node (lf 139104127639781) (lf 6936714450018637217824) (lf 139104127639781) (lf 139104127639781)) (lf 3293515))) (node (node (node (lf 679955) (lf 107214464483380) (lf 679955) (lf 679955)) (node (lf 106114751783057) (lf 7895990175650529263644) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150857) (lf 98418102894640) (lf 14430150857) (lf 14430150857)) (node (lf 1693423836756623476) (lf 8707854098070271393852) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 51129505521677) (lf 1144021519011135528) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711688377) (lf 8486313008707584557086) (lf 16711688377) (lf 16711688377)) (node (lf 17114603735) (lf 720652911562194956) (lf 17114603735) (lf 17114603735)) (lf 70926889590849)) (node (node (lf 88521223381137) (lf 1117015865977405536) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325179) (lf 9371909869724328706120) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 8117360104038119899150) (lf 16040911015) (lf 16040911015)) (lf 3440943)) (node (node (lf 12416524453) (lf 7822122132363240767512) (lf 12416524453) (lf 12416524453)) (node (lf 1679555) (lf 1062947927880466446) (lf 1679555) (lf 1679555)) (node (lf 140203907735759) (lf 8707709967489032486944) (lf 140203907735759) (lf 140203907735759)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p34607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c392880d10b621743c287470ebe09bc13880cf01a2059c0e8836b01020bb4124c2c11dda0922820d0190c7d40fe12f8fd09fa703e41c9826f047210847e98334960b2c140ad903d80862af281dcfb119e2039c79e50398a82175a0f1c0bb07d2078a81bc8050fc940d6418885d0fc940ce11c826ea06308dc12f85cb034e08347df8611029a3a9a817c413202140b638d873d90ba1cf2815c0b5033540a616a83aea0230eec80884f0a04f11bc233900ea04b0fd427b84f101c2114479b50238e521d8c0b6501188de119c8085021813e1cfe426873ea03f214c408501d8e8e216c3e047fb90aa1fea80dc1a7039540661df85cd0821405e2e785cd0c7d1d7605d8f3d02ce1d1c42d875ca02b097c7ea501389763d4a3b2c7b50ec94046208900f8b92171c31f500d841a003c032500b8806072c155833120130c1c1065007801e0832802c23900ca05340905003827a3eba800c0bb1fff01f404d4ffd89763c642894ffb898a17242084eb79d6e20c27fcc01508213fde26380da9feb06b41064ff38dda144a7f8c8b302f222fa7f7c4111fdb0efc31f4feb816a00a27e6cfcd0bb13fa605d80289fcf04347f380488f5721743d54f7f87ea3dfa7f3c40101b13f961c3826e9fc7103c1064fe1898e037a7efc83b0f5d3f763da872c9e7b0fd41f88f3c9fb702d40154fd988d213ca7d8c3f51f611d8e41d87629faf1e0c1374fcd87ea0fc47e64f898b963e24106480590ba20127eac5cb0c213f4e1838fd18b96083400b84109f9f003c7da4fcd905e216c3a38f3c9f97019c7e4c25f00c53f1e0338fab000a017a7e2c0111f87172c2084fc18976144a7dfc07700c53ef6296841b023612ec28984f309ee1ba47ddc6610dad3ede1dd8417003a3eda7dcc0ab0fed3ede2b583d29f6b0cd41838fb38b9608327d8c0fd007d3ebe26380d89f5b010c4f04fab8836019c7d4c11b00913e9e2898b751f4b3d6c30e4fa39ede1fa27d0c3f31f093e7e33d86770a2d3e7620083fd1f3719ec33b850c9f33054c1c180649f2f04740ce4f9580d63e4e12b80609f2300f4391885b0e8e03ac79e4f8f828a3dd2344c6890c7d3e361f7868d095a0f342d24f8b81ca3d9c03e8f388e9b20ec3a64f89834e08da775c1a7056b0ad40e540a981a2034c0548eeb026d3e1e0d3820c9f0b3de401e4f838d8204247c0c5d91eff3aac01f4f7d9ebe20227bdc2a9054e00627bcceab0bb13dde0f681b89eeb097c0324f738d6217627b8c25f00c13dbe40687849edb04ec06c4f6b828a143a7b4c7eb101610dc1f884de9db3106476c4f67806603dc01d4f65827e050c16e4f6383a63a7a7b0c0411d56175a7afc80d106d145600f83d48a23145420385109ebb1024207850e9eb717fc2fc84109eb30d1c35286d69eaf0a8c17b82ba9eab1cbc42d87189ea714b427b47e18fc20fea7a8cf3b0fc93d3e01e84371e9b1cb43da87ea9e970dec1d84f49807a1c9c0168f1d909a1c72433cf1d10cd3d1e42e8830861b0a74063830c9e8b0a74186486990d2219a7a1c2d5076d3d060c483b49e7f06141da4f3d80fa033a79acf3500793cee42e87c29e73033c75687229e6f00ec1e28f358e5a1ed43e54f338fa2213439948658ce23a7a3dec7bd0f7e21923cfc8690f3d3cc616a80c29e5f155c31f4f2d853a0db4063866d05e23c8e0528f229e57118c31f4f2986f20eda78ac66d05ca3c5278bc65f1e2d3c9e17d837b05220ec23fbc66d0c8e3aa43418f1d0fed3ad60f982c11d6a1dda792c66305793c8e09a8eeb85823bac3ab4791820e33ca38ac7150f211fc643087f09e4303bc6d14f1f85460d3c179866305751e4e16086830f263c76434884e9e37179436d485390aa214a15fc2a3057d3c6634f86d68ef71dec41f88569e2f178436b4f158d060ac4789c78b10a13c460778ce89e1f198c36c4f0d86f60eda420c7fd104f20fc41347178e2e2104314478b90c21e2a785c7170f260b02410c86910411fe63fc8ea88f6f18e416e439d8f6e0e72784c2a50cee1aac31f42b985460ae215ec2a305793c1e72b86b91ca93c1634a830b853a0c2a781c82110d21dda780c7771dff21a43fb4efd8d3e1bba0f1c3c51df602720d2c1a503c53bee3e3874190761d0236fc4c101b10ade15182b68db71b7c31686da8dbb29b458d832516490ee633086dc87470d941d182c11d6a1eda1dac3b9058a0ed2759c3fb00823acc3eb4ef996ee2e7437a8b9e9def046c77ac01d00913bce4198ef1909a1f12777c2d307613a8e00e8ea29ddb1dfc775c8550f2d3ba617d830103353b9e01e8ee584da3b8e392885d0f053b86128860e8e1f00f4393870f0f8a0f1a76fc7291dbb20ec4034edb8a960f1a224c4490c7d3b662e284109daf16fc2084ed5878e06f43e48773901a1dca769c45b09c53b46261863e9d9f09047624ecd898e1042765c6c10bb500f6019803c9d9307b4763c3e900593b1601a80509d87093c0304ec189a6176a75fc2fd076d3af623b87f98c521fe475dc86110853ae642d87cc9d6f217438d4eb590d21e4a759c85b0e453ac63918eaf90b61cba756c85b0e8d3aae41b880d0e551dc642687709d5310fc23b4ea786fe1aac18d4ea588660192751c41707a53a8633b860703c307842c04285850a010c11b41f9840207e416e4b8b8ce219cc5c54e9f8a6615ea33fc66d0cfd) (ReplayFast.packedGroup 6 0x20343c287b104de08e4032800f1fae3ed21c8c085015221bc0f1842107e61ebc35d839090df108c0f1842107ea14b425d8f9f10de32cc69e803f0e561cb440687b50f0a1ec43e5826f04e208e40f281ed00ca38ec002800f1f6a1ac48178e8307d20f1c8128541201521be21083f310de1ebe2ec8831106a217441d87830f5e09bc11c8fcf00c921be211842107ea1ac435d8d41198200fc817872b0e4a3a1c406885d07d21e143d8871b204a1c3c016826f1d9215040f282391c7e0194002800f201502a604281e3084602a41ca83910e8f3a6c2118fa11a810e4621183910d823a6a1c8c4231d2d02a61c48391072a055c215842308420fd41f8852d09763e7c74d8d41198632fc6608fa1007e1ac4191872d0e461c9481787b510b6217474387cb0e8e1c6c1f483c5005a11440f484f5015204446ec41e3884610a474c8d3f1f421aec74e4085810a108c21581e31b1237f473c842107e621bc07d8e77195a1ac42ec883110ba1e0c615814d01c63712615c41b097637f41338e7d076a0e6c2958c2a995b038425d841b0a5613da437c42303c610ac6c4886f029a37140958dfd1cfa0e6c3ae486f810a108c0f18e7910de39dc2118dfd07e60fc465685d9106a20ec40384e10a3e39f2656c423202121be2118421085636246fe84291cf6099c25d841b1cfa0ed41cd852b10dd021621181e31bfa349c07b842303c6349c73c84291cf610ac6c483f507e60fc401f872b0e46203442d88370e8e17647e9812b029a371406780d10102021465690319cee404635c8e7c9f6308dc12f8fa58b963e1a656c3f31bfa0fd401f872b101a20dc2ec86950bae192c358872510ba1d7c3c28c8d1922324c6478421097639f41cd826f04e205ac0b381d106d6146417682c1205e1e5473788610a862c16421862883c72c140f184290856108c1338421195a3a4c6cb8e991c1a04041c98fb1025605346ea90111f4a0c1c12f85cb041a08640078e3b00c207b40218045207e141c30a8611076a16345364fa587ea0fc47d25011884632b40f18fd71d253ec62118fb11d253eb67d68abe9f631084211842b1b2e10a474c8fb11c1a0e4c08083f120220cd43d987b51016138428f8e9aa023108c7ebc6bd1d3532b658281e30856108c1f983f1195a3f5c6ca86c1020240c27ebcfd70846053480880e70202374a808cfd70256108c1f983f120221764418883510ba20ec3af87830f5e201c81e84e307260ce404b8166a07b0e4c10c8e39207707b41384fd78856108c1f983f101f23f5c6ca86c12063176441a883b100e138428f8d9aa01b003406f4fd788420e4c214842307e640347eb842320231aec3608e96a01b0e4c1f98e950d821764418885d0f0609c40f682191c793f5e2ec883510761ebc7eb4cad83c610ac21183f31c16358c36085d9105e20d442d883b0e8e1ebc656812b029a369407a8f3c995b108c2148e0f0856358c0f18e0b0842041c6568fd7866a3ec61838eed84be172c8064cad884632a61ca8e10960b078c215842307ea0fcc5828cdf1b2a3e0c6cb4b05884610ac0f18b05072610a413384212062108c0f1842b160a10a41f98fb10256053465486c10bb220bc41b885b101a1d1c395903a995332b46548d3b1dda374a7d8c4230852078c7d88fd384ce108412f8fbe8eb3204c3ac4fb187ea0fcc74a8f831a7d2c161fa83f31c1a382c7c18cfe83c714ac0f1424981ce33c20f1c4290856108c133842107e60ed47d881e31b32365c6b18d9b07261aec2ec882f106a216c41d87470f5e2c1409580f9084610ac25d84291b322fe45fe841b08420cd41838f3d0492355a582c4bb0836144c582833501c213dc27986611ff92c1620d83070b963f4420886011285092608a8abf117e037427984110112198480741e39f62099c1da8423049238341c9842308523a6425d841b08420fd41f8886f025605346ea80e703c61ac45828fa5866a034475687a8960b0c1c81f41e381ce108c2148e99196e32cc20d842109e2404422881e31d0521be2898b050c0218144a18410849312ec7d88267076a0fcc124886f0bb220c441a885d10761e0c3d780f91f493e9e1f483c49f4b0e4c20d82671f4a3f4c30e4fa5a07a277a615c26720662c16289806300ca00447d38fa5160921be20d84290846108435886bb09ee13c46628e9d1982038408a84512022376474381e380fa078a124cfb104ce0ed4214842308420fcc7088e0f0d760e542ec882f106220d442d885d10761d1c3c1886f0f5e3f5c095814d1b4a108c615827104de03b41244fd78976106c28986e10e0a19f425d851304e209bc0f2823900ca00442088f5b0c062de42d3865f1ff93ec6215842307e63f5c66f8d971ac6366c35d8f791f613f5e214842b0846099c21084bb20860e4c7eb9031996232d469e8fb10e5620343c2826f04723efc095814d1dda37527ebc393085210ac21183f31fae04ac0a690310d7617644178831106a20dc42d885d107620343a387830f5e1cac7d8827104de2f2c67880e704930744214842b07ea0fc419a8339053a0b8c1b580cf01020922818cd41198632fc7768dd89faf0e4c1338429084610841f98fbf0a2608e481886bb0bb220c442e8fd6a0633a7466086012061410e1f98e0d1c2233fc35d85d9106e2034395810307ea00fa776c0e707260fd41f88fb10e56)) (q (ReplayFast.packedGroup 6 0x3ac6e2853120cd419673783e920c9419e035813b0dbe06640068087074e0eb402e825384a60b7241ec80d107941961098d270f8a152c1078e248f8b00cc1e387c5109a1c9c02050638ab2159c31f504f88260eec23483d68f87084c69387c31cf2084c693806b209d3dae21884bb0a5a3daa82ec1b10135416e219905584ae183a827c413077600cc1f78469079e0f442a080051ec216cc73d8f9388663e4a780c095005500ee724803b1def084c693403b807639bc73c8c8d19220fa441b80510e4b21743924051806a1c6c39887cf005600b4027805107ba029c1b881d11d6920de2a5870e8e4b1c9401e47cd806a1c6c398802b009e02d409581948077012c73c803b1c921dfc69387c388260384298846909e613040758dc48e5f0f740158473016a14c423484a4807700ec6bc872f0426336a397cd890e3b00cc82a403b906e0f941f7803b1c92391c82e8d170836046c82687e50fc61f9c42e885b109a1f0c3e6871d07ba11cc72383e5005614c41e280b508a2129c27984fb0d0e12fc36b403b906e0fbc01d8ef707ca00d421c87e50fc61f9c42e885b109a1f0c39787cd0e3a014402783dd07be07642988f009f53106c7d44f0182560f9482783c7078a152c21f8673015600ac01680bd03e63c0423b504f9a4a01b408d802b016a065277bc3e5006a413a01dc83707de00ea4ddc5b30bed00ee737803b1a4e01b420d811b009226f400d85951c4a1cb62a589ba8077323464883e5006a00ec39687230e4a1ed442d885d0f961f54397871b078e0f741ef8051009e152c0ec837101563ad6016802b05da3ad23bfc41300da3bda123c2c10f2e21543bf824698b31ac425784f0958710bc25d852d0a1d20de82d8e49106e391c1f3905d1a2e046c561861d0bda0f9c62c803508721f943f187e710ba216c42687c30e5e1f3438e83c700a20f7c015802d0a9607647b182ed1e073c0c0f9505d806a416282dc83720ba416a830c3c720bf3bcc2eb505ba0b601b46928d2707ce41343f287e30fce217442d884d0f861f3438e83c507ba00ac2288473016a14c4252505ba0b6349c737811b07d226d282dc53107d626d421c811b0fca1f8c3f38d2510ba216c42687c30f9a1c7482d83c4a0bb00d429890551cde00d401d872510ba1c6c39687b50faa0fa479b905b87ba00ac2289052a0b30f9c827d04f08711c863da8720a0ab413c8264837906e415282bc4131ded415620983bb0a6211a41e8801d1a4e0fac82687e30fce216c42687cd0e3a0f74015905388e602d4252505182221b7a827c7e5193200ea826c3eb087120de20983bb0a6211a41e78541106e1ac425d84f0906f00d401d872b101a20dc2ee504b8d42412632f86d6a08f0eec2098469003e0f4275dc2c10c523aec3ca41ff83fe0b727bac6df001a3dd2822c02304c20182821c4bd0c7d40f626081150dbe036c006820500c9092681e80fd049140f667f80f11b491e7616087bf0f391d2642e8748a05340a407a81011b4940a670580e71ba5409600d81ca9feb17347fa425985ba008c12c80648a7716bc2d6853b0b01402e32b86d69dc7131c0a68ee29fcb1c6c64cc85d0e49325e64b8c9905b93f5e1cd86b913c13f4e1de84109f9f0eec00f83d29ceb39c435c8e749f9b02ec0154fb5841a3a9e1528ea69f0324f44a486f7128920ee1f8845b09c60f14403c80710761f1a7bfc6011fa13b8e06c8e9f801a017a65fc6c10bb132b6771827086fb0bf481480c286370a941be831a98570034437c25f1d49210e36089e09063010c441482580c6180428943f58a3e13820f1c2a5063502a61c9826e810b173c31f403f885210ac2118421010a02a46c48e791cf6051401f81e301c2108c7d0803d0d621cb43da87cb07ea041473b43f5884610842148e7b1926323c29684bb205e13d4737825b88a23e9a01fc42301521084042842b1b1205142148e7b1cf200fc0f1cfcb1a4d00fe2118fa120620fcc1fa803f0e56203441b85d70c961c9442e871b0e5a1ed43ea86b1084610842158d89028a10a473d8c8d1922324c647852d097640bc2878e7d1cde11cc35983e90a863cdc1f0802d03a63a7c41188611086115c31440a9810a10ac21180a91b2e078c09e8d5701da108c215813d1aae04ac1f9825b1b2a1b047e6425b884610ac12d813d1aae04ac1f9841b0236404c3588fcc84b70fcc66f8f7f0bb21aec6cd41e3885210ac21180a91b32021421081e30206337c7de81071b29078e21584230152365c2148d99010a10841f981e319be3ef46ca86c10bb220c442e878304b51e161ca833484b7108c2158d9b072a09c40f682191add078e1fa83f303c6366a054c085028a108421180850152019c7e3842904b6017c002800d1fce3f2474a80f51bad096e0428145010a02a4033842908461084031825f04b50e4642a882484b71084033805f00c608e401080231f8e0fcc1f88e99197232f474a86c10bb220c441a885d10761e0c40384e10a32096c16e8fe50182066a054c085028a108c05483910e8f040c0838d3a87230e4443784bb0f0a1d1a437c1031a791e1621083f30d7617647d088390f0a1e1e3da87868f5f06640ca82fd07611e16070826f0472019400680d901da33c23a3c1031a810e4619683950e8d078e35d8f8081530214054886f0846078c21083f507223a4c69e803f0e56) (ReplayFast.packedGroup 6 0x4da1d0c1e31a4e00ec6c480671cf239ec2d98fab20ae006c73783699c4a152c1f490608107078c77b403b9cf600ec3de8e49048239e42d98157191a324476787310e6e3d1c7b7883d0bb2175c137826d0bea17dc35c86b50d7e14cc1b482e7074207a40f687bb0f6a1f6c3b5855308a612c40418475088d1ef673c85b30076078c693806d0f7a3bd47378fc510663bc484282250a9638927e2d04d1cf13bd620b8ef48f7b39e42d9803b03c6349c01a810d1b8a12d43cb8fc4807739e40ab8e770076090476787310e6e3d1c2d985d90bae192c3de4ff383523fca808c2510c213e4640c88229ddb114408284e288ab14bc28741e383c639dc73c8f9108a91ee63d087b888ab11546c481451dda00f27e2c82f20993bb673c81e31cee11546c4872b0e461ca47af8eb91dba41cc73d8433209a0fdc2d8825f1dda3a940108023202204140f18e7709c61384228851903c600e46478c9320fa1bb475382dd098e1a340608fc5095a0fbc20f507d8c2a14442ba907188e60f8a818c24f202b10c4031445583c639dc73c84551f2341d41f9907088ab078c73b84551f2241d2068c4b501a13e4639181e31cee04ac019907d07ee405222ac1e31cee41d40f18e77020a11522b8c5d908bb0fdc27044559f2239e43948edd0e563d7c0f18e770072323464885710bba17641fb85b50b6e138c22d845508ba1f6440e8553035e08da2b8ce7903c640c22afc55f0ae218fa842c45b079142061c3902b005141de05e80289f2341dc0f18e771cf2041473b9071041e38942db85b507ee3e448408dc49f231ca476e87231d5a1cac7af8c8d19223e4483d813306161e8c80885dd09c6194422a87daa107146480884e0a1031c8c75c872b1ebe323c649842f0a5e131c287883f08e639f435c85dd0a82152c737847b07de18640fc85a90aea0f8a83fc13d1b8941f609e8dc5096a1e5a83dc4b520f301f406950779cf639e40f18e7720e641d60828040a0e716cc838c72b1ebe413680885d8a00f05146c441e3a00e04ac0f183f1202b04f47c88dc4a00f078c8038d8910bf217c01f8e48a00f10ac0f14ffd84ae018a7f9c55b0afa14fa7c5c06b04ae10cc0314f2d836a1c220f1cf2d1b120514298803d1e5a362401d81e31cf21c8c7c58e7b1d7210cc25d850f08e60f741f487c31cdd3e2e3958f5f099a055c2d985d90bae1ac432587bd04723e2c36f84c1001a13dc1fe80648f7b20f47b7826f04da17dc1b482e70dea1a441d087bd0d853e2e11c84bb0862144c80980651d4e100c8034f2d807a3cb409587231ec73abc0274f618e4a1cc2796c52d0976078c01d804b04ce00e4038803d03321c8c7578f2d0a260dec3d74f3983461e52796c42f1cf63aa6120906e90e314b425d842f0a2521863918eaf1d89078e4308e49007e21847248e7901c2010439181e31b123ab40888dc500fa13346468c9110e20fdc796812b1e7121c6020872b1ede00cc391807d0e1221c4393873f1e3a3d7c7ee85d910961f84754864b0a6a1a4c25b8ec9036a1f7404f8f378fe61182796c3f70b66034c73d8f15860e3b8e2198eec9d5301043958f5f1fba00cc2ec884b0fc2192c29a8693096e2c160d187d890e307540e7826c83c73abc0888dc500fa00cc0278ec50a5a12ec095823904821c2473d819f085e20fc7d985130d56078a430c0e100821c8c75681111b8a099c01d8f3d0256217c2158d8890bf1084035806304ae10a473d485d849e0192412c4331049216e2178ffc90ab00cc79b484d806e3e2a3aec0e30eb9212e0198f608e3b108c38e484988464132423c1591e5921163248f14907f10bc7f9482d8ce23d8a2bdc6710af50c3e14e830e88ef19cc23b481b8ce63aa2342c66d0d091a0633686808d0719b434146e58cde1b92373c66f0dcd1b8e33786e2819b00dc06640d3806e034a068c03701a1033e01b80ce85630a6c158404d806a0132027c035009d01060198040902710cc80a47bf88623b8a3b3c7bf0ecd1e9e3df87a68efb1efc3be475b8f7e1d6a3edc8550fb51dae42a876a8f6b215440d47138f6a1c4a3d9c7b50f651dd63da87748ea31ed43a847458f6a1d1239cc7b50e71111e42e84468f3721743cd470b90ba1c2a3b7c85d0edd1ffe40987fe8fe7204c3f9475390261d4a0d1c83f0345207641f881c90332184582471190c21c42406c86110bd1fb643088188f4321843d047df901a21c23d8c80d0f611c36426870c8fa321343e8479790b61e5a384c85b0e1118a642586288fbb212431447db908a18a23ecc8470c5116f641685bc888f1fb422343fb8fba0fea3ebc7db07f51e6e3ec83fa8f331f7c1fd47978fae0fea160c79b05811e563cc82c08ed71e5c16047698f2a0b020d1c76903451d9e3b581a28e231d9c0d140038e22000a385c70b00051c4e38980028e1b1c3400147098e12000a837c42b1d893bf633b8efc8a2b0eec28a46ef8cee1bba227c3bd089d0f461dd83d081170aa404542bb85460aea0f0c67903c1160633c85808a7f0efc29f43cf87760f3a1ebc3bb07ad0f561dd83d487a70eec1e95045886641125c5c66d17153a8e1dd8ea2a0db11442794f9180663e4279cc03301c201f479c8040a0d73cec38d50699e020f12832c4c1208714c43e14fd9897e410a3e1c4131fb100ee724803b1b1239e41098d270f8641940708c93191e))) (q (q (ReplayFast.packedGroup 6 0x1cac3918f5f1d5e013c09584131cf211a429583cf09e215042b386b110b6176c2d98e7aa19b16fc76650c9a192349a865c0bb1345432686483e500763f346fe50c9807637f438d90c799323d9a862c5cb1d99430e07090c1807637f485fc041217b1c9c846cf1d1f9900ee846803aa1771d0439450b9835a14fa796cf2d013d42d67b0906ea15b01e406c509786ee0ec27b8c4331ee13e562198f948b87170c2e0863e9923199c15f41a987be08e42ba860e8077349c0d48c91215a39dc84b8e49007642d473790b787d2426285acc8f192610542b1856f079e389422881ed20ea041439587291ede3b7421890b5215e12bc27184df04e21c0473e50b58b86170480350b39fb218fc2e18410a163097c10650af877610542084c918352349c6c490af1921425632b86d8992339dc01d8c911cde0fa473b803b192242647374c91877610542b19095079e39ec228803d0b7e1ca40828edd192115be20a856e9f9f3aa47aa80288adf15bc7e750af9a4e06a4856c03b2152425c72490ad0bbe3892856c21b007542a620c83e9215239ba855c4192153158c23483cea14f0be415d509f88e60f72799cf3320dd177e0f68f48879710542ae856d07963f6427c85df082141a6264863e8353349c01d8c8f1926427c6c483ef1cde06a430b9069027e4284724413f80d63e2c12b9045028604fc7b281f9075a0a5a852c8230fda153a84dc4190bd642063668fd38d8e3f647e9863e83530f940d4909aa0cf1f040f141a987ca419c72481a9214238920d4cc93191e00ec8408531214639ec21483e50976106427b84f30d9a1b1c2288463078a18fc3e085c103523ae429f857507bd419e6498c8f00764204298803300d6419c6e2807d01d6089c7128145008206543918727016a1c2478e8ef1005e06cc1e350a3883215842ab8fd909ee13cc3638f2aa13f0f9469383ef1cde427c84d50a19d923f9401e509f9a4e10ac02590810a62425c038909d8e4a1f3284dce772133041422d8854a12f085401d50698076086c71248619d8a218439887331e763c748345095885608547249093807a3ac4767504f803e15bc8275081a1024236110803aa10300ec69385c5042a086c7248e2501c201043948edd0e4e3c743918eaf03da00ec764802d1cde0f941dd84150ac60f4c1e7800508a211a473b8c911cf63aa46c48431211a08e47734c918c2e324484085eaa1234224416508f83da3b9a846c06102e20192797c5611e5d422e2a7881d0fb142264138794a10f08e4136508380be008416e50818d62138a83fc3e90e261f2c1e250738862144a803c46508da18fa7e5c3dd078a3f1675c87c090c321840204f398e62217e64c80408f6b198436c431b9d721c620f1c45b078900ee0f18d89028a217c01d41e3885600ea041c07d01de033a01dc03b0106401a0ddc6ad0635020e01d812b1cf23ce402787311e76020c73781bb1c4a152c84241bb83c608646934083807604ac0f18d27010601b4724804f0e663c74398876f0e923ce47e28417003a086471281ed005a00a41f283d30a8206fc0dd80010126033c83f408380763ce409581e31a4e3f2c77a8e6f1cf2084c10c8e491c4a013c0f6854b0f6a020a7e5c03b1e723f1409581e31a4e3f2c095904d8e9a1cd40274fcb81c204342238dc49f8b12d483f4f39807604ac0f18d271cf239dc79c8e6f043238942a582191c4a084c72481ed009e1cc4399876f1e763c740df83c9012e00a279cc1e31a4e106c01d812b0efe0074724804f0e663c7410c8e2503da00b41f287bb88d20f4201dc1e31a4e00ec73c87bb043238942a590850f923d7c73e872d8d721772041ce7904323894041872c8c77150c79c40838782133422d89b70cca11c431d8572807700ec0f18d27010636242198fca810739bc04181e31a4e105c3dd803b0776172c0778fc4a057067c7d9408383c6349c01d8e6f0776105c2e580831f8b3b346e24ef787a60f4423286650ab218fa766c42f1d99324625781eb885e1042041c1e31a4e020c77a806d1c9239e43dd82191c4a00ec2e581ed1f8a07ac3a8cec50e9f1cdc3a5cf6f04d907ae2db807d096a07b401a8c8d192208e411e823b0ea2202c84181eb033e083418380d30e9e1d2c7b78f1d005202d477b819683d701f40f6870903d61c6405b80289f8b12d401a879b0fc21cc43a882391d891f6e0df809f055b150422883d683d701f438480030eda1d3483d830b0f461dac15681eb037109ae35c85d88107078c6938043010639243dd81e31a4e04346e284b5006a39e401d85cb043238940f6826b04721f6a135cec50e621cdc39988051ede3c74841908104d53ef61c3902a8fb701f425a87511016420c7de87490fb61c2a7dec71b0f0600a405a819b1def0e1c138475180fa1d4438987dba0f61ef60cf90088f7700ec0f18d2706d239da3dac7310ede3cec0df809907911afe38987e08d6b41ac1e3444780fa033a1d0ceb907b90da62178fbc807700ec6c481e31a4e019c73c8e7b0b660e840708368874300ec6c481e31a4e019c73c8e7b0b660e841b4cef51cde08641b443a18076078c6938e79074239dc73d85b302ae04346e28037096a01f43f087970ea21f0406980cf088e39bc23ac45b1f4d111e2d98797105e175c2a085d90d6a0db43f08745082e00741eb845106161e943ac809d014a) (ReplayFast.packedGroup 6 0x1fb43bc5113a2223d34755511181fe010287fce79086d43de06080bf05b9436609e81949ec73d8c38c50738cea169a7c5c70d0e4d3b3e218814500bd3b3600f856b07ad1fae39c87ea9d57147421b47758eea20e273cc7210fd539de3e887e69cdf10c42874e498fd210e2712c5d71d5600f26fecf4d0079371625a879a9b1305147c54781828a41ca356d0d908ed1086757878080b33abc881403b88421ab401d8dfd00b2106c8884c938b7e184202ccc930d5a006c71280591cde084c1108e49221e39e2649c0591cde362421080e10d5a01240348e49192638948878ecc9b13108401d8dfd01f639dc0718dc50176362402c8e6f01c210ac1f4802b0e323abc027812b0dbe001c7674c9384321ab2647c66721fd016601d86ad0842038477a90f700b201d21e5c5cb21610166356801d0842038477a803b1bfa323c64980e301f6371473b8469098213e41eb83cb0cbe17a402c8f5901b5444607d8e76a21f0fa4885510d8ac60fbc751415182a2017a885cec90a961ad2879c4c521e51e667af8798a2131e7442c5107898a1042882c54b0791440e215804e9d7b12cc25883e907ba00ac0538ebca2031e7c1854ebd878a0f1c1ee83df08b214cc75e50ff838e0ae281fc41b022a01227fec6b90a3e139273dc2e50d01108673d84211cde00ec87c8dfc9eeb1c840154f3d89ee13cc33086a10c7d39ee3568e771ffa10c473d8f3d022a05347ba4f3d89763ff4218803b1bfa108473783e91f9a1c6475c871b1e761d2439e86ad083602ec6e2803700fa1c2c04d852b207e3cf41e3812b036a349c7128e49046600fa81fc43107ba11cc2868ea7207d43f638a82b0a1f713cc87ac451078939ee2108e6f07d200ec6fe8fcd0e323ae473d842907ba11cc38d873d1cee3ff43568431097643d46e28115029a036c28b837f8d560dfc37750f59cee12ec7fe84310d5a106c01d8dfd017601f404e84510a5613c4287850d02a63bf27fec03b1bfa10847378ffd000e43d473b90f987d2434a87acd89007637f42108e6f0d5a10ac1f4904b1f9a371438c81151d5e1b7c095804ea1db0e1c14b50d39f9a41ae83581e29ffb362401d8dfd084239bc35683e920963f346e2871b1e76078c73b841b1d9f1ab401d811521a60122766c2211cf13ade2e7900688431ab400e841708420fbc75183d108a21ab420b8c8f19263adc73d8ecf07763b342e485c7200d3b3e01d8dfd017643b43568dc5024a01f477a809d00d21d04724871f005207b42b58e249d6f150401d8dfd01761ab42b585631c4a39e475b82131c913ade2d981ed00523adc2eb456d8a8206f22aec55d0ada18fa693c0691ff9108621090ed1cee1ab420b83bb007637f46c4842b21ea37141f790f90b9e349a210c43108421ab46c483ef1d4615042b18e79085e39ec87b8e491d9e1cc47a390cea1f31ab420b801d191e324c77b50f784261ab287ac07d209943ce2e784108beb17d441e8736a1a7084c03a504b9f9a1c6c38c87491d5e434a1e5c3bb082211a41e883d709f20f2c82550f1825a013a877c56b039543b635690e1803a105c23483ef07a1432629584f0a18312cc7a24fef8976106429584f309ee11ac23186c70b863fba76cc4bb1db1094e02f825300c11d163a2880aa15314ac279438182a2054c16e42538702094a693c4cb0821217642f871a8f771c9c02046ada1821ab41f48e6e8d5b438485490c921da349c01d8dfd01fe0104393873f1e3a1c8c26687bb1b1200cc6478c93017604a401481ed20ba392403c814d01b2035c20086ad1dee101c002885ca1db349c01d8dfd01fe0104393873f1e3a1c8c0198dc5017601f482e8028a1c338948768e6f07d2389487090eda152349c01d8dfd01fe432400f8d27007637f402087270e7e3c742b5851508a202ec05080290556079480d50eb83820062870ce6f21c242a2874c56b0a2942a686490a88f4f1e9c31450a99cee349c3dd8d89191e324c86083e91cde0eec209846921520f3c73c85410ace15647ec90e91cf610cc7e150e9807637f407b90e78b66212a82ed05d0e114306693803b1bfa03dc86050bf81ee42fa872c47707c1438e010802305b9438684c8d269e07074c781882ca09b12d4096904d019d437e00781caa1bb403c76650db862e0c643774c8d8c22160c30a47bb8076012c0378dfd1a4e1eec73b90d11b8a03fc02087231d5e131c215804f02561c9c39f8f1d0066323405d8129005203644d18079010e030c384809b0d1a06c442289bea1b31e7440050d782d21cd63b18734a1ab158c1e750d3825a42ae79e804e90b701f404e47bb807637f469387bb10b639bc8558f670856434c01d8dfd21a23714260841900661c8c3938eaf0e7e013c10d812b1c4a03dc36f80790a5613cc2288f2d0791434e01d8dfd0f963f747b350ab807637f48688dc5191e324c07080410e461c9c7578ef120de42ac8698e7b0482085472450d3883216fc30b842f1d9a0efc84d50ab8a56130420c85410ac2155c1e4845109e21b1c31f8089089f11e4227485ba19242ac3ddc03b1bfa349c864885b0f7639bc07b83e90076012c03789b4a1a310ac861c12d01ca3ce679c804e8f7710ac01d8dfd08263d9c3918eaf009e04ac0968dc50dbe001c3dd485b9a4e216c73783e92185433e2d985d690b7349c21590c9007637f40908f670982)) (q (ReplayFast.packedGroup 6 0xa7c7bb87090ed93dde14f829b1eed494e9278bd8a4a30a7414d81090d820cda927c0351f170a8414f8f8aa49b108c1f583dea49712ec86452498982045c27c5247827a131c08780d8a48b202c7ee9074a0e315d4838850ea2b31f948ac524387ce3b6a920c0d9080e017a804c19f0472402291fd1571db548f68ab81e2a33345543f28f3b238a326402087e71e3a466291dc76b1022149291cc0eb008148de32e90a69fdb0ef47f652358f961c847e652338fce3c741f68fcca46301a47c94f7587e210da7b4c51d07da116c05d80fb1eea3da28e3c3ef1f6d394605d885b81c6216a716d1c7109134be697803b0426394410c91f11c5948be4028f4709be0fdc2eb522d83521c6273ed1fd007534be697803d19321f944248e7c9d6f0eec20890191d6d48ae2e586191dc148a62a083cea44f04148d952259e3a1f9c42452238982044482152218ac6470a8c2c0bb13e906ee20d918481ab03540dd521f827a036a90ec3e907b9486e00e8469236d184e2138eaa8c1b184c204860c9e2748447898e7a8c1311ec28746058c0a182420852198cd23d5a90bc645242b0bbc34052138f3e3c12908c64905610ae633182b88dcb1a44372480d8d021b0e361880d10a1479621691e49f173e2c01e520f87ca3cd234cc6990dc91eee38687baa40f481c067520d86f20eca905c2f90cba0ae20d4c42b035148267ef8728a40f0fc402752059e3a00a2901c66909e1480644480189e970bfc7a54fe7827604347f38049001a0ff402f51ff86a20ed273cce791a6a3a0c8fecdfd109147ee26086a2a3f31b4431f519b8a3e0e6c8cd408181020294067474f9d5209043a7473581da04b41c980bb0e691d7680986cb0da214b425d84f308c618fc80783bf03d51cd63ae81670e6a013a8fbc40d0c2947d618d8fcca3e7180430e4e79843239e28ebc39523ad316603e873d0e921eac04e80d3066a114462c4e799cf238ca7f4c1ed1fd147be21891ee9cf339e472b8e8323e307b48ef51ef828a3f1a8f6c2f7056d46b62e586149cf346b473c51e5a3ca3b128f4c08f0e1540de81b84e09cf339e41098d349cf33a0c73c8d91084e10e43f287e30fce32647578f1d1ece381402080e1009e00ac09580b5020639cc1d591e9032d479e20680189cf33a0c73c806b23cd39e674191e70a5e39e28f5d08d0871479e2118e0523ce10e27b1cf63005539e673c8145223210c414080629cf33a0c05a802b1cf245528f4c53120ea3a228f3d0c70fc9479639b883d0bed40b621483de805f00bc816809aa3c702d428c819aa3c30abc4ec51dd884e477421c51df87d621248eece790059476e1f591d99092423684687e69dcb3b9402051d78d7a0cd27cbc3ab1f2d4756032817b00c1474e36091d18b663de28e7c29d06da1e728e6c3530db54706212843a9ff3132c18a8ff8a11710ac8e045bb8b6616ec84551cb8b7e10640f541a99d5e3ae40d48ec4a39303f402051c7a06a175a8e2c3ed0789470e1f7846922f93e4629985b71f2221928e0ceb91d5e0f740278473229946fe35885d4a0db038483651bd8f9246ee7af85d4a37302ac40d51b7882e0f42180c301018546d60a680dea36701048d8cc990fca4552895c42700563c7489551af90b21a0a8d6c3eb1d0546ae08180f71bfd46a600e83d6a1ff43fc01551a787d200aa8d2c42907b9468e0f9877b8ef61a0a8d0d01b046d467e1468b7aa33b0abc4fb519b817605b28ccc09522e1465e2998ebaa32b0bf41d94ff99ff203728c9c2af135d437e00290dea323109421c4f3185fa3cc41d9518f88260f5a73bce77087146361f38438a3170a241da518988560f7282cc427006641628c0c5312301461e2138436a30b12ec08a84f2a30712ec89c5181897613ca8bfc103008145f620983cea2f719b417880a50ed545e62af801f07ad458603e916101a545de1578c34a2eb0a6c19288448d6b1ad48b851739d4e18528b8c3ed005545be10e803aa2db109c762516b8ab215f485c5169a2121a028b3cc990fca10e2880c69506da440442751658cf619d42535163854e06b47ec51618e9a1ca4020515f88d63f628aec869101d456e13481d1074545662138438a2af3d4421c513fa27e10e273dc6491cf53cd679a83c4a2ab108c21c5153881e101c305c6790cee182a724c26f007e3dbc724515194ca295c1938a588167001c00280b2a29f16cc2128796a29b04ac2874edf820a41d476f84dea2971f9427dcf3b03c513d627a840109f5412e071904aa293100c1065147800e01227bccf7900814516263813d0a1d450e83d809f064e138a8a0c6c109c5020e25a8082900f201c27147b38f66202a7a6cf4d087544fe7a883c4a27b03cc02046a3862603720eec0191ef6077416e46a18d421a8c208414384c6050c031513b8776104c20851398836046c27951378d3e1b5289ac6490d0544ce0c4834d07651b8e34886e2a263380c35c8e04a25f0e0c3008efca25b0fcc895c7e7087144a621384390fd63b1288dc72719323bc476d911b078d07ae25d81eaa24f1f8c42451259cee212221ac51b0869448e35884f0a1b3043486c51218f2e20bc2ec511f87221fec2bd862708ed44767ae850d070a1bba88dc71b0f9e00ac01683df05da3c0a3bcc1f30ef2153a88cc06b028a066a09fc619027d445e25d8e6ea22b044426084f28ef3) (q (ReplayFast.packedGroup 6 0x3bc03e84b517e641ec04e84df09c602041b686b9026e149c3ad8814942308646f18edb0a9607b43e48773037e27f6157916e861300c48858431061208646d7814d098e02ec8698e390a5604540dd850f08fe120c5088a4102b627f23eeceb91d7a1e5a184c03122160c2410c90d31c711f662d984290f2d111e2d984290f350c2610c923501c602ec295841b1db60f141e38c3f1886114422f84570a8643ac01f803b07263f3438d87190e3e316475c876306120f740b387dd0ffe46e2018ce0d0062434c74943f982563c52018ce0d0a5602ec2238e99043238ec0f680310e361c6439e8eb907f237540a6911708e646921fcc3f91c19111e295841b196e32cc7e6871b0e7a086471d81ed07f237540a6811503761b7c2358463002a43721fcc0bb01c601f4017809d055e1144875803a87e33c0c1f48cff246a3c0c1f48d3d07e234fc2d9927b19fe0f1c1e285470a86078c22b8d3b0a563f3438c8eb90e361d245e38bcb234a40b42398579222e05342238cf107f212e403e87d903461c221f8cf0319fe0fa491a8f0300ee3dcc1f48d3d1db634348ec871b0e920f1c2a083f1086605447f99045179a2f2467f81e31a7612ec29584471f7e2094289883f1d420b740ff868d0b4d111e095814d088e33c28ecc3e91e063f3467f5173842e45cc7d94f739e0633fc1f492351e063dcc23a8d3a9ee73c0c68d8cff07d202ec7e687190e3e14ac75c876307ba11cc88b8d41025605341cd8cf101c6059a781c3e91e06108c7b991d9043248cc91f8ddca46748cc21c527388f218fa8eccf7323b237d27b9d1d9252244b410c8f731bca4a5c9418de89ee7086494891d9252e44b46f491910fca3cec1e391c50fc63d1c2a084511d7216cc20d8c171836477c81681e50aea42e4939861d0b4e1a1c24d8fd91ee613c294bc5ed252b212421191df0fca1f8c3f38f3b1d723c748e283c725270f741ef9171087e029c41688290ffe11da948d1d9043247c46f3528f8a363852942c1ed1e254a0e0f192799de21f9c8c8514f806e453a93ac6c124e316cc2ec50c989761ac486445718d8204042b850a5811e1c227c8c533214a15ea781c3e91e0647645d74f0387d24a147c8927908623e4467c83e91e064a346904f039f2201dc1f4904504be3efc2f681af0846477c42487e50fc63cec75c9275078e0f7c16f8f029f234a141f48f91250649c2946d08d232147ae41388569f233e449418d0507d24a148c887e51e8e16cc10b85d919f61aec6834f91a50a0fa48f58f90a5172064411882c9f232eb45d485ed1092108c8ef87e50fc607a47a38f3b1d7247141e383df07ba19442a1882d087e208c7c888190bb21acc68351eb87d2085c01f91eaa5132084943c84f0d054a16681928387d24762940c61d13bd49fe21986770cf246b612f91aca4fb0d5c0e5514f896a453a936c54b24d949ee2a590609ea3116c7a85279a25a342293bcef10fce1eea93acbbb070149ce30e85a8a4e333dc896cedb0a963bc48969060a4db16cc8305255845e00ea74fc431029a3a7c06f444781c6111a901c4b52405493e7ef88350bb9482629581baa24316cc890502b860e40aa901c0e909bd457e006841b022a1b7c0298048810f02b404386dea1d714ac20d84bb023e13ca0ffc1f703fd42ce08a84c109f106962bf81a4a0db09c47a38782a0d3130406d45d78a96175a810d01d09e61b447ec501d89ee457c27a4da781d603dc0828da6a01b07248754151804205427bbc4b501e61382664c14d201a3a92600c6770cf6051428b42538046094a5f9c1e3203a020a5f6c41921650cc615482a501b903365f6803d0e561ec492780cd053a0a6c10f8bf3020630041984bed819a493c10a8bec819b00f43958773019a32547bb821b187d325601e8c99180f1f943ddc3e722a9033610f8c070f7608540664c558a4234ba3ddc21f042a1eea603cc07043e3252603c21524d930061ca8c0085430104904833081a7132c83440cd88320a8414e8c551992301c07880410e463ab406680d3025612bc218920299930444260810324aa40823ddcc55183a03f401987ba992b41b464a803d0e561ec414e829b02060cc41ca8cc89ea30f147a8843ca4df004c06b526da0da31b2935c3e7087949a6218814500c5499e2188064a1073d9484150738cf241ca932c4190da60474809525fa4be45528adc2e722b53bde1f78ef6a09b03a482646b587da1ad28b0c0eb22c110d621284349f0700cc7c1521d88564872789c2e51e25498e3228682a2670bcc8994767853e1d9a0d1c29f03451c4614f8710908b0a6c422521185ca48427f3c0671fcd45ae21583de8d330dbc34c45cd8b9a45aa89ac2e52269050e2198142889f130c2274d278866349a83dc0ef20f53e662188f98a36f00748db51a9882e46a285cc5cd21713fce2e38ff2a4c310e492fcf51078d480e2968419053a0a6c76c85131d4e086c48782bf0d9a480a92ac45124a94086150829b2042010292ec39b04dd496e1bb8264a4b31b4c92447bb85420a7c3dd525785420a7c38452558a5a13ca836c2a1053641d422d906ca4a7146c21d506d820a408681087269bfb37f421c4f8b878a41b402040038e82000a63cc427006a0a8414f87090fc64632627c2a105362f6605d809a8edb00d43b68c791f16084c5ec476da4a6086462780350542) (ReplayFast.packedGroup 6 0xfa461f460d8cee1832621c0eb1aad30fe41b8c3f041e016c6b74c3f807a20dc133820f229630fc6218eb522354a0e2988578a4f7426471c5267a1323a5a920c3f709b948ce2d991d2a3b300ec8e9c1030d763de23adc75b0079446e215911aa36300f47f2802aa3330fcc2ec514b884e37f2890c13d021e0c4c7fb4eb5885a1c8c3938eaf1e3a013c7628eb5005506760ce80ad0331034e06980dea22f04248e9510b833e083275ac0a506e2090c75a50f58a96176a7c5cc991e763e2a795c46b1e55439607f83f58d720fd2664c66f0ce217ca520c4c1022e13da042c20d1fea02123eec4251bf91c467538ee280bb081402e42b5898e3322018ca410e22397c01882b51c320fa441b42b5806200f43938ef11e3a29043888e5f0e4643946358c6700660fa43ee8e6121ea001415a90991cb91f7675c8c6518d216cc21491a50fba11cc7b58e5ca1eb290438890e514223982872ca410e2237c401890699ece1c9c78e83e91f993ef608890688e233ef401883e90e1e150c2a3803d0e4e3c7476381e91e6a443c3918711007a1c9c78e87231d721cac7af80330b661f642ec902d08821a4c3388fc9160b0a7c582471180620fa479a802b1d7200cc7e48457016e068c38887fd104615ec87250a583ae068a182c68d06093f9e08286b91ef13f26852802a9f7b290401883e91f7a3a647e4803d0e46426475c8e93234a11cc7b54fc9a17e38327ded0a1006617b401e8f350e461c9c75c8f1d1de200b401583c703d219447c883e1087e029c23b87fd103a153c29a90a49f570e6c0b64eeb862608da769c6870c7d02ce23d80b294830f9c5204c2b8cbe15ca159c2b3060929068cc80308eb7108c88d4579823a13d2264c2f305b903d615282a71f65016e8d8803c80630fa40184055a3b23f9a01fc13b18561d6a018ca4100620154033805b099200fc07a80050036476402f8daf08663b6c2a58dd70f923d7c86740f5807e016c018805514823f9c7d58dd31dd615e201fc03100aa019c88b80370062015402d8a411f563bac7de8fc9096a43d410e803b007e03d436091211c7a3b6c3e38edd1da543d670c8e611db61f643e04fc99c7249b474a4fbd84320152775c03100aa019c26484331f9115e66eb85b324f636bc117857893fb1f0487a44c9828a00c202dc03100aa016c033911680b7290401880551fce3eac6ea8e9300fa03bc0f1845b04321f1c71d874113fa027a02ac031148234f402a8145047e08e40038157009610c429784c900b634fa264c03100aa097c11fc005010310c40a2806480ab290469e8031099234fc02a8157009610c40a2852f1d9e49a4006823900b708fc69d8eeb010233c202ac0550472015c02d8fbc9f8b043c20780da9f7b290469e84c91a7e00c4297823f1a763ef467884c70a1e11cc0f18fc523493ef652080311a7a055c0258080847f10a47b584bb08e6144c8d286e10fa620f44dd4055948234f468d8031099234fc2d9927b1a1a0514933800d00aa08fc67890511a76085c2bc4eeba48e15e6775803a847f10a42d98bc71796012c01b852f1f7a34ec7b584bb08e6144c8d286e10f9e1f4c3ea8f3b088e20f439083c7097212dc2f989bb005a00ac2a385430c5215e411f81f1016e1e727dec15701013df627b846b1eb13bae2d981e31de632fa264ca41006234f468d910b1a1a34f45e68bc902ae0f04025814504be3a94008802100460ad420f8d3b010233c47f984331dc63f0c18c8317099218fc16e81ff0ad23baa15ac0230042003c29781451fe610cc7b584bb08f2144c41f86e905ba07fc31f8569056929061f38a409c933df42ee43f981060fe483d4a418062290403391171f563ef47248f8f043a48cc92085b3229610d410c90610a963882920ce4f0a5e1b0430e8e6d0db6146c5c852339f56399c2d9821920c2152c70d4fbd80ce445c7248f8f1f7a464494a4fbda29644b4919842508721f9c78e87e91ede019c0a2852f24d208e48b88fbd04dd48ce7d582191c8539267c78e4923de14bc732821d1c9a39ac30e86db0a361af45c851d9800a001c033813b021a4902724c067043a05142979269084608e421c8e490fce0e1c0cd8f1d1fb545ce25a845b01de137a88bc0051d9d40f633d86770a212e0e28d8b829fff1b042ee4f8f80ce2f3e12f926894830fb45e7803114823dce68e8f15884648f275ec51b087939de12f81a722e51a2616e81ff0d12169a5e7c42300623af41e0841f1e2a004421c87e71e3a45c401681f103d210e43f28f3b078e47143f38f1d0fc63ae41ee8e7718b211cc33980a7100217b40f18bcf0862051429785110f3a43cc1b086ee9e2b108c0188a1108721f8c75c83dd08e610c40a2852f0a22143c7cc86a90ddd3c0e3fe881d0a9d3b5628d8d4a9d7b29040184e7787ba45c4053881a98b34a4c8ef45bba13e3daa2dcc5b90b7529067b58473084639dc1ee4a1188623e3a3adc13b20a10fc690c82bb0cc613d2018c3e91e060fc40188e5f1be2086470c8edb0a961f243e38f5f1dba1d6c72e916f02021b042ed83f709c2147c731430981760abc07c83091da91d6e218875b1b72053481e475b9cbe386476d87c70e821d6c40ac0e701760abc7ff475b9db61f1c3a0803b0176038c03e809d08a243aa184c001013500c61848a11006102060f187c71dba1d043e08ead08b6))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c15190ee82cb05948ed821316d5279e36089e696d72eac38e80e1020a03ac6178b6b18052d7e065879a95770fbc8db49d5822a2daa0b2cc1f02ca31bc21183eb211a3aaa4d3c4c71d3d059629581648877045c5b54165983e05945dd8b5f218e1f94211843a82cb2aec16682c3134e0ebc62b8c1f05a20a8c86589d513a2059406189a4a19708648bb49a79576307c16182d1134e047c5b58c090186038c86549a7983e31bc28e8abb183e0b0c16880c30176269a55dcc1f05860b4455d8c6f0a3a01dc06180fb0176010c501504d80fa41325b5c4c106612aee55d8c1f00ee12ec31e8631023e08bc20d84f706621f0c61a86d31812317c63f8c750ae6038c290854b15a12aee60f8abb16bf148463f4abb98ae0b3416183af183e0a941518c7f072e2d7c5b5832515764b96021807697db15845f6484b882611a4925884b22f94b6e07d8d32a58f06dc86752c58d824b0e9388f5f251b1fa4424524f8a8248d2924d14f0fc548d62d98e2ca3930fbc22891b6a37f19c41ef407f842601fa1f8c2f707e1448e289847d0a2d44760a68064a1cf10242958479223939be263814d1cdd42f6044844e80ff083c03f50399fb2448a54fc56b238501fe03f8a9f2072378c8348d0ca07310a41f3903919ee3f3478e87e7258e345281cc3e70fb92a7e03f83c1153e48d27acc74101352a7e7ac8a9f00fe08541f3927907ce10a47e68f1d0fce4b1c6a54f59953e01fc1f3821524f2340a54fca9f00fd290620c8a40953f00cc1f38f35007a3d2439187271e3a3bc41e3838f83663f2203fd2c300fe0e3c6868de3042a38ec7b3872b1ebe16cc54f8e392072470a54fd2931c7d212e2a091be871f0fac425928d19ed01fe961807f071e0fac4258baf17560eec2f683ef153e340c68384351a02104c23491c307a2159c2ac80070862113c9258c4f8d4218fa21ac435206a4a4a54fd0d5045611a467d81291a020abc0838a9e90970fac3ee47ad87de16a21c7c3eb251901fe961807f19fe1eb470590750e563d7c1c7822b1c1a4a4c708438f99fe1eb41c78cff1c1641d439587b10e46041401987d9096a36940a692da8f5b11a486a8e0d1c2248cc2b6c21100750e3e10a8e0c80ff4b0c03f80bb071e084401d82af1a7603ec6a086bd072e0ce43d68fdf0e7e20d4050929308a2435469e438f87de2f245e6841308d2470c86a83d10a82156469e80071a8204e4970803a827303e415786bb249d01fe96182150ada03dc02087270e7e00cc39180bb1e3a00a482e807b00fe01f40f781e7189e1ca43b1872b107a012c4258cb51d263a6c28f816902da0e3c3b587570271212e01984290fb216cc7bc884b1992192c34981b70a8a1c5c05087ef09a611822b6c56d007608ac07b80bb0066010439187271e3a1cfc7e6802907ca417403c807d08d245f42a084130ace15648738cb3196e37547ec811724923d6406e456d88d24724393873f0e561dcc05d82af217a4b141f280010ada45f254fc5630c364b9454f52e7800e113a972d20b057e0adc17a85a70c5e0b1c2c052e388623b62970d24b089e47e296fc72b1ebe433c2a091c2a5bb114486ac41507de435296dc03b02521b041578ff7060e0cda961c21525854b66082871ca5874b0c70091fd19f94b0e9618e831a6a4b5e1f590bea5874b0c85f928d1a614b0e1f592c2a17b42f48e45235842648d296ac03701760abc03e802f0366000a968c4c7029a036291ad2d1246a0fa410a92d48007000c96252d59c1a42fc69e52d1a46a085474152cb896a03a41fa43358d760cd291ad2d1246a0fa43ad92caa46b48d41f4875b0426343291ac3e9246a3b6a968d2d11c01493e927929aa5a70c4c09452d184264b0e05d8e2f1a6200cc07b8f670e461c9c3ec8f1d0e7e12bc014905d00f201f46e692c3259f0c4c8da52cd85de07ca965c21319fd0c2676d87c70e82152c18452c98cc60afa963c52108754b1607c82af01354b0e01d92331d0d06f615781bca58340d486741518862054293cd2791db54afe0758dc6a56f041495b52bd814e1fda520c6d314814aee00081bca3f31b2c8fc52b9836e21123dbc6330f6d3d367a6803c866b0e5c19a51e3898e03720fdc5751dc107d60fd81f505b945ce0f187c71dba1d0422d8bf300fa45cc09591e30139077e0cf870883bb07740ef82dc8b7304f482844538ca2114c2dc51b18eb600cc133803d1e6a1c8c3938f1d1de20f1c32891b1005a0bb47e481cf8366073a95bc1031cfd073e0e785350ef14ad60d5820ca5671af4272415b82b6058c7b1414f829e20fa958d16b2312440c83781d910ca21048dc52af822e03741a39248a55b19e433a85aca55710c40a6805ea55304ac8814ee18b963b82953c041254b32648ac51fb822e47ea951c33b0765132615184c8a54309447d9415f807a32643f287231d5e109c8d8804f02be461a7eac2511fa91d6e85f875aa53f3ae4391475b841e1d6c61f88371bc5069601181a4a53b109c3f287e30fce32647578f1d0082013c0ac802a9a9f03ac6a7529b8d760e5c19c475b84ce1f743ad51a3854a0a9c10643ad8d7649c212ac06b24d209542978145207a3b3c01184310759446617791a2875b43dc84183ad22314a663f49190987f30fc94bc06b252b093c9344fe78b663f9a949c6b924e14a461d5811d06bd446e0958ff6987f) (ReplayFast.packedGroup 6 0xf14228920885eb0bd40e18f248ed3313c73183e70ed2041c10e8d2e8ed31da47b48df903c61f2c390802b016a14bc5f990d91b812fce0f187c71dba1d043e08ead08b612d403e8bf320f2138c04f812b064e065408c8d2e8ed33da46fc81e30f961c843e38edd0e821f047568eaf08b6320463e80671b0a00b4015842722da013c05b82ed06e207443b4876b0f421d5c09a84b501de01f483c84e3013e0c9c77c4c4f9a46313c84c50a59a4637e407b8c4f2366398a83ec46b2495313e1f38e628a7b0eec209913b09e214f462750278026037a7dbc3bb220e3bda2e4c4030b913cf62878511098a40ca15cc2f505713be61b68f049cff070c9054e73863202125d0ce731df22e845bd4e738dc2409a0fbc15700fd06960fb81a49c9b14b48c14b6b803e2daa714c539214937fe002915e980310c46004c2980a630a2659c9c71965014621580509b9310bc83e4d8b881e3cf2397c72f00750e861d0872288b311647c84d2b83da00f490287268e5f362c739872f1a560fbc7db8e291b9247c47264dc98e5e084c695472f8e5e4b5c6ff472f9b921cbc73f842307d6010464c87e5086d1cbe6e484231b1639cc1f580410e461c9c75c8f1d07de1cba829c46920a537268d58dff1b1639cc94e80eb1b914a760709065256d46ae0ab91aa9b17362c1f6929d236234aa950ceaf1d724ac294ec2131b154a361e287cb0e4245c21c7c38f0059362e726803b0062362c21383ed08721f943f38c991e3a00b40f6803d1c5208646955083992a00ea7ecc4010a1d050e822814321052fb67ec8fc28aaf155c5f64437a11e10da791c37105da0744791528b8eae04d2034c06900614a060f6802c8b93172477b40d5886603528c2c3ed24d943fe21183eb21fd44961f4922ca2270e6c69750e587d206a2854c239205503567b885cb04be003c008841100c603547d9508f8a3634ba82bc6b90d8234ba819c60107061bba813cef9204e2e8637c8ba0a04f1bc45bc4ba18dfe2e82812c06720ad3efe25d846921513eae01880709ec301ac03f4eb58aea42e2716c1291fed34a63918eaf1d523ad2676c14d0a25333e8138c4a999b444439587291ebe3b7413583f721c9331e53c80431395329609691029947010439587291ebe3b7422ec45d0bb5326e05291cf235d31d633885332515314669480ef19d917062e0853e98970eec20981ea8a033aa43f5843c89fb140427e8410986703c40204c3187d6108c889444d8a3e3eaa058c44d0162022a612c053193d307e892924c982f0dec602c3750d5d2786228851493b73abc8b649d1803e07f45b540cf8e92033a4e3c9db138e2744602821b0442278461d8bc30472423a602c21518bd27464e3821513a1296e26382a50552296a5ffd06b1d9127464e3821b13a20fb41108bb31bfa452c2128be9139e31424e8c22107da278411c8bff177627440f689cf04da2f6c7b7929897ff37f48a58425211e2f5663d89cf17dd27465dd8ba7043647740f68bb289f713ec39849c793a2271c1098c74938f276c65283ed054e0a8c133803117fe109c4e38ec50e621ccc79d8f1d078e00b42a081e503da40946254b59804a43ba4e3c2390482271a4edcb5913b62eae0258b5f8776307a5accbab16b22ffc8fe8221174d2d664ed8b5916bd2f061f7856e96b310542b18b5896bf014c16782c3054631d41f58b5f1896080c0f6802d0e36326401e8bd500ce3bd44e28119055e326a5afcb5f04322f525d5c21516be084c5ea4b5f88460fac01e87230e4e326475c8f1d0fca0f74015843707de11cc05a8519094a11a4667851b198d2d661f783d296473d847624aa5898e296e09e80de93c317148d140f5847203d24edc01f003a014c16782c3054a0a8c4ed91fd1766085410f820317762f040f682af138a2c7c58c85e516460c8c1948b1b030a29a23d6c5630f59276e00e89d1a3fa2f52029d1fd00a6476c5d549cf854e0a941e549c7854e0a947d98ccc8dbb10cc7df45d9882a158c2f54165a0660832029c21d02ca014c10c85d904ce0b3416183af059e080c31c86310442273c36e81ed182e0e4c36b80e68dbb0a9415189c5138e0c7c36e49cf990e326c61c89c987da44b22ecc22102ca014c10c826700ea010c01882d10586030c16782670406309c61d81ed0bb202ec65189f513aa038c6064053843a014a2ecc0fb2309039e15282a313a2276c19389e080a708840b285d904ce0b3416183af13922d640b283930b96103c2d88267059e0b0c10c820704061b7402981ed18a1014e0b2839305860b3c13382030dba014c03a89cf048207b45f440538726099c940839305860b3c13382030dba43bc21282a50552014c02180df03da3014424803701ce1f945528b5f14b52d6610c8b58939305942ec821913922d6694e8c3893930a9c152820d047202a47b7928c8843108405446dd854a0a8c36e8043139117662ec8b59044230c25acc2a7054a16cc6198fb304be30ba2eccc2502ca4a7460b82331862007415382a5054638b442485410fca1fa475181cb1e8e3dbc0f285a10bb209c4195832316b14a768f88164a2ef0fdc27150ef877600747bd50cb825a431e02c804082b7109c1f5929d254a10dc0ad80409d570abc0504e9f854e0a949504331898e0cc202cc0590e4530be1dd801d183f3dec16782d10049300e11c8fb296d7)) (q (ReplayFast.packedGroup 6 0xed490c8613173613241b0837907e237b47358e6f1af226dc17b8c8f10d62954371818b136226fc43389c28dc72b2456b8ad915b6194433f884f10d21b8c56a85f115a6163456b8a6f1c9e2b6a53ecaef15b2219c5754a5585ee197415d486b94fa295453d8a8d15162a0c54086510de61b94433886b15121fec8dc848d14fd219e37b88669ce3191c3268aea8d3321a434c4e6f83020482735c4c906f22e6c0fa83b50302062c0c791ed00362e340244aed8dfa1bcc5764e4fa42a213c43486e49c970fac01d4ded89920de40fa86131bda103c06d818107693886009820c90cf19fc43386989bdb26dc3098f8723d90fc61f88d7983ea26d60c783b487e303842648379136e184c1f880d701b6004c7f143f181c20fc48f682190f21135e07089b509ad316e1948d16971b0ff4200851289930bdc26449b785ee0ddc264cc5b099126ae3788ada8c571bf457443a79b2646c467341f5971a26dc90c82f7054647b415d862b0cba030c1d3818b03ea26aa68bc6fd1a5d2e3617b8b8c935706bc13382751355316e31582ba98a30ffc20584f2936f03844db818f18b60fc430989b702ee345c3c8c79118a2041495f4c518f22314268bc0e11fed316e11291ec936f0bdc06149ad83a244624d5c9ab136e26b44df877b83a24b3417786470ef5315e03f8d0498ab39c40828d248493092401d45af83f216ba618cc311cea1cba618c6bd0d763a225cdc67706f613225ccc6f70dfa2e6a5cbd1e302a92e360c080c28f23040c0768790956f2ab455986f7156d27c65cc8b970de62e324f6c40d13d7005c10649b989b613644af46138c2647b24dac4db09b227aa309c375232a06040bb818b031e0dd410787ae8b73135c4dc84d5136d135e4e089ed09ae27c229ec2ef0fed10de7378e4f1a2e10dc7258469153e435411b443780760fac21b8e211af110de28e8ded0a5e00ec21b851d1bda108c767800d18aa391c002843118b6315c1f7853d1c9616e468b84171dee173c7db45b987d600e40828041136a1c8c0938eb9213e451228ece6f07de1474725921b1a2e4b5c01d451d807614747b48e468a3b14746188d168a3b16e46bc851d086e105c1f7910d1d461cbc2a08f251cd516e61f5908d0c2510de76b8d1700763d440208c990fca16e4725842307d610da7a8ced71a2e16e40828e4a9daf39bc727ced71d4600ec72785630e5d393e75185411ea248d47274f5198b6315c82c45b998aa391c2dc90e11a2d362e25d811b208516e601c8e6f0826316c62b807700e212ec218852d1ed644ec2dc80b107de14f22dcc52d097610c408885b9011240646c5453d88d214f48be4ed787de39be62a8e469cdb00d47578797009e12bc8a64e6b81aa393a62ace6b21063152735c03b1c96423c734c3e91ea1315668b803b07d249dc1e284511c9a37b405d8c5521fd398e1f491569cb7444407f902283bf077c1064df9a576027a6e0c2af037d36160ed82649a4710cc76b4c8381de45ca22ec8051e8e1172640c62d0c6a15ca63fc2d3058a080a63ec5bf085e42ba1d0c5cb18950d061a08e5b074239a42098c8118fa31fc6418e630a6211a48be83d1000e348c6c2853d88d2104c25d84312496113c32f853c9a4737e469183a11cd231f41a08e5b2446370491c8c9907d645626fcc3a11cd232041a0921b1cb5279e2d8910a8743398c1f5842313ce31f42978df91b0a01547378d2308e604141d080409bf3398c4f383eb1bf2348c710c105254d37e664083411cb60eec63f8c83082e46dc751846d08ca150486e8e6d246a37e24f3c9e71b82398c63e83411cb638847358d2300ce3bd2735c0ef0e3938864f38dc101de398c64083411cb631fc64183eb136a01c475185411c4241647364e21a46a44347354df98ac639aa4f3cdc101de398c64083eb1c42429484e8c7d0682396c8db811908da34bc4f3856f1bf1279e69784cd1cd61b6c4f350a5808601c2710ce6301de31f471080672139388673183eb01de3204710909d8e3a348a710cc7d0682396c8db8119043211b46978df99c420afc15789d298fb398c63e8d2325ae37e263ecc7d0682396c63f8c8320b300747f7c5c9082e10bc7db4f25a582470263ecdf91cc639b41a08e5b07de43848db8ea31cd2114407d8c7c99030d041f78e5a98fb150428e85631cd6470491787e4989f403c6254bf3a1161da620781a88d6b114442d43419cc63c9469187691cd20fb46278dc117e63c9469187691cd2313c6e0811509821ad46c283ed084e106c3e087cb1de23abc39087e7009e3f348b89187025637e405a85191f7a065c89c84f70d4a0d0423582210dad313e35a8d8507da109c01a8769190231f403e904b1fde471462787c11de202dc05e8eaf0e121f9c027916d230e04cc0ea923a9fdf0fb435a8d85209637e47928d230ed239a42288e4c9e4b1ad46c28f251b8203ac82c8e629e4b00e485286b51b0a1da473481111e4a1144298911508323eac73183ed084e4272792c7691cd200e485281110d6a36142988e6300e20fb41e284271e761f3277cc02b1f161c6a627c3ed25191ad63b48e690d6a37e401884191cc60fb429884bb1ed647bc2398d231f16108c3e783dc8d6b1da47348c7f1906055c05d90a51cc600c41f68ef91b82038c627811f1a5e1ad496a82331c413be663f8c83022a313e2188fee97e7) (q (ReplayFast.packedGroup 6 0x4a52154c2a50552131c8da40598532016452d829906620a648fe80a2866301646088331042a028c655913d0e563d7c6598cc1252618f2198c9d11882028c075807d0a5a12ec02087270e7e0854198811d20850cc620986390c6200ec157809f08a21b5c2784059814600e4029806f18522fe419889d101c2310402c90cb182101660298bf9185200e403789a9025610ec6558059222110ee0298c2905860b44151843b018600ec05d82af134926a615282a91fc10cc60298bf918520b34168833118220554072812d135118f674f8cb881472b8431e801d0ada007c5d98e9f01462f6a31ecb5f0adb4a5c02942a79d3e2f6a14cc2a7186a0a6410c8bba85330a9c61a8c67138e174414c8bef0062317c1f5856c8533319c4e382a7186a2e9414c89d9003e18f24eccc67138e0a9c5d28299175618f662f83eb00a23cec55b456d96d607947a4444587de2792153c2a7054a319c4e385d1088a15b45dd863d18be00c41f68edb17de2b243e0463da1de0b3c15382d1054a3ecc12f80248adb11142f68c67054e0a9401c856d1f662f54391823913b5111663389c718f6461462f83ef088915b601e8bba888b319c4e38c7b0ba2014c16781af0586080c026863d0c620a8c2c083eb0b521f745978b630ae62eec96380a3204a20bc02a8c6f229e3022026cad7009a039e10a8cb2809b01341f58ad71982039c2b685b30426474c5e4404d95ae039c22282cd0c72013437789d913c62b861098bc893c72b5c22280e7059a18e402686ef13b233042d991d904222b5a4ecc9d90fba084c5ef49d9886a27643ee821317a127660298693886214b40a28fc0888b11140738ad70d262f2410a8cb3042216cc7c2803b0d763302349c21315ad11160738ad7088a1a4c029806d044a08a44e385d10c7218c415186d713b22b346538c3b0d7647824ecc9c70b6627642a58c3918a60eb41f68f5f253127664e383ed20c11a4e22289c701ce1a4c86788391ebe3f743f4803d23220fb45e14693888a039c4e385b300a62b5c0268639059a0a9415186ef13b2152c5e18ca71f0a1a4c35886bb2522321a4ecc9c700a6276461f89dd841e2eca222c0e7138e16cc56b844513a2314c6178bb31c4a3e142a086b92386311a222c0e7138e111401e872b1ebe433c2a08ad7009a18e416686ef23861a4e4e3803d19321f948e0872b1ebe16cc7c28053059e0b3416182d10d26332c35d87010de6325c1d5919f13c51a4e4e385b325263e0c1088d2e888b039c051c9c7059e0a64168802521de2e9c5d192351092307c01a91df07d615242a287e503a607bc0d9912922563d1c223870b048a028c9388693088a3aea4ecc20f1875039e0268cb901ce47f45ed40e7809a2b5c65c805300da08a464e89c70ba218e431882a50546334436b86bb13b22774145831f01cd2b6e093819493e32e644f84ad795ae2b842d08ada95c32b84633804d19722b5c0f2874f17f12b6e0268ae119722b5c0f282cf0586080c2cb8adb179200cc58d90470ade32ac65990750e462b2c3ec4b1b993e2b9e01e8fe51d8d2b6e1198ea30062327a56cc5e50de2251a56bc04d15b22b6c56b804d197207b46208b6b193e2b9c577c21b00612bb61ca826e95cf2fe47548731193200f410c8bc895c3013456c4adb809a319c56cc9c70ba21872361ce7b09b21b0a56bc04d0c3a17444e38cc118ce0b3416182a50546087c1d8803b0bca0e5458d8b25064e2cb2568c895159f1be44484acd8452321a07ac1191de9013630c8617009a32cc07a89cf159e0fac566912d04322fa2567c6190c2e013407a83eb139e0b3c1688acd16b22fd2566c2a7054a300c8944ac99d5e2b2207ac9cf01e92b2e15282a9095e12d48da8c1081eb330430c8c670c2e01345fc80f515963b143a8873703da3dbc620826f072a4952565c42b17f1013665989cf00e22b2c6338bc919822fe401e872b0e463d7c7b78eaf159a0fcc7d0826b0d7632ac01d80f524ba09bc0268c29070e04ac296811d03312b3615382a518063b12565d1fd174e2b2c757912695970a9c1528ac9980645b255bc3eb084e490c21c91292256477c3f181d105da3abc0f9804f0eee2a361b880a51e152a2e28d851f1c012a265b880c716152a0e20185cf1ded18ae77d83c883930ef41dd83ff09ee11c20e0cad50c562b9a00cc1c90382199c151900d23ce006453fc6af1fd929f630d857294ab39c43218ace84ff0ddc13f83b693870ddc14083b6936f0bbc341467f8c8e19fa3f8c7f125b633f2433cda710ce33cc0718d00936334ec1f68d3293571aa4768475599de03bc6994623815604d43ab87550ff61e8423b8623061921ae07d8f2090d3350c699854b1a1d219e07d8f108fe3041407b8e028dcb0fa43ad45b990ae214440e87f10aa6189c230444b85a60eda16cc54b1cbd07d60188e568033102c00c40b1869607d2045c0b10116112c251425385b2094a26bc4d70b711b8e0c783b6861b0db4186437386e61b92292c67f06c3407c29241f583ea0d8417b8eee8c27232400c44c9918200621f8c40523ed0d8678f92190c262e6c1f88ded1cd639bc17b8c8f1af229541b08aaf15c22b2c56f8ad11ce2219a1b0ca551af237b47358e6f07e22e6c309921909920d8455b8a7d15da26ac56b4361a4320fc46f68e6b1cde29541b084c98c8a1944566436183ea) (ReplayFast.packedGroup 6 0x11dc54b4a0186da0a743388a01014a1e74160876b105621643ac87a30af604d431080c706160c9c89a8aea94030db414e8671140202ac3ce82c10ed620ac3ac87a30af604d431080c706160c9c5054a01948e280433280991489286e0e98671105a20ac8e780a50156286c5144a1f808a179c7c44a1b905a208442788230f1606dc32982b1064a44d4504443d9436287c511854106da0a74338843d13ea299c05281d9168510f61928d2f086e09c42d586170f063dbc1f2872f00763d1c3f4843d08721bf48cc4a1b94d2286c5908a531625287e5108a1f144729dc0498a22943f28545378a1f162e294e0ec884694430c941938a791e2e29c250acd2f086e1bf413887831e8e177439785e50bc62cda506ca1514a62bc40498a0c942b288452b8a15142e024c5314a15942a29740498a12942b285452f8f1714c329948a88d16942b0c9469786fd0126285478b8a1894af2c0457d8afd14ae3c5c526cc5b16052886416882310421e2c4278a2124c62c02510c653036e0ac4192913514c5281e37785fb20662d5c5038b0f15ea2bfc5308b0d036e45d2503ca0714e62c740498a20940f28b45038b95149a2d2c5f38adc940f281c527cae30126293a503c1b7150a45d45034a858cda0db414e80a522ea2a140e88b43a21244d2516cb4316ce2a745168be783a2211a5abcb571476024c5584be58d563a9c81986ef1f5e131c00680151eb60114752807097b70bcc1a583b08c3f43cc82045f5895a129434392728aab3aa4120842d0be915462a8861f0aa91a6634c880e97ab0a846914bc3828a065a5ddc4271e9915e65c78b910dfe2dd225fc469250506765dd8b7123fa03dc07589d702060384621803b0a620674369857908a211a46e6825387d23cd20cec531182630446ea84bf00d60eac61f8f97033206746e680c120863d942038252897f304c6088031097d2eee5b891fd01ee03ac4eb810300720384025803b0a622eec038821f1baa00f43918eaf17864a0c3588fa1009e04ac1a98198978700f43938ef108a211a46e69105042e36ba5ddcbbb24ca37525ddcc13182230fc25fc4bf1b992eae80e902108c647e25cdc03d17333ac47544b71820a47f40758dd2897f410c25e84bf0aaf418c8e142a1897a101c2ab4227877635845cd8b990a82089c3878cd4844f08741508d6516e20ed41134ba786ea0ddc7d94b99854235941138b99174e356c5dd8d5f17562dc41d782f3055e246a5ddcb99044e102c00a8351067a087446480dd1a9e33525d3c217174e002c00b822717662eac1d74bb385e60bec0e54bab844e103400b8baa97330a846b282270776358420680170016152c6ad8b9903962e9c1a582f317652e661dd8d61054235942a58d5b044e103400b82fb03fa2e645d9c3af17570dd45d1c37704192e661508d65077635842a58d5b045e2e8c66a42a1877635845cc822119aa016c6b142279ac6089c5cd83bb24be3582113cb9b077635841138d5b0542152c6b28bab0c3635a46ae8d63072a108c6af82351bfa33525d5c2271ab60eec6b0854b1aca15045cd82a1081a0ffc5f38be50bd61b246af8d69072a35748d8822d19a92e9e1128bb319a9089e1508bab0462357c1138ba697670eec6b08b9b23612eae6b282171abe2dc45d3cd5d072a35a25d1c3bb1ac2079457342a197460a846b28b71174b01dc4414ba3877635845cc893712862e8c2ca893e97470a846b283bb1ac2152c10c8d5a96e30eec6b08b9b16e10a8610f82a10d9f17944a142a18d9e0a846af8d690d7635945d1821b1ab52e8e1578d5e8543357c6b48ba31aba0e541da86cf0d76359420680170542249c194822119aa01043958f6f041a08e457642a19abe35a45d18d5d072a1b3c35d8d65060e088466a810305412e8e6b48d5f0d9e1aec5d146cf877635843678b9b16e22e8e10a8d6497370eec6b08b9987ce358a367cd691abe35741da8395128d1b2636486cf1fd92dc63ad821319a92dae3e38edd0f923d7c08386c109c60fdc2ea49dd83da27725b1c07d096a116c0f187c10f8e3ab43a08edd22852d7e3508fba96b307642f88864965f0db47a28135165b1d643d244dd8f8e3bc476e87e71eea13723b4c42f0f821da44ed4b2588a248a23a7c1ed0e9d2c6e2ac856717d92b862138e6295af1a541864acd86a20eca28ac56b07de1452067c0cf0e61276e1f387c11de2422c3f3851924d50aee33182ba93b300c403a49d793b6367c4ec8da313ae471c6744ac987d637f24f1d1911f2249324ecc9e313b6276255bd1250059278e6d28c9519d127760168f551d51276e4ed8da103da477c6d24247a3ba44a421c912b03ce07bc3f18eaf009e0dc4052824693b7275c1098ce893b308646cf49d7807a32643f288491b4927467d982111d4d006e00d804893530bc4321880c9033191c21f8818934b193c19582b08fc31314286463d86b63c3a318c187008604a217cc65d05f20af2212c42524a50cc60738059053218f45e18acd066201b431882af187518f602c80e723fa327a318c04d0546275a2b6c3550db10a9e1f491b081cf0a9c073829887bf0fa41ef443b8b6610b43f042a78532084c1534331844a0a62153c2a705321b945e442a78532014c61f843b06620a9a21dc29900a630fc19883ed24f22772198c2130531016614c80590ada3a7c65c807f1ec2)))) (q (q (ReplayFast.packedGroup 6 0x135626a802701262a9a26ac09314d5134621e829506f61404046833d147a13442c48a3a89a3023419e829506f614045ed8a27087a28f41a889f909aa28c42fc89f909a2289a2fcc48107b628d226ac49509a30264519443d852a0dec280808d06a60d4419e831d17b610f481986ef0bda17ec26881570322135451389f9147e289451d8a3705ca1bf40ec86211019135633682f106c22a3c5588a590eb229ea1b0c2f101262d741b08b5289a30dec14a8501087a1bbc2fd9033011a0d4c1a8833d063a2f6c1db82df05f617e431284d509a11896336868116322be45478b5d16822d4c052864303a20dc440686fd0c4a45a2340c66d0536024c55a8ab114b22ab453d8a1f0dfa2a344278e7a8bf317ec2f68a27113a27e451f8a25147628740e885f9146e203437e86218c4239ec8f5857a8bf317e427e80450dba01ca280c18b1d7d10f6046833d052a0dec5ed843d05ca0bc4513443d8c6a02341a8833d063a0a541bd8bdb087a06441db82c705f6285426884d5143a289c44e86a9108a06bc0db8a390132178c6408a330c3a0f347ad44d581262c6404a802716a2123c5a744d1951e27e45588a5914d6074c324829b0cda1a0c422884f036e2a345578a7b0bc647ca21ec08d067a0d441a9829506f62f6c1c3843d0d02079435480db0d1e18b431b831d0a022ad44fc86fd068226a413884cd09aa13443c18aa919321d24020907919ea11c42d085971d4514063478501144e28fc32486fd0d8510f6347808d06a60d4419e831d052a0dec5ed843d101a2a3c55a8a6b0dfa4a141a0480d8a02289c51f86490dfa1364406450181262d7437e84d9135110f60468351067a0a541bd8bdb0d01023614a837b17b60e1c8c583b11e963c9c79f81570322062c0bc82df17ca10f434f88a90a0217fc500808d0d032d4c5568093146d023633888dd151e2ad44fc88bb14d60a6c32486fd03a60d043408d2f109e215c04682af151a09bc3c18e290e15237646e8a0d144d23760498b5d06c3190c37e84d906c21a0a2ffcb5b147a14960498ab28a0322a421e829506f62f6c7938f3f2316062c0bc8be507620b7c0c88f4b0a021aa434f868f02ae1ba433880db0c3a17442f185e709ee149453b8a6315be2a8450481d3036e14cc3298a1b103e153a292c5ff0a4a2c2c5448a4b0c4f029459745ff86520c945b4452593ee031c5808093142d1406454829506f63c9c5ed83b1058e10f431a86a90d4e285434f862d1e7e462c0c5817917ca0b7c0c88f4b070e17fc3138be501b613dc29284310c3a09942f185ab07ca23744fa8a051a5e10dc2808a130dfa2862280c03b018e372c6aa89f70a0128161948325145d27de697803b0a36371a4fac9f5140a282c4fb81b7064e211246ec29d0ce223745078a6106da029450f8f0b109e1a0c89a86451535287e0e981d914cd286e05291ce941f19c45408a5d15320764546884f2269237646e8847141e024c57d4a0f8126293246ec1d303b2024c58945258ce2055c20881c90c3a178c46e8525141e074c45a809311cd149645388af112e191437e89b90a49283e5078ff10126235a507c0a5108e473c52a91ae91bb237447988c7114a074c42345ff8d5218042ff8a1f1fa122a614a837b17b60ec4163843d0c6a1aa43538a151e7e462c0c5817917ca283c30085ff143e22a42084a0f852a0dec5ed8f4b1e4e3cfc8c58191031605e41d88be5058e10f431a86a90d4e28545ab869f0c3a179c45484110862099450d8a0f149d286e57f8a2d1639283e5078d2f1436292437e8a509437286c37e809315c9286e5848b3316922f9c56948a9919622a4049891c942b17ec2c04a078822189e2f3861c887b0a541bd8bdb1e4e3cfc8c5818b02f22f941d882df03223d2c1c390330dde3fdc2fd8a1f087a2d5c50385410bc63c5c8098627142a293c5b34a15942a286c19483271539286e697872f0d721bf46e38b09018e2b4a50acae516222d345f38a50941f0c941938ae48c4f2ccc58e8b391442285221ec29506f62f6c7938f3f2316062c0bc8be520661bbc50f83b105be06447a58671087a189c78b8595141e2bcc50e8b2916322c543acc1d90eb1283e5008a0f16da009c51e4a0f83a619c45078b4f004e289a507c759146e27e4506ca23147d1d6614d9135109e024c5468a7a8c4f189c3ac8a0195f229640498a0e8eb3074c33885ed0eb22dcc5ad8a3d168e20b414d80a514191d662f6875916aa20b432292888eb317b414d8759140128361b890889403074c33885ed1472289444e882d06e23d6c41585050f3a02ac51a47598536074c3389135109e2084546882d1689189e3388af3143a2ca458c8b150c920a6c0ec8a8d250d10f614a837b17b63c9c79f918b031605e45f290330dde287c2fd85ed07620b7c0c88f4b0cee01341c38a0d087a1d642f186271fda3d6c85c89aa8c4f2f9481986ef143e055c2f68a0d0bf208342f185e503a617b400b8f5b0a0a286c50086268eb30e1c14a837b17b63d2c7938f3f231606440c583b105be40cc377817917ca17ec2f68a0d087a287c3ac4a238dfa0cbc69746278c4e28aa3acc1d306da17b4217837b07620b7c0ab8f4b17b619dc0268ff51f123f441b485051356473450d8a010c4e28a44fb8a2f018e0ca4311462786da0a7433880a50f3a0b0441588010eb215ec09a8627018e) (ReplayFast.packedGroup 6 0x352a453cedb041e34523bbca8d0eee07ca1d3c67f054e0e9c025803900e20462392c00103711a1604b88a6874f0e9c1a086850cfe26a401883e90ba2276c3928e3e93b719fc1d390a1068126a633f88dd992a366a45dc3e71bf90e9e01c867f02320eec1d34725807a1c3c79a8ae70e46326432881e91d721f944f146858cfe00e408c86851b3601ac10d8faa874f01ac1f483a68d0b325433fc3bb1d0e108c33f8ac91a7119fe10c83bb1c6e19fc1a091f11d0d19fe1dd8e8702321034202806d00d634e46c983eb0fba00f474887230c3206a230dc72500a104661dd861b1d0e0fac3428d3902320d042068011080a1f7401e8e910e4618647ca81a91b25186e4d483eb02320d0450491b10cfe08b4673861b0ef60f1230dc11906820cc433f861b13520fac8d8822d08a2116c6a38be3081a102c1ff83bf080a426c2b08fd311b919fe08c8341042604641a089a907d628248d883311a960d048d88ce717c6005c00588850ef60f1492183c70cfe34542a0868f03fa072c7f68a0d10f51dee205840513b519fe1a0854b1a2a07f443d85430cfe22442ce888e8cff2f745f0867f0ef6214440c88ba941b19a432e888711221dec8944a0982320d0400884051d850c1687b8304935304641a08685054e3502454c40b13511a1608c852984260d0208cc15707fe0eec00585290d0a35047438fa900923a5c45481191bb234bc1f48a068d0b1a141f588850846223c42491df227e16743f187e703e2224475c8f1d07ba4af48b846858a520ffc1dd800b1a723ea402481191a5e0eec745888f23be3c6c0f688931c6e1b041198e8e8a5314a41f58529110a1a14445888f0b3a162c2d08891111a21ec90b86450a6607b442b881d192a154a342c8850b2a223a294c3bb1d0e0fa48508e3f110a282443a83bb1d0e055c20583ff002e002c0088015017a426474b85311f16480438d85291d8e20440f288530d0a224424a859909e6072c93e923694130eec743840b07fe02d424e8ef924cd281e0768b62940b22fc4938329128d28062188ffa93f30b247a1446f99e203bc69d446789760eec23784670c3d27de00a80d9068a037a4fac13d1fed27a628d92b2935310643638f5291bb14c427848cb9d521fac8c848c9a48a138a45dcce71e664872251c675094521ae1ae886a862346dc75184510a823924271425d84ba172c1068311046d22de7a388050a361ae4920826a83ab075438648a99c2204346a0489d8d3e402a435c4ed0f69200617d82911e190d3e1a782f30502425a32ac33101ce0164613462392161bfc4844621898e10c4676430186f20ddc031428f8c8e1a0a057c0a506ce3c2a056c0af015a290c310835106960a3a13dc37704f60eda147c28f158d02be05783011e3e2d92180c0ad148627a40c28093158d0a3e0498b64815f02b452189e902f22c1c0c28ac702ae0bfc5c4809316ca02bc147833b16de0db40638623012a2dfc2408b7c851f27a40c28ac7015a290c049923716c902be18e832916de0a241ba83b0815b21ac24f828f16ca02c405680af0a210a3e24c82ff0caa0b8c59889e9051e3d0c18046558caa2e142c98b868cab2df432a8b310b3e2e1a32ac1b70caa0bfc24680c316fe02b47988b07063a46e41588715100121ae0c589e88c4f010c039428385f60a0c1d84621a31627a226ac4eb1e35058e25d84f6811b06448c54069811a0ad41d481630d5201a4819886b052a087403841638c420a5404682b506f62f6c18e833d06a20d4c0b1806909aa189c1d4807110d70dec33b804d08621a02313c2350c4e1872406c19d19e51d6606384d915ae1e943a9810b833a042a361c0c7165d1a0687180648c4f01147ad44d583220a541bd850109aa1bbc316868f0392055c2fc84d111b6228c312c0c70c4d17e644b88b90a0f025c46144d587fe10147bf44d18132025444d42b5811a087415a4361916a22e40db88c8856b0a54034808d00e617e430086dc80d302341a8833d06f60a540bc83b705920d840348b97002a141c7ad804500e501a61b086010bf605e41bd8295076e0bfc17d82df02c61404046835306a20cf45ed85070a06142415a8b8b09aa1344034443d833a10f467e40698c0217ec14e8f5b09ee0eec03488cb118a225c45b8a1f1172029c1b58b4280d3219c11a806910d6380c0718dce89ab0dec14a8bdb011a0d442808179076e0d8428382ff09aa3d6c49085ff915a179e04988ce89ab0a540bc84d1808a01da21ec0e319dd0d860bc837b052a0edc17f8501011a0d4c1a886ef0a06134428385090c5a0724253416386f60a5421e8179076e0b1c0b1860100ae09920b1c4d5087a05e41bd8295076e0bec280808d06a60d4419e831d17b60d840b1450b80263eca1b0c29506f610f4280808d06a20cf45ed86e909a2227448780931179058e37785070a0614240b18a27113a27e450e8f5b0bce211404c81af036e28cc51c8ff50cca0f342b941638a162a3c5a9816306c1142e049850a8a4b214489a450b8bf62ad45588aad14d62aac37e8f1307b606dc5538595155d13561bd8295087a05e41db82ff0a0202341a8833d17b617fa268c6a70d520a542858a06887b02341a8833d052a0dec5ed843d09a213542928b5a8c43023414a86010bf3087c30e44d589a20a541bd808d06a20cf45ed859d0b3e135458c8027169d)) (q (ReplayFast.packedGroup 6 0x1bec1ed897d090e25c252bcc5f072a321a52ac8e714a223cc24f80971131294637d88f9225e23fa51dc6c5144e0ae403583bf147629448978ea10b4a265c175870312fa140c27f88df12e202ac3fb8a53891e2592528c6c5144e01ac524c5e50b0e265a51dc5e9144d1b1636286cf144f1b140358a27147627dc2d0858d143226445248945148a251c37e893d149f13fc526c3db1275292e4cf86f51339292610a82b900d608e41dd8221043e29246928ee71c8d29261ca91df1ca5289e15c86c500d60efc47588fd143a289c3808ea111f223cc47b859d11da13fc1ed88f085731b1415c88eb081a005c106821f10c601ac5138ea711f2291e30b90da857310341df8017080a468c106821f057219d42cf859b1476426c35290948573087c2068017041a1b1403582b9148a3a9c86d8617128529164a2894915b2250a15cc06b0572161c4cf89970dea17944ce45878dfe1be44d085e513350ae610f840d002e083410d806b077e0ef47538f0921b6185c2c382b90cc2247c4cb89650e0625f489a850309fe213c46f89711dfe46e2521c2af1c2d0e161c28efc947f01ac51b86ff0dea140c4cf4a3d80d6251c4a286f10dfa2524281893c947710341ff859f0b3617aa47ac8e91c8e0e6c6fd48e9872a0e5c6f748d591261bfc44846c5842a103400b86c505f6087c5184587881a0ffc20286170c1e161c2f548b5938e327a362c6c510c7179447c46c5842a01ac47e88f90c2e1b1447d86f10dfa23fc479837b0dde140c34786ab09fe235447488f10156218c17988e7064e440489a486386f63c341d8815703120c7436188b48d8b085447c88fd0ba216242c982ff11ee23d4299864b0a9a20744318a33063a0d4419e88b511d21a5436284d909b623cc24888ee9473061c44845258fda149251bc6ff0e0225fa51ac8ad0dfe227a519c40d002e28c684b8a2b076128be10f83b0945b0044202806102f20192515c375041928a61638eee944f23f437a88fe86570eec1ca832b1c2e262c0db88fc944b06444474a238cee1a7c7f649a585c22692510c40d080a200417d89c30c29287e4ab89590de2256a311c6231201287650d88fc932326444c94a1b91d61bfc47d499193221bfc4a04a19926e255c37f8958942f266c4cb86f912852856144888e8c370fac30d4a1395163a042908e02941f102c1ff8499093e13c2506c40d08160bfc60b83b293ef26644cb86ff12851dee3bd897c93c7224c0c3898091bb0eec1f58e808ef7266437e89968d6b246437d892484a70cc4612422793361bd44cc4169804e22aa0adc027115d04661f483c680d705a408c815b1a8e01ac3bd8d071ed235020adc11902d22f8c5ef806b1a0e1dec0ad83ff077e0054113811719ea35041f38fcd01761c6c39e86b525c1089e0ad83bf077a04640b48be317be47e420583ff09ee13e40358d070ef6089c67a848f1a820f9c07188c0844f056c1df83bd023205a45f18bdf23f2102c1ff84f9081a10144fb416982b6102c1ff801502d2089c22892af044e1dec12983e708b63a5a129c77b192a499a0b4c16913c61dea113c2530ef505a60b4877b007a1c9c778825a82d3089c07288dd0ef600f4394876302b604640358a0f142605a403b8a0d142905a620583ff0022101402f8877110e04ac1ae835709e221fc28c809702d128560ad83ff077e00546628cc125c1284e3bd803d19321f943dd8e96941f046403584cd0246116c46149f79ff23caa46ec2270ef600f43918eaf02b6237486891030256229c4f1cc951bb1237646e877a914f102c4fb422780d6229c1138e10914f01ac3bd815b114e00c410f815a914f08ac3728e148ef70eec3bd83eb1d0d1dee1dd877b023234e48d98e868ef70eec08c8d3900d603dc704467f896a1f620adc8a7023219fc11389e30682056c64a877a82b719fc4538119044e0eec69c815b1b250e9e33181ca844f04640358d07074e452c11348a780d619fc1dd88a7141e32547044a0f8cfe229c0358d2f01fa28341a083b5072622fc697839301fa01043958f6f00d604640088405200a09ba506c0410e463ae420683bb080a282483481f7249a3a442ba9054941300442028279051a0182453c06b023219fc20683bb0022101469c8d0707ce229c0fb8d4d1f260a3482a857523ea4932453c11900d6341c4538d2e93c734bc08c806b04ce0e4c1da80731105229e1a083b507262e9233fc3bb1d0e04646a0806b20d2384208cc06b0232384433f82130682010c10e8d2f076a0e4c4f1467f84260ffc0058049023201ac708834123fe220c1c9916e8a53026449c41198a5201ac1dd81191c120e9c33f806b0232108c1dd88a71c11278e07c88be82330874133806b1a5e0ed41c988830232010c45f49a987fe002c1a88048914f46343f38f1d1d9208cc6f5467f9c2a44b410c8dea874f01ac1dd83e71c11046607c8d2e80d704641d380670cfe0fa4453806b0682366c8ef81ed043235da1d3c67f074e0fa4453806b19ce00c410d83a700d635041a091f11a29229e33f89a9114e276e57083c5078e109c42487e30fce3ae478e8c589353229c03583410cfe10342028e9d135238fc88781ed1d36185c55b49a9874e08646a048a7809601ac1a0811913ba3aa40388eaf0fc6464410c8e3e80d70e9c33f811900da01ac6a0877b87d2339c3bd88a7042a) (q (ReplayFast.packedGroup 6 0xcf420680170b26002c2cf834b039608342ce861d0a9a097c038887a8a9b05a430e825f00e2153444545e3851605a430e85e30eaa1b6c42b817900d221c242bc28b02d218742f187550db614c403580170016004400a8fa9046e2e9c448920107621bdc5d988950d3e3c5a3aac5e3051605a4035840d07fe005c005861d0eaa08141bd8f2700d218045ed8857009204347da4857881a0efc00b800b077a08dc8d0820d0ad23c223aac3bb1cf20ffc00581910312012444986bb0bf339f469245e3851605a4035834b06a218742f18191031e22a22f1c33d06a6103400b82050b4f1804106459991a2233c37e88c68ac30eec21e887689af0eec16fc2b90a6210f215cc19d0ea905a610f8168840b081415c89830de2260215cc6f70dfa2682102c99d133e1bcc4bf4169840a0854206801702d20bcc518416982d2178c16f4169842a081426b82b903ca1b141da85d1044205a45168071112221fc4459135036e215c40e855082d30b7c30b83bf042a0814514858109ae0ae40f285ab07ca28ec0b4823903da0eec717826f1f46455226bc2df0bca0b7c33a804d09ae1a1c7f6454d90fe153444244d7840a085410f8a5e85bf17441dd88b5081a0ffc16f85eb0ac2169c10282ff0b3219d410a840b077e3fb452f834b06a20cf43578f0d145e255480e88dd0bf2062c24c84d68bf30ae420581c90bf226e452a4a2f8696127c5174a5f85fe10342058f4b180a0ec2517c2ff081a102c1a8833d0d5e3c340c888a990fe21d404988768b4f10341ff82df0bd615841028215077a22a453085a71e5e0b5c51745a794be169a530c5d1077622d252fc40d067a0d441a5806b0ef6102c357837b076e063c52cc91f1156291e04988cc915310341ff8205042a0eec20282cb05863fb42d38351046a0ea47fc843d1199169e035877b08160ffc0058015076a3d040c8817d01b20124454879111990b7e1028215081a005c1a982df05fe28c216fc215040a0d4c51482b903ca17a483985d1081a0ffc1df84050b4e291c2c08c9306ee425c5ed82c305be0bf4840891f130e0eec1de81b70ca615443f6885114b2259452ec66108e1296604b86831159291e15c81e50bd241cc1028353042a10341ff83bf080a0dec34f8bdb07620b0c17e90810f6a291648f86cf9156025c4b245fd91b2142449d454d877606dc1f58e2e840b087c52e86cf0436482c2fe816900d6251c4a286fd127a190c15c82ef0cda296449f8a4513ee174410281e1124e250451e829d03a614cc27f88d90a9a24ec1b6881d01561e522fec16900d61b3c52e821b241629144fb840d002e08345238ea683c30efc2fe81e08d9f05a43674a5d82d21b3c0b48911057207943628169128e0ae411083bb14b224fc0db8e231a160cbc38e8e2e94b305a42f1894294af031c6e14a3b877608547298a3b00b6088468c47e187b6121c49d438d926e14842cc89f682d3085403583870fc20e340b4858714770eec1f58e528b0f14844fb859912a914862ca8593143105a61dd8215071a394c0b48233065747f468c416980d61f8410a838d02d210341ff85eb0776185c72c8e530a420ae40f28e47065628ec52c920b14ae26044ce85870a06102c0088405002a088468c8bbb1af6475402f8205030e14b406e8b710e39295e03586ff0646292c52b893094b301ac49186f5064624944878a57a1b63a9a51dc701144e482c4914521877610a411a8d191e9a146c9328e5482d30eec10a838d0fc201ac20683ff11d237bc72381690bd608d430b8d191cb2394c21485211e9905a603583bb042a0e343f0838702d216542c98e5307d628620b4c7e1070e0ae403589f70b3228ec0b4895494ab056c4ac4a3b80d61f841c389f70776127c5078a1312f90e3603583bb072a0e6c1c6821f1bf50e3615c87e100d60e3411385871496167451d8a499486268437d898094871c0437a8982947728ec4498959031a056a51dc6f5112a256c0c68847804e22c21c6c2b90fc20e1c035840d07fe0e342f589f71332223c2cc870112aa25f40c68168871b0ae403583950fc2211c2ce838d0e02256410f8e4a871b1f841c6852f13010e3615c87e1108e164c2c4806b071a0e5413485d10a5e24144bd89792066192c29986ab0a9a24b49098816908f01ac1cd839504d20e1c1df86231d4240cc4c8868f0d56074c5138847146e1bfc51f84ff112224c44708973030e02ac36188ce908f267444989331302061c0bd818d11a2238c42388ae944f1c04381899c90c728dc4ce870313011f8610a806b0776218c3f082a30cc60d645138fed0d3e2922513cc63072a322a3f0c2b903ca085436287e10776289c3648c6303da30f23f0c2b903ca1b1410a83bb0fc20ae40f286c510c6085403583bb11d20e5470b82af12421c0c297891890c719d443182a30d92086c90548638cae19d415c81e5042a174403583bb0d8a218c24d88b50d923fb43f0869f072a290c35a486385720794362806b042a19d41dd88630fc21b24513cc5f03da30ea431c3bb072a394c70b83eb055e244a3f0ce4703da388a362c017001615940e542b9842a174403583bb080a0ae451386c5147619d432b88630922120445a8fed0d3e1f82431c86314aa23bc2cf896490c719d415186c91cfe218a52ac6750cae0eec52a859f0b46164410f8a571fda1a7c4cd8955131e) (ReplayFast.packedGroup 6 0x2c28384f10cb6429c2cf81ca8a0f05cc29285890b3a25043f08936838b032c06484cd087a05cc27584ed127a24e40e2894287b316e489a41c582e624fc32881af02d201ac0e289450dee25242dc869f226a1b5c3318910838b005c005859f02df48dc0e540cb819210f40b9816900d6032c0b784eb0cbe1b5c49e869f12921bdc4a18593128905be0b9894302e6251c0b4806b077e0eec1de8e790d761adc6448569071a165c2c9858311d625144a086f10dfa0bbc0e983db129224f449d8f090a12122445e8926819706bc21e8173063a0d741ab81c5128e2444475864f05c60ac43c588510a4a15344db8944819310f40b781730192141c4a340c9877601ac0b487890b2230c40b980c90eb224fc06588dd11d5032e2cf894281930eec03581690f12164461886b102e621cc4a289f70de239e44a486b911d216342d08597128224dc49f83db07b2174c49d850906ae0d1445388d91222249c6e781b50192032c35f48e982e601ac4a286fd127a1bc44a486b113ee286c46e893f071a160c3cfc79f128123760db835712211e7e0b98a4e8f1301ac0b483bb18621ac40b983bf002e002c1de8789128a27dc33686f10c861bf473c8949127a1ae43cf927d14360e342b4858305de3c244a0892703a60f6c49d8509091222f646c8c9b113d1e7e2d088dd126d1e261dd806b02d230c4292854d802e002c2c9859f24f914960b9894282df10f41dd806b02d205bc61883570a9a085c292454d877601ac0b486ff0d6205cc4fb854d1e0e0a34448454d80d605a41dd86ff146e0e6c51c91308a4b0eec03581690b221c043ac852512fa261c48f848712e206dc2a688f88b2338cc35c8e308a9b126c2c8895507b6263a292c1690eb201ac38083bb1cf21ae4718859f0a4a16242ce854d036e23cc47b88ed07b6121c478454d9232247448983db090e245a292c9790b1216744c2895107b6121c4b7416f8a9a05bc21e817302d201ac1dd8a2713ee267473c8a250a4a26e445e81af0776005c00588e911ea0d5c1a2822f24fa248c499854124220d8c2ee8789106a20e43cf8edd1fba28bc72a8d1909c23ddc8604a2f8736010467e4525835e26744fb81c3038a1634491898b1322192429985250aa528b628188e2945709e48f94a2980221014281805e93c7103400b89e2944b01ac0b989f702d2103400b89b91126278e021828d046e01cc30e8345216126e651389e28a3b289c4c089f706ae14744dc8187112514761cd8397117a14724dcc3bb1bf623a445ec28d112505be21e854d116605bc1ab920a82df22cc454892302d21d644c583bb11fa06dc71888bd00d6102c1dd8405093e2604246851f1bc205bc28748bd87760ef445e88c58cb611c245ec8af012e25a23acc3bf07761d62459c857002e002c45988a9039522d604b88ae91670d5c91b48a98b3e266242bc59313311d6632c85728c4b14cc2a9454d887a141e0b4835d0db510f60b9816900d622fc21e854d119e141c38086fb11a2234c32b91368a0f141c45c854d119e48dc10b82f88a0f231c2a688cf087a0eec1de8625112e1d64468865708e2141a3acc2ab0a9a233c21e8173117e05a403583bf07760ef435886f51862234c1af8f090cb6141a312c54d093e233a2a6c43d02e622fc0b4806b05d61bfc38186f911a2231c46991370a06198445988c309fe3ee4462443d82e622fc035840b077e0eec1de8011080a005421e854d119e1c0c37c88c711a623342738677225e140c34f804d1186019406c88b323f23fb47538663117a22e418f8dc31b0e025c096889710ee06346fd454d82e622fc21e816900d60efc1de86750a9a231c37d88cd11a617e602691f9113915360b988bf087a19d41df83bb077a139c24f88c3112e14c461291f9246e025c45c443d80d6102c1ff84f711a213e437f8491119d05ce21e854d144a05ca197c99713361bc44cc4173887a01ac19785f902e61d64312897d133613b437989988eb31d6421e816900d60eec36d8c31133118962a6832f0bf206043ac843d246e29122fcc43d0a9a0cbc0c0875902d201ac3bd86db09da3c7c52241738a9a1d640b4889d07fe0cbc0c2817300d6102c1dd85f9090213c461888928bf3102c202850e865f1d642a68157087a05a420583ff065e1b6c78f84f30cc21b5c34786a50bf205e40c588cd123e24bc46f88ab064a18922fcc40b065e1d640b483ff0db613cc33086d70d4a10f41dd8f1f0a9a002c7d488cd123e24bc19285f8865f1d6421e806b08160ffc005877b09ee48dc42b8049077623344cc891f065e315242bc06b087a1dec3ac92370a9a062c52c41c98816196c0e447598a9a0c740ab843d081600541a8833d06a6233406e892f1332215c4d481790322237c3ac897c90af233420583ff07760ae451284f68a9b153421e8a14874f005c005865f074d1d561ff800b051201222a6c43d076a47fc1a5833d0a9a0edc17e8a588ac322ac049891e8a9b103400b8ba2887b153421e85e3052a08741da443d8eaa15341dd806b0816005414583b523fe0cf41a980dd087a234446786f111a601a42b047558516153417f89c3081a005c51583b68bc726a414583b48a9b05a42f182ff0b120a2c2a6875513523d2c84b83f10c391d562f1854d0516162417f8169081a1014034861d0c2a087484b454d82d2178c17f828b1466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec1de82f71eae0af48fc822f181e03ac5e2416f8cc61a941a186d6822f0eec1de8a5d02d21b6c0648359022d05962fe897f0cee1a7c18f804d1fda1984331811792ce032e04c8920819305cc035840d07fe0efc1dd8017077a10f406480cb022e05940b781c509d613b42fe86770d3e0a144bf831f009a44bc8fc8fed074e07f40e1428580d605cc21e80c90196045c0b2816f038a13ac2fe869f0cee13b40d784cd077e0ef4175870312fa257c026864723f23c5c29285b90d0507160d78017001627dc43184e9038a28740e585210b0626440e982850dfe25a4491864722320e54422428593ee26740138a351122060c13cc28d25c907164fb85970b1a26440e2881f0fda1c544288279124226944ce42798dfe44d449141c5838a1bfc4b4898b0a66191c2a941c5931226743258624838723d488a8fb482df05bc0e1811682df05a4035816502e610f406480cb038a045c0e389f7002e002c93e8863077614c447a828d11a9059608b80170016059413c82850b2605ba142c1650196032421e816900d60a14275889d0d090a1613c8117019205cc035801700160a1c0e58a0f05090a1e0b2923684f3059473f806b0b3e032c35a859b022e06bc06484cd087a22cc3808278850b161c455802711f109e648f897d130e194c4d284e9090e1e3c4b289710fe610fc2304165842e045e08b82f9022e032c064843d02e605a403581650dfe14740e2c06b09d60d6c0e24165822e032c064843d02d201ac1ab816509d607163318f190bf90596035816902e627dc0658863071a10f208bc0cb019210f40b9816900d60efc1dd83bd038a15042a6828513ee218c73c84e90cd605944ce892114961aec78482791452045c71181b7050e287208bc3bb023a045c08f8287143606dc6f08dad1a1643446b64287881a005c14341658a9a0a1421e806b02ca032a143c2870a0e0832142c54d0196032421e806b09d60a142fcc97d063f1c0c4cb428580d6032c2a6843d019213ac2fe867709da07140b483bf07760ef402691f9050a1c0c490831f036e17e41438237023623d218fc5fd07fe0eec7118397063e378449891151d4d0a16026806b0bfa19dc34f8fed0c8244bc48c897f120a0a1447981b704d226b2142d12f120a013433b869f1fda19040b4858d12f607642c6897b05c20a1434145fd8bfa260c37c897e8bfb1c0c37d899e8bf323cc38188fa8a9b032c064843d02d201ac2a684eb0bf217f444e86b50b3e23cc37d88fe8d6b05a42fe889d087a032427580cb00d61a164cd86fb12f917f633a80c9087a0efc1dd83bd023a30948fc45f98a9a195c21e80c909d60714065816900d6174c31c835d0dad174e32b8675077e0eec1de91f91fda227435286b5036e388c18f892d0df624d22a6c1c5019601ac2a6892305c2194c45488fd036e26642c4899303a614cc2a9881f0e2a1df4158839503e515360e280cb019210f40b4806b07761c042a685d31cf21aec2fe85f9123117f60358169077639e435d81c50196032421e85f904f221fa2fcc64b077606dc71189a5022e047c3c68dad1a16207401b807d0082154c39185350e11174e3258701099a247c4be8487036e13a44b889a512ca10fc79b878e8a9b032c0358701019210f42a6891f12fa13a44b28591812e127c455454d838a192c065806b0e020324266843d02d20eec73c86b30b3e239c479829b09d2121c47788f10ce610fc23087ef0fea1c5c38a85451349071606580c9087a05a4035854d038915a634289608a9b0efc1dd84eb07b230ac292c9790e0626221ecc3bf077a19d43ac89790df6261c2fc898c838b032c21e816900d607144c58701130e25e413c888a838b032421e817302d201ac20583ff077e0eec2b987590cca27dc27881c5071b224413cc18713c50716035816901961d6421e81658dfe2892065c0c902e605a4035840b07fe0efc1dd80cb02ca15cc3ac865f0cca0e344a2894713ee13c437885830f3e25220b2c0cb019210f40b9816900d60efc1de893f0a4a01340b2894709d624f413c88eb0b1a167c4a089450dee252433b912f23f224040e281d9122244d4142c84f104221942f682870c3909e60b9893f02ca251c21e835d02e610f40648165128e13b449c865109d624f406584cd038a24440db827907b2251213cc0cb02e605944a3843d0a4a05a420680170cae1b5c352820d04f220c411b41c582e605a4035866324161b5c4a2869f0dee25220b2c1690776149473c80cb019210f40b9806b0c961aec35981c5128a19b437886fd129224f42748939050a23ac51582ef120207440b28e23190a15140db891123da227c341884f10a22a3440c85fc850b032c064843d02d2103400b8287050a04741a289e3041a28a4283c3830c023612142c0cb087a05cc0b48285110507160b981690776149473c806b0d76032c064843d038a167c47541c582ca0eec711920b036e24420b2c3bb081a005c08e8117023e0d1446e8de11b5a342c7b390d10e5635b47b78a0902ca385a065c525087a032c0e2831d02e624fc1ab89110ca615a42a68944838b05cc065893f035e0324266843d02d201ac1dd81c5128e192c2928e790d76141c4a286fd127a13a449c8569038623ac2dc89b68ad324fc0d78017001624440e592110b1a1e344a0881d0c49141e0e285250196032420583ff002e) (ReplayFast.packedGroup 6 0x9c45240af8196060c057415d87b625ba057c27900d60efc1de8227120e237c248848706ca25944b88673057a261c2cd865911f2127c78482e703a209a4455892f02ba0a7419180af07390af606483c304fb126c4aa4183819609e406480170016004400a849b030623042c98613078612444614183819609e424d8011080a01940c182bd04fa221215ec49101920af444383c30b26222a15ec28d00e9060e06582790936060c0c3888510ea167c013887a8573254c2c688ec84f301ac37f83870022101446789f710c6059451f827912621aac81980651472224413ec28d0c4d09e603583870dfe09f451a806b10c6060c1c389f704f2224213ec3230d2a0a741c3806b0dfe218c0b282bd147e23841b389f705d2057405282b90ed604de09b85fb0c0226440ec8622826f073403589f7077e16044c881d903a6188c50e838304fa09940258137165a0c2a15ec67309fe25ca15cc06b0dfe28fc470832306ce1e8c78241fd819201ac1d3895f0b260f0c4bc4173930e0f0c4b240cb81c201ac38080c902e607f426b80cb05720e9c2ce83e9129d0ae61ff80e1071a103420292370cea0a8c32e8fed1ff20674064849f093611bc15c809507da252a15cc3bb1146228422d89b083fb038403586ff070e0324431816502de07f415c8967012a28d415e866713120f0c24e8a18857b0bdc4318f57057a08bc433818d11210ae61dd83bd050f19a423841fd80d614ac431417381c201ac3808173019605a424f89190132257a0b9c6ff070e218c4908093013228d4249896682d3134448a80931145045e4b28099123d032e24881c8819301ac0b980c9019607f415c816903860a1c2488116850f01ac0b4828701920ae437a8923062a024c4574315819601ac0fe816902e6127c0e142878192032c15c81731222024c04c889f093224e20e1ca491292251c379893c82d30ae40fe80cb0cea0324070817302d201ac206840b07fe005c005865703860d0c279831509320a1c7f686a506be167c2c981cb041a10f41ec85d314a110f64888093113d0d7e3428942850f01343428286868714ac0e1431583860ae406580c901c2102c1ff84f31232126404988a4857305a415c831506b21b6a18ac2b901960a8c33a83bf077a47e491b42b9819607f406480e100d6102c1ff82b90686290c2308314868701ac0fe82b90196089c2c4859d134225644c986fb1302121c196c3db12e90c560b483bb00d607f415c82271cf2103420580cb0cea0a8c32e8fed0d5e03241968a431cea0c541a142b9819619d4151865d1fda07f406480e102e605a4035840d08160ffc1dd84051292251c379893d12860d0c2488e791ff213e435d8e7483fb032c06480e102e6102c1ff83bf07760ef400a82b903fa251c1af865d1e1203744938343127a13dc26c8dcf1286031c2ce858911b224dc4a0850914990d7e0b982b903fa24444a380cb019203840b4806b077e0eec1de84d718620d7c784865b0a510ae606580c901c205a420583ff0cae1a7c51186d50546013429584f3093215820fec0cb019203840b4840b07fe0eec21e849909f20ae40fe8e791d12136c4b242b981920ae4065843d0932248c04c8968887b10f406480e101960ae426b8169077607f473c856089af102c1ff84f708c3124427c41fd80d61ae4064832d02d20eec73a81fd0fe2380c114839b1e0d10f606482b9115e024c49142b981960324070840b07fe0efc1dd83bd002a197478480dd068613dc15c838d01950e9e4cc870112f90e3617c822f246d0d0e06580c905f248dc11784d685bf198c51141c78bfa3e02065c0c901c205cc03580cb038e25144a386f10dfa252449e816f06860b7c26b4343819203840b981c700d6032c4a389450dfa24f4378894902de05a41dd89f71cf21ae435986bb06860d6e51e88d88687249c070840b07fe0eec063830d1b9e1e9427c875302160564190c493113d071e0b4806b02e6032c4fb80c901c210341ff80170016218c0b2816f038e0124146861d0c020bd610682df843a3a9a0e3c0c901c201ac065886302ca05bc26b41c5881a005c2d3416f8816005428180d882cb292c37f86f91341032e06480e102d201ac20583bb002a032c0b282a30cc605bc06e8a23038e1be42fe893513360b7c1518663144603841ff83bb001601241ac828d038a23d40bd88e4838f0a8c3318a2302e605a403589490dee24f417a835911d61b6c15f82ef099a139c0d781c7127224fc14786470b710c7e0c68882850b19dc34f804d1fd90596064817307760ef40b28911050a026452e8938850b01ac0b980c9050e0a144a486f7127a139c2944287809a250a142c69f0cee3fb4330852882cb01ac1df83bb077a1c0c37c81650cc211c427385fd12fa19dc34f804d1e5505960b281c283fb032400a924703f9070e0b486db01920eec0e181690db60324070840b002a1a8a0fec3bb0387087415c41658192038420583ff09e60594070840b0776005408b850301b23a9c0e181c5121e026449541c58642295a0e1c8d70132236a0b2c40b07fe038427983bf07760ef400a86d1022e19dc2818f0923f203640268c0d11be031c497411792d6026449240cb819205cc035894502ca045c2738967019601ac0648173128a0594273896701c205a4205801502de03740e180951159070e33182a3077e)) (q (ReplayFast.packedGroup 6 0x1862978060822f045c44d88b9012a245208bc1691186025c44b406188161014030837b06f2144a030c06100920bfc1d8811706a201240e4833d0b26018400c840d002e083410f859d019247cc15e417787760ef4462411780c2012417f83b106a22f6c0e48117119904de0a0860880c3103413a89eb00320a2c4cd8049019210141bf8ee107d2163c4aa404980d6012437e80af00c214bc49e410b830e220a06cc0150816037c05788d9124e1a5403586fd127a22fc502830d018e1e8c3d287530216136c49c832106da0a7400c80af129201ac4fb80a5026e45ea030c06b00921bf400c80170016004400a8061040a1dec034920080c301ac37e817701c2055c205801502fa06440c780d910f2225443a806101962202030c0a50d2a01820bbc1770312064443b4177802e002c0088015118e061490040cb867a3a9a024c019015e25144cf837b00922f6c057894500d607f413e877a809302bc4a2804902ee07f44678921015e2514035877b031e089a024c0af128a248413e8049019622b20bbc185112101264bf80af128a00644cf837b08160ffc005801505fa062c0bb81810762238406c88cf09ee012426c833d1262031c40640cb912206142f34019815e01ac37080cb040a0cbc00c86f1128a070c13c827d8322224213cc06b0de207f413c837512420ed41db833f05fa17fa13cc06b0de22484348866f081a102c00b801512620dbc0fe83b506a2233c06e827911f60bec4e1820c84f30c9c14d82e304fa24240e88279076e0de4470830d018e1e8c4eb876b02b2026405588ad12ce120c4b9427d938609e617e8227812622b20e1c0cb015e01ac00c86f1128a1b841978205081a005c17981c3138607cc10641fd852a22420f9c2f306ea4a8a0e1c2f300d61bc40ab817d031e062447088ad119e02940e1893106ea0cec14583b083871a44030c3290d85006603580cb0dc208140578947038625a400c849d115e01840c4815b812a2342030c06b01961b841978205015e251c0ad8061069a07cc7a0406183fa01ac06586e1065e02bc4a3815b05e6270c1028019081600442028015090a145c1bc920d076e0cec14a8061172d07f603580cb0dc20cbc057894703e627e200cc1c312d202bc4a3815b05e601ac06586e1065e013410280c9077e0eec0088015143e0f0c4c5866703c244cc0fe818f01621b8c1d982db14fa0cec00c41fd91a225a404a88ae8387032c057894700d61b8419781c303e70a5444941c38dc201ac065832f009a02bc4a3815b0cd2078410282f303860eda0f0c40d08160b5c1ba8a7e83870644449415b81962674057894700d61b84197820512460b940ad82fb052216344c985971316498c427882116b2242c1bb827b0dc60624457809311a1056e0658923015e251c03586e102b623f44c581b7133a1924172820524c621443c582b111260c74046415b82b625a4065806b0dc20cbc10285830b2a264c50f847d0659056e065892300d61b8419782050192056c0e181e10b2a0fa450f41e18b56127445a41c380d6032c370832f0192165c2d0898b0786287a0adc0cb00d61b8419780c90b06262c1e1858b12b1032e37080cb02b60596151816482b701ac0ad81c3092225942c8891e83872664379897c82b716742c9815b13161b84064840b080a25641e18969038607820adc593009a032c370806b0de6056c4bc8165093e164c48d84910ad1056e2ce806b0de61b84205840502b6060c0e1895f03c3120428641c38922121c4ae83db0b12258a0c1c94f0922252a0adc06b0de6013406582ff0dc203241e1894f0b12167c4a988ed02ca244c0ad84871299056e0db82e303a601ac37980c90786253c3258691087e056c38a877d012e0ac40f988a1063a099c4da41658cea1034205865d1fda1abc19d923682b714cc337882b0c522d6414d829d1206244c49482810676425a065c6e1015e032403581c30922250c49c8593093624fc1e18936815f03240358387015e1b8437a81c302ca089c24d84910b2625644b483c3131502be05789a100d6032c1c3899d05d6056c4c5864503c24a240c141e1815e268403580cb10c60e1c4ce82eb02b6262c0f08a19090a25d4322866d0a060dfc471893306ce0a74055879300d627dc0ae85a1143907864ce80c900d60f0c4b49263109e216441081830a06238c1bf893303c211f44ba41e18cda02ac8e781cd80d60efc0e6858107b626420c1c9f70bda18042fd862313220764432415b80d60e1c06580af134227dc2c1899110c6056c50c84ff065905764fb81d303a226440f0862282b7032c03583870b2a27da065c0af10ae02bc064806b1316032c1d3849b12b20f0c2488968819702bc4c580c90b3e167447e8959078625a424c815a815f01ac38080cb04f2060c05780cb04f2032424881fd04fa126c0f082bd090e40cc34786ab093e167c173815d12c60f6c4ae415d878605744c242e791da252c4a888a1129a24a44a982e703a619340538673087e0a741b1919684fb07f4064817304f907f603583870b0a164c4c7848712e20f6c2c340af819609e403580c9015e07f42488503044e126c2c982bc85d331d44a942bd92b626341e1896a83fb01ac3808a490a1225b403583a70b1216744bd83db129d02be065827900d61c040578183874e167c479806b074e16744a781fd0932) (ReplayFast.packedGroup 6 0x288c44886f71129088e1a9806083fb0eec1de847083e70a2c44741cd8cae288a0e4c661144505f677f881a82bb0724030815d0196223c2f680610d3e19dc1df83bd009a17ec31f888d0cbe195c331888b112221fc41691eb2269057644a888f019205742ca83e91109057622881cd1112032444580d902fa21f40ae8b590b1622320aec45103c222440308821109e057443a828b06a626d20bec06105020ddc1a7817d10fe025c43a41e18192164c24d80d8839b032403586f71122223c2c9859d01b10726228887b111e165c06485a101b1070e0188d18834b1a541b183230615063e16c8e528317076c63f8264815f02bc02489468033012400c89a083130d8c191839e830334043608cfa816312f4058417d85fa1b8a0bbc677135505ce379837282cb0d7426a415d85e20a3a0aac2ff1e19042e13081a481bb039c12940cb86f63bf2024c6b1009102c631b90e6815b4ab429d406191260126030806b015a02c4102877b0092102c1ff8015051647fc15a83b50b3213dc2f1833d01ba219a058c0b1093a006402480610196042c458815d02ca0ed409591ff067a229c46981591269042e065812b02ba0184024828b076a47fc15a833d114e21d4440815910ed032e0ae80610092032c0aa828b02de0ed4085833f13d90556058815d015a01840248019133e23940b28379076a0edc18e82fb05e623fc4928595108a06dc4c640cb82ba018402480190192032c472837902ca27e41da8155006205cc11a88d30a56219a0b9c061009247fa0b2c2951129032e0ae806100920594065810b13d9059614a850310f105760588061009200644cd837b02ba247c0f99133125e23340b7849d1156056428188de82b3056406389d682bb02c40ae849d11550576058809714a502c603080b1142a018400c899b06f601241da83b705fa0bcc455891f06a2291a058c0ad00c2012400c80c9009a02c417d82911002163413d83b7133e2654486837906ea0784336864303b2239449a8597057a19a449282e519360572058c06101620594034888482cb0fa4064410b9e1a0b1c300925b056a28a2058c10b015a0184024801900d6287c47f80b1124a0594486828113860ed417e88b106a2024c4694165803201ac0568a1f11fe267c3218061009207440b282fd02e60a2c1db417385de19b41bc837511ca24d42448977136e02ac8e7885882cb211c47f40b1803201340308049081a102c0f986670d5e3fb416d80b1108d042e0568019019201ac08582bd143e23fc013815d892622c2085c15d00c201240568069076a0c7408582f3112221ec44592b910fd05761458060815b02b4248806105fe19d402480190192057450683b3059a0dec7f6865909360af20aec0ad093602b42488061003205740b2896b124a127c04b88b082bb018417f80491e1a05743aa8043135105760248061015a0bfc78680c90922057411582230eb203620aec04900c20bfc0568011080a09fc037850300c9036644588850786221a056c06101b2012417f8019015a266c1bd8acd0391036605680d912aa012403082ff0032266c786837b076608ac0ae82230eb105760b980c881b3128403082ff092a012400c80ad13360dec1d980d90696247a06cc6cf015b0184024801901b205740bb80ad09421254458809712d505de17f8f0d052a1674442415d80c20bfc0ae859d0b26013433a806100920064064840d08160af4492865b03e629fa0aec06100920dec7868211076503661f2806105fe01242c980190192036424c810b0579036603082ff0092006406c88b102170a2c78640d980c20bfc02480190b3e009c47f8f0d052a21ea030c0af01b2250c0c4889f00c2167c0c04061815e0364030840b07fe24dc24a84f102ed018606c80af00c2244405784911272127c04b889e81b302bc03589450dfa24f403089110c9e00644a484ff0a0624ec46c80d9113e042c50c80af012e123c49c410b815e251414d82e50216249c05789450cda01ac4fb801912920f6c4a08c9b0bf60732085c0ab015e2514336806b13ee00644a483bf077a1aac784837f206617b42fd862313220dc40ec87950582209c3ff8865103624fc332893881b302bc00c894900d6251437e893d09fe24ec28188d90156018448882e509261fdc49c4061803202bc4a4867700d60efc1de82a300c2251432186fd127a042c45f815d1fda3c243478927140a05f449d850311b2036418680ab02b21e8c44f87fb0926206c49c417d877a0efc00c80af129205747848061128a190c03586fd127a042c45f85090912236406c8159113d05760578061128a190c03586fd127a042c45f80c90cd2199c49c893f0786286424e817c821702bc03580191292057449c810b1432121449d850311b202ac057894500d627dc2d0853d1439042e057815d021624e20aec3bb077a13a4143410b815e00644a480c9077e0ef41e1893f0cce3c24493810b113e0d5c7ab410b80d627dc2cb8a1d02ba02bc4a282ef0cda326c1ad4061815e250c2ce8937015e06242cf8181113d0126057804900c2042c0bb41898b2624fc064849912720f0c250893682ef250c2c9893f019205dc49c83c30b3a24da085c0af00c20124085894308160ffc2788499092a227c2cf89370303009c475410b815e01840858061015e0124248831f117e24e40bec095113d))) (q (q (ReplayFast.packedGroup 6 0x8646ee418d831a17b410c83eb1bc200c44ed8d5a831b21243f18eaf043237846f480311d52356a0c2c2191bc905f6110817d031a06148f883eb244e33e20c6c22102fa06141f583ef0ade489c67b41859be647c45e08de482fb08841f5842302fa108c1f5816f1bfa33f20becdfd1a0105be21183eb247905a621183eb0f76498489f8c1f0fc61f9c328853303a63ae478e854f1f2246948d38817014e05f20b2c00b0b7e10cc20c8bd521350576029905882b7109c123415988623eda0aac43304be172c2088417003a0fbc77b8ea30d52323208bc00b239503d62178fd481cf3bac77140d98b8a0832064c4b5109902be03380f4813316cc2aa406b801643141bf406980160e0c0ee406187d64a02024c4130862119a00cc19d0081005e189810f24de083200ad29f0079004633d84a28017032400580af009200440058017133a125400a40178cfa002c00b801900d601a410240198cfa026400bc011091e0052008c00b00c2004406c80190322005a04cc00b01310066073800b00320262073c01100160184144804912d20dec03081550a0206140ad88ae803301a4008401782b20ed2008c0190017045c073801700160184035801106bd045e00a859d01ce005c005806100d600440e340e7802e002c00a840b080a144c035806102f20d7c2ce81c6802f005c1ac82bb00d6005c00a849b06b2198c005806105e6285c14685e5057e08647d5401780c2005c275835d0c61005e00a849d091e045a008c3532315002e0b286770d3e057400a8061081a102c1ff8017002201342d08595225e0a340e4861d01ce002c10e86db02de13ca005c00b0cee1a7c0ae8061051a07141a391a081cf0184005835d00864682065c3c703c621a2008c1650d3e00540088657113a1b541ae849509363142008c165002200c403089d900e2010c0738179019647341a9836881cf0054030816513b201ac33b869f02ba094c466848f031a05a2008c06b02ca19dc34f815d002a0184133828901ce094c0e4849d00221b6c1ae81ca802301ac030828904a6101413b80110a060194298821300dd05be0b78fb482cb085400a81650b42168c0e681fd093a07ca0fec6770d3e057452241cd802a05942e883e508a2072479a82c3059e271c5e48233040505960b28015092e17440e489c70cee1a7c0ae86c5039a039c03085e9214207b45e488e71132010c049836082cb0054205840502ca1284245849d03e6185c1c2850e83e70184035825306f614020b2c5e903e619dc34f815d0ba210341ff83bf080a07f44e3908102c907f633b869f02ba07cc2f2840d077e10140fe909b0da60b0c16680e700d600ec1d882af072a24420fec6770d3e05740b2c16502d20d820b2c5e500c20d74021863102520614130816483e719dc34f815d0d8a1744370801507ca1ac4030840d07fe0efc20281cd0d92420403581f31c72386401d845b020e0e544618f3f127107ce0f98e271c360e542118439227e477c3f487e30fce07c43ef8eb91e3a1c141ee92bd005507ce22d81e30a3613720f0d27b1a1907364e38c40839705a44664183a05200ea00ac3e900290596129806a82bb0efc1de826482b30124030819106f60a248ff833d0a0223440b78933115e056451640998ef601aa034c06900c102368828ef30bad00564aa804d002a023404c815d039a02ba0aec08d002a24dc4a7822312ad026649b894f12b61bec0354015811a018404c80d9002a0dec2808955009a288c33086570959005606c8099011a253c1df83bd12b62554026806b0dee255c33a859f05fe164c32b85890c7e1a9478f892912a223b400b800b1226072c0db835312a6256c03080170016004400a8f3f212e132448183f1064a17c471540d985120182046c08d12a902660248958811b03640ae895700c201ac0248959013205942f2861d0b5617ec4ad86f9126e0d4c0464165851a01820aec8ed00c214642c98487030625444a68651087e0a3402489590bca01244ac8675009a0efc1de86570c7e1a94494829d0d1e164c4a8861d0bda162417440d981b2167c4ab40d98b1a0184149804d0092256404c895101b224dc0c882fb076a28841db861d05ae1b2206cc6450092256403581e50572018414982eb0df21a0c4ad884f225e208448181d910ca17b42f2861c81330184026865f03e601ac511895b0df224dc14a819100ee08bc1da4061911e057406c8099110e223c02680610cc2288c1138ad100d5036624881e081331144064809902ba059424f81fd01b1059604c815d02ca121c13c81fd08a2089c064806b11160af41e186f912ad09e627f815c83fb089c0358acf111e018432f81fc82cb0264228888f02ba0784254409982ba126c24e888f02ba018413c8099012e059444b4279911e05740308279115a02540b288ce84f3089c03586f904f601ac11386f904f109ee447804d00c2226c16f88b084f305740308095112a21dc43f869f09d618f2132c2a30cc618fa130c69f2129088e381806a82bb057403541f3877e0eec2f0857282bb0574111888303e62222129c5f91285088e030865704462222113c15d1105088e0ae888300c21bec44781fd850a22520f9c70311210576111806102ba221c33081f30016005c008801503fa139c9008227058a28ca113c22300c20574443866103e601ac1d882c305fe) (ReplayFast.packedGroup 6 0xcbc1b042c18ba200c416089db05b635c2160c5d1006217b493c82c083b3272470d4135a20641bc8b5918906e207640558135223e1d5a0b4c169044a3c541e08377006239941ad815c86ef08cc0b4c2131e2a05a46dd91f11b6105a60b48037039b07343dd4375821a400a1b9c67103910b8e57082e286df36040308d7286af146c1ab436d9d7a0d0216fc2df1c610ab67a3872d055a22da1b5c15702f90da66bd92791ad50d9e28c87cc86cb363c93c8d7086c30fac4ed435f87d646443f18eaf1d520cbc72a435b87d646443f18eaf1d5236440b78d9c82bb307c8ef81ed02b90d66218911c816310c405843578d721c1a0aec3eb0846477c0e9815c86a710cc1434351882611a41f791c307a2159c003844f189d0cfe209833e82cb10cc0b2434b869634420b2c5bf0c2e182c0b2434fa3e234621a6cce324423372058c52b09763e6c20c80b104f50d2e9108d0a8163106418f80b0868737fc918433f89760a1a19dc41b0667172c0f5432f848e16cc21183e723221fa441e8cc924f231e40c6432da1c23742194d0e11c650c9e0ec881b108215ea192c73d10290c8e8708e56857b0af41a08397086d0c8625d843104f50c7e366907c816302c42e1431588361b4c08f8162862310bc9158575183d0c36881906f025608e4178c50b01bd0bbe639905885db10bc143827d0891000600081bc822708a408980751de90bae12b81fc85d310bc8a98f9a85cf3aa4120842085cb476c00a418da3221f8c8948eaf03190b8e8e283c700c24a8438c42df80620f9c4ed8d7085b700c44e48d9c857710bc13f82ba85b315f42e042c19c86386c1238d70857b0e4c88942bb885e182c768827a857334cc1f783eb13c90ad601b8dc4856317440b4c16923bd0a8e217827c8543270496489ae82fb00d4211919104c244a43f287e3048a111c7578eb90962440c1ee80ab02f90a762178286853704ac11c8dc88017002c50042978016187a14ac00b16bd0a4e00590cc8523002c971428f801613f2146c00b0c090a2e0058ed8850f002c7e1428580164312140c00b1ef509fe00586a083d7002c0f5427d801643ca13dc00b082109e694990350849059600586170b7e10646918165054218bc2be91630a7d09de30c829684cb15d430a405380a6274a130d2492321094e15f920b23da11ac25642479d521fac3dd42278016105c86241c78d8232fc1fb8107038d088e360831083f70d0435e851b206e461a0e3c42308721f943f188051e8e138c95085dc8323002c20e90cc830b1cf43b787da80b7087406a405388da0afa00ac1c700b6108c1f5819103f600546fe85ed04ce0fac5d68ba902b6335200ac05b03f610cc00a805b038e06140c881fb0866089c02982230016104c5d78b1b2385088e21983eb1a02088c75e8d068447088c3f1422788460fac6fe842307d648fc67e42239d72088a0fdc191030a071c1f581fb044e091c13091c3249e094a130c25307d61f748c88bad17520724680425388460fac6fe8d04848f359c3ee8cd4844f064402d842307d637f462b41fb838e061402d83eb03f61f7493c8cfc83971f8c92b87e303963ae4338924c83fb19e4306418583fa064402d842307d6061468191b11c0a00f47a787230e4e146475c8f1d07ba00ac1f79052802b0054111d24d040b15d491541fd832206147098d0308460fac9478f4e83f734148d88e0683e70fac0eec423006a10e40e6c7e50fc61f9c79d8f1d078e0e3c1e241c9806a108c1f587e50fc63abc75c906f220649341ee91df048617bc12280ab03de07220e5c03508460fac3f287e30fce3abc75c8f1d20de440c92683dd005a07641b880ab03de1dac3ce8757105615ec29b879b096a04d20e4c79b0ed612d494541c780b6083c0c8805b04ce305460c8cf7038e186c6ad41c780b601fc6f48619086607ec60f41918426016a0c6d103183e07641f591df22560bb43bb417d82fa04d20c2c21500b506061c0868082fb1d5c3fd847682ab108c1f59261227e1eec60f91df0a6619443f381d31e3a1de417691a680b7108c1f5805b030205f402d8155031a06144e48df4831b016c0c84185a1c237ba02dd1f123fa05540be805b030a2a7c67b418582aa05f4870805b80b647c40c6405b87d6016c67e884900621f8c66a8eaf1d52276a0bec18502aa05f40e391fd19f1071e0e3910d1bdd071e21183eb1092477c930913f0fc61f9c0d984511e3a14ac0dd89d7006e3f220e2c4a50b3a129a0c2d1f102fb05540be818507d6016c8278cf6830b17441f591df00b605a467e417da21a174411991df02d237820aed261227e19447c8415588460fac0be815502ba47c40c0cdfd19f105760ae8cf925b237ca0aec15d10921f9464c8f3b007a340467b8185003e21243f28c99007a34045d483eb08461f8c75c83dd0fce3c743f48f6f0f563d1c60f867123be00ac0f281e903e2029c2b581c5042e406c67d818105561774416882b0f3a0e24137836b0665071693a821719f506161f581e319f9057621183eb1bfa340a0aac17d038a05748f88df5001637cc0c28df718423074611841707d6014c0ad81551ab9061610e92c5086d05760be8185038a086460d815c830b071442487e51e8e06140e381c924ea471c10e8dde839308646f441c78432379a0e2c42307d607148f88def247e37d20e2c18d0323)) (q (ReplayFast.packedGroup 6 0x75c3f140559e9e32641b3405384260fac110819101b605540fa821900a6064406d805b23b6005402a83691b05014e15082e501b606440b48052832308640aa805b03220ab20aac05302aa088a156c0db00a6016c08a84c108360ab422884f30a620b92156c42323e244fc6b642a180a6016c08a8ef50982106c150835300e90a8602982a100b5036e11080da8447014c02d81150982088a150c11520c9036e029805b022a130421184390fc63abc027812b01b60b9420d85311efa13ca111cef5208601d2029c21900a5022604480de80a70fac02941d9855e0a82030c6ed0c21014e109806100b60b9402a80531afe47c4029806100b635c40c8c05505c9014e109805282fb1b6c4e0405382fa016c172805500a601840c882211b2241ac1b74191a3e227246bd417d80b60b9402a805300c2108c91e8d6c826b04340368ef480a7016c03082e500a604d40868ef500da015411091f11b0104d602a82211ae5014e02d8055026a016c0868ef500da47c410e8437020e014a09ac01d082e21243f282ad1aed0186172821300c2055c02d80c5026a07640c8817d06be399a0bec17d1cb2078c0eb87c0832306442f68157006a0b6c2f683611c2d076609a806103b2088c0ab803505be0b8c8c887e3183e495c1b942e382ae00d416d42df82fa387a0ecc1350bda07646388c6d02b6386a0ecc5ed0662055c01a81d905b7072c1b641d9986e41620e3c319061904d602d88490fc63abc75c88cb02ae031409a419183b239520acc42308721f947a388cb038d01860ac89c700b604340c88417003a01841108c771dee0a5618c89f480c3055c02d80c50442232c72280610e32075e7578eb90269064621181910442395c91e8e6483230564025822106b639141718e8c82b3016c11385ed02b208840c882df05c63a220c8c5ed05b62b840f1415982b2395c0b78e6482b3064402d4155a04a0b9202dc2190426075c0aa815900b6106c6d482e50236393480986b1052a4b0c6df429598160a644e48ccf1b6d075e109815902aa08846de4155a3b6084c02d90e102aa016c00a815902d3108c72691ef08a244fc6bd415582d201f40aa803702b2108c0eb829518c2317472c843923be06343f2870b036648d214ac1d702aa056419789c90432387a0ebc05b002a05542e881d7045e07320ebc5ed00b6005408d81590caa055420d81d7052a318462e815b1c2d0a564e48c370eb907ee2e38baa83af00540aa85d100b6073608d841b1c9a10bc14a901282ab476c00a805b02aa1dfc1e0815904420c8a0aac1cd02b206bc112823302aa395a0e6c01502b2075c0fd8437006e05641768e1d039a395a176d26500b507ee114822d0e5d075e0eb801483eb07d46c041d781da01f4109805b02b2088470e8e571c9a0abc228809f1df60f120b4d0e100b50566172805b21c205a40eb82190ba2099c1ab803102b2232c4ed41d782d206168f881d682d3016c0b4818507820884196418582d2099c1108dd100623564123815c82d3016c0b48219003a0f0420d822100fa087439780ed030a0ca20b4c21900b6046c133822102d2019c0188e79043a1cbc07689bc82d3088402d81691b2238cc4ee82da82d3106c8f88d73048e0ccc722405b842605a402d81fb1b7647c48e38db083f7016c0b481fb05da075e03e80370846075a176d1f105320bbc111c3ef1cce493c75141fb842605a402d81fb221a376a0fdc05b03f6399410e807d02d2007420b805b0e5e03b40c291c71c8107ee8868168830b07b40c2806082d307ec109816900b6373c01b807d084639548f881d790921f943f187e7183e1c2c75c8f1d07ba00ac05b853903ae00dc71487670ffa20ac2bd8447096e11da0fdc16900b6088474440d59ede421a02dc2130432016a057c107055e1c9415787da80b705a4172805b0442055c11180d51b5236f40fd8d5300ce02bc77a843701c2014a0fdcc0b053205f482c8dbe81ab105c0fd82ed1ad6387403380af04c2035470f42ed83f603bc14c8053086e02bc5f88d8120b209846c1405387de46dc236831d055e0afc0298043152507ee0fd821d086d07ee07784b503f5088e70b8e571b6e098472c82231f1e35ea111c26118ba31840ad405b85ca05a4185805b04420d5c20b815900ce02bc06a91f11b6636ac9628db482b347c46a8405b86160b940b4822105ea105c07791f105da019c057805b003a105c25a83ef236e11b4232815904c2088c7154159938e313480b815885db007420b8beb17d235cc77b83ef04c218b431a91b705da35d2029c3ef00a646da17ad1f11c6635b41308067183e38d42ba85cb08663dc412f8615001e0bd20c2c2af030a1c6a185c2e50616108c21c87e31d723abc465815702690d5e8f88dac86170d5c11088cb06160d9438d837086cb0c2c46584230e920ad483d869b06ca1c641b8c371250239121b8c9c72502313482c430b81de12d4465842306150d967578eb920de45ac11d85370af60e442de435782d2088407784b51196108c16d830b887244a43f287e3047608f44028749056a3ae4041907b0b6e16d48b591890af6208c41487a10ffe0c2c8dc914085b739e47198e8d250210bc2e5922c85830e64373835682d30b9410c8f1502d20f04160826701ba0b6c1b8825506c90dc616083c104ce03744e48d711c86312409f42db82d2) (q (ReplayFast.packedGroup 6 0x85c2e5825f0aea3ec430a806b038907be0f3815b00aa3fcc00a8053003e15ac1f7851507a610040f78bd317a2077480341ef90921f9402a851508a2059445b82171a5d079e0ad80550bda014c0f38cd919c62f040ae8cdc83cf056c00a805500a6079c10d829b1a69079e4e38ff3003e2f042b583ef0a2a0f4c5eb90070802077629786e90f0107162198e7682b7015410780cf02b607140298055153e34dc1f3803113b633920e2c3eb00a6056c0678d491a8a015421184390fca3cec0e281e31a6d071628a845102ca085c696415b82b60636107805482b7033c00a815b031a07740b7805307d6071466c832f1a3107160298071002a108c21c87e50fc61f9c79d8eb91e3a232c1ee8cdd08e647148b88451016a02540c285310223334c0e281111379077602a80531a3e338c1238a9f1a6906361f5805302b607740c681e71a3a0dac66c41e7a3221f8c75787e51e76014c7548ce103c633720eec05303b90636029815b00aa06bc60f867103ce2ee40c68cd883cf108c029815b03ba46443f18eb907ba11cc02a856b003e232c670826119a60fbc1e983fd0a5e45120eecd1f1196338a0adc3eb23221f8c75c815b084616ea0b7ca9f00a9056e1f5805302de00c402a91910fca3d1c0ad8d3324ea085c692415ba3221f8c75c842300aa0f74239856b003e056a0b7c053006234d402a856b003e108c1f588490fc63ae41ee847302b710c40a283ef0a5e3f641e9413f82de3462067c21b00a90296067910280ab015402991fd014a04fc1888d12827f04fc052805523fa0b94029929719ad04fe02980a523fa2ec45da83eb00aa099c0c640a580aa47f4172813f0149050603e80ed013d04fe10a8053027e27240a0413f827e0fac029852d02b600d44e48d490c321da40f391c5055a0f1a0adc2670662014c12a89c919c505066a18ed51cd104fe1f5927900a6099c198825503ba338a05fc563082a0fbc1e9800921aa11b42df82d905761762059c0bf028202ca052c0a502b604fa0f3c42f17e5029609f803507d6108c912802b005a07bc0f38849183e1f943f186711d5e3ae492b906f22060f7412285ef014a1e6c22186ac827f0fac02a91fd05ca014c13c829d027e099c19882550a5e0fbc6708ce50c322e0c673429d80a604fc20984bb252e014c14e8ce4827f04fc66e427987d601548fe82e500a60ac413c8267066209542978cdd19c20fbc86a822b08da336c15f82af16c2146c673427980a6099c198825504f2338a158c3eb23fa0b9402a805304ce0cc412a834d19ba16cc8c883ef0fca3d1c42542ad8e3245c401681b323d2301a0adc05504ce056a14cc3ef0959056e01a83eb183e212433887e324ae056a09fc26706622f1409f8d3684f3339c13c8ce083e744840ce40cba0e2183a049d27f027d016e15781030141015602a80cb0126016c0298cd900a607cc684405b80aa032c049805307ce3dcc0298d09055a016c14c80b0855b014c4e48d1e819701548f882b123e2024c02a80530062335c1f380530f76091c68987e51e760b941e080cb07ce1eec150c7e31d7246242398eaf220604ac561429b8062338a0e4c7111025024e21188bb00ab014c02a8093053647f41728d090542014c68e8d21055a347c02990d50a5e10541f7856307a6001468e8157177a2ee44248c1f23be07242ba81e519b21eb42d58081086205142408f3c855b0fac0298d21086a0d02150c0531a42014c8e192210a8248d468f429b8126014c1954223818202fc12c41d795063882049d1fd0125072e36091771f05024e8f8809282cb3d1c40286c1197e041c8bb40e786364692049c0531a160b940498d0f0696488c0e5409380a6342c1f783eb183e21242ba87e50fce201478e80e70ba243542b184510056477c05e81e50b56345424882f90a362e045b085510126194c40f89e921f9039e02980551a2634441f584351a29016e2e889c702c901568fe805500a6016c1a78d0a80b70b9402983ef00b60a6466c8bbf0866039c68f85bf0c2e435420a85630bb209fc1e98223200d039e0298bbf0532174429781d680b7014c07389c723e234445db8cd70b7e185c86a84150ac61764219846d00b63eda111c00905b1039e8f880e683af05144378ee3001e008c12e8237067a43dc1a2819681cf1744172805319ae051407381d683eb3cac2fa4055a3fa01520efc11122421eba02ac05300aa17b40ef8d0917722ef41f5815a83bf014c1d091f11a15075e8f881cb80a633ac1f58184838f3ebc96980de832312d48b0807d060e077a0bbc4cb038d05a6183819f01b1057e28784ab0d0e05da0aaceaf1d723b1414d910280b7002416c82ba80ab015402d80e10e39016e02a83eb00a6012c038842302a9015602a8053009601c402d8d430c2e0ae202dc2e502ae0fac01a85ed00a621240e58d111a16185c222405580b6015206dd0070be9016e070871d07d600d42f6805305ca055c06d82e502ae17b40b480c500b5055601e815f1e9e32641b3801480ab014c025807123b60fac211801502aa01541f580350bda014c0b480db81b634220b4c3eb0bda014c211884923e244a460f87e50fd21f8c6758d0f176a2ec411e823b056a1f7c75785b50b6e440c2bd81311056209c3ce886d058234520aac0c502a9015602a803c82ab17b402d40db85b6347202dc3eb1092) (ReplayFast.packedGroup 6 0x31a21eec01518c90f6e00a8c6a87b3005469d43c3802a3a4a1dfc01519550ef600a8e968777005474143b3802a3a021d3c0151d0d0e9600a8e00873f00546c6439d802a327a1ccc01519410e4600a8e84871f005474a438d802a3a721c4c0151be10e1600a8e1087030054705437b802a37321bcc0151aad0dde00a8dd486e700546eb4371802a36ba1b7c01518210db600a8dd286d700546ec4369802a36e21b3c0151c5d0d9600a8e1886c3005471f435f802a378a1adc0151c710d5e00a8d0c869f005471e434d802a31021a5c01518890cce00a8d30866300545e6432f802a3662196c0151ac50cae00a8d6e865300546ca4323802a2fe218fc01517ed0c6e00a8cde862f00546cb4311802a366a186c0151af90c2e75487311e76091425790fa85a31af416842f9971a144c28884c3098a0b9217ac469082610c425d852b24961f0c89d86b101c216c47bc4247855e091a179c5151fe6401a177c0671d9d0bb643381231345076e0ed868082bf057c28840698cee01a214cc68d05310a8e08e91808377106c0f582a30a56171c79581ba83eb11a42098ef725ce155a076c03d017607d2017c07d01da0abc01742e5803e45e42af847f07a50b8e1f79063079d0a560868294821f0eac08742df8d8205f216dc129138109de0f2838704ed0b66901874510b50b461da86db1f590b0693a824110721e1c05442bd8d820aee2a5910505761f241fb91ba8577201c88242b9802a346a158c6c10e561ca47af8edd22ee32fa156c0151ca50a86157810301350a7603e8037013e06c438941df8a5a04f47de831703bd0a4e2a5829285370ea41d282dc8527116c5b5908485032e64020410f827a043c0cc41558856055213cc0151cbd02362d9808c804b0b441678025050109161228ea884cb3ae41f141cb8212072a131c2af1c71098607c919c84ab02ec69541cb9ffe072c2a089e0848f3ffc3ba81be848b1ce40ee42338922126c8db4231885a43c2069c0d3002607820fad0bb00b505be0b781f50e061bec5cf41f582de2dec37b8b7680c310cc1318060837311e40dc41438866050a0f0c63703c106e621881b883df106418f41e7a2ca17d20f0c6331ce5077601a843a83b314644f841b9828a11520c8c7470075061655e8a7504d22a1a0b7cb93171e1be45ba416994f21c045374147855e040c0a3415d88b60abc0a3c725013d042e35280d280a7085402940dd80b20372029c11700a502fe0a3883e80a7185c2df8015017e014c72e810b1d021764358815d1b2a05a410d8e3882d300540f6821f0076040c15780410e561c8c3b987b11d5e06e419b900920dd057630b85bf002a014c0858e810bb21ac405f8e5d178238e40f6825f043e00ec08182af00821cac3b987b103721ef419b410b817e00e400a80531cba0fa4850821b03c1014e05f8033002a014c0c290750e461c9c757906f0216394c0b4841502dd042e02980bf030a41d43918eaf20de08e4082804b007200cc30b85bf002a01c4085815d035e06446e685d9043e1ac401d812703b1057601985bf043606446d7410b80a602fc83a87230216185c0ae41c58f6a43520aeceaf20de08e475c842b0b7e10bc30785750a5e00fc1f1410b817e061408290750e521d8c00a8293082a05747434053817e185c2df8015020a41d43948edd00a635f4219818503ce394a029c0bf20ea1ca476e81050c2e16fc00a818500a6042c6c68d570bb212d435881dc821702fc83a87291dba1c8c75681050c2e16fc00a843303ce042a0aed19b1c01014e0c2801502ba014c6c6415d817e41d439587b1020a071409d8015052610547438ee322420c1c0ae41e78bb242bc35884af03bb4b7427141c5817e00e403b81c3934e1efc1a28128830b42dc05f415da3ae00ea085c3f91b9902fe00a81850216088430b85bf002a2f2421780bf07d205720c6c39b0a3e05aa085c015021606161108d3a821708840858617002a346c5e48d0d030a02fe05f8d30830b0fa45ff410b802a08cc66f810b19e211bc0c283e916c608c401d410b802a08cc0858185978234c2085c01504662f245e685650c2e0fa486981e319fe1f042638eb90276042c2198ff30a5e07748a2883f0c1211cc23c83e10aea1a220b4c2391d5a01f483d81690e1905be1498db882cb0bcc0cb41618736147c5ba415d8352419a057c73d0ede02ba0adc03b057a32a46f840d7801a035a00ac3eb0846459c01e801482b305844d9413f88260a12088c5311fe621c437481f4819f1aec3c240558832496200ad1db0029014e2638c7c807f11cc8a24015831a00fc02a815b002a0fac1508848807f033c02981e70ba200fc0e18cd8807f0fac21181e710921f8c75c83dd08e61f9c78e87e51e76033c02a801500a614c401f8cdd00e247148b8818508a2025405a8110807f079c2e8803102b60fac0678055002a014c0c2803f19dd033e0b7805480d71af4397405582b617b4029806b07d6059402a89db1a6501560b28053027e014c0b2806b07d601540678f15042e056469240cf82b617b402980cf02ba34d20b2c06b02b6015400f8ff30ad60fbc28a83d308ca11b41f5840307fa01548aa91290fc608e475c8fa522d63c24132406b80aa014c1f581e700d633844248f150fca337428a8451042e059466d406b83ce17440ad805500a610cc0f7841f183e))))) (q (q (q (ReplayFast.packedGroup 6 0x44443918eaf20de08e41b5851f22221c9c78e80bb005209dc72d4327864e014416f90c6864f01441338059085e04ac096847106da104c29584bb08d2492c28786d108f2313a16fc0e101ca0db42098fbe85b701bc029817c853b07c401c804b00de084401d829d01fe133402982df0db60fe435e82da85bf07c401c804b00de084401d829d01fe133402986c10db60b6a14ec1f104220a7401e872b0e461ec475792a902bf00ec02983c30072057a14ec13f00a1057e71683bd060e057a0f8c05104ce01640f8840d050f4164212423d87722aea0f8c213009601bc0298443047a133407d821103e108f6028826700b208f4141c42f067e014211ec3d908ce4162102c6a91ded07e601d84690826411c1e7835f1922150402d82af037e07ce01389d283e304a416f803a8377014c1dd415f81fa0cd20aac41f050d04be34c840481970fa441b836480a3014c02883bb019604bc02880390096057c038803d0e561c8c3938f5f1d5e14bc01c803520de440c11c812b0b9605541d381bb039b0ecc20f826b050a0fdc26c837a8377077c24c870d033e3ecc75381a9868a0cf40cc415f873a0e642978039085e18640d187231d5e052c881841f0256172c915828701ea06a42bf857d0dda14141f290f702bd068e8bf81f30075052e25d8eaf255207e2065c051025e00e41d280bb01ee3d9c39587230e4e1ec47578f1d0052032c15681ed06ce41bc11c82171f1200ec1838335074d032e1d280bb1ece1c9c78e802903ca1c8c757804b007201bc30c80cb074e0ecc8378a13047243b472d40cb873a032a097c14b025e014410982ad073a0e640e683b30a5e068c142837b01de08641b381ed055a08641d983a70d72087401d86db0505068e1d98401017e068c1bd807d096a03bc052812b008e011410e87ae8347100405f813d021a448402287ae8297052c028812f074a0ab405d83a506760ecc07d83a707660e94509844d0ebe08744028f470ae200ea0a5c213025f0ccc028c051085e0fa40978443217e42641f883c30a5e12ec84587230e323cd47808040825f0fa4659846b042609e409783f1039a0f0c0f187cb0e424a0410c83fe825f11ac869904b078606ec1bb409782961822028c097025e30fc0ab842f0a5e0fa405581a3106e0f9c1ee83eb00a212ec64c8f3b211601041e28719012a469a097c097054e41a40558388812f07c404b812e83a33abc39081fa812f10bc2978097040a055c0d1c3e903c61f0475c921d08e610ac8df87cb0e421f1c3a0803524ae3abc22d910320de469c01681fb1cda04cc09881d1017a01f407785b5053a1e540d1907e840b0fa4297842f040a0fac887821906b5081625d8e4d211627f204bc42f05723eac21583e9221e0d5c04b83d903c61f0479d908b0f9a131c10b8126812f443c1ab83e9085e12ec84584210e321ea43e091a7078a025404b821700760e5435d8338825f17b410285ed025e0e24887821906bd0816097842483e308140f8423b940e320c1d5803a840b10bc21583e903c61f0475c820507bd07ee881906f00563c8c01641f183f607c2097c3e9085602ec7e68f630e361c640978f3b1d5e3ae41e383c520de48741ef8543064d07ee30c81fb09f20fa4296842f09ae1f0476d84d083f7186419d842f084a14ac05d83e9234e135c38c41f184260f62055c03d0e4e3c743918eb91d5e00d421590b52206487411e823b0156495c75c83e921422b9c3878f35237e3f240f8863a83f310bc29580cb107e18240fc41cd8a5e106c08d81cd03f6137227cc229039913c61da86db157d032e21784bb0a56422c1f286191d5e440c09592ad085e12ec29585130196143c37485c70c0611e431f86870b59032e2158eaf1d72440c837812b0472032a168c27907e200ec1c983c305a20fe2276c03b0db60ed426d8fac89d7217401444e9842e0d3a273c38f00760a4c1a74283998e0e5463f82831f59137620d81ea815f02bc25144db8d761b041de44d980fa4584815870889af422c20790e481e303c41bd42f186260bc2035d05700d5135636089c089a3083c1ab44cb884a13265cd83888987082413d44bda1ae013a25bc03b02520abc4ff91ed152912ae2a584a9a37a4412252cb9b0665128e10e803a83e707cc02042e58cf60b920aec10702b90c161658304837727540dd41e18c7207820dcc4c30371036e1f780da860b0b0c18241818862060213fc27f0da912865cd83ea893f3aa41b2430f8f4e0c3a24ec1911d5600ea24dcf8b0f9d016e8bf872b0e4e1dcc39f800180b62c94000449980f201f4828837a800300041504261822a00ec2498260892f07b47e7449388360afc33186692165098e10c8366802b00541314191802a06420adc01502b5063e00a818e830700540c1446f802a11ba248c0151595092600a8248891f00546214489802a148a242c015197511f600a8cb488ef005474c4471802a304a235c015196d119e00a8cae8077005401d4461802a2f2222ac015178d112600a8d3e888b00545e54443802a34f221ec0151c1d10ee00a8cc08873005465c4437802a2fea21ac0151961109e00a8cc2884b005467f4423802a33c2210c0151a81107600a8cc48823005465e440d802a30b2205c01517f9101600a852687ff005471d43f9802a3a6a1f8c0151c190fb600a8e6087d7005472e43e7802a) (ReplayFast.packedGroup 6 0x10642988a41027a445401d849908a2040c10d809f055e0d9a015c0ab00560fa41d99265007645fc3918eaf1d5205da015c03500fa1c3414f80eb0fa23c742e880ab085a46fc016802b017a04c41d99265007604cc4ee8177842a0ab2099cd29186504c614087c510aa19440e740ab802a00d43b68485015611dc0f087230e4e3abc7568eb91e3a075c0ce837300fa481c098813302ee0e44215906f234e0fa476383df03aa02f484887c482ef00540eb8373015611dc0f087231d5e1c9c01a9221071e10ac0bb906e83af0054055847703c21c9c39f872b0ee607c40eb839083e343545e0821508a2087c1a783ed007607b40a341d7802a02ac23b81e10e4e3bc40eb8475071d075e20c92230a62445412d8390815700f400a87230e4e3abc215906f220604ac055805103ae07ec0f8837283f708e42e880392446005c1c7803b032207ec22882b083f7145411b41d7802a02ac02887231d5e440c095906f047210ac39587b10e4e07c41b984c724460e3c08284110872083c00b834f00761b041578337060e037c00381d683e3005411c8411087200d403e870d033e05dc1c7841308d2492c0fa86a50c6e18b4042417784723ab40bb40ab802a30fc05583ec80a301441c841e180a641d41c7926522fe00ea0e0c86b0db21a1c25641a9a04e0362069c62d0c6a0c6406941998c5a07820cbc07d20f61ef4386417780fa12d483d83070e1a279c3cb401786263f1400b4165820a23220a7c07f08ed050603f8448826f01fc21e413580ee0bb204bc09707fd03d603b827681470d9c04bc1ed005101ce1dd92750721006693a839320d90056029801500a204d42218097033a0ddc03e842b006a00641e184b520ea1c8c7578ead0e123b1485490788033014c659846b06a1005604b80a300a201cc0b2803b00321ca476e82830072049c3c8852f00a6012c1f78137029e005436084b509c6114400882371d3e1734297842f0c3248ac07a857f0dda1ba40bb4015829e028c025805100e60a0c0b2809700721e44093813700760064393873f0e463abc2978035002a01f40a091030e1a026c228812b033e02d414c8197032a2e9c14483b0829f012c02880730506059404b80a300721e440938137007600643918eaf0a5e014c1b683710d820abc0a79102826f0fbc01d852f085e014c00f85150ad60f4c2008f9d004a04dc05f82f303fe1ba428686db09b6120c5628a0b004e29e20b2c0a3012e0064051807302ca1c8c7568eaf0a5e00e404b80350096067403e90ab20de1c240958239033e172c108820d00e206a20b2c0a302ca0144039852f0506025c1b7847106da0dc40ce90750856431c3918727164604ac75c8f1d0472172c2e682111b920da437481ed1fd6036a0bbd0f701b5059602880730096057e00f852f085e0fbc28a856b07a610047ce8025026e02fc17981ff0dd2143424184810b5615fc14d82b305b9053e09586db027d028e051813580a20074039852f012e012c870802520b2119c238903d00fa03bc25a81348147028c028833108c20d442e5814f00a608dc04b842300a201cc19884610146012c038835107b212d4237807d014a04ac15c842b0b96053c1ab81ed0a5e014c21086b90ea208e40af834506ba4ad44e58ee90405057e4e091cd0331053e04b842307b212d4039805108c20cc4297842f003e0bcc7db86e908de2e3403e813582560292051c051014601cc29780970c320ba482c835108420f6435c861900a611bc108803b024e1b6c0e09237041e2a8c1578356812f01cc0288135012e10bc29784c7027a144c374903d14b600e40af409780a201cc217852f027a131c8a28097029e3e7c289847902971ba402cc26700b20fbc0a5413580a2089c0398135085e04f429784c70a261ba47cf8a5b00a2057e02982f3224208da09ac0730a5e10bc8a2847300a203140ab8135088a11540af83e523121f54390873903f5057e21784c7027a3e7c297814f0a261ba48a28479012e296c0a5c6190b9a418c76985ae827f2a8c15b91ed02c901ce0a5813f007a1c8c757807313ae014401a906f0472172c6258381096a136209fc0730296014c215813f21860dda09fc0730296014486885cb189609240f84073898e052c01c813f00a601442158073081a30a401e8b230e4608e4757910302ee04ac14340738856131c0a58039027e014c028815f01fe01cc2358cb322223ce4391812b1d5e41bc0bb8239050f0bc4179823680e7052c0af80ff099a131c01c813f009601cc0299111218e1c8c0958eaf20de08e4178803b02b60ed436d884282bf10ac263814b00a2172c625803d16461cac39182390f623abc0af9102849333341b541f186da0b7c865415f82560bc40af414b80a207c414e814b00a20a1c00e8248853b01441138287827e0ae402580750296133407d80bb04ee085c1ab81ed00521c7c3b1844d084109de01d8129072626cc1be89a2849310ac13b8249209a0dba13bd04d08e109267f78050829f131c0a741f1881a30a4143414b80a20a0c1ec8467077e416209fc14b027e275c1418381096a07c401a8251007a1364391413f83e2052c0288039009604fc1c0805307e2084401d81090d8204a416d414b83e20a741938039049209dc020872300a23abc1338059194a11c40a5836c864f07c414e8327007209de025806f21a2)) (q (ReplayFast.packedGroup 6 0x5403983e903c61f2c3909281010708641a740739d521cc479d8474804b13ec754400780e614bc00a8001000e009422485b301060ae43a78131048a0d5c37084b5003e0fbc2b5842301560f4a041c02500021344012800108c20054224842d0662001c29784cd010604f408791210076064436082af014a062c41a8eaf1fbe3b1419b8239060e034c7fa89f502fe036a087c13d098e14bc08784cd0076064436082af014a20d47ef833706720c1c1c380df033601e405a8f58814b00ec0528448831720bc052c3ad0841020e0128001002a112400380350b6610b421184b50fae0ad439883fb0e9a020c2018ec50472065a041c0010846118400a8449085a0cc4297803500fa41ec041870d060e04ac0cf8ec504720834204840f0b9e3d7475b847905c5009610991c7000e029400e8417009600940c5834b06ca091477b84b5052a0dc20c5c5b3003a105c1f78ea307a205de2a08451028f0874057c03b0d82041c15785db10661cfc3b88df8814b00541f691c707de0d3c75181ed0a820874123803a800f005400080070892443423b4007800e44348e383ff0266007420b8ea903da02bc39840078002012c2218007042a01c2003c41507de158c1e9800700022f041ab90d508da14bc00a80a5248e00ec15f82af042a04fe000835700960ae412081ed138a062c4e640a580022f041ab84cd084611bc25a807d042a0ae424b80a5016a04ac10f8ada8267084c13c413184824792085c047032902ae09e8b8c80e70054000833302160ab405587311e8e08840288001066601cc3a7803b045e0d9a096c10d228e0dd2085c00104260cca07ac4510bb21ac40b240eb8b663b2a05bc463217902560f785c2802319c433983e28003025400a8011007a1c8c7578001017610f47548388800300f43938f1d000202543918eaf234e02ae0288ea9055902561538001012a08541dd4095854e000404a80508003005400880b701d603d407b80bb00020d3c1f681ed09d500060088001016e03d405d80eb082a042c1b290bf07ca087c055410b8022000405b80f5017603ac75484970e62326483a922106b503d600a84c9087903ae10d8000819702ec20a90bf07ca15bc1a7805b005502de10a8000805708ac01d4001802200ac1f88f670e463abc00081af016e03ac13c4001805600441f88f670e463abc05b800104f102de00a8ea908ed0006015800107fe005423b801107e23d9c393873f21a20ddc2168105099a00e405d8f390256131c108803b025242b4150402b800204142668015002200e4025802b087a3d9c39387291e3a3b7403780bb1f9a032c01d8129134602dc1a791ed232502de1f280b68197084400a8011087a3d9c3938f1d017600a408284cd00720fb407a81ed09d102de87484511ffa0e32015c42d000204142668011007200d401580b7024641d439187271d5e3c7439f821109963ce405d8313025600a4263821701be127c03c905c817b0fbc20484031dee0f443539122816f00ac000810520ea1c8c7ee81dd1d5e12d4108842d1d523ce41b48313223500ae00091170075000600a8011007200d40158001071e0e0421684a101ee3d9c39187271d5e3c7439f820f06b602ec79c8231005204ac1b684c7042204a4856905c8003104c1f7846907a2001c8e185670ab215040088a9f002a00041a7835f069a0d2c21680f71e7204ac09681f52496042c1b84001882611a41e88007002200e4025806f007a1cac3938f5f0ee61cfc00080b7017a16cc86485da817b005420892e0816f005421c8b9901b90006209803b03f202ec00040ab80b600ea04fc465217900ae00883f1078602ec234841308d632cc1f791c301960f442ac805b000e4b8401d4011802200ac0474011802202ac216809f212609e204fc02b00f7087c01d402b802200ac1f7803900960c7405b917f0e561c9c3b9873f013e01c413c807b21aa2f0420a82af08a211b40008147057e07ca04fc0ab085a00ac00880b722fe1c8c757804f02563b1412182390e4e1cfc39587b10ee6027c0ab8655063a0fbc09881af055e085423e843502660f0c2098531238600042a08c91017a2a340df880f004e12245b0413388d60abc0d78103063a0fbc01c84cd0d7a1b6c19b83070a5e3fd409f812701a6131c80381e701be02d403c82a082630854075c20f07fd032e1ff9047078502de5cd80aa813f00441a0821507f101ee13c8bc106c900460558b9b0022027c91980b70681004601580ab0b66055c5cd8655007a1cac7af809f002210b43918eaf1d8a48cc12187b1077a4944213807a80230fbc2098531238611a42a085590ace004481c85da813f02ac015803d0e563d7c01d809f1fce49c435884bf0422128205bc20f06c1027e01d80ab0056027c04784a1082611a4151409f807602ac216803d0e463abc027812b1d8a08e400b836b015600f47ee84b503b901ee83a87270e7e3c7439587b1020a1b041578339013e01ec05b82a0813f0e8c8ad9076805700ac04f80cb054e02ac216827907d2090443040cb854e02ac5cd80cb07d20f741f381af1a52068a04fc02b015600e425282ad077602561d39233011f084401d402b815600ac83a87231d5e3aa40bb90b7005700ac39381a28057174405580351e3a1cfc778802b013e469c1f48ec7078a02f4047809502621c3204fc3b306f6) (q (ReplayFast.packedGroup 6 0x34c09d81030076085c00b8367047207b4036405581260ab408780e500aa0dea049c0d3012601fc94b80d280ab03fc07e83b300aa00ea049c391073a034c08d80930749046e1c8803d0e561ec407b81bb041e0d9c108803b055e4a6c1d3410f80821c9c78e81570072099c03b80bb021e00a408f82690235047e06987290ec6059c0959014821f01043958f6f0472043a08dc0410e563dbc087d25d074d0006000848e821b000421b40d98002102a069c001073d032e0008378818b000419740b380020cb2057c001065502ae00083228153000418f40a780020c6a052c001062d02760008310813700041864099800215042a58ea3073d0216109805302ae01fc87c839101961122041c1a50f720622036cee70665012e00783ca806b000422d839e804b03ec071836c802b003c06c4007865200060008007002a0e3c01a874f06b6086404e8001804a020c036804b006a00540008449088a11542d9824123ca3aa412280990d2e1cc43998f3b1e3a1f441f491a7243a15dc1e283c7014e10fc2a387f88107012c01a8015000211243a78a9f06ad01b602580010665012e025806d010612ec29580350076047c11787c30e9e0d9a025c0350106090475487371ede02a4036804b006a020c036874f1b16098a036c0830a56106c01a802500da046c1f4830a80db00d40418241004a14ac20d8ea907d21cdc1858f6f023e00ec0368aed0709020e04180150149020e0128015006a443c041406d85ce00d601a809b00da021487082ac810b009403680af06ca152c01a809b0a56106c05580b30076047c875816308a21ac404240b3806a026c0368025015e0d942a580ab0b6601bc1c48139068102be10c8034810b00942d984a880df106c08d8e4d00de404a036c213006b000415c820f000202cc1998025015616cc1ab854b006a114482f83c8806b009400080b306660d5c2a58085084a026c2e8806d042200ec07c82af006a02bc27792c920922a6a01ac001015600940598333042200ec0428425013614ac22a844509ea00d435d842080db00040598333010a109404d84bb0a56115422280ab09e6492c358808f006b0094070854b0b6610b401a831d055e12ac03690f50242117c2208833106a03143b88fdf037a0cdc19c81a10d3a0e2c18740af804a000405983330a96021421280af013502ce0008085084a0cc406e809b004a11a42098a9f238607d492583570a8202be365803b02721082042c00101ba026c0578333000212ec821811d082611a4925852b06622a7c8e183ef03ea094c2b383d10c6e1a9400480b3010a0934125827504e60c143db40af800202ac1f48025041e49b41ab40ab802a0004224801504260fb2052d0e10721026e04d809d800e00041ec409b800e084c1f5406f88a21ac4255404ba1c20e92012c09b00020274221821f0002005422482150572012c01287371ede109412080a90075012e000800707b207bc025821500e2005422481af24ca00ec15f806e813b08841098279002a11dc3a7809b8136000410d82190885026e000835707fe08b404d835f00020d5c025800706b614ac18a803b06ca027408a873506e10276295831500760d7c1b2839301f20ed403a89b281370d341a5801500020d5c003835b0a5607bc20d834f045a046c7268d8b2026127c23183670d8e1ccc1f4863f0fa240b48518eb4812302ec04e404f898a1a9c13d4007800e013a037c2af027d001e109800680db1e6487a400780de087401d8091014a087401d827905260ab4003806d07120fbc04d40a5843a00ec048821906c90246048882f1d5e3aa40034091800e49d40484051a5960e32003c015000e10f4048804f099a087401d810101560d3c05280af08a20af41f78050815f00542738abb00a102ae10c804e814b0054003843d009e087404884cd09ce014475191b70a821144109834f00760abc08086c107da02bc1c983f706721ecc271409b8122026c01d82c10b66013c0558ea3236e1504228821304320292055c21321f20ab2052c0af06c9026e10e804e8123013c048806f000e0fc487c91c70775024603783ff00de005423b800707e2013c05d8497026501ce15680bb014501be110804f800201cc1998007084a03ec00a8449085a133401a80bb209a108c037845121aa145422183570122013c01480a5025602ac04d87430e763d7c38481b3219d02962168035220612f439884cf088d013e2168001084a1c6c38c873d1d5e2f64027812b0155024601a8091014a00a438d84470e16134c26781b508b902962d98035036e06c43848713105e3b040ee406f800200542248007084a10b405d80fb014a000400a84490096001c212842d209a108c05d806f01f60cc423084cd0156027439d8eaf004a3b1411c80d3042a083c108844306ae00ec09484b707721352055c4c700f2071a052c12b097a147c21040738002001c87c8424804b005400084491d520ae2003c015000200d4003806d089210b401284430b6601cc25a8797100612d422d80ef09c61ae42104073800201b422a8445000e055c1f481e30f8207443e54025842a0054036800707d2000415c8025089101b6110821900da01cc1098279000e0f041b2818f06ca16cc22d814680db001c039852f002a0fb403683e9014a08ec1b940a580da04f408689f5025a0dfc5c64073800e) (ReplayFast.packedGroup 6 0x514288838f071a1e0426284af171a40f494b81b900aa0d3c049844905de088400280311dee0e42049c03701e644f485087230e4e0e4439f906305c61144240807d1e5a3b7c0b286b103b100b6349852f0f0212bc2078621014200b40f6835b06e200dc0568357227a1c8c3ec809307fd02b62978781081e05145c6903d252e015421882ef044200140188fb706cd028610c801b0d2614bc3c084c5028a14440dc8b8d00aa0b9494b821b00620ecc19983a707761ae48e8401b8d2614bc0a28b8d0c4203840878067003500b601181450a5e144423d802d01c2028406382d301b6122c24680ac81b7038434981450a5e144423d8621207a01540ca8bc300ce0a6c3c840c7805a031c0a2852f0a2211ec81e805501b5031e07086930a5e18840a280c1032a2f0c03383a90f2102860a2852f207a4a5c02a843118fe039c06082fb178500b60118693028a14bc288847b08e61e0426284af081e40f494b80550862055c0638c7f01ce0c0c0608ee905f6019c5e1816f08422b9c214802d01420e9c1f283f90bb2087c0e040f5843e0712063caf7166a29d459f80c7167a18f458f80f5080a04bc4088b2710a60d2473d86d90d0e2cea07ac6f70df62cec59586570ad9031e379817322ba101202ac023028a055c15282c3059a0b3c31c804d0caa296c37782670d260dbc21d83bf0a5e124402a8203069a07b457b8b35164e2cfc06386fb0de629d45958b3d06aa0ec2073c1db05b900b6073802c81b710c412c40cf84ca1c8a05fc3e9234a0f8401683c5078e074c22c4055804610e41b783bf006e0864230913d0e461f6410d8cb280473e3c12f92691422003c4e7927f0046003402a84c703323db40bf818701b5015602a8217139e0514771927f004610c4753852f05f1015602980f48047014c6c480310046131c1bd84af028a3b8c7c7830722c20cca011c02300a636240188bcf00ce03c2011c52f00a601540a284310a1e120423f802300ce0552011cc011422008c05f802100a63624018839d05ba1e040a292691dd2209430385ac80ab36240a284310976045c2968fc71ed6300401880fd06660ab41ce83a700aa11fc24180b50222033a087c19d08dd03f64e781450a5e40f40dc84bb10e2104c07e828d047d03f621884bb08d2313c817865f231d03d66c481450a5e40f44378ee3139e003c011825d046e0cf41a290f71785036e2e680da816b00f439587271ede3c7405a40cf87fe0bd41b340b583da40ec0148387072a02d4067803a81db10841b085df0681037e4d3837f0c41021e3778153010d028e05d8e5a81430e3421085b300663aca04cc1e30f921f1c3b9874102b9024e85b836701ea4352048cbc11fd202ba046c3e9018a006484c80a6810f0e0c0314079846a00ea039c01900df014c062401980320884052401980320864057406d844a02ba001c0030165006600c8213013500660f68019099a087401d806d003201cc0694019803202cc00385b321c201bc069401984ce055c03a8019000e0874001803b003a024c81f80ca803307b400c84a280e700d4046406d800e49d41f7883301321dc46e0405d88b63f2a022c66104fd010e35c851f02c22b541aa8b90805f438400b4003802e011400180f90945000e00b8043000e01740d780bb0006045410e803b04c2124c157808701860bf454883970139000e00b8043000e032c02e8003007600bc87584510c563942017c54b046a0292001c07d006e02ec40a87410f8e0fa41e38003036600ba02ec0af04320112023d2330075011683480a6808743e400bc04506ce005c10c8332802f0e9407b80390086114406980410e4e1cfc0488e5100f20dec00b83b3008e131c9674017874a03dc02087271e3a02ec02184510e7e024401481e501420aac728837b00f21ca43b18039002e0e44022836707320e7406984c123f600ec051831900e601b413380771e56156c86f805c80db01b40694073807601cc06940a381a6037c039c12b03ee059c1c982ac80db07dc1564017837601141b380d30432085c107825f0666005c1d34045808a0844022806d043a0cca036c3a501ee01043938f1d035e01cc1d240458076010c22883a5008a03b41994045814600ec1d2804308a20112023c0d3099a04a49684045855e03e40f680bb01421d0438f80288087015419980a300da034c21880550666053426380430f7e3fdc02284c28087131c2188047008609ec10489a681e3015419940a384260ab2049c393012501b61bd806d074a00ec1c98055066608641b3809383da09c4192878280db0e941bd83a700aa0ccc0368235077501b6071806d07664b2c4058765233501b602a90eb066501561d38093055a00f43958f6f00aa2bb4136803b03da03f202ac093055a015401e87271e3a1cac7b780d3047201b41c883a7021e005c10b8367014640ec05a8387073614ac1d280cf823a2f0a00bc2ad007a1cac3d885d1007200ec7c48307019e005c078410f847200e402a806d07220e9c01e872b1ebe1c8c2e88033039901b602a803d0e563d7c1d383ad007601b407ec21706cd01b604982ad00aa00f43958f5f0b6609ac1d983ad007649c43588f6f20760e6c94183a480ab034c0498239055a0eec02a83a501020a442e2800f0766083401e8307043e1cac01d81050f62475c1d34017802e03dc1d240178072)))) (q (q (ReplayFast.packedGroup 6 0x560048011014e0004009803b2242032c07984b50066084404d80410e561c8c7b78015018a057c05784d903da421a00ac0f300821c8c25a80330fb2087c05240138012004c05282150012005400980a50022029c00081090136010404e872b072a2f047b7903b015d005600480d30012004c0528053011a0002009c0090022029c000810900821c8c756872b0f623d7c39386c1006602a408680150136083c05782af06720cdc1838363003603142e58251032e083406580131549006e01987d901d612cc25a84b10a8a15241874015801200440538001021201043958f5f0d821744266826724ea031421785cb002a006c20f803504f612bc0b2401b8012000400880a7021201043958f5f0e523b741f781ca802b0c7411b4011801202ac06c8019018a004482c80d28023002400c80c500e60294000821d00760f041f486c1085e14bc01a8107140e20ec065803f1f9500060048011000e0054053800100de031405285cb1896034c61f807103be032c00485cb1896034c61f809b007a1c9c7788f1d0e4600cc08683e921422b9c7d384d91f921c3c0f4865108ae12e429a8b0480030024053809d0bda008c05285b30036034c61f861d00e2077c7c280010d7626f408e803a8037104c234801a8047002410d80af0046085404d4023a1424884069401b8546011a008c01104720024003809d097614b400a80a70036008c01d811d24ca029461f87c301a5008e0048251018a085491980a480370024053809d013601c400d81df0076032c619872b1ede2bb200dc0090a5a12ec08e926509ee02943588f850b6216cc0f580c4802b001c00c833b0189004611c800907fa10042018007013a44ec145841b01a602940538c3f013600f43958f6f04da2bb40f6803b042e02ba004c0550046051421880090a5e004403382ef02a249a4043800d000a01a402780c10215004600d8023252e004415c802d00ba0ccc1f4821b06ae07b404c807a8023008c00d9297005a017400883ed0722428410d834e8023006c94b8011005a42dc1564011805a006c01e872b107a008c94b805d01260254008802300120dfc37080a10472005404040a1885217da04ac3a70d7a01ea049c02d003600f43948edd01260fdc04a8eed01e10256049802d003600f4011929700ba004606683f30e4e3bc43918eb9023242847d3801108a5024e016801b007a00cc011929700ba00241bf86e1028a024c04a83e9043603b204ac14500121b84011837f003600b494b805d006600f404987271de21cac3ef883d0e4610a45738fa70f2e17dc13484cf0e0d024e395883d0e4610a43cb85f7095e12d411c81a906f5017601883bb074e0e447f38332805b008c94b852f001219dc02a8145086200b431a84c5009e1a9c37590af0c1218741118259058e16047c6402d804600241bf867700aa024a00dc0090cee008c218801b005a12ec89d86a70dde3e640028413097610c489d8055037211a4925809507ae0a8c824402d8012006c016802306fe19dc02a8145252e0f6402e80938dde3e641c18005001e452477b405d871e0fbc21486770dc210c426286a70dd642bc30e83c30b6600f43958f5f107a433c4dd85f30a8208e42ba85a90b4a0c0c340402d804610c40338417009e021a00dc01b005a0ecc1ec9297044200c2016c14508623f1c19992970059006e00d805d252e0faa02ec023097614b47b58473252e0fb402e82ac805b0a44018401b803600b485083b2805b099c2968291006202d41d3401b84ce008c00d84bb0a5a3dac239802d06ce0d3c02ec03107d2106424d91a4805b099c011829100620e9c1c883bb0b663e1435d82170075006e13383b315de0d6a004c0230d264a5c016861d0442028400483d9071e01741d980ad2142010400d835a80bb1a4c0508145004614bc5c69297005a1874110800907b21e042078621207a015421882f91f6e0d6c087800503da010404080d50e55002605080230d2614bc3c084c500aa051481e81b9252e00b430e8f2f171a08842888473095e103c310843100ba0be47db82e3021e00140048451200e02042e082390aea024c05f8357085207b41f1874b0fa502fe25780410e561ca47b78edd09c6137c772826f03da1c041b04093871a0dcc2248093069d01760508145004614bc5c69297005a187411085d10a2211cc3c084c5095e188481e81b900aa01741c6837308920e44049913d0e461c9c75c8f1d1de202fa02ec145004614bc94b802d0c3a08842888473018e0ccc214805c818f02842978621018e0dec85080ad06e2006c02040c7a27a02b63918eb90e563dbc0508033028a008c2979297005a18743c0851108e612bc21491a50f2e0f8c1f485ef074e2bb403d40a180461a4c2978781098a051494b802d0c3a2e34110851108e6103c31083eb07da0da415c842901420ab402ec3e900b9028602a81450a5e40f40dc8f2f08623edc1718009200e17042ba80cf227900b601186930a5e1e042578621252e00b41f5834107da0da401b80a104f21f644179292814300b40118693252e01540dc81450a5e40f45c68781081e1314288847307d618841b480a1055a157407a85ea81430fb401883e90442469415c87cf01e6217a016c023028a14bc2888781098a2e3494b81b900aa00b405082e515de0e42050c0230d2614bc310802d06e6) (ReplayFast.packedGroup 6 0xe12002c073000a055c0178017082611a4766842104aa0d82017c157005d01ce00c803080e3026402e406f85860b3402e406d8062005a033c09d0149004e33b801280cb00ac14b40578056145a011c07b004500462638010809f00ac0274053805609f2019c02b1f3d00b6000804713ad007e0278086800f001c0028031044241a40164005800a001e0008066800b01cc002805300ea007c0ab805700ee023c003807f25a60222003c06f005a44443948edd0ec61c9c39f87231d5a055c03b80fb0176001c032812301860bf40649001259641ec0ac803280af01b406e9058806712d40b684e105c2020a002c073003e01bc0ab803304421054016807722221c9c39f83ef21aa158c22883d31ca200140468064806701d4039801f07de01c42d9806f0066471c75191b702ee015a019c071003e01bc0ab802d00ee00cc8888723002a19fc032407d802a048a00fd0e100da037400f802d010a019403e80e3006e104c7b387270e7e3c7439180bb005241747668056810b104c0568157014e01dc04282070145029e023802b0112082c02840a5814a029a057c09905fa0172001c0df0005021e04380028097012c00140118022000a056c3210005001e00381348157001c27840a9800e3ca2053c00705a1029600384ec81470d6400140a18286000a04ec00702b5026e310800281330c0400140958552000a049c003000e1b72048c9cf0005023e0a88002811b4aac00140318006001c018408b9ee2000a044c9a7000502166ff800281034114001407f8f7e000a03bc00700ed01ee219800280eb001c13c4073800e0ab2038c00707d901be00383ea80db001c1ed4069800e1872033c00707110196003836880c7097c0014061800e0eba02fc0070769017600383b680b7001c11b4059800e080a02bc00706c90156033800280a3018c001404980be000a023c14d000500f609d8002806b015c001402d800e0ae2015c4310005008e8d68002803f0124001400f803e2eca005c007058e112a003c0010006001c0058136800f003c003802d00160dca009c003040a0d4a007c02d0026014c0118bc1069e00ac0078c330e4e1cfc40a40138016008c01a800f01ca0104393873f1e3a1c8c0198069217e01f401483e520ba411c0094035801e0394016847700821ca476e8051006900b60fb80028047000c0078017001641a409b400b8c32002a006d27f0005002e001802d04ce037412b800b0b96018482d857f0301002e016826701ba0b24162868d0402003401183ef0b5a16bc2be800a80470034228800f002e483c011400d805a099c06e8053001e003400b802307ca1d6c85f83f08047003c00b803d0e4e3bc434682c50592099c06e802d0b5e150408c400d80061a3416282c908620fbc2d78567001a40442e492e7201d003600183ef0d1a0b141648257000e1ba402c844f001a022c2818ea48017000c80383cd0015003e1098003001e00040a0400f8c32084c0074013800601fc1a7400f80060854221833104ce037400380010862004c12b80230a56083c7ea85cb13a20d5c37486ed1896003c0d681ab06660194795818107d23b6c284868d0f96129c3908fda8047108400183d90002109410a8443000e108c965880b0eca147c00980e9042200ec1cb816b02560722009c1410005001e0008003000e04dc009826701ba011c011805500ba005c209821307de2a7c0a08069069e016c047405d80061b941f48141044a08a41a783090075015603f8002808f02c400140078006095c30c81fd00260d0c02984330982099c06e814d000e14ac7e080b7008e0d6441f86e900aa005c00686810d1601b436f828509de0a2401fc579007e1c0437e8b76807f2de43818b9c8027000c0a684c7007e014c6938013008f000c0a682571d4a001413380dd098e10c47cf80470c32027c05e861100c2052a01fc035007e084c0018023026e03ec0a081f700ba44441c680170e521ae428f83ef1dba13942288ca30a82093c1ea800506b100fe01f800280db0fe4372842080d3000c05d813680bb1b940114055800618fc807857d20b5011e00182c905aa0524340403f826e021401ac003070207dc1c7402d800601fc17584108047053c0014021a3521254751401b800600840a4805e80330a440014015800600040e14013883e0d4a003c003029a40c2001c0010006006400983a1000d004e04e80150036004c057401b804608bc00d4013817603ec011801b0a3e055c0098053014a1ae401681130196472416c402d8026014c05280d3006a0aea011c01300a6029466680a68037147c01d83970046006c05180a68047004c02984cd0db6055c052809b00ea0ed47eb401b807604040098053014a006c94d82af00d9006e080801300a6029405580d90f6220247fe90590069006606280190036034c053800120d202ca00dc0c500260064003801b2442029200dc0a725be00f200ac0010165004e06280150026029c7f3809c802b029400980a7099a031400080b322221c9c78e873f002a034c5e090d5012202bc228809b017608ac24e4015a2221c9c7788f1d0e463ae407f8429054e0fa476391a710aa0f7c08c809b234a02e4328881b0aee07b4781401380320312008c14d0111002632f83d68003002400a8011014e0004009803b2242032c07980410e4e3bc406980351f4d)) (q (ReplayFast.packedGroup 5 0x140f2800700760e540088191024e2afc35e83d906da32b461940118006001c01d8395001e01541108183024a02ac02486bb078500360008047001a131c01980950056003c03b822100a640640369007013e0b8a006c017001d00160008011000a00340078019007e013403b822100da01a400e8417002500660088005001a19dc0078077044201b400e8417009e00641668ef6801b003c5d0804d00ee08840368069001a4162002c06f000a003c03b8221003701b400e841700a63bda00bc0770442105c0364011801e004400b81790035005e001800f002200d4003801702ea01540bd8171007a043c0c2859d003e0084013816914d9008650589fb0e02280a00fcac515721c045604017805e01b4007801700ee105c00e80370045005e0088047004900460078001005a007c000867500da00c400e8021082e196401b837f002e009400882cd098e019201bc091002500c60008077001d007e000802f00da007c012802300c6024a011c0210b0a008a012c003000201b40038675001e01a40188025073601dc00e841700a6010c024803700820dda024c003024a01ac055404380060efc77b40418466010a01bc4b5000e02ec226875f0ec2201478e83f50432025a018c00300d201b41c0843d07e2275c2d986b9006e12d407787d915d220bc09185d50a820082017c001001e00b61108076803f131c04d848700ad006e17f80a88033005c2e5828e802f013c377400f8032003c1108ef5000201b2007c01f003226f400f800f00821ca43b187231d5a012400d800700d201ec031802f00a20c1c09580d1031a00b2007c003003e01240188019000e0cc423080170666012c01d86db00b60e5457481a701562afc03480a10ad6003a025c049002e007c00c804b005e0d1c4e0404b80d226f200fc003003600640c8810f009603ec212803d0626035c00f404b820a006a024c0030092087c0c84049843e006c00c803b0d7a27042f289bc8037000c00c80070036088410f803b03220e544d9800100bd006e001801900620ecc77a801b00d226f403f810e8037000c00c83c300620ecc77a83d9009200ec23383bf00f60204025810f01ee006c1c0829b014200f406081928097000c03d8019000e00041c0839b017626cc05789a28093000c18e810309b605f2017c04b0115006600c80e1043a0004001822100cd007e90f803d080e012200cc003000201f200bc00307b21ae4221400585960b5c02e4003805e14ac25d80010056005c002801900d201dc036800313de104c23487c30242007c925835513e61bec4ef402f80020064870806c802f000400c80310742005a002c0050002) (q (ReplayFast.packedGroup 3 0x3bdc16182cd00c1003e110846b1966000400d400d800a1072005c003000e0014000803900ee00ac00a810f024626cc1c2807101760bf44d14007800a00240ab800700ee0884036801d082e014c20e843b1ded001e00180050012001c1c9803b02ae087400683bd084202ec88887271e3a003c04780c30d1a0bdc014807d0015003e001800700120e4c01d8157043a02ec006807d13450036001800901ee03ec1ec400b935e4a144df400980020e14002c003000a002401786da80130c74001800100560014007807700f201b420b801d04fe0114004400580020034005805f000a0bec10b8058801b00c410e8003001a) (ReplayFast.packedGroup 1 0xa002c2108003000e087401d800f00120004110806d082e014c00e800d00861b0407c823d1f5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34607 : (runProg 6 (evenMask 217) (s34607,get4 s34607 0) p34607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h35 h38 h47 h56 h68 h74 h85 h86 h104 h108 h111 h116 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u3 := (R u35 (R u4 (R u1 Z92 1) 4) 35)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s34607 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1033 116),Z4913,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1891 101),(R Z6165 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2841,(R Z7445 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z417 1),(R Z4004 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1236,Z5108,Z1236,Z1236⟩,⟨(R u108 Z2252 108),(R Z6491 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3074 u52 52),(R Z7742 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z687,Z4380,Z687,Z687⟩,⟨(R u91 Z1428 91),Z5244,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u111 Z2416 111),Z6940,(R u111 Z2416 111),(R u111 Z2416 111)⟩,Z3280⟩,⟨⟨Z815,Z4668,Z815,Z815⟩,⟨(R u91 Z1596 91),Z5768,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2646 u99 99),Z7115,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3784,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z4947,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨Z1958,Z6303,Z1958,Z1958⟩,⟨(R u57 Z2923 57),(R Z7511 u128 128),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4084,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5124,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2269 108),(R Z6540 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z718 u74 74),Z4460,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1503,Z5349,Z1503,Z1503⟩,⟨Z2455,Z6980,Z2455,Z2455⟩,Z3359⟩,⟨⟨(R u1 Z840 1),Z4732,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1629,(R Z5871 u56 56),Z1629,Z1629⟩,⟨(R u116 Z2692 116),Z7295,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),Z3833,(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1158,Z5014,Z1158,Z1158⟩,⟨(R u57 Z2070 57),(R Z6370 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2946,Z7554,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z610 108),Z4152,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1377 27),Z5150,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),(R (R Z6626 u104 104) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3178⟩,⟨⟨(R u111 Z757 111),Z4536,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1530,Z5509,Z1530,Z1530⟩,⟨Z2541,(R (R Z7015 u104 104) u128 128),Z2541,Z2541⟩,Z3417⟩,⟨⟨Z918,(R Z4766 u8 8),Z918,Z918⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨(R u101 Z2732 101),(R Z7342 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3875,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1193,Z5068,Z1193,Z1193⟩,⟨(R Z2138 u44 44),Z6455,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7665 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z4244,Z671,Z671⟩,⟨(R u27 Z1395 27),Z5182,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),Z6895,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3211⟩,⟨⟨Z787,Z4600,Z787,Z787⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R u116 Z2578 116),Z7072,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3471⟩,⟨⟨(R u91 Z980 91),(R Z4857 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u35 (R (R Z1789 u3 3) u33 33) 35),(R Z6099 u128 128),(R u35 (R (R Z1789 u3 3) u33 33) 35),(R u35 (R (R Z1789 u3 3) u33 33) 35)⟩,⟨Z2790,Z7401,Z2790,Z2790⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 (R u85 Z1077 85) 86),Z4918,(R u86 (R u85 Z1077 85) 86),(R u86 (R u85 Z1077 85) 86)⟩,⟨(R u101 Z1896 101),Z6246,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2852,(R Z7452 u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z450 65),(R Z4024 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1241 86),Z5112,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u108 Z2256 108),Z6495,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u116 Z3093 116),Z7756,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z691,Z4412,Z691,Z691⟩,⟨Z1457,Z5293,Z1457,Z1457⟩,⟨(R u111 Z2427 111),Z6947,(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3317⟩,⟨⟨Z819,Z4684,Z819,Z819⟩,⟨Z1608,Z5788,Z1608,Z1608⟩,⟨(R u116 Z2678 116),(R Z7120 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3563⟩⟩,⟨⟨⟨(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8),Z3791,(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8),(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8)⟩,⟨(R u86 Z1135 86),Z4983,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 (R u35 Z1970 35) 37),(R Z6318 u104 104),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2929 57),Z7519,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4104,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5129,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2273 108),(R Z6605 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z723 u74 74),Z4476,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1510,Z5360,Z1510,Z1510⟩,⟨(R Z2461 u44 44),Z6986,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3376⟩,⟨⟨(R u65 Z866 65),(R Z4751 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1644,Z6041,Z1644,Z1644⟩,⟨(R u116 Z2696 116),Z7308,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3598⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3840,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1174 u21 21),Z5037,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2096 121),Z6380,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),(R Z7635 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z630,Z4168,Z630,Z630⟩,⟨(R u91 Z1381 91),Z5158,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R Z6669 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3193⟩,⟨⟨Z761,Z4552,Z761,Z761⟩,⟨Z1536,Z5567,Z1536,Z1536⟩,⟨Z2559,Z7034,Z2559,Z2559⟩,Z3443⟩,⟨⟨Z929,(R Z4788 u8 8),Z929,Z929⟩,⟨(R (R (R Z1737 u2 2) u33 33) u38 38),(R Z6070 u104 104),(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R (R Z1737 u2 2) u33 33) u38 38)⟩,⟨(R u101 Z2740 101),Z7350,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩⟩,⟨⟨⟨Z382,Z3881,Z382,Z382⟩,⟨Z1206,Z5075,Z1206,Z1206⟩,⟨(R u108 Z2154 108),(R Z6463 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2982 121),(R Z7677 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z675,Z4268,Z675,Z675⟩,⟨(R u27 Z1400 27),(R Z5188 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2368,Z6917,Z2368,Z2368⟩,(R u111 Z3251 111)⟩,⟨⟨(R Z799 u8 8),Z4616,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),Z5650,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2582 116),(R Z7081 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3483⟩,⟨⟨(R u4 Z995 4),(R Z4867 u8 8),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u35 (R u4 Z1822 4) 35),Z6114,(R u35 (R u4 Z1822 4) 35),(R u35 (R u4 Z1822 4) 35)⟩,⟨(R u86 Z2797 86),Z7409,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z4927,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6262 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2856,(R (R Z7467 u104 104) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u10 Z469 10),(R Z4040 u8 8),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1245,Z5116,Z1245,Z1245⟩,⟨(R u108 Z2261 108),(R Z6503 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3106 57),(R Z7768 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z701,Z4428,Z701,Z701⟩,⟨(R u85 Z1475 85),Z5305,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u111 Z2431 111),Z6956,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3323⟩,⟨⟨Z823,Z4700,Z823,Z823⟩,⟨Z1617,(R Z5848 u56 56),Z1617,Z1617⟩,⟨(R u116 Z2682 116),Z7134,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3570⟩⟩,⟨⟨⟨(R (R u4 (R Z167 u2 2) 4) u8 8),Z3811,(R (R u4 (R Z167 u2 2) 4) u8 8),(R (R u4 (R Z167 u2 2) 4) u8 8)⟩,⟨(R u86 Z1139 86),Z4992,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6338,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u121 Z2934 121),Z7525,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4120,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1329,Z5133,Z1329,Z1329⟩,⟨(R u37 Z2281 37),(R Z6617 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3158⟩,⟨⟨Z735,Z4504,Z735,Z735⟩,⟨(R Z1521 u22 22),Z5381,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u108 Z2474 108),(R Z6993 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3384⟩,⟨⟨Z885,(R Z4756 u8 8),Z885,Z885⟩,⟨(R Z1654 u128 128),Z6045,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2700,Z7314,Z2700,Z2700⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),Z3859,(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,⟨(R u85 Z1178 85),Z5049,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2117,Z6394,Z2117,Z2117⟩,⟨(R u57 Z2954 57),(R Z7642 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z642,Z4184,Z642,Z642⟩,⟨(R u91 Z1385 91),Z5172,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2332,(R Z6710 u128 128),Z2332,Z2332⟩,Z3203⟩,⟨⟨(R u111 Z768 111),Z4568,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u86 Z1540 86),Z5589,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2564 u52 52),Z7054,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3449⟩,⟨⟨(R u27 Z941 27),(R Z4827 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1760,Z6078,Z1760,Z1760⟩,⟨Z2753,Z7359,Z2753,Z2753⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z402 u68 68) u104 104),Z3891,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z5082,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R Z2168 u74 74),Z6471,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7691,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z679,Z4284,Z679,Z679⟩,⟨(R u27 Z1404 27),Z5195,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2376,(R Z6924 u104 104),Z2376,Z2376⟩,Z3265⟩,⟨⟨Z805,(R Z4636 u56 56),Z805,Z805⟩,⟨(R u27 Z1570 27),Z5690,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2587,Z7089,Z2587,Z2587⟩,Z3491⟩,⟨⟨(R u4 Z1006 4),(R Z4887 u8 8),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u37 Z1879 37),Z6124,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,(R Z7426 u104 104),Z2824,Z2824⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z4935,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u101 Z1939 101),Z6295,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u116 Z2892 116),(R Z7504 u104 104),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u10 Z478 10),Z4060,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1254,Z5120,Z1254,Z1254⟩,⟨(R u108 Z2265 108),Z6512,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3118 57),(R Z7815 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z711,Z4444,Z711,Z711⟩,⟨(R u85 Z1493 85),Z5340,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2435,Z6972,Z2435,Z2435⟩,Z3351⟩,⟨⟨Z827,(R Z4716 u56 56),Z827,Z827⟩,⟨Z1624,Z5861,Z1624,Z1624⟩,⟨(R u116 Z2687 116),(R Z7150 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3577⟩⟩,⟨⟨⟨Z247,Z3817,Z247,Z247⟩,⟨Z1148,Z4996,Z1148,Z1148⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6358,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2941 121),(R Z7540 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z570 4),Z4140,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1355,Z5138,Z1355,Z1355⟩,⟨(R u37 Z2296 37),(R Z6622 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3172⟩,⟨⟨(R Z750 u47 47),Z4520,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1526 u22 22),Z5409,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u57 Z2503 57),(R Z7000 u128 128),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3390⟩,⟨⟨(R (R Z904 u2 2) u22 22),(R Z4761 u8 8),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨(R Z1658 u128 128),Z6053,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u37 Z2712 37),(R Z7335 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3615⟩⟩,⟨⟨⟨Z335,Z3864,Z335,Z335⟩,⟨(R u85 Z1186 85),Z5061,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2134,Z6451,Z2134,Z2134⟩,⟨(R u121 Z2974 121),Z7650,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4212,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1391 91),Z5176,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,Z6889,Z2345,Z2345⟩,(R Z3207 u128 128)⟩,⟨⟨Z778,Z4584,Z778,Z778⟩,⟨(R u86 Z1544 86),(R Z5594 u56 56),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u116 Z2570 116),Z7065,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3465⟩,⟨⟨(R u27 Z954 27),(R Z4836 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u35 Z1771 35),Z6093,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z7376 u104 104) u128 128),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3663⟩⟩,⟨⟨⟨Z406,(R Z3984 u8 8),Z406,Z406⟩,⟨(R u86 Z1231 86),Z5086,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6485,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7709 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4300 u56 56),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1424 91),Z5235,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2380,Z6934,Z2380,Z2380⟩,Z3271⟩,⟨⟨Z811,Z4652,Z811,Z811⟩,⟨(R u91 Z1585 91),(R Z5748 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u35 Z2613 35),Z7107,(R u35 Z2613 35),(R u35 Z2613 35)⟩,Z3509⟩,⟨⟨(R u116 Z1022 116),Z4909,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1886 37),(R Z6138 u104 104),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2834,(R Z7433 u128 128),Z2834,Z2834⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u33 33),Z3742,(R (R (R (R u1 Z18 1) u2 2) u3 3) u33 33),(R (R (R (R u1 Z18 1) u2 2) u3 3) u33 33)⟩,⟨(R Z1036 u68 68),Z4914,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1892 101),Z6234,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2843,Z7447,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z421 1),(R Z4008 u8 8),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u86 Z1238 86),Z5109,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u108 Z2253 108),(R Z6492 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7745 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z688 10),Z4384,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1429 91),Z5245,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u111 Z2418 111),Z6943,(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3283⟩,⟨⟨Z816,Z4672,Z816,Z816⟩,⟨(R u91 Z1597 91),(R Z5770 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2674 116),Z7116,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1132 86),Z4949,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u37 (R u35 Z1959 35) 37),Z6304,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u57 Z2924 57),Z7512,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4088,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5125,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2270 108),Z6546,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z719 u74 74),Z4464,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1504,Z5350,Z1504,Z1504⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z6981 u128 128),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3372⟩,⟨⟨(R Z852 u21 21),(R Z4733 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1631,Z5879,Z1631,Z1631⟩,⟨(R u116 Z2693 116),Z7297,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3835,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1167,Z5020,Z1167,Z1167⟩,⟨(R u57 Z2076 57),(R Z6371 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2947 57),Z7555,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4156,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u91 Z1378 91),(R Z5153 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z6627 u104 104) u128 128),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3181⟩,⟨⟨Z758,(R Z4540 u56 56),Z758,Z758⟩,⟨Z1533,Z5516,Z1533,Z1533⟩,⟨Z2547,Z7024,Z2547,Z2547⟩,Z3418⟩,⟨⟨(R u86 Z920 86),(R Z4767 u8 8),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1726,Z6062,Z1726,Z1726⟩,⟨(R u101 Z2734 101),Z7343,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3877,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1194,Z5070,Z1194,Z1194⟩,⟨(R u108 Z2144 108),Z6456,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2979 121),(R (R Z7666 u104 104) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4248,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1396 27),Z5184,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),Z6898,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3233⟩,⟨⟨Z790,Z4604,Z790,Z790⟩,⟨(R u27 Z1554 27),(R Z5613 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2579 116),(R Z7074 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3472⟩,⟨⟨Z985,(R Z4858 u8 8),Z985,Z985⟩,⟨(R u35 (R (R Z1791 u3 3) u33 33) 35),(R Z6100 u128 128),(R u35 (R (R Z1791 u3 3) u33 33) 35),(R u35 (R (R Z1791 u3 3) u33 33) 35)⟩,⟨(R u86 Z2792 86),(R Z7403 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3749,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1083 85),Z4919,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1898 101),Z6248,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2853,(R Z7462 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z455 u74 74),(R Z4028 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u86 Z1242 86),Z5113,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u108 Z2258 108),Z6496,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3094 108),(R Z7758 u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z695,Z4416,Z695,Z695⟩,⟨(R Z1469 u21 21),Z5295,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u111 Z2428 111),Z6949,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3319⟩,⟨⟨Z820,Z4688,Z820,Z820⟩,⟨Z1609,Z5829,Z1609,Z1609⟩,⟨(R u116 Z2679 116),Z7125,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3564⟩⟩,⟨⟨⟨(R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8),Z3792,(R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8),(R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8)⟩,⟨(R u86 Z1136 86),Z4985,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 (R u35 Z1971 35) 37),(R Z6319 u104 104),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u121 Z2930 121),Z7520,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4108 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z5130,Z1307,Z1307⟩,⟨(R u108 Z2274 108),(R Z6606 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z724,Z4480,Z724,Z724⟩,⟨Z1513,(R Z5369 u56 56),Z1513,Z1513⟩,⟨(R u111 (R u108 Z2462 108) 111),Z6989,(R u111 (R u108 Z2462 108) 111),(R u111 (R u108 Z2462 108) 111)⟩,Z3378⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4752 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1646,Z6042,Z1646,Z1646⟩,⟨(R u116 Z2697 116),Z7309,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3599⟩⟩,⟨⟨⟨Z300,Z3841,Z300,Z300⟩,⟨(R u85 Z1175 85),Z5039,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2100 121),Z6390,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),Z7637,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z634,Z4172,Z634,Z634⟩,⟨(R u91 Z1382 91),Z5159,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R Z6670 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3194⟩,⟨⟨(R u111 Z763 111),Z4556,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u86 Z1537 86),Z5572,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2560,(R Z7035 u128 128),Z2560,Z2560⟩,Z3445⟩,⟨⟨Z933,(R Z4797 u8 8),Z933,Z933⟩,⟨Z1752,(R Z6071 u104 104),Z1752,Z1752⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7351,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3641⟩⟩,⟨⟨⟨Z387,Z3883,Z387,Z387⟩,⟨(R (R Z1222 u8 8) u22 22),Z5076,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 Z2155 108),(R Z6464 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2998,(R Z7686 u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u10 Z676 10),Z4272,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1401 27),Z5190,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,Z6918,Z2371,Z2371⟩,(R u111 Z3253 111)⟩,⟨⟨(R Z801 u8 8),Z4620,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),Z5656,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2583 116),Z7083,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3486⟩,⟨⟨Z1000,(R Z4869 u8 8),Z1000,Z1000⟩,⟨(R u35 (R u4 Z1825 4) 35),Z6116,(R u35 (R u4 Z1825 4) 35),(R u35 (R u4 Z1825 4) 35)⟩,⟨Z2800,(R Z7410 u128 128),Z2800,Z2800⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 (R u85 Z1124 85) 86),Z4930,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R u101 Z1936 101),(R Z6264 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2857,Z7476,Z2857,Z2857⟩⟩,⟨⟨(R u10 Z471 10),(R Z4044 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1246,Z5117,Z1246,Z1246⟩,⟨(R u108 Z2262 108),(R Z6504 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3111 57),(R Z7805 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z705,Z4432,Z705,Z705⟩,⟨(R u85 Z1481 85),Z5327,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u111 Z2432 111),Z6957,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3327⟩,⟨⟨Z824,Z4704,Z824,Z824⟩,⟨Z1620,(R Z5849 u56 56),Z1620,Z1620⟩,⟨(R u116 Z2684 116),(R Z7136 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3813,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u86 Z1140 86),Z4993,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z2000 101),Z6342,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),Z7528,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z560,Z4124,Z560,Z560⟩,⟨Z1344,Z5135,Z1344,Z1344⟩,⟨(R u37 Z2284 37),(R Z6618 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3160⟩,⟨⟨Z738,Z4508,Z738,Z738⟩,⟨(R Z1522 u22 22),Z5398,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u57 Z2490 57),Z6995,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3385⟩,⟨⟨Z887,(R Z4757 u8 8),Z887,Z887⟩,⟨(R Z1655 u128 128),Z6046,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u37 Z2703 37),Z7317,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3604⟩⟩,⟨⟨⟨Z331,Z3860,Z331,Z331⟩,⟨Z1180,Z5057,Z1180,Z1180⟩,⟨Z2122,(R Z6398 u128 128),Z2122,Z2122⟩,⟨(R u57 Z2955 57),(R Z7644 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z643,Z4188,Z643,Z643⟩,⟨(R u91 Z1387 91),Z5173,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2335,Z6885,Z2335,Z2335⟩,Z3204⟩,⟨⟨(R u111 Z770 111),Z4572,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u86 Z1541 86),Z5591,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2565 u52 52),Z7056,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3456⟩,⟨⟨(R u27 Z945 27),(R Z4828 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1761,Z6080,Z1761,Z1761⟩,⟨Z2758,(R Z7371 u104 104),Z2758,Z2758⟩,Z3649⟩⟩,⟨⟨⟨(R Z403 u104 104),Z3930,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u86 Z1228 86),Z5083,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2170,Z6472,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7694,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z680,Z4288,Z680,Z680⟩,⟨(R u91 Z1421 91),Z5196,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,Z6926,Z2377,Z2377⟩,Z3267⟩,⟨⟨Z806,Z4640,Z806,Z806⟩,⟨(R u27 Z1572 27),Z5695,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2592,Z7092,Z2592,Z2592⟩,Z3495⟩,⟨⟨(R Z1011 u52 52),(R (R Z4900 u8 8) u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1880 37),Z6125,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2827 u56 56),Z7428,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z4939,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u101 Z1940 101),Z6296,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u116 Z2898 116),Z7506,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4072,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5121,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2266 108),Z6522,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3123 57),(R (R Z7816 u104 104) u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z712,Z4448,Z712,Z712⟩,⟨Z1496,Z5341,Z1496,Z1496⟩,⟨Z2449,(R Z6974 u104 104),Z2449,Z2449⟩,Z3352⟩,⟨⟨Z828,(R Z4720 u56 56),Z828,Z828⟩,⟨Z1626,Z5862,Z1626,Z1626⟩,⟨(R u116 Z2688 116),(R (R Z7151 u104 104) u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3578⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3823,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1154,Z4997,Z1154,Z1154⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6362,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),(R Z7543 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 (R u4 Z576 4) 10),Z4141,(R u10 (R u4 Z576 4) 10),(R u10 (R u4 Z576 4) 10)⟩,⟨(R Z1356 u74 74),Z5141,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z6623 u104 104),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3173⟩,⟨⟨Z752,Z4524,Z752,Z752⟩,⟨Z1527,(R Z5412 u56 56),Z1527,Z1527⟩,⟨(R u121 Z2516 121),(R Z7010 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3412⟩,⟨⟨(R (R Z906 u2 2) u22 22),(R Z4762 u8 8),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6054,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2714 37),Z7337,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3616⟩⟩,⟨⟨⟨Z336,Z3866,Z336,Z336⟩,⟨(R u85 Z1188 85),Z5062,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u10 Z2135 10),Z6452,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2975 121),(R Z7651 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4220,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1392 91),Z5177,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z6890,Z2348,Z2348⟩,(R Z3208 u128 128)⟩,⟨⟨Z781,Z4588,Z781,Z781⟩,⟨Z1545,Z5595,Z1545,Z1545⟩,⟨(R u116 Z2571 116),Z7068,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3467⟩,⟨⟨(R u91 Z967 91),(R Z4838 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u35 Z1773 35),Z6094,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7385,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R Z3988 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1232,Z5103,Z1232,Z1232⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6486,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7710 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4304,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1425 91),Z5240,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2381,Z6935,Z2381,Z2381⟩,Z3274⟩,⟨⟨Z812,Z4656,Z812,Z812⟩,⟨(R u91 Z1586 91),(R Z5749 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2616 u52 52),Z7108,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3512⟩,⟨⟨Z1026,Z4910,Z1026,Z1026⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6139 u104 104),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2837,Z7434,Z2837,Z2837⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z4915,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u101 Z1894 101),Z6238,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2847,Z7450,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z424 1),(R Z4012 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1239 86),Z5110,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u108 Z2254 108),Z6493,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7746 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z689 10),Z4396,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1446,(R Z5264 u56 56),Z1446,Z1446⟩,⟨(R u111 Z2420 111),Z6944,(R u111 Z2420 111),(R u111 Z2420 111)⟩,(R Z3286 u56 56)⟩,⟨⟨Z817,Z4676,Z817,Z817⟩,⟨(R u91 Z1598 91),Z5778,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2675 116),(R Z7117 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3787,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u86 Z1133 86),Z4967,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u37 Z1961 37),Z6306,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2925 57),(R Z7514 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4096,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5127,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2271 108),Z6558,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z720 u74 74),Z4468,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1506,Z5352,Z1506,Z1506⟩,⟨(R (R Z2458 u44 44) u47 47),Z6982,(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,Z3373⟩,⟨⟨(R u65 Z859 65),(R Z4738 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1635,Z5907,Z1635,Z1635⟩,⟨(R u116 Z2694 116),(R Z7299 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u86 Z289 86),Z3837,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1168,Z5021,Z1168,Z1168⟩,⟨(R u57 Z2083 57),(R Z6372 u104 104),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2948 57),Z7564,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,⟨(R u91 Z1379 91),Z5155,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),(R (R Z6628 u104 104) u128 128),(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3183⟩,⟨⟨(R u111 Z759 111),Z4544,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u86 Z1534 86),Z5526,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2548,Z7025,Z2548,Z2548⟩,Z3420⟩,⟨⟨(R u86 Z922 86),(R Z4786 u8 8),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u38 38),Z6064,(R (R (R Z1734 u2 2) u33 33) u38 38),(R (R (R Z1734 u2 2) u33 33) u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7345 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3635⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3879,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1199,Z5071,Z1199,Z1199⟩,⟨(R u108 Z2145 108),(R Z6461 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2980 121),Z7675,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z673,Z4252,Z673,Z673⟩,⟨(R u27 Z1398 27),Z5185,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),Z6899,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3234 u47 47)⟩,⟨⟨Z796,(R Z4608 u56 56),Z796,Z796⟩,⟨(R u27 Z1558 27),Z5616,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2580 116),Z7079,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3475⟩,⟨⟨Z989,(R (R Z4864 u8 8) u56 56),Z989,Z989⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨(R u86 Z2794 86),Z7405,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4921,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z6254,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2854,(R Z7465 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u10 Z462 10),(R Z4032 u8 8),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u86 Z1243 86),Z5114,(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨(R u108 Z2259 108),(R Z6501 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7766,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z699,Z4420,Z699,Z699⟩,⟨Z1470,Z5298,Z1470,Z1470⟩,⟨(R u111 Z2429 111),(R Z6951 u104 104),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3321⟩,⟨⟨Z821,Z4692,Z821,Z821⟩,⟨Z1615,Z5840,Z1615,Z1615⟩,⟨(R u116 Z2680 116),(R Z7129 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3568⟩⟩,⟨⟨⟨(R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8),Z3805,(R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8),(R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8)⟩,⟨(R u86 Z1137 86),Z4986,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1974 37),(R Z6320 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2931 121),(R Z7521 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4112,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u10 Z1321 10),Z5131,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2275 108),(R Z6607 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z726,Z4488,Z726,Z726⟩,⟨Z1516,Z5371,Z1516,Z1516⟩,⟨(R u111 Z2465 111),Z6990,(R u111 Z2465 111),(R u111 Z2465 111)⟩,Z3380⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4754 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1649,Z6043,Z1649,Z1649⟩,⟨(R u116 Z2698 116),Z7310,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3601⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u8 8),Z3854,(R (R Z321 u3 3) u8 8),(R (R Z321 u3 3) u8 8)⟩,⟨(R u85 Z1176 85),Z5042,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2106 121),Z6392,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),Z7640,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z639,(R Z4176 u56 56),Z639,Z639⟩,⟨(R u91 Z1383 91),Z5162,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,Z6702,Z2329,Z2329⟩,Z3201⟩,⟨⟨(R u111 Z765 111),Z4560,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1538,Z5579,Z1538,Z1538⟩,⟨(R Z2562 u52 52),(R Z7036 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3446⟩,⟨⟨Z936,(R Z4813 u8 8),Z936,Z936⟩,⟨Z1755,(R Z6072 u104 104),Z1755,Z1755⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7354 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3642⟩⟩,⟨⟨⟨Z393,Z3884,Z393,Z393⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z5077,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2157 108),Z6469,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7687 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4276,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1402 27),Z5191,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,Z6921,Z2374,Z2374⟩,(R u111 Z3257 111)⟩,⟨⟨(R Z803 u8 8),Z4624,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),Z5669,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2584,Z7085,Z2584,Z2584⟩,Z3488⟩,⟨⟨(R u4 Z1001 4),(R Z4874 u8 8),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u4 Z1831 4),Z6121,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,Z7423,Z2806,Z2806⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z4931,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u101 Z1937 101),Z6293,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2858,(R Z7487 u128 128),Z2858,Z2858⟩⟩,⟨⟨(R u10 Z472 10),(R Z4048 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1247,Z5118,Z1247,Z1247⟩,⟨(R u108 Z2263 108),Z6509,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3112 57),(R Z7806 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z706,Z4436,Z706,Z706⟩,⟨Z1483,Z5328,Z1483,Z1483⟩,⟨(R u111 Z2433 111),(R Z6958 u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3339⟩,⟨⟨Z825,Z4708,Z825,Z825⟩,⟨Z1621,Z5854,Z1621,Z1621⟩,⟨(R u116 Z2685 116),(R Z7146 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3814,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u86 Z1141 86),Z4994,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6354,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2939 121),Z7529,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,⟨Z1348,Z5136,Z1348,Z1348⟩,⟨(R u37 Z2285 37),(R Z6619 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3166⟩,⟨⟨(R Z747 u47 47),Z4512,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R Z1524 u22 22),(R Z5399 u56 56),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u57 Z2497 57),Z6998,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3386⟩,⟨⟨Z892,(R Z4758 u8 8),Z892,Z892⟩,⟨(R Z1656 u128 128),Z6047,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u37 Z2706 37),Z7318,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3613⟩⟩,⟨⟨⟨Z333,Z3861,Z333,Z333⟩,⟨Z1182,Z5059,Z1182,Z1182⟩,⟨(R u10 Z2124 10),Z6449,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2956 57),Z7646,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z660,Z4192,Z660,Z660⟩,⟨(R u91 Z1388 91),(R Z5174 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,Z6886,Z2341,Z2341⟩,(R Z3205 u128 128)⟩,⟨⟨Z771,(R Z4576 u56 56),Z771,Z771⟩,⟨Z1542,Z5592,Z1542,Z1542⟩,⟨(R Z2567 u52 52),Z7057,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3462⟩,⟨⟨(R u27 Z947 27),(R Z4831 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1762,Z6090,Z1762,Z1762⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7374 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u104 104),(R Z3976 u8 8),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R u86 Z1229 86),(R Z5084 u56 56),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u35 Z2185 35),Z6482,(R u35 Z2185 35),(R u35 Z2185 35)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7696 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z681,Z4292,Z681,Z681⟩,⟨(R u91 Z1422 91),Z5203,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2378,(R Z6931 u128 128),Z2378,Z2378⟩,Z3268⟩,⟨⟨Z808,Z4644,Z808,Z808⟩,⟨(R u91 Z1580 91),(R Z5734 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z7093,Z2594,Z2594⟩,Z3496⟩,⟨⟨Z1016,Z4905,Z1016,Z1016⟩,⟨(R u37 Z1881 37),Z6130,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2829 u56 56),Z7431,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z4940,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u101 Z1941 101),Z6301,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7509,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4076,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5122,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2267 108),Z6526,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3124 57),(R (R Z7817 u104 104) u128 128),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z713,Z4452,Z713,Z713⟩,⟨Z1500,Z5347,Z1500,Z1500⟩,⟨Z2450,Z6976,Z2450,Z2450⟩,Z3353⟩,⟨⟨Z829,Z4724,Z829,Z829⟩,⟨Z1627,(R Z5869 u56 56),Z1627,Z1627⟩,⟨(R u116 Z2690 116),Z7160,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3579⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),Z3824,(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38)⟩,⟨Z1156,Z4999,Z1156,Z1156⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6364,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R Z7544 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 (R u4 Z579 4) 10),Z4144,(R u10 (R u4 Z579 4) 10),(R u10 (R u4 Z579 4) 10)⟩,⟨(R Z1357 u74 74),(R Z5144 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2307 101),(R Z6624 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3174⟩,⟨⟨(R u111 Z754 111),Z4528,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u86 Z1528 86),(R Z5413 u56 56),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u121 Z2519 121),(R Z7013 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3413⟩,⟨⟨(R (R Z908 u2 2) u22 22),(R (R Z4764 u8 8) u56 56),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6055,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2722 u21 21),Z7340,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3619⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3868,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1189 85),Z5066,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u10 Z2136 10),Z6453,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2976 121),(R Z7661 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4228,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1393 91),Z5178,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z6891,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3209⟩,⟨⟨Z783,Z4592,Z783,Z783⟩,⟨(R u86 Z1546 86),Z5596,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2573,Z7070,Z2573,Z2573⟩,Z3469⟩,⟨⟨(R u91 Z973 91),(R Z4847 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),(R Z6097 u128 128),(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7399,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R Z3996 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1234,Z5106,Z1234,Z1234⟩,⟨(R u108 Z2250 108),(R Z6489 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,(R (R Z7711 u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z685,Z4308,Z685,Z685⟩,⟨(R u91 Z1426 91),Z5241,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u111 Z2411 111),Z6936,(R u111 Z2411 111),(R u111 Z2411 111)⟩,Z3276⟩,⟨⟨Z813,(R Z4660 u56 56),Z813,Z813⟩,⟨(R u91 Z1591 91),Z5760,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2621 116),(R Z7110 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3515⟩,⟨⟨(R u116 Z1028 116),Z4911,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1889 101),(R Z6140 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2839,(R Z7436 u104 104),Z2839,Z2839⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 (R u85 Z1072 85) 86),Z4916,(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R u101 Z1895 101),Z6245,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2850,Z7451,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z443 65),(R Z4016 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u86 Z1240 86),(R Z5111 u56 56),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u108 Z2255 108),Z6494,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7747 u104 104) u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4408 u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1447,Z5276,Z1447,Z1447⟩,⟨(R u111 Z2424 111),(R Z6945 u128 128),(R u111 Z2424 111),(R u111 Z2424 111)⟩,(R Z3288 u56 56)⟩,⟨⟨Z818,(R Z4680 u56 56),Z818,Z818⟩,⟨Z1606,(R Z5785 u56 56),Z1606,Z1606⟩,⟨(R u116 Z2677 116),Z7118,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3789,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u86 Z1134 86),Z4979,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u37 Z1962 37),Z6310,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2926 57),Z7516,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5128,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2272 108),(R Z6566 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z722 u74 74),Z4472,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1507,(R Z5359 u56 56),Z1507,Z1507⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z6984 u104 104),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,Z3375⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4744 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1640,Z6030,Z1640,Z1640⟩,⟨(R u116 Z2695 116),Z7301,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3839,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1170 u21 21),Z5030,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2086 u33 33),Z6378,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2949 57),Z7633,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z621,Z4164,Z621,Z621⟩,⟨(R u91 Z1380 91),Z5156,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6662,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3192⟩,⟨⟨(R u111 Z760 111),Z4548,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u86 Z1535 86),Z5529,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2558,(R Z7026 u128 128),Z2558,Z2558⟩,Z3441⟩,⟨⟨(R u86 Z927 86),(R Z4787 u8 8),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u38 38),(R Z6069 u104 104),(R (R (R Z1735 u2 2) u33 33) u38 38),(R (R (R Z1735 u2 2) u33 33) u38 38)⟩,⟨(R u101 Z2738 101),Z7347,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩⟩,⟨⟨⟨Z381,Z3880,Z381,Z381⟩,⟨Z1201,Z5074,Z1201,Z1201⟩,⟨Z2148,(R Z6462 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2981 121),Z7676,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z674,Z4264,Z674,Z674⟩,⟨(R u27 Z1399 27),(R Z5187 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,(R Z6900 u128 128),Z2367,Z2367⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z798 u8 8),Z4612,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1559 27),Z5644,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2581 116),Z7080,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3479⟩,⟨⟨(R u4 Z992 4),(R Z4866 u8 8),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u35 Z1819 35),Z6112,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u86 Z2795 86),Z7408,(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z4925,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u101 Z1901 101),Z6256,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2855,(R Z7466 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u10 Z463 10),(R (R Z4036 u8 8) u56 56),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1244,Z5115,Z1244,Z1244⟩,⟨(R u108 Z2260 108),(R Z6502 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3105,(R Z7767 u128 128),Z3105,Z3105⟩⟩,⟨⟨Z700,Z4424,Z700,Z700⟩,⟨(R Z1473 u21 21),Z5304,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u111 Z2430 111),Z6953,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3322⟩,⟨⟨Z822,(R Z4696 u56 56),Z822,Z822⟩,⟨Z1616,(R Z5847 u56 56),Z1616,Z1616⟩,⟨(R u116 Z2681 116),Z7131,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3810,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u86 Z1138 86),Z4989,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6326,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u121 Z2932 121),(R Z7523 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4116,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u10 Z1324 10),Z5132,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2276,(R Z6608 u104 104),Z2276,Z2276⟩,Z3155⟩,⟨⟨Z729,(R Z4500 u56 56),Z729,Z729⟩,⟨Z1519,(R Z5378 u56 56),Z1519,Z1519⟩,⟨(R u111 (R u108 Z2468 108) 111),(R Z6991 u128 128),(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,Z3382⟩,⟨⟨Z883,(R Z4755 u8 8),Z883,Z883⟩,⟨Z1653,Z6044,Z1653,Z1653⟩,⟨(R u116 Z2699 116),(R Z7312 u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u8 8),Z3858,(R (R Z322 u3 3) u8 8),(R (R Z322 u3 3) u8 8)⟩,⟨(R u85 Z1177 85),Z5048,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2112,Z6393,Z2112,Z2112⟩,⟨(R u57 Z2953 57),Z7641,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z640,Z4180,Z640,Z640⟩,⟨(R u91 Z1384 91),Z5163,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2330,(R Z6706 u128 128),Z2330,Z2330⟩,Z3202⟩,⟨⟨(R u111 Z766 111),Z4564,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1539,Z5588,Z1539,Z1539⟩,⟨(R Z2563 u52 52),Z7053,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3447⟩,⟨⟨(R u27 Z938 27),(R Z4815 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1759,Z6077,Z1759,Z1759⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7356,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u104 104),Z3888,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z5081,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2160,Z6470,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7689 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4280,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1403 27),Z5192,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2375,Z6922,Z2375,Z2375⟩,(R Z3259 u128 128)⟩,⟨⟨Z804,Z4628,Z804,Z804⟩,⟨(R u27 Z1566 27),Z5671,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2586,(R Z7087 u104 104),Z2586,Z2586⟩,Z3489⟩,⟨⟨(R u4 Z1003 4),(R (R Z4885 u8 8) u56 56),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6122,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2819,Z7424,Z2819,Z2819⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z4934,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u101 Z1938 101),Z6294,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u116 Z2886 116),Z7502,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u10 Z475 10),Z4052,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1252,Z5119,Z1252,Z1252⟩,⟨(R u108 Z2264 108),Z6510,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3117 57),(R (R Z7807 u104 104) u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z707,Z4440,Z707,Z707⟩,⟨(R u85 Z1487 85),Z5333,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u111 Z2434 111),Z6971,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3341⟩,⟨⟨Z826,(R Z4712 u56 56),Z826,Z826⟩,⟨Z1622,Z5860,Z1622,Z1622⟩,⟨(R u116 Z2686 116),(R Z7149 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u86 Z1147 86),Z4995,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6356,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7530 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 (R u4 Z567 4) 10),Z4136,(R u10 (R u4 Z567 4) 10),(R u10 (R u4 Z567 4) 10)⟩,⟨(R Z1354 u74 74),Z5137,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2294 37),(R Z6620 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3169⟩,⟨⟨(R Z749 u47 47),Z4516,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R Z1525 u22 22),Z5406,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u57 Z2499 57),Z6999,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3388⟩,⟨⟨Z898,(R Z4759 u8 8),Z898,Z898⟩,⟨(R Z1657 u128 128),Z6048,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u37 Z2708 37),Z7333,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3614⟩⟩,⟨⟨⟨Z334,Z3862,Z334,Z334⟩,⟨Z1184,Z5060,Z1184,Z1184⟩,⟨(R u10 Z2126 10),Z6450,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2973 121),Z7649,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4204,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z5175,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,Z6887,Z2342,Z2342⟩,(R Z3206 u128 128)⟩,⟨⟨Z777,Z4580,Z777,Z777⟩,⟨(R u86 Z1543 86),Z5593,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u116 Z2568 116),(R Z7060 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3463⟩,⟨⟨(R u27 Z951 27),(R (R Z4834 u8 8) u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1763,Z6092,Z1763,Z1763⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7375 u104 104),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u104 104),(R Z3980 u8 8),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u86 Z1230 86),Z5085,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6484,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7706 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4296,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1423 91),(R Z5204 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2379,Z6932,Z2379,Z2379⟩,Z3270⟩,⟨⟨Z809,Z4648,Z809,Z809⟩,⟨(R u91 Z1584 91),(R Z5747 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u35 Z2606 35),(R Z7094 u128 128),(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3508⟩,⟨⟨(R u116 Z1019 116),Z4908,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1885 37),(R Z6137 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u56 56),Z7432,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z4945,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R Z1957 u104 104),Z6302,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2916 57),Z7510,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4080,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5123 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2268 108),(R Z6538 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z717,(R Z4456 u56 56),Z717,Z717⟩,⟨Z1501,(R Z5348 u56 56),Z1501,Z1501⟩,⟨Z2451,Z6979,Z2451,Z2451⟩,Z3355⟩,⟨⟨Z830,Z4728,Z830,Z830⟩,⟨Z1628,(R Z5870 u56 56),Z1628,Z1628⟩,⟨(R u116 Z2691 116),Z7293,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3830,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1157,Z5000,Z1157,Z1157⟩,⟨(R u57 Z2067 57),(R Z6369 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),(R (R Z7545 u104 104) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4148,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1358 u74 74),Z5146,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2310 101),(R (R Z6625 u104 104) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3175⟩,⟨⟨Z755,Z4532,Z755,Z755⟩,⟨Z1529,(R Z5414 u56 56),Z1529,Z1529⟩,⟨Z2537,(R Z7014 u104 104),Z2537,Z2537⟩,Z3415⟩,⟨⟨(R (R Z909 u2 2) u22 22),(R Z4765 u8 8),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6056,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2729 101),Z7341,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3874,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1190 85),Z5067,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u10 Z2137 10),Z6454,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2977 121),(R Z7664 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4240 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1394,Z5180,Z1394,Z1394⟩,⟨(R Z2351 u38 38),(R Z6893 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3210 u128 128)⟩,⟨⟨Z784,Z4596,Z784,Z784⟩,⟨Z1549,Z5601,Z1549,Z1549⟩,⟨Z2577,Z7071,Z2577,Z2577⟩,Z3470⟩,⟨⟨(R u91 Z979 91),(R (R Z4855 u8 8) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u35 (R (R Z1788 u3 3) u33 33) 35),(R Z6098 u128 128),(R u35 (R (R Z1788 u3 3) u33 33) 35),(R u35 (R (R Z1788 u3 3) u33 33) 35)⟩,⟨Z2784,Z7400,Z2784,Z2784⟩,Z3668⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4000 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1235,Z5107,Z1235,Z1235⟩,⟨(R u108 Z2251 108),(R Z6490 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7720,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z686,Z4312,Z686,Z686⟩,⟨(R u91 Z1427 91),Z5242,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u111 Z2414 111),(R Z6938 u104 104),(R u111 Z2414 111),(R u111 Z2414 111)⟩,Z3277⟩,⟨⟨Z814,Z4664,Z814,Z814⟩,⟨(R u91 Z1592 91),Z5767,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2627 116),Z7112,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3539⟩,⟨⟨(R u116 Z1030 116),Z4912,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1890 101),Z6158,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2840,Z7441,Z2840,Z2840⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34607 ok34607)
