import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 130857453863016) (lf 57349)) (node (lf 99517413499013) (lf 1026937276360065108) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1026922981165400122) (lf 680003) (lf 680003)) (node (lf 128108608643271) (lf 120955809267726) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 110512261243017) (lf 3293521) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511117) (lf 136350046027806) (lf 103915728511117) (lf 103915728511117)) (node (lf 22549364817) (lf 8486466160781729382484) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538450182222) (lf 108864268189756) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10404368998033204142098) (lf 10470121500) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564857) (lf 117661971955796) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 7674737322161552801800) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 8191246166121964421146) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 878307491728326696) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 837764099160358940) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 8560081960708442816524) (lf 70925010329681) (lf 70925010329681)) (node (lf 1153061709118554302) (lf 108862657576996) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1138823) (lf 3309867) (lf 8707908146763358076998) (lf 1138823)) (node (lf 11745419427) (lf 1135032463510175844) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 1026943871886327904) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760168) (lf 8781587005880947834894) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 774704907278172292) (lf 3514795) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060967) (lf 12081004596) (lf 61026184060967) (lf 61026184060967)) (node (lf 16376307922) (lf 76974940848136) (lf 16376307922) (lf 16376307922)) (node (lf 16040960177) (lf 122059079008326) (lf 16040960177) (lf 16040960177))) (node (node (lf 8043618172539877081226) (lf 13087752250) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 139654620758136) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218709) (lf 8781713103371979554824) (lf 139103322218709) (lf 139103322218709)) (node (lf 8255135803) (lf 90170691190816) (lf 8255135803) (lf 8255135803))) (node (node (lf 35736342749209) (lf 123158389948512) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 9371810766343270563868) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490641) (lf 8707754992490189996044) (lf 141302345490641) (lf 141302345490641)) (node (lf 14167680482238421270592) (lf 120958090969136) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 9445804936808404729936) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 11543969816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1679555) (lf 8265006138411358617658) (lf 1679555) (lf 1679555)) (node (lf 15638012073) (lf 96767761055776) (lf 15638012073) (lf 15638012073))) (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176731410574) (lf 123156980039726) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167513) (lf 122054918258696) (lf 5839167513) (lf 5839167513)) (node (lf 17248690353) (lf 129757271130206) (lf 17248690353) (lf 17248690353))) (node (node (lf 103914654638235) (lf 16643981379) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 9371756720948718764056) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 120955675049996) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889361469) (lf 127554087092256) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123705863954585) (lf 1008913530995081268) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325167) (lf 7084387486198430908456) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 84671925010446) (lf 15369789603) (lf 15369789603)) (node (lf 17249018081) (lf 130854501072956) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 105563585773596) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 1008922878186094676) (lf 5436465223) (lf 5436465223)) (node (lf 200118431989860) (lf 120957285662756) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (node (lf 12953460905) (lf 139650460008506) (lf 12953460905) (lf 12953460905)) (node (lf 8255168603) (lf 9445471630853560107016) (lf 8255168603) (lf 8255168603)) (node (lf 8389599349) (lf 96767358402586) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454287) (lf 878297595318222876) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 9150539907251877609496) (lf 68723839311925) (lf 68723839311925)) (node (lf 122610245099679) (lf 87970325725196) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131196) (lf 8560280130087163756576) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 124255955353763) (lf 1116998270033264704) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197744801) (lf 8486511172588747358248) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497681061) (lf 6936696425724523053070) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260685) (lf 120960238452816) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155655) (lf 3293473) (lf 8117504250012521594950) (lf 155655)) (node (lf 8412526040113757855906) (lf 1117010368419266646) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1859779) (lf 1135012670757371968) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 130851414065166) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454317793297612932) (lf 3473755) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 98967321215016) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734856) (lf 8486511197877514797142) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114718443) (lf 129754989428796) (lf 17114718443) (lf 17114718443))) (node (node (lf 87421711769747) (lf 13087522846) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564823) (lf 123159664394326) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 8781541966586139164680) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 13872528070710125199416) (lf 9445624763136495632410) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 122608365592731) (lf 1035935127954047016) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472861) (lf 1135001674567352348) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 108861046964236) (lf 8657838173) (lf 8657838173)) (node (lf 2105473) (lf 129753378816036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3211569) (lf 9445804931310846591046) (lf 1204363)) (node (lf 15503515783) (lf 1144040762276560998) (lf 15503515783) (lf 15503515783)) (node (lf 127557309112518) (lf 1035953270164340836) (lf 127557309112518) (lf 127557309112518)) (node (lf 16712016103) (lf 8781650056275731136526) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046286980775231620) (lf 3359079) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468943) (lf 14228488276) (lf 7449468943) (lf 7449468943)) (node (lf 5839151175) (lf 8781280757807751200776) (lf 5839151175) (lf 5839151175)) (node (lf 17248936145) (lf 140750776959046) (lf 17248936145) (lf 17248936145))) (node (node (lf 51129505521691) (lf 1638467) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 7895963151853741735960) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 78074720927756) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980598971) (lf 8191147090228696973344) (lf 16980598971) (lf 16980598971))) (node (node (lf 53328528777241) (lf 138550008963196) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341883) (lf 9150611967044938924060) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 8191291194421656813580) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304359002305) (lf 130853695766576) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 9445732885811436437596) (lf 1006706695)) (node (lf 97318121824421) (lf 105563317338136) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794243) (lf 9298276008120105762874) (lf 1794243) (lf 1794243)) (node (lf 7449976939) (lf 114359947362336) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 105565196386356) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967253) (lf 140746616209416) (lf 8120967253) (lf 8120967253)) (node (lf 1153052362061512880) (lf 130857722298476) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 121508719730843) (lf 17046790270) (lf 121508719730843) (lf 121508719730843)) (node (lf 137451705696443) (lf 9371783742546483036184) (lf 137451705696443) (lf 137451705696443)) (node (lf 69825364451415) (lf 130851279847436) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792889672658288700) (lf 7674737335355692335136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123708011454621) (lf 878307492936286266) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862583857) (lf 900825489865179176) (lf 70922862583857) (lf 70922862583857)) (node (lf 8634112179769926238370) (lf 108861181181966) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770506747171569856) (lf 8560181066288524214332) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 123155772080156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6375989319) (lf 1035945575461994582) (lf 6375989319) (lf 6375989319)) (node (lf 15906726117) (lf 130852890460196) (lf 15906726117) (lf 15906726117))) (node (node (lf 88520954929289) (lf 3391869) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387172460931514421) (lf 123158187999296) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14967087323) (lf 8707655911099364409352) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 8560081968405024210970) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870927) (lf 1008892087766876188) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658900736126696767516) (lf 9150548914451132366872) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1008928926708973726) (lf 8560009903114404757516) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445872510601273245884) (lf 8707863089876363362336) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10773348927599102173218) (lf 1144019867797536832) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115557105825) (lf 9371972902526925963304) (lf 106115557105825) (lf 106115557105825)) (node (lf 134706081079461) (lf 6493992582353198022670) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211535) (lf 130855843250256) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3326245) (lf 8560280150977884684358) (lf 548883)) (node (lf 8412526040113757855876) (lf 1117015865977405536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027664488512300269574) (lf 125357748748388) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1044962122311188646) (lf 8191246159524894654478) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1171595) (lf 3293533) (lf 1171595) (lf 1171595)) (node (lf 1062946280693858444) (lf 117659019165736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 9298194964217533874272) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 1802332) (lf 17114718383) (lf 17114718383))) (node (node (lf 120407060603027) (lf 1409091) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362543157) (lf 139652339056726) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441811996) (lf 8707800026287440527368) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905574121656) (lf 8707800036183045177370) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 8191075032088930599054) (lf 107214062059566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905906333) (lf 9297969746852769595420) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313249) (lf 127552744914956) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808609) (lf 9445624768634053771300) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597587) (lf 3326257) (lf 8781641085360360095824) (lf 1597587)) (node (lf 26940786663433) (lf 1144050654123114616) (lf 26940786663433) (lf 26940786663433)) (node (lf 127557309112456) (lf 9297996781644673400884) (lf 127557309112456) (lf 127557309112456)) (node (lf 128108608430249) (lf 1261594) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1216014783430770703) (lf 3539303) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015240155279) (lf 16644407416) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631495) (lf 84671522357256) (lf 122609976631495) (lf 122609976631495)) (node (lf 15906709713) (lf 130855843250256) (lf 15906709713) (lf 15906709713))) (node (node (lf 33537319477261) (lf 14362435670) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 954857689203769368) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 84671790792716) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16846250171) (lf 7305757417884556427296) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625756950164884652056) (lf 837765197531136046) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 8264898036627138740254) (lf 12953575611) (lf 12953575611)) (node (lf 1013431976714698912) (lf 8560280119092047478796) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249067201) (lf 8191345257408394657840) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1543626759) (lf 3277117) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173263921290) (lf 1135017070146060352) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16040960235) (lf 129753110380576) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3359091) (lf 10671562903) (lf 10671562903)) (node (lf 167130062790696) (lf 105565599039546) (lf 167130062790696) (lf 167130062790696)) (node (lf 1549291054145634328) (lf 8559982879317617229832) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056437) (lf 87971265249306) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730829) (lf 963877532842246168) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 954873082366558232) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 6493947545257412608012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653533) (lf 8707755003485306273824) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1008911880453079196) (lf 1144021520219095098) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862567457) (lf 1026930677478359080) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930430971941) (lf 127552879132686) (lf 59930430971941) (lf 59930430971941)) (node (lf 3383707) (lf 8781695117560772362300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188972292462395396) (lf 3244363) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 163831125229602) (lf 139648446742556) (lf 163831125229602) (lf 163831125229602)) (node (lf 6375989263) (lf 1117015866312949856) (lf 6375989263) (lf 6375989263)) (node (lf 15906676941) (lf 108863462883376) (lf 15906676941) (lf 15906676941))) (node (node (lf 101165338640520) (lf 3359103) (lf 101165338640520) (lf 101165338640520)) (node (lf 134702859460773) (lf 14228717652) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070931) (lf 8560136001704948105224) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 120956614574106) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615255) (lf 1116999920441557020) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187741) (lf 9371954879332323426328) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 90169349013516) (lf 1843297) (lf 1843297)) (node (lf 14093889002893577404478) (lf 8781713116566119088160) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 99517145063587) (lf 125357748936804) (lf 99517145063587) (lf 99517145063587)) (node (lf 7121298999747529801888) (lf 9372080988917983051816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099008066820260004) (lf 7305703364793423233038) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326223) (lf 129757136912476) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 8560289158177139441734) (lf 1138821)) (node (lf 11342766243) (lf 1144037459110920259) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575462789314) (lf 1026937274816561236) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500755045) (lf 9445624756539425865742) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 17985282052) (lf 3244383) (lf 17985282052) (lf 17985282052)) (node (lf 3288719399) (lf 136350717116456) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 5239505895649074839560) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144045712696983726) (lf 1949806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6862900449933387776138) (lf 13087653934) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 138553498501216) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766869) (lf 9445723832432693313544) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615707) (lf 9445723842328297963546) (lf 8389615707) (lf 8389615707))) (node (node (lf 1318945) (lf 13423370412) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401632412) (lf 8265006121918684200988) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010214945) (lf 7674737324360576057356) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590849) (lf 9445732855025110859812) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 872488965) (lf 3473717) (lf 9445732879214366670928) (lf 872488965)) (node (lf 57727112224777) (lf 1144052856904466556) (lf 57727112224777) (lf 57727112224777)) (node (lf 745539) (lf 8265105214304626065460) (lf 745539) (lf 745539)) (node (lf 136904835899593) (lf 122056126218266) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95667109314694) (lf 3195245) (lf 95667109314694) (lf 95667109314694)) (node (lf 131404458745999) (lf 105564793733166) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211594469526) (lf 1114120) (lf 118211594469526) (lf 118211594469526)) (node (lf 15906513073) (lf 129757136912476) (lf 15906513073) (lf 15906513073))) (node (node (lf 10478020867438799962124) (lf 15033983072) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124059) (lf 1116987275789402136) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976408625308) (lf 103363488743436) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889607277) (lf 108862389141536) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88521357631641) (lf 1116999921649516590) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 109962706878504) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214430625952) (lf 8781695091172493295628) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304224751809) (lf 108864268189756) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 92369446043676) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 9298167925027583557696) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 103365099356196) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642899) (lf 3375481) (lf 14429642899) (lf 14429642899)) (node (lf 12953460911) (lf 125356808634426) (lf 12953460911) (lf 12953460911)) (node (lf 6241869907) (lf 6936714436824497684488) (lf 6241869907) (lf 6241869907)) (node (lf 2056403) (lf 8707583863400931000346) (lf 2056403) (lf 2056403))) (node (node (lf 8117414157133615939724) (lf 1135014318682636312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 1144024266716463128) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 8559982881516640485388) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527037) (lf 8191291205416773091360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 303139) (lf 1008911878976176192) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241712) (lf 8265096200508301541416) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13134568226422340206628) (lf 6493947546356924235790) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3326217) (lf 127556637229126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325703) (lf 3178833) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342130966965370914) (lf 116558836432926) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 184724396580942) (lf 1117019164847833190) (lf 184724396580942) (lf 184724396580942)) (node (lf 15906480301) (lf 127555160834096) (lf 15906480301) (lf 15906480301))) (node (node (lf 32437673631771) (lf 3277185) (lf 32437673631771) (lf 32437673631771)) (node (lf 134152768102564) (lf 15436677222) (lf 134152768102564) (lf 134152768102564)) (node (lf 16846119067) (lf 127552476479496) (lf 16846119067) (lf 16846119067)) (node (lf 16980549861) (lf 130852219371546) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357582479) (lf 1008893187278503966) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 8412471988117571960860) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051105) (lf 8781388846397831544844) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358756543) (lf 8117360116132747804708) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 95119098552453) (lf 138551888470140) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933327044768) (lf 1008905284121002036) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273252903) (lf 7305757407988951777294) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293467) (lf 129757271130206) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 140753058660456) (lf 155653)) (node (lf 125906229502117) (lf 1135023667417153620) (lf 125906229502117) (lf 125906229502117)) (node (lf 811075) (lf 1135009372222488634) (lf 811075) (lf 811075)) (node (lf 131407277777095) (lf 122055320911886) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 756688309476966532) (lf 3342673) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577741) (lf 139648580960286) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432137) (lf 9150548947436481200212) (lf 14027432137) (lf 14027432137)) (node (lf 13503516619794991923246) (lf 114361826410556) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10404369013426501156891) (lf 10469531676) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515687) (lf 123159530176596) (lf 1515687) (lf 1515687)) (node (lf 53332555767837) (lf 8117459179931387346952) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 8560181047596826542106) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421577519247) (lf 109964250382376) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 864785696924631068) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332689952801) (lf 103363488743436) (lf 53332689952801) (lf 53332689952801)) (node (lf 1153061709118423230) (lf 114360215797796) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1204359) (lf 3326251) (lf 8781695123058330501190) (lf 1204359)) (node (lf 15503515811) (lf 1144039662764933220) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 1117015864433901664) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598295080) (lf 9445669792535699652622) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 918820095354028164) (lf 3375461) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 61026184060943) (lf 12483657786) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283858) (lf 7305541231908302716936) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248936169) (lf 127556637229126) (lf 17248936169) (lf 17248936169))) (node (node (lf 1286173) (lf 12886040640) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 139654889193596) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928797) (lf 78074720927756) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114833147) (lf 96767761055776) (lf 17114833147) (lf 17114833147))) (node (node (lf 53328528793625) (lf 125357413204068) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523358271) (lf 9150593952646429409308) (lf 8523358271) (lf 8523358271)) (node (lf 123710025113761) (lf 8781541968785162420236) (lf 123710025113761) (lf 123710025113761)) (node (lf 14167680481138641207360) (lf 122057602613296) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 11074117765) (lf 3473719) (lf 8560289170271767347292) (lf 11074117765)) (node (lf 89464347826477860678582308) (lf 95667712540696) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794253) (lf 8412670162993851039802) (lf 1794253) (lf 1794253)) (node (lf 136904835670185) (lf 103364830920736) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161240211) (lf 3211631) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 136351119769646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967255) (lf 127552476479496) (lf 8120967255) (lf 8120967255)) (node (lf 1153052362330144944) (lf 130856782774366) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 121506840682651) (lf 16644595832) (lf 121506840682651) (lf 121506840682651)) (node (lf 138001528627387) (lf 7084387477402337886232) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690001951) (lf 122055186694156) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727329366109) (lf 129753110380576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454623) (lf 1116999922052169780) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 900822191330246696) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 90169483231246) (lf 15772475619) (lf 15772475619)) (node (lf 17249018049) (lf 140750105870396) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 13423050780) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376005711) (lf 1117009269243183188) (lf 6376005711) (lf 6376005711)) (node (lf 200119438647402) (lf 122056797306916) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 18143619768329) (lf 3187075) (lf 18143619768329) (lf 18143619768329)) (node (lf 864788446912544936) (lf 13423345728) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 96766150443016) (lf 6376087579) (lf 6376087579)) (node (lf 8121131109) (lf 7305703371390492999706) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165851) (lf 864776899690758172) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311901) (lf 9298113859841822457880) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612319) (lf 7305631306099873546252) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345000124) (lf 8781641058972081029152) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 1116999922857476160) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 9150593959243499175976) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081112293) (lf 87970459942926) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293453) (lf 122059750096976) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286727) (lf 3326241) (lf 8191291226307494019142) (lf 286727)) (node (lf 8412490009117514285188) (lf 1026943873429831776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 116561655726164) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 140747018862606) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900812294652502150) (lf 3178845) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304812884109) (lf 102265856147496) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 9150593984532266614870) (lf 6107619411) (lf 6107619411)) (node (lf 16040943791) (lf 140750105870396) (lf 16040943791) (lf 16040943791))) (node (node (lf 102815008792731) (lf 11275427880) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 125358687682646) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 9445624753240890982408) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140754200461544) (lf 8117504225823265783834) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 122606218043535) (lf 1116999921246863400) (lf 122606218043535) (lf 122606218043535)) (node (lf 103915996946589) (lf 6862999529118679597084) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510321697) (lf 114358605185036) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841401) (lf 130852890460196) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335435) (lf 3244337) (lf 8191345275000580702288) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1135043454868357240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362699792520) (lf 1117018063457157220) (lf 114362699792520) (lf 114362699792520)) (node (lf 15638257865) (lf 9445732842930482954254) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3408231) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 14362706006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376054855) (lf 78074452492296) (lf 6376054855) (lf 6376054855)) (node (lf 17248936113) (lf 120960238452816) (lf 17248936113) (lf 17248936113))) (node (node (lf 33537051025421) (lf 1638595) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 8264898033328603856920) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 7674485122781442850828) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816747) (lf 8560081971703559094304) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293661) (lf 138551552737404) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228243487) (lf 9150620974244193681436) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474209) (lf 8707800028486463782924) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067257) (lf 8191246178216592326704) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 8707908159957497610334) (lf 1543577607)) (node (lf 92919941079177) (lf 13423018008) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925315) (lf 963880284305670208) (lf 1925315) (lf 1925315)) (node (lf 893035) (lf 120957017227296) (lf 893035) (lf 893035))) (node (node (lf 2080563219) (lf 3309935) (lf 2080563219) (lf 2080563219)) (node (lf 1369129474381430824) (lf 117659824472116) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6510256153) (lf 84671522357256) (lf 6510256153) (lf 6510256153)) (node (lf 1153051262549885104) (lf 140753327095916) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 103914654638221) (lf 17047249022) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004373065261210) (lf 7822284261949826400280) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 69825364451359) (lf 140746884644876) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180253) (lf 8117459193125526880288) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454617) (lf 1008913531397734458) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010417) (lf 8265006128515753967656) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 114358739402766) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 8707755018878469062716) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 125354795368476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449731143) (lf 1117010368754810966) (lf 7449731143) (lf 7449731143)) (node (lf 16980484331) (lf 140748495257636) (lf 16980484331) (lf 16980484331))) (node (node (lf 101715631349897) (lf 3416479) (lf 101715631349897) (lf 101715631349897)) (node (lf 1387172460663054372) (lf 136352327729216) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 14832853203) (lf 103363220307976) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 103364428267546) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 1008913529384468508) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658900736126696718364) (lf 8486511163792654336024) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1144037465621479582) (lf 8781370831999322030092) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 2089087) (lf 8781650066171335786528) (lf 2089087) (lf 2089087))) (node (node (lf 10773348921001831055364) (lf 1144021520621748288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197728417) (lf 9371981909726180720680) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008067021611234) (lf 90169483231246) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3244303) (lf 140751448047696) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3375401) (lf 8707854103567829532742) (lf 548899)) (node (lf 3154452519) (lf 1135030260728823904) (lf 3154452519) (lf 3154452519)) (node (lf 12027736546106338197510) (lf 136352865026168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071984270166769830) (lf 8560181040999756775438) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1269899) (lf 3342685) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025420) (lf 123156577386536) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698602707) (lf 9298276029010826690656) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994799) (lf 1818718) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073885339) (lf 1597612) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825639465) (lf 125359358771296) (lf 3825639465) (lf 3825639465)) (node (lf 123709890978005) (lf 9445669789237164769288) (lf 123709890978005) (lf 123709890978005)) (node (lf 140754200363192) (lf 8781587012478017601562) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 8191210140627843104918) (lf 107214464712756) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7084401006900703232156) (lf 7084387479601361141788) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838161) (lf 129751768203276) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808577) (lf 8707800041680603316260) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597603) (lf 3375413) (lf 9445723872015111913552) (lf 1597603)) (node (lf 26940786647049) (lf 1144050653250650179) (lf 26940786647049) (lf 26940786647049)) (node (lf 647235) (lf 7822284277342989189172) (lf 647235) (lf 647235)) (node (lf 16712016101) (lf 108861986488346) (lf 16712016101) (lf 16712016101))) (node (node (lf 9961593105864873598982) (lf 3211625) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458762415) (lf 16912842876) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976533143) (lf 87970057289736) (lf 122609976533143) (lf 122609976533143)) (node (lf 15906709681) (lf 140751448047696) (lf 15906709681) (lf 15906709681))) (node (node (lf 51129505521677) (lf 14362894422) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 963864888458526744) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 87970325725196) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846119099) (lf 8191201133424225517600) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625756967207516225564) (lf 878304193596047406) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 8265006123018195828766) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 8781641047976964751372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358772929) (lf 8560280138883256778800) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3309885) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222821) (lf 136349643374616) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832771277) (lf 9298113881832055013440) (lf 14832771277) (lf 14832771277)) (node (lf 15906726115) (lf 130852622024736) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893319) (lf 3391859) (lf 10268893319) (lf 10268893319)) (node (lf 11879702701) (lf 13423296570) (lf 11879702701) (lf 11879702701)) (node (lf 1549304248956272664) (lf 6936696422425988169736) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2007267) (lf 7305631313796454940698) (lf 2007267) (lf 2007267))) (node (node (lf 846764701413228684) (lf 1008913529116033048) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026805) (lf 963880281621315608) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 84671790792716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653501) (lf 8781541979780278698016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1008911880453079192) (lf 109964250579008) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862534705) (lf 1035937876733116456) (lf 70922862534705) (lf 70922862534705)) (node (lf 64328745918501) (lf 129751902421006) (lf 64328745918501) (lf 64328745918501)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3260747) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 163834346455074) (lf 92369580261406) (lf 163834346455074) (lf 163834346455074)) (node (lf 7449731087) (lf 1135030264822464608) (lf 7449731087) (lf 7449731087)) (node (lf 15906676909) (lf 114361021104176) (lf 15906676909) (lf 15906676909))) (node (node (lf 828750302635278472) (lf 3383707) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103366442524836) (lf 14362935382) (lf 103366442524836) (lf 103366442524836)) (node (lf 16846151899) (lf 108860778528776) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 122056126218266) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615247) (lf 1134992877333479452) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 9372080980121890029592) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338141) (lf 7305649320498383061004) (lf 6510338141) (lf 6510338141)) (node (lf 14093889002893577273406) (lf 9445795903220870905888) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 99517413499043) (lf 126457260564582) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595545776) (lf 837765199745728558) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008067021611172) (lf 8191147080333092323342) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162395) (lf 130856648556636) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 8707863110767084290118) (lf 1204357)) (node (lf 11745435815) (lf 1144037463741677664) (lf 11745435815) (lf 11745435815)) (node (lf 963880284776317062) (lf 1117009267364134996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731273498665) (lf 8117504219226196017166) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 17985404941) (lf 3277151) (lf 17985404941) (lf 17985404941)) (node (lf 4228259887) (lf 138549740404776) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 76974940848136) (lf 1744981) (lf 1744981)) (node (lf 16040960233) (lf 2097280) (lf 16040960233) (lf 16040960233))) (node (node (lf 8043492070650799079562) (lf 12080734260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 139653010145376) (lf 8120705081) (lf 8120705081)) (node (lf 121510733455517) (lf 9445732839631948070920) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615675) (lf 8560289133987883630618) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022470681) (lf 117659287601219) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 8486367050803601473564) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212113) (lf 8117459182130410602508) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889394241) (lf 103365904662576) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 8707908152260916215888) (lf 2483101701)) (node (lf 31339370061833) (lf 85772107743256) (lf 31339370061833) (lf 31339370061833)) (node (lf 876611) (lf 9298167918430513791028) (lf 876611) (lf 876611)) (node (lf 136904835899561) (lf 129752707727386) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95668115988618) (lf 3260781) (lf 95668115988618) (lf 95668115988618)) (node (lf 855780697969049742) (lf 13423198254) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122060220711062) (lf 108860778528776) (lf 122060220711062) (lf 122060220711062)) (node (lf 17248886993) (lf 130856648556636) (lf 17248886993) (lf 17248886993))) (node (node (lf 10478164998020239958042) (lf 15302418532) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341787) (lf 1135001674298916888) (lf 4228341787) (lf 4228341787)) (node (lf 1826911) (lf 1146892) (lf 1826911) (lf 1826911)) (node (lf 68727732019293) (lf 114359947362336) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 106113677910173) (lf 1135014320159031342) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 1008900885806055464) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 9445777877827245113356) (lf 6913040483) (lf 6913040483)) (node (lf 17249050849) (lf 120958896275516) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 11544002588) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738445) (lf 9371954901322555981888) (lf 14832738445) (lf 14832738445)) (node (lf 1126030764565946594) (lf 1343524) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10671546503) (lf 3408249) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766697) (lf 126456320278586) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255152219) (lf 90169080578056) (lf 8255152219) (lf 8255152219)) (node (lf 1859795) (lf 9445453626350655242266) (lf 1859795) (lf 1859795))) (node (node (lf 990895282651873420) (lf 1144021517937393688) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860085) (lf 7896161310237346398232) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 8781343810401557757964) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664395965) (lf 8707800039481580060704) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241696) (lf 9150539916047970631720) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13134604255219359170596) (lf 84671925010446) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3178765) (lf 129755660517446) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3211601) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511141) (lf 117658348077086) (lf 103915728511141) (lf 103915728511141)) (node (lf 22549241934) (lf 1135043458961997944) (lf 22549241934) (lf 22549241934)) (node (lf 9298226494919463764140) (lf 129754184122416) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 50031738724379) (lf 3309953) (lf 50031738724379) (lf 50031738724379)) (node (lf 134153036538020) (lf 16644636792) (lf 134153036538020) (lf 134153036538020)) (node (lf 9224371956933029675162) (lf 129751499767816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549845) (lf 140747824168986) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326807) (lf 1134993976845107230) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 8486258964412544385052) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338129) (lf 96766418878476) (lf 6510338129) (lf 6510338129)) (node (lf 140204578824415) (lf 8191147092427720228900) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125905692598437) (lf 139651400097918) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602263833815416992) (lf 1135006073687605300) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13208364209916567371814) (lf 8560136005003482988558) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3326235) (lf 130856782774366) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 130857722298476) (lf 286725)) (node (lf 125906229436549) (lf 1144030866671910996) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 1008911881190768704) (lf 1630403) (lf 1630403)) (node (lf 131407277777063) (lf 127552879132686) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 900803497552822404) (lf 3227993) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915460010125) (lf 11544100904) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 9150593983432754987092) (lf 15101206733) (lf 15101206733)) (node (lf 13503584176538449985582) (lf 120958896275516) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10404369013426366930962) (lf 13087506460) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515671) (lf 136353669906516) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 8191246156226359771144) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298276040562678857908) (lf 8707755000186771390490) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014032031887) (lf 1008913530189774888) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557073053) (lf 109962706780188) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329633) (lf 7305757406889440149516) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153061708313116862) (lf 120957285662756) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1335431) (lf 3440943) (lf 8781713137456840015942) (lf 1335431)) (node (lf 11745419399) (lf 1117019164512288870) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147913) (lf 1135030262943416416) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257893) (lf 8560280120191559106574) (lf 15638257893) (lf 15638257893))) (node (node (lf 918828891447050372) (lf 3391845) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3154436111) (lf 12886310976) (lf 3154436111) (lf 3154436111)) (node (lf 16376365269) (lf 7674476113383164837896) (lf 16376365269) (lf 16376365269)) (node (lf 16040927441) (lf 129755660517446) (lf 16040927441) (lf 16040927441))) (node (node (lf 18143888236557) (lf 13087801408) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 774704908015468568) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 5903597691702104670220) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599019) (lf 7674638256163890004000) (lf 16980599019) (lf 16980599019))) (node (node (lf 53330676293663) (lf 126456924831846) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341807) (lf 9371954881531346681884) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490593) (lf 9445624755439914237964) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002361) (lf 127555160834096) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 90169349832837) (lf 3522871) (lf 8707863122861712195676) (lf 90169349832837)) (node (lf 89464347826474012186542088) (lf 98966247473176) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925325) (lf 9150539925943575281722) (lf 1925325) (lf 1925325)) (node (lf 9150634525732254580904) (lf 1310752) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 115459056910483) (lf 3244399) (lf 115459056910483) (lf 115459056910483)) (node (lf 1071961176664227982) (lf 139649654702126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272537) (lf 129751499767816) (lf 6510272537) (lf 6510272537)) (node (lf 1071986469257216176) (lf 140752387571806) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 103914386186381) (lf 16912572540) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 900822190256504856) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701903) (lf 127552744914956) (lf 69825498701903) (lf 69825498701903)) (node (lf 68726792364093) (lf 130852622024736) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 106113677893785) (lf 1135014320561684532) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 7822257249148155150376) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 96766553096206) (lf 15504007331) (lf 15504007331)) (node (lf 141303956119745) (lf 7674737350748855124028) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 13355835527) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 116558702215196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449747535) (lf 1008923977697722454) (lf 7449747535) (lf 7449747535)) (node (lf 1639378441399517284) (lf 127554355527716) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 31338296188937) (lf 3219847) (lf 31338296188937) (lf 31338296188937)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 8255135771) (lf 7305703361494888349704) (lf 8255135771) (lf 8255135771)) (node (lf 8121131061) (lf 8117360110635189665818) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165839) (lf 878307490923020316) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810909) (lf 9371900836136794882072) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 7674566187574735667212) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513899808129212) (lf 9445723845626832846880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528894308389) (lf 1135012668542779456) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171361) (lf 9298167911833444024360) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307766132901) (lf 7305631307199385174030) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326221) (lf 127557308317776) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 8707800060372300988486) (lf 548871)) (node (lf 8412526037914533249156) (lf 1035951072684589152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 117661167353942) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166999238) (lf 7674737325460087685134) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 900812294652502148) (lf 3195229) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 846773498580074636) (lf 105564391079976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107586579) (lf 9371954913417183887446) (lf 6107586579) (lf 6107586579)) (node (lf 17114718439) (lf 1622086) (lf 17114718439) (lf 17114718439))) (node (node (lf 120407194837147) (lf 13087604776) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954029718) (lf 136353804124246) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839492374438441861148) (lf 8117504215927661133832) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410180968632) (lf 8191291202118238208026) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 122608365592719) (lf 1135014319756378152) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 7084360458003596869660) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313297) (lf 120955675049996) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841377) (lf 140748495257636) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597579) (lf 3260721) (lf 8560280156475442823248) (lf 1597579)) (node (lf 1384489) (lf 1135043453861691459) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747592) (lf 1144050656337707128) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257833) (lf 87971265249306) (lf 15638257833) (lf 15638257833))) (node (node (lf 1216014782356905990) (lf 3424615) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524477583) (lf 15033794656) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839052823) (lf 78074452492296) (lf 5839052823) (lf 5839052823)) (node (lf 16040730801) (lf 122059750096976) (lf 16040730801) (lf 16040730801))) (node (node (lf 51129237069837) (lf 14228217940) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 810742501127651352) (lf 16711688377) (lf 16711688377)) (node (lf 139103053652125) (lf 8190993956846249820172) (lf 139103053652125) (lf 139103053652125)) (node (lf 17114816731) (lf 8781442900588476366880) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293657) (lf 139649520590974) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 9372062967922403770396) (lf 8523341871) (lf 8523341871)) (node (lf 141302345375905) (lf 8781587004781436207116) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358969537) (lf 8560181059691454447664) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2617319431) (lf 3178813) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925339) (lf 1008916280579457088) (lf 1925339) (lf 1925339)) (node (lf 8255299691) (lf 122056528871456) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838725143) (lf 3342703) (lf 5838725143) (lf 5838725143)) (node (lf 167129056133160) (lf 123157382692916) (lf 167129056133160) (lf 167129056133160)) (node (lf 8120868889) (lf 7305604282303086018568) (lf 8120868889) (lf 8120868889)) (node (lf 958563) (lf 140753461313646) (lf 958563) (lf 958563))) (node (node (lf 121506840682637) (lf 878307490654584856) (lf 121506840682637) (lf 121506840682637)) (node (lf 137451571470490) (lf 9298023787849274884120) (lf 137451571470490) (lf 137451571470490)) (node (lf 69825364418591) (lf 5903651734897633214476) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180221) (lf 8191246169420499304480) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 864779649745649816) (lf 1116999922454822970) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738221944865) (lf 9150449844055423057960) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930162520101) (lf 120955809267726) (lf 59930162520101) (lf 59930162520101)) (node (lf 3318163) (lf 8781541995173441486908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118009301034123400) (lf 136349911810076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302181903) (lf 1144031966519083094) (lf 5302181903) (lf 5302181903)) (node (lf 15906726061) (lf 103365904662576) (lf 15906726061) (lf 15906726061))) (node (node (lf 87971199107208) (lf 3441021) (lf 87971199107208) (lf 87971199107208)) (node (lf 103916265447589) (lf 138551351017536) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846135515) (lf 7305757404690416893960) (lf 16846135515) (lf 16846135515)) (node (lf 7852564533) (lf 108861986488346) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550798358) (lf 1035913683047833628) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557187765) (lf 9150593950447406153752) (lf 106115557187765) (lf 106115557187765)) (node (lf 1144037465621446814) (lf 9445453618654073847820) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023726687) (lf 9445732852826087604256) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10773348927599102173188) (lf 116561655914580) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115288670369) (lf 9298275998224501112872) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062977070778040484) (lf 8191093037137563779086) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260687) (lf 122060555403356) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 9518817198302440767492) (lf 3408169) (lf 8781641079862801956934) (lf 9518817198302440767492)) (node (lf 6912548903) (lf 1135030259721961539) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504384708614) (lf 138551888281724) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1071983720075411622) (lf 8707754993589701623822) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 3162463) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 125355600674856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 9372063005305799114848) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 1900648) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120407194820755) (lf 11678081070) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639541) (lf 126458870415456) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 8191345235418162102280) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 9445669799132769419290) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 102266125246522) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697964) (lf 9297996768450533867548) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510223393) (lf 130851279847436) (lf 6510223393) (lf 6510223393)) (node (lf 70927023611969) (lf 8191345250811324891172) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 8560289163674697580624) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 1144050657881211000) (lf 57727649128485) (lf 57727649128485)) (node (lf 745551) (lf 7896071253637961613364) (lf 745551) (lf 745551)) (node (lf 15638241481) (lf 114359544709146) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 3309929) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 17047060606) (lf 131403519221903) (lf 131403519221903)) (node (lf 122060220809414) (lf 90169080578056) (lf 122060220809414) (lf 122060220809414)) (node (lf 17248919761) (lf 122060555403356) (lf 17248919761) (lf 17248919761))) (node (node (lf 51131384602653) (lf 15033524320) (lf 51131384602653) (lf 51131384602653)) (node (lf 9150449853405299277976) (lf 1008900884732313624) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811278492) (lf 90169349013516) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9372081034554964132026) (lf 8560136014899087638560) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625756967207516225560) (lf 1008901983371526190) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 9150539910550412492830) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005126304) (lf 9445723834631716569100) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050873) (lf 8781641067768174051376) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 97318121808009) (lf 138548666662936) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906513101) (lf 9298122889031309770816) (lf 15906513101) (lf 15906513101)) (node (lf 16846266603) (lf 140748226822176) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429659287) (lf 3539315) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783081) (lf 116560715481146) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794139) (lf 87970057289736) (lf 1794139) (lf 1794139)) (node (lf 2007251) (lf 8191075029336124031002) (lf 2007251) (lf 2007251))) (node (node (lf 990879889489084556) (lf 1116999920173121560) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738222026781) (lf 1008916277895102488) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862875) (lf 7305604284502109274124) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224522429) (lf 9445624766435030515744) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1008911880453062808) (lf 954870336271843392) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862469153) (lf 1117002670025932840) (lf 70922862469153) (lf 70922862469153)) (node (lf 13134604257418583777378) (lf 130851414065166) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3211529) (lf 120959567364166) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972293469052934) (lf 3293515) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 163834346553390) (lf 95668115193886) (lf 163834346553390) (lf 163834346553390)) (node (lf 1712209) (lf 1035953272043389028) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 120958090969136) (lf 16980484301) (lf 16980484301))) (node (node (lf 101165808427144) (lf 3441023) (lf 101165808427144) (lf 101165808427144)) (node (lf 1098981675520925860) (lf 15034024032) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967070875) (lf 120955406614536) (lf 14967070875) (lf 14967070875)) (node (lf 16712114389) (lf 127553684439066) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 1135014318951071772) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 774706007795548188) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051153) (lf 7674584201973245181964) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093889002892771967038) (lf 9445804910420125663264) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 125906229436579) (lf 136352865214584) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595545760) (lf 837768498280611892) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 8560081961807954444302) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 140752253354076) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 8781650087062056714310) (lf 1335429)) (node (lf 11342766215) (lf 1035953271707844708) (lf 11342766215) (lf 11342766215)) (node (lf 1035937878814244998) (lf 1008923975818674262) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500754985) (lf 8191291195521168441358) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 147336437276676) (lf 3318163) (lf 147336437276676) (lf 147336437276676)) (node (lf 3288719375) (lf 139649252048936) (lf 3288719375) (lf 3288719375)) (node (lf 134155184283858) (lf 6051162634893771505672) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248936173) (lf 114362497499206) (lf 17248936173) (lf 17248936173))) (node (node (lf 8043618172539944263818) (lf 13087703092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 138553901154406) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 8781695088973470040072) (lf 139103053766813) (lf 139103053766813)) (node (lf 8523833435) (lf 9445777885523826507802) (lf 8523833435) (lf 8523833435))) (node (node (lf 35736342749213) (lf 123156846174304) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 9150449837458353291292) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 8191246158425383026700) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926620958785) (lf 108863462883376) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 8781713142954398154832) (lf 2483134469)) (node (lf 57727649128457) (lf 86871619387416) (lf 57727649128457) (lf 57727649128457)) (node (lf 876635) (lf 7822284280641524072506) (lf 876635) (lf 876635)) (node (lf 16712016073) (lf 140747824168986) (lf 16712016073) (lf 16712016073))) (node (node (lf 783713206178758790) (lf 3309933) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410598) (lf 116559910174766) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510272597) (lf 114358336749576) (lf 6510272597) (lf 6510272597)) (node (lf 17248886961) (lf 140752253354076) (lf 17248886961) (lf 17248886961))) (node (node (lf 85837127663781805736280076) (lf 15436636262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8254873627) (lf 1144008873553674264) (lf 8254873627) (lf 8254873627)) (node (lf 53332690034775) (lf 108861046964236) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889492573) (lf 120957017227296) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863954589) (lf 878304193998700596) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 1026915284315570216) (lf 17114325179) (lf 17114325179)) (node (lf 7181492323) (lf 9445795892225754628108) (lf 7181492323) (lf 7181492323)) (node (lf 17249050817) (lf 122058407919676) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 98966515908636) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 9298194946625347829824) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 108862657576996) (lf 1941613) (lf 1941613))) (node (node (lf 14429708439) (lf 3424633) (lf 14429708439) (lf 14429708439)) (node (lf 11879686313) (lf 136351925076026) (lf 11879686313) (lf 11879686313)) (node (lf 6241869851) (lf 8117306057544056471560) (lf 6241869851) (lf 6241869851)) (node (lf 137455329886418) (lf 6493992588950267789338) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 990895282853224588) (lf 94568470110236) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570860061) (lf 8265096191712208519192) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 9445426597056309575692) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104127525053) (lf 8781587015776552484896) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 1026927930309902400) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 8265105207707556298792) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604257418583777316) (lf 7305604285601620901902) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3195149) (lf 130855172161606) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110511187370117) (lf 3244369) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 123155906297886) (lf 97318390243469) (lf 97318390243469)) (node (lf 184724396580942) (lf 8265105231896812109908) (lf 184724396580942) (lf 184724396580942)) (node (lf 1957999) (lf 140749300564016) (lf 1957999) (lf 1957999))) (node (node (lf 50031738740763) (lf 10201686040) (lf 50031738740763) (lf 50031738740763)) (node (lf 466983) (lf 16913072252) (lf 466983) (lf 466983)) (node (lf 1810525) (lf 130851011411976) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 7674737332057157451802) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282383) (lf 1144001176099864606) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 9150341751067296202780) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838175) (lf 8117360102938608271372) (lf 8657838175) (lf 8657838175)) (node (lf 140203773386943) (lf 103365099356196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517145063557) (lf 963886881576763476) (lf 99517145063557) (lf 99517145063557)) (node (lf 1597507) (lf 864793394579767354) (lf 1597507) (lf 1597507)) (node (lf 13208337187768711561254) (lf 108861181181966) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3490077) (lf 140752387571806) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 140753461313646) (lf 548869)) (node (lf 6641602578041397330052) (lf 1008923977362178134) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 1116998272247857216) (lf 1728707) (lf 1728707)) (node (lf 128108608413863) (lf 129751902421006) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 900812293645844612) (lf 3277145) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812884133) (lf 95668786282536) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206729) (lf 8412724221582542372950) (lf 15101206729) (lf 15101206729)) (node (lf 16040943847) (lf 122058407919676) (lf 16040943847) (lf 16040943847))) (node (node (lf 10404369013426501148690) (lf 10604339230) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564839) (lf 138552693194836) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 8707754990291166740488) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034793) (lf 8781541976481743814682) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606218076303) (lf 1026927928699289640) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472877) (lf 1008900885000749084) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321745) (lf 8117414146134136815628) (lf 6510321745) (lf 6510321745)) (node (lf 1148555359906676926) (lf 122056797306916) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597575) (lf 3178801) (lf 9445795924111591833670) (lf 1597575)) (node (lf 15503581351) (lf 1135033563021803622) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 1144037462198173792) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608659657) (lf 9445723835731228196878) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 918828892453707914) (lf 3457381) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228243471) (lf 1638572) (lf 4228243471) (lf 4228243471)) (node (lf 1761367) (lf 8559919828922833928200) (lf 1761367) (lf 1761367)) (node (lf 16040927409) (lf 130855172161606) (lf 16040927409) (lf 16040927409))) (node (node (lf 33537319477275) (lf 1638539) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 7822176175558769311768) (lf 16711622837) (lf 16711622837)) (node (lf 123709890863261) (lf 6051171644292049518604) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980599003) (lf 8117360113933724549152) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342732825) (lf 136352529481848) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 8486529180390187106332) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474257) (lf 8117504218126684389388) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249067261) (lf 129754184122416) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8781650099156684619868) (lf 1105927)) (node (lf 89464347826477860678565896) (lf 102264782405656) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679499) (lf 9298167921729048674362) (lf 1679499) (lf 1679499)) (node (lf 1925227) (lf 108862389141536) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3260783) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 130851011411976) (lf 8120885273) (lf 8120885273)) (node (lf 1153052362329948336) (lf 140753058660456) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 121506572230797) (lf 16913031292) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466222637210) (lf 7822257240352062128152) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825498701855) (lf 129751768203276) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419772) (lf 140748226822176) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863938201) (lf 1144021519816441908) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356260913) (lf 8264979106917989695528) (lf 35738356260913) (lf 35738356260913)) (node (lf 15772442787) (lf 1163278) (lf 15772442787) (lf 15772442787)) (node (lf 17248821441) (lf 8191246184813662093372) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034123428) (lf 117658213859356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465167) (lf 1026938376207237206) (lf 5436465167) (lf 5436465167)) (node (lf 200119438647396) (lf 129753378816036) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 2214797321) (lf 3375485) (lf 2214797321) (lf 2214797321)) (node (lf 11363716799950966136868) (lf 117660629778496) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 104576584825608357357961242) (lf 8117360100739585015816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566565) (lf 8191147086930162090010) (lf 8389566565) (lf 8389566565))) (node (node (lf 17044242358287) (lf 954848892238331932) (lf 17044242358287) (lf 17044242358287)) (node (lf 11658630518499585720348) (lf 8265105198911463276568) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1144037465621479638) (lf 8191075021639542636556) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9335178535360133824700) (lf 8560289137286418513952) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773132748219717271556) (lf 1135014321366990912) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 141300197728441) (lf 9371954888128416448552) (lf 141300197728441) (lf 141300197728441)) (node (lf 134705812644005) (lf 7674566188674247294990) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162383) (lf 129756331606096) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 8191345269503022563398) (lf 286739)) (node (lf 8412526040113556504708) (lf 1117015862219309152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504854511682) (lf 123158725492832) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1071984270166999206) (lf 8117459183229922230286) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155211) (lf 3277149) (lf 1155211) (lf 1155211)) (node (lf 1062952877965025444) (lf 13423149096) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430150867) (lf 9150621011627589025888) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 1704016) (lf 16040911023) (lf 16040911023))) (node (node (lf 102814874558611) (lf 1409163) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043740) (lf 8191291192222633558024) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140754200461496) (lf 8560226083593100328986) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 7010483411371519295630) (lf 1144021519011135528) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905971869) (lf 9150395794262824747036) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332555735073) (lf 122055186694156) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841345) (lf 8707755005684329529380) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335443) (lf 3309873) (lf 8707854109065387671632) (lf 1335443)) (node (lf 22542605918217) (lf 1135043458626453624) (lf 22542605918217) (lf 22542605918217)) (node (lf 127556839325832) (lf 8264979113515059462196) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835915977) (lf 103364428267546) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1216014783430647814) (lf 3457383) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403519221927) (lf 15302230116) (lf 131403519221927) (lf 131403519221927)) (node (lf 47834326425623) (lf 8559928836122088685576) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248919785) (lf 129756331606096) (lf 17248919785) (lf 17248919785))) (node (node (lf 51131384569883) (lf 14228676692) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 109962706747416) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 8559928838321111941132) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816699) (lf 103364830920736) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625612834976808796184) (lf 139651064365182) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341855) (lf 7822176178857304195102) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 9445669791436188024844) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249067233) (lf 8191291214212866113584) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764803079) (lf 3195197) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824393) (lf 117657945423896) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794187) (lf 1117002671636545600) (lf 1794187) (lf 1794187)) (node (lf 909419) (lf 127554087092256) (lf 909419) (lf 909419))) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 167130062790702) (lf 138550545711156) (lf 167130062790702) (lf 167130062790702)) (node (lf 8120967193) (lf 7674539163777948139528) (lf 8120967193) (lf 8120967193)) (node (lf 1666398940121808978) (lf 6936696432321592819738) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 121508719763613) (lf 954870333587488792) (lf 121508719763613) (lf 121508719763613)) (node (lf 137451705688218) (lf 9371810764144247308312) (lf 137451705688218) (lf 137451705688218)) (node (lf 69825364353055) (lf 6051225687487578062860) (lf 69825364353055) (lf 69825364353055)) (node (lf 139105067049149) (lf 8560181050895361425440) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1008894837821505688) (lf 1135014320964337722) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862567473) (lf 9371810772940340330536) (lf 70922862567473) (lf 70922862567473)) (node (lf 64328745951333) (lf 122055320911886) (lf 64328745951333) (lf 64328745951333)) (node (lf 3547567) (lf 9445624781828193304636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188963496369373188) (lf 3195211) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118009301034107016) (lf 138548935098396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449862223) (lf 1035951073020133472) (lf 7449862223) (lf 7449862223)) (node (lf 16980484325) (lf 1441840) (lf 16980484325) (lf 16980484325))) (node (node (lf 101165808427158) (lf 3539325) (lf 101165808427158) (lf 101165808427158)) (node (lf 134702591025317) (lf 139650862661696) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853147) (lf 8117414143935113560072) (lf 14832853147) (lf 14832853147)) (node (lf 7852433461) (lf 114359544709146) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572614550765582) (lf 1116978478823964700) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557187757) (lf 9298167903037351002136) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144036915530088606) (lf 6493992581253686394892) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 69827243663455) (lf 9445777888822361391136) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 95119098552483) (lf 117661167542358) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197695649) (lf 9372062974519473537064) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099005867797004452) (lf 96766553096206) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293455) (lf 127558113624156) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 9445723866517553774662) (lf 1106053)) (node (lf 6912598055) (lf 1135030264486920288) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 1008922876307046484) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 8781541969884674048014) (lf 1908841) (lf 1908841))) (node (node (lf 147336437276676) (lf 3211615) (lf 147336437276676) (lf 147336437276676)) (node (lf 1433647) (lf 126455112319016) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9372081019704308629600) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452463) (lf 1933420) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120409073901723) (lf 11677491246) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543145) (lf 136354475212896) (lf 4362543145) (lf 4362543145)) (node (lf 123709890977949) (lf 8560280116893024223240) (lf 123709890977949) (lf 123709890977949)) (node (lf 8523849851) (lf 8560280126788628873242) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140077751713934) (lf 107215270019136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697948) (lf 7896071240443822080028) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838113) (lf 140746884644876) (lf 8657838113) (lf 8657838113)) (node (lf 70926889590881) (lf 8781641061171104284708) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1089541) (lf 3424565) (lf 8707863116264642429008) (lf 1089541)) (node (lf 31338833158153) (lf 1144052853146370172) (lf 31338833158153) (lf 31338833158153)) (node (lf 876623) (lf 8265006135112823734324) (lf 876623) (lf 876623)) (node (lf 15638241449) (lf 120956614574106) (lf 15638241449) (lf 15638241449))) (node (node (lf 86871016292486) (lf 3178861) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403384938639) (lf 102266258800686) (lf 131403384938639) (lf 131403384938639)) (node (lf 122060220809366) (lf 96766150443016) (lf 122060220809366) (lf 122060220809366)) (node (lf 17248919729) (lf 127558113624156) (lf 17248919729) (lf 17248919729))) (node (node (lf 51131384569869) (lf 15033172035) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 1026915283241828376) (lf 1531963) (lf 1531963)) (node (lf 9298154428528259072156) (lf 96766418878476) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2072701) (lf 8781496943784004911136) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516209176) (lf 1008913530592428078) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 8412724190796216795166) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564843680) (lf 8560289126291302236172) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224751841) (lf 8560289146082511536176) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 4764917767) (lf 4764917767)) (node (lf 128104984289445) (lf 139648178307096) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027432077) (lf 9150593972437638709312) (lf 14027432077) (lf 14027432077)) (node (lf 16040943843) (lf 96768029491236) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 123157785346106) (lf 11879702697) (lf 11879702697)) (node (lf 6376104027) (lf 7305631303900850290696) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 8560009910810986151962) (lf 2056419) (lf 2056419))) (node (node (lf 990895282853224602) (lf 1134990678310223896) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311931) (lf 1117002668952191000) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195679) (lf 7674539165976971395084) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664527069) (lf 8117504229121800667168) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1335331) (lf 963877535526600768) (lf 1335331) (lf 1335331)) (node (lf 96716463925156082222497824) (lf 7896161319033439420456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 107598678076773038304280612) (lf 5903651735997144842254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 122059079008326) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972293469052932) (lf 3342667) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 163834346553378) (lf 105563719991326) (lf 163834346553378) (lf 163834346553378)) (node (lf 184724396580942) (lf 1117018065336205412) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980484269) (lf 122057602613296) (lf 16980484269) (lf 16980484269))) (node (node (lf 1269787) (lf 3211649) (lf 1269787) (lf 1269787)) (node (lf 134153036562613) (lf 15302459492) (lf 134153036562613) (lf 134153036562613)) (node (lf 14698569883) (lf 122054918258696) (lf 14698569883) (lf 14698569883)) (node (lf 16712114357) (lf 129752707727386) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 864777999202385950) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 900812294920142876) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 8191093036038052151308) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 96768029491236) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413531813) (lf 138551887888451) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933595480224) (lf 864790096044884020) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616135) (lf 103363622961166) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277083) (lf 127558247841886) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 9445732873716808532038) (lf 1597573)) (node (lf 15503532199) (lf 1117018065000661092) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 1144031964640034902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738601) (lf 8707800029585975410702) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95118293049477) (lf 3342687) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 11678351406) (lf 7449485359) (lf 7449485359)) (node (lf 14765695186) (lf 6493884492663606050824) (lf 14765695186) (lf 14765695186)) (node (lf 16040960209) (lf 120959567364166) (lf 16040960209) (lf 16040960209))) (node (node (lf 8043618171440365453450) (lf 12483387450) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 138555109113976) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928845) (lf 9445777875628221857800) (lf 123709890928845) (lf 123709890928845)) (node (lf 8523833403) (lf 6936714450018637217824) (lf 8523833403) (lf 8523833403))) (node (node (lf 53328528793629) (lf 123156845822019) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592315) (lf 9298023790048298139676) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 8560181039900245147660) (lf 123710025212065) (lf 123710025212065)) (node (lf 14167680482238421467232) (lf 114361021104176) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9445795929609149972560) (lf 9463472261)) (node (lf 57728185999369) (lf 92369177608216) (lf 57728185999369) (lf 57728185999369)) (node (lf 1486246157188972610) (lf 7896071256936496496698) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16712016041) (lf 90170691190816) (lf 16712016041) (lf 16712016041))) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 1071953480082833550) (lf 117659421818926) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120885333) (lf 120955406614536) (lf 8120885333) (lf 8120885333)) (node (lf 15638077617) (lf 127558247841886) (lf 15638077617) (lf 15638077617))) (node (node (lf 88521223397517) (lf 16644137080) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751533025091610) (lf 7084360455804573614104) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 69825498701915) (lf 114358605185036) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926889492541) (lf 122056528871456) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677910169) (lf 878307492533633076) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 8264925063722461151272) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 9445804899425009385484) (lf 15504023779) (lf 15504023779)) (node (lf 141304224555201) (lf 127555966140476) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222793) (lf 102265050841116) (lf 101716705222793) (lf 101716705222793)) (node (lf 1062970472298815628) (lf 963886881912307796) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1639378441399517284) (lf 114360215797796) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460909) (lf 138550948364346) (lf 12953460909) (lf 12953460909)) (node (lf 6376087635) (lf 8781388844198808289288) (lf 6376087635) (lf 6376087635)) (node (lf 2007157) (lf 90170288537626) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 94568469520412) (lf 1302559) (lf 1302559)) (node (lf 35738221977629) (lf 8412670144302153367576) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612375) (lf 6936696424625011425292) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131228) (lf 8191345248612301635616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15235063971) (lf 1035935129564659776) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 9150548923247225389096) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307766132963) (lf 7674539167076483022862) (lf 130307766132963) (lf 130307766132963)) (node (lf 3244301) (lf 140750776959046) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261111941) (lf 3260753) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577765) (lf 125354929586206) (lf 130304007577765) (lf 130304007577765)) (node (lf 184724396580942) (lf 8412679184486756958292) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 1540156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404224882845128286226) (lf 13087473688) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973103722518) (lf 17047289982) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725718605853) (lf 140746616209416) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443547861) (lf 8117459189826991996954) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326799) (lf 107213927809064) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 810742501396086812) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338081) (lf 8191147079233580695564) (lf 6510338081) (lf 6510338081)) (node (lf 1153061709118554334) (lf 8117414159328276348964) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 125906229469349) (lf 1008922877850550356) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 963872586382098490) (lf 581699) (lf 581699)) (node (lf 13208364209916567142438) (lf 114358739402766) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3440927) (lf 129757942218856) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p35730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113c77281990126023c6f9819d0b3a05524abcdd91a9a166c6be815512c506561ec8199012602444ec87a70f5e279450981a512ae06544bd49d98332276487f83d9128a44fc6a6c1991a9a16e24ecce7d0b2e44844ec511f8666420a772c56b1be524c60498091076a03740c747c58c7e44f21ecc3d9126a1f14772893111f93b966f987c507b206647724df38332024c04881911be524c604881990126068c48383b5031e037426289309dcb0cac77280eea16b14d46be4ee5805a00ac00c802101aa42d23e2c3d9033224d4491911f035a3b9c47e855981a203ba1ecc55907b2248a2acc7c51dca06642ac914907ee24041c2890ea293066c47e45599dca06642ac914787f20c2407745599dca39f4196832b0f8a376449f88fd0f1625242ac9141898e24c23e2c7c5120d3b961ec87c7124535f6049808f1afa35440998ee4a25f03e419f47c587b2066404980910322156c897893112460ed43e2818f127e034426388fca25f06641ec88f312453b9e0498091060a0c040c748f38126024489743d983320f6473e878f11e643fc4a448f3a282241a1ecc78922823b9c0cc8093011e024448390ff032214ec4a48717228a0e8c3b988fd11e2069c18c88f31202215c0ac835107b145160498199012203440c7830101dd35f609281291af9450e47988f0a2833b9c1e281990126023c0af8155033944fe24389269dcf44fc773859d1cfa06843cc893f216e18f44934ee7a27e37ce4838dd9812602446ec8ee702c237ca6ecc0930122058c0b28dd8a27f0664049809121fe06442ce8e7d0f1e25224f0d0f113c144f6198870ca277138c0b58100a2730c241fc513783920fda89ac09700060402899c861116d44c637a90d0a25f0ed41fc8305031d44b683287daa257190c85f512981ba449e24784b8a24b219446b87eaa2472254471887890bb217442f88eea2430664049802d005600640108091223e06442b283c3031e42d449a81ad11f9447e48381a51269068648381a111f920de46f8836908f23cc4234957942606b44ab4d67877e0aea6a6c529033b24040ce89069a4b024c048808f1ace35340b58d24a23b04b4718511b8c5a087a88cc923127e1e4c4a4421f843e184288bce451a7604947185115a1e60ba2889c33121c118ee31d870ca2231be4337875ea21f0cc4378863f0e19443636c8762a1eb1be487a507986520edc17083f29027090c17f90791025430617f90c10ffd442e391877e833b067449150dd8a52072486e510987060c84883c6fd05ed4376049808f21b944160b58e2ca20723cc46c5101928a1e644914819919e206287fc093012215740c850fd811e0b7c149808f0056006416f8673041a0a3287dc6770ec9237646f88dca1cf024c87350f98e461d8287bc32105ed43d63378760a1e720d446d50f1a1e2284c3cc89d8a1e31e5c3ce89e4832b03441e1818e832306441848194a1df1f744728802a1db1b5c3af50eb9c5e04b47424ed586723b52874c6fd0ec51f3e3e7885c9ec33c5c6d881251ec1439e1d88346915f233c45748d18dee0c9c38647d18fa2234436745bf8b7e184241ac8eb106943963978782907b1f4441e82fe902f237c40b48a991e622a2871c2270d1e184a870c6f10e19437e0998e2ca1bb0e240ac50db8e020be286cc12d024a392a518c72f0db928ae5158a310f1e278286bc79b14554356148837f0419434e325866285831c8c3c042bf857e0c1c1604b3996721324598422b83ba08aa868c48f0941433e277811a8ed305d40b8830c8ecb1da43688764a19b1ca41a645f381aa17b624784b687f7088c2e2860e81eb17b436985f281db03d418280ec87ef0fec18083f6979b2f3c5e587911799432e1db8782a1930cbc13648b58086417a3e6c7cd1169431e047828908ba010c05250c5865209b4861c30707e52096196871285570aac17f88252183237c420441d880a107285fc3310e2542f6194832f03a522ce31188b911ca22ca252c68908a2124c2af872d096e0c243c1449f893e1b5425250bb8da21b6424e426f84fa0292134c269060609ba85cc3310e2142d606880cf0ad2113c01a4b69a16a2d845b484bd16d942de199871297bf0ccc3884bdba16e2f7c5f184bd17b542de85b8bdd097e2f6285bc4c309922f5a85acb5b16ce12fc5ae4b5b898613245ad50b3812202e2858c2270b7e183a857c6f30e1542b606e8565078612dc36c8782a15700f4854c099214f0b34852c7dd11ca20a2851c091016e02e4043808501ba0efc197905aa0bf023c82f50a191c6206a1fac32107e9427e3f0909d9192223a84dc03b047201c284cc7cd1041425e3288450a12b13c436e509391ca2072848c055211f0a8c057508d815e418e831881ca11713d422850898466421e0278070a10b193c14f8272a1071bc4387508184c2021a83fc8eb11a521864718860a0fb192c330507b85fe20cc83cc8f3107941de12a8086a0eb206c47187daa0e70154057507184ba021a837c0af20db10dc139506b8fb641a647187e6a0cf03a4186506591c61fca831c8e50fd1418645e889d0fc5417e22b80a4901f235c407505d8ba2198282dc21f061941661de872f0695415e1138614a0ab087c30750538992133c26190528c63087c31884170c21414e5af8c7f20a3035425b504f80ce107a826c5bb0bf507e60f781f90069) (ReplayFast.packedGroup 6 0x2dc58ec061097117fe8ce809108ca118c2ff91bf203a45ec45c88e5105202ec14b82cd047a1a8c80c45ff88ca118c8c791b5012211d416384372052409c3b28663117202ec47282970d961a3c34888290c2e2c7459182cf059a08542ff83a30eea470645688df11e946fe232919d0122169405b80611d4e1ddc2b591bd8ada46ee27884b8a3730ce456f51b7a35202f402386a300e208f481051b5a33e46848d6919b203646346ce51ada04e46346d251a1a04a46346d1519f812245e400b80b6a33b119c232918f08c610dc21a919f012a461c8ce8cd71a0e468433191ad1a0546762318f39233a45ec45c88e5236721ec8d7c5950901467679c918f086e10d48ce8ea50cc622ec464888f235e46c480b51af886e3a9433191af079a10d445c88bb11ca2324414888f05a208f435190112363163c8c951af88ca10dc21a9025202a198c8d6c58f026a46ae45d909d0a19467679c83cd08ca463c8cf8091086e116c274919d2052409c33188b911ca20a443d82cf052e02f40138689235546768ce87771d4d46ae2b58571090146a621b8297234f0ce413a51a589d215aa8cfc091233e0f348b891a391ca20a41678297017546866828d091a16466e27487772335467e2318465086e3d547a68f53216a1ddc7a5919d89d2466e2ce856a99af37946b1918719ad46662c68480a32f166424051958df61d828c3c08f230d464e09a850ca32302448c3518f886e3a9433188b911ca21ec8c4518d807245927c7c0911f960b1c6d0917111ca20a416782d1052e08b405e8023002e009402c8d07007208cc04c8f8f0fc62274429918b024604dc0959013219e3c128c5c36b05ca0a4c10351898b2612028b8c09122e2461e02c80b6a30b04c404d51838fca460642a8883090145fe2948aeca2fb116c2338e150122028a8bdc4370cc6406a8bcc45b012245de0a680a2a2eb10dc3318f50a2e71a2436351718fba22e421b86631a0e36848b7c039013145b6240916b85a245a68728880a2cf21ec2405165886e454a8aac00900e105be2c9816ea1af053c0ea416fa1ae05bc23184671c163ff48aa85951e8d4556032844722a9458e172820ca1af05bc23085931fbd430601c8070a16b3d448a78d628fef05fc0c38ed282df05bc85a846108ca119c2b884431bfa3f743bb856b02fe165479c43e791921fda0b7d0b521ae0f9c2328467086a15c4221816f1c1237dc3bb85950ad6378c0af817722c2376a0b7c44700ca458c05b40cb8206041406590c102dd458e86b90b507ce10d40af817f030e16547688f2f22c304ac8afc09b22bb1f6c8adc8e30fe6455e19c8102a1af42d423284670ae2110c86b845b1a5236543bb856b02fe44062ca8d60a1af42d423385710886435c88087770ad605fc89fc58721bb165479e445f8eee15aa1f3d0b521ba1194233857108ea02541f38e090b2a117c22187770ace1d546f183eb029e1f24898853287cf15c485a90dd08ea110c8ab87770ad605fc0c5818d0b2a1a8c03280950ae211147a0845f0eaa44fc20e869908620a5c15a82b71e460c341f387c906620ccc04180411e42456611a90aaa27f019489f515780ca42d423284470b2a3d148aac17f016d44d645b88bd11c622743f987e32269454e8a28098a2a309ec171514f8e8a04dc8a6c6632297418404d51498cc6451e51b889087c30f841f7830ca28b41843315141913a22f4331513f8d1e42ca89ec5870b2a3d7a890c0eb010943fe01c823d215142d6230846308ce111c7018fd700ca02dc23184611fae119c7018065088e02e423190b508b611947fd84671c0643742b890ff0b2a3cfa87fc2b5056e0efc0b98dd907de43fc3aa814f03aa0ccc881c6910f9143fe77982931f7a0d1c19c8aa2a1bb437487f51018b0e380287fc4590b0e43c62c98ff4a1cb227441750dd88b21a7486bc4650b0e3fca85ac4630b0e3fb2773cee7216a15ec2c39048a16b3b9c819857320713b9e2be85930b1240aa772d05b083937ce0438085065e03ba6ecc17902fa0c326bec215209935362c78480946f227445e4a2b889a15a2509c72d0f5e15543bf46898d1211424f4c0d9096d27961de90e493c30cc413649d9864a0bda4bec67304060a3a4bdca2b12f627943c589e892f71e4c3cc8a3692f301bc3f3c7e712ef238c3e9497393c243c486b8a0e832f0c14180819692c7440449f49578b3e14d243bc877087d252604c893188f223f63f28855110523ce1dd834691e30edc1f947bf91ae1f5a1ecc32d0c7a1c4a0cdc95d06ba26520cac3d9128a066c0ca819907121efc1fb419b833606540cc88fd11e61efe3df819503321ea44788df291fb1efc1ec844f088e42d44b947bf87b225140cd819503321efc479c8f3120d066e0ca81991bb224c4480819f033635f449a88fd0b3a0cac8a349319bb206541ec8931033223c44a283890f520fda498c19507b243744a248f1889e15ac49885668343440c478419d91ca22e20cac195033a06840cc80930122113c0c8856701ba3b9c49a8923035a03bc47e41a187b225140d0819d0126066404881910ab63b9c0ca89491cfa1edc49f914111f925263c49083223106868a2819d832a0f640cc8093011e06744b181a113ca255c4bb41a19cfa0f644a48793034224fc88f894492c7067473e8195089e15ac6ec897912ee1e544be419d832a)) (q (ReplayFast.packedGroup 6 0x3f1614e8e0c9e0f0b3c41488e511724672780c29d059d3bf614e8e14999b04fc66680a29da710dc81389779a121fdc331484f91ca213a039c07312ee206a750c32b07e138ce19c8d0906d2206c471884c9b3f15dc2864d09886e469a3fbd0a1116d153e74087f7012217fc1638ed30a9d335e753846f1d413336221811a8a9f10dc8ce854f0fee17fc666815f02fe05cc6848457012222e447288291b3e335c02c803f2166028c14b81b923620b326cfc45701221e241e782cf052e02e400b917901461d940dd8aec99af335c2378ea70d523aa266bc8b911ca1f5445b88e30fe610d47808d0519ae040400191549a1310dc21a900d1dfa33b68ad8662999b17fc3fb8091086e461c05d82971d3a467445c88e510520b3c1e78ccc99af341480f823d0d764062666c8b911ca20a41668cbb047a3a8c446c6bb1d511fde740854f0bfe1fdc0918cd7111a33340b98ced08de34247198091086e04ac6d08663116e22e447188e50d521a9440d88291b4a367c8d483cf01720b4402c823d194534266d1812b1e0d33b66ce812b1e0133362a785ff0fee22340918cd701220b1c8b88d09017623942d48297105233340e8488d9b322234095919102e63bf266bc09102fe45c48c888e5105222342d180bb03a20a5c666c3c5059d22368068d99231a34023fbc54f086e10d43fb815f02e622343318da122be3c12446c8bd237e22746aa87e301351fde44685ff19ae33348c883cf19da11bc3fb86a9235a342a7c7c437204a368c8a790149a134644676846f0fee0a4c55986a90ec933b680d8d9d231a3412446c54f0bfe335c048843702fe168c8b880b7017646444728047052e1f5441482cf059a0f141e781d301c2223433188bd113a1f8c04d8ca31b4a08f435d8d9e911b3684683803900dd1fde8d08d088a9f02442ff82c7086e1fdc676888d1f8e3f2c7988fc508ae198c45c88e5100623dc2a781231b09153e2378fcd0d523f3c1ea85850f42153c0d9488d99da02442ff82c7111a3b4e0918e9d08ae36160518d73814e010c147488d8bfe33b43fb8091086e10d46b983cd1b0a057c76984572282452c47288b9109e22348bd866306d211bc7828337204a3e3c2869013028e13bc051801b023d452e22b8091100620a40d982cf052e02e400b80a31d4211bc2c285791e12051c80b86a920293c2678386a91e1145066c2815f086e46fc8ce4ed3879a10dc805900d0cc622e447288030afe06ca6c2cd73079a17fc67687f7012210dc21a8d8508ae02dc05d8017052e028c167882911ca22e440e888d22f6198c8d48f05028e404c2bc850c9b0b024421b91a3201935ce2ff8ced0fee0b1c7a491751e9a22dc45c846f11c623947a987f3105235cc0af8d851da61aa41fb8f55079e298457681470ec9361621a91569ae7024405d8297059e0f3c3548f5499db10dc6b98fcb1b0a46348b2866319da001445b805911c642cc40d829704e535ce8ea87f70bfe10dc8a583cd199a057c66b8d7322f6198c2378da1204a026c3ee88e5100606cc7c7c5850d52409a6b9c8bd113a1f8c04d8d3c99af10dc806914d1b313336048843722e2239441482cf05a20a5c05e8017004a0164666822d058e22ec45e88c9113a21443f1809b194608cc8c58d72999b198c7c747f79d021fdc66681871c66049c7234ccd8fee048c8a080910bfe3a7422b80b7002e028a3fbce81086e335c0af818d030e1fdc1e691d7199a3c1433188b911ca200c8e551d7879a0b1c1a3833915a22b7c3de83f68fef335c0af843522ea456c3fb4cd7a282335c1e680910bfe10dc8ec91d70cc64034782845709ea02dc05d8023004e048422883b923b71cc41a451a3a346198a8ecc09101760a5c167882911ca213c8e851d78122468e8d188b899af450404a80ab012217fc7a4917519ae22e405d88e5052e20a416782cd079e08f47aa86bb1e9d45068a08e8123ab34f40988e46a28310dc8a08fcb229a36128a0c091086e452c1e6914102be475c6d08663117223944018829035e0b3c14b80e723aa328a8ebd14b079a024421b809b0fc61f7444e88e5117a20bc4018663059e06bc14b80e71a0e475602c80b8a283452c1e68091086e45c48ea88e510520b3c14b80bd004645046aa8da109ea0484331833711760da48e7c8c910a14506048917111ca20a41678297017a016421b809b239e1f8c8a08d06a3ab024421b917111ca20a48a583cd059e0a5c05e805923aa328c8a68d06a3ab10dc8e78da123a7198c45d88c910a2474619c8368a39f46347c7514ba2ea452c6b1518f90aa1f922ffc5ff08ce37226eec15f1bb917fe2ff8463231e05fc750518fa31e3a0289ac435024a44d28c7d18f239b118c75051cb81ce06ba8e4c8c9100d333604884371e0a33343318059117202e44728297238f20a416751c5852e46a416791c39036238c41351bf886a456e8ad88b6a36b2394446518f8bfe10dc8c7919d8cc63a92810c2d1047a1a8c810518f830e22ec46488511c8e0f348c781271c65463e1b483391c6537e600b8025231537762ca81b28bff119c2328463086e10d48c785ff1c2e38547088e191bf2466c3bb86631c1e22ec464888f233a37942d2856b09ea377409785870a1946c61168082a33b10d48d845ff9d020244232918f08c646748c885ff1a0a3424685901d8b4a1ddc2b5856d09e2) (q (ReplayFast.packedGroup 6 0x3bbc7f283cd0262461489a87e30fca1f6c330889d10aa238c417886b0fe60b44080861b00121052753c4351eba0f3409891850fc61f6c44e88e3105e1fcc16782971c1e057c0c391571e2538ce0688df29c2f121c5714e0d81ce01d26eec0e7036137268da887a8a9f153c7404da19172239443d4d99852e0b3a6c2d19b0316366266bc23d0fad201e1f8830901e1153e2a788071f1e3a923ebc3cd01ce0b44415807791ae1f5c03ac077000201d2446c04700e120263eb88d71055201e752854f1012201c39f8ea90d52335a403c8090a9e201c752873f1d521cdc2cd845309d214bc4468d07a3361ddc7694d058ace037425c488d9b9211cc75348079d4a20242cd84e90a9e1cdc229852f1a0a122458e818b031a057c29a81230e7e377433e8d07079a223440384270d76342a403c2c7085e016401f8fc5052e0b3c41688c9100e06bc07080831ae7086c15e488d80d622342174d079a0e391a58ec09116393416404854f0e6e166c22984e90a5e3414683c09109d2166c0bf8b1d8ad22c7405b4d058a9e1cdc404859b08a613a42978535024634147a88da1079a026c3f1889d105e0b3c14b8d03012213a42cd8569017a2c762478b1c9a0b153c39b88090b36114c27485351a06153c39f80911012166c229873709d214d4091852f058e10dc2b4856b1a0e0f348c88d051b4a342c04d87e3113a22f44178661059e0b442e58297045a08cc05e8d851f213416163919b0ef2123c0488d049a0f166c2748569091e15ac0488f5523361de4682c4b90616018415e80bc9013202474e4ca388b6023c0a68d7290171fcc47188009013328c2a7846708ca118c6828e0d10162024719808f0e6e05fc05d80b700c6018470b8745204a341c8134e1782fe405480b8d0787c20ae42d287770f92074c199830c9017403c3a2901a9013153c2338d051c1a38cc2328e1702be061c4058f51202640948138f05079a163c09a91c51b3a3f144048d07113a20bc810480b8e8a3d2c77f81270b2a202a7e2c0592165385e2a784671a0a383465191871f1e3d448098d07079a163c09a80e71c2e35327c7c7451d3d341623184671946023c2a78737058e116c682814d12ae38446b9cd7322f1255e27489569a0b34148e64e1980b200fc043480b9b3a46044054e17836e38564418de590aa202a682cca308b61194233854f0e6e13a46828e151c2e1cfc70c4d0588ca328c2a78737086a34140af81870316377439f8f511e0a16640938d9d100623943fa91569bbb116c7538ea91b3313a42ce87770a5e449c2b34d0589d2328c047854f1a0a1cfc6cc81470236006c8be4d998a9e328c682873f079e023c78291c5017534166cc84651d4d3406023806e9947153c21b8d011bca3774233846508c634147068f8f012238cc7e78fc502fe3d248c884f5194600e404c87e30fba227447288210faa3f1c8a791b71e093f1e0488eff235202f402386a322e240427e2c437203d3d260bf91409c671cfc3a090129bbb40343a290089a0b153c6808de5086a119c6ee83cd026246143f187db0fba227447188e5105e1fcc40182cf052e38346828e0f02be061c6ce858f22ae3bfa707c0910175383670a87451c1d37966d087451b35377621b90b51e9536761e681b29a03153c6808e331d3a119c6e484651b3a1cfc7524d9d82fe3a9c6ccd19b1d51361600b80250526082a680cd851a0a36647a4900b230a04c41e684710fc61f74706889d11ca20bc40182cf052e42cc02c8fc71a01341623384631e9a38446ce83cd0122461409887e30fba2274472882f10060b3c14b90b3017601640af91cb1a0936166c28d991e92461409883cd0fc61f7444e88e5105e200c16782971f8a3d2404890b3017601640af91cb1a0136166c282c708ce11948ea91291c2a3d446d09025079a46143ee88e5100637746f2859902be06ca894c46708ca13a46c2854f0e6e1cfc6ee8e171c333864784c59d1dfb466c3bb852f1da744a42b34ddda3aa11942a787370122391c76983cd230a1f8c3ee889d11ca20bc40182cf052e377405d4ed389d236946d1859d2336340c29a4d859b0a119c7e94d859b0a38ce8e68fd29b0b3a748ea8d851e720b1c1e68a6107ee1f1c2ca8a689b0b37f42328447058e3ce41e68d851a0637968cd83f705262a926c2cda301361f8c44e882f059e0a5c05d8d03830e054a2a7c54f1d0117fe22985a90911153e6f28d030bfe153c6e48d8508ae11cc75386a90eca2acc04782c7086e0a3c02180a3024604fc76986631e0a409c77e83cf1c653b4e23988b911ca20a414e82cf079e3b4c7844d8588ae023c163814d1b0917fe2ff8e9ca2e308f4038515b806211428a0c5a508bd340e6f2854f0bfe3a746e4847308e23f748a08d02a2ab1df42b5514b808203ac12c808c9a070b1c1498d03121e244c5598aa50f121d9422985a909122ab41ec8ab10f222ad43918689076e13a43c151418bfe153c74e8dc908e20f3c681501fa036453c8074fcf886e3694813914f202d340e1638293121e244c5598d030d52407c3b2829d09d2114c54f8f078d161142681c2c7057e0a7454f4ca3886e328c683914f1a0537966f283cd0a9e372421b829d1e0d3f3639483489f97102436e4f01807e028a6f2c54f0bfe3d246f2917508e622e47a988e510521aa47aa83cf1e013f1e2bf80e7036d) (ReplayFast.packedGroup 6 0x214416782d1052e08b411980bd1bf235d2065d1910a9e11847588437103a032c6528d0d229e3442065c54f1d62118440e8469086e10542a781a31d62118440e83c707960f3c0cc846d08d210d44478b871b5640fc01c8f49013613d43ed87dd1e22238c47283390fe61f540658231210d2e1e2a7846111a746346c5488f88c2234c3a28dab207e00e404d87dd0d462394447903a91a711846d390330072026c3ee86a311ca40b4447c7d50a4d207623484611d5a0f3c230919b1fd51f5e07381b48ddf46ac3314527847a421a206c4611d05068e2a7846103463a0a175c8d30d9d068e2a7846908c23ab40d1840d0a9e11b423082eb205e387c7ad8135079a1f5c0af81871e22149c19c84351f8d149e2a7846105d611b470f840d03461f5c0c38f111eb60f3481781350e8240fc19c846108d640f42368e1f08663f1468886ef0a4d1f5e230846d1c3e3d6c1e6902f058e461c68887d707ee1d9481f874115d91f5e230846b207a1f5c377c23d0d4640ea293c437086a0b4441488e50fea207422fc105001e09da219c437052e0b3c414909304e90bae0d1840d0a9e11b423084331b96117c230818705d6049c09a8f0a85d7117c0c3815f079a118421b84351d62149c33188b9117623944648803105221444478369164a143c1e6836b0dde0da423082cf05a206bc14b8fc505d6474466742eb86260e9410980e3046641ec17548bd907e0bfa293c3cd086a1cfc3a290331e162c9408187f311c6209c5cd82cf05a20a5c11e8fc51a19117e1e6846b08da118421b8435117a117c70d8e210e8a198c45d88c910a2223c1b4850d0ae2164471187770ad613d429348bd826a3aaa22fc3cd011e10dc22f84f5170e1184235808f08be13d445e83cd086e40c43a28b878cc622e445d88e5119220a442882cf06d20a5c19b80bd0046048222fd187079a11ac2308437086a2e5c5c3846108d62e5c8c3873f0e8a40cc22f8d0c97371a8c81648bda30e11843a28d0d0e7e22f48194b97879a10dc8188f130e8a474a5c3c663117222ec47288c9105221444478369164a14342c88b8706723c525c3c3cd0672333c168823d16eb1a8c7874b2586723c2a4cbc025041522f6230845f8d46335c81644339da6153a0d1c40d0a9e11a42308437034610568158da9229e40da0d1c40d0a9e11b42308437034634ac70d914f1c3d068e2a78461081a10541e68f910a9e11842068415086e068c0af818708be1d1433188bd113a1f8c219445f9b4e3c1478541a38a9e11842068415164a0f3416382930346117c1fb876518121cfc3a2903288bf05743e38b8283470b1c230846b082a265c707829305722c941e681a302b213d422f8f5c964b04c409a8da683472e0c5ba8b8707e2068c1958b24932f10dc818914f1b59105621b8f5b1eae453c6b2440d882a340c2db854f1dfa153c2368461081a372a293c3391bbd10362a784150a4e340c769857108c210344cb81871dfd265e09183cd09d2023c2a78461086e3acc39f86631172239447b87a10ed615bc77f90cf018602fc25c440d8a9e10542938d03058e0fdc76983cd09d2116c04784610d8e265c2ad8c5d12ca2e5c228840d0d0e2e6a62ec45b011e11842948eb30e7e279c62a8451081a1a1c62e4997879a13a416383f708b6023c8c3899712ca11448b9868b0cb215bc05e806109721b5424787610a6d265e1e680ed132e344c6abc0e71491340e2a784150b3a3612293c57108da11841638d030b3a0fdc2938d2b1c3e379c7118131079a29844cbc73f22fd149e2b884611c920f342938dab026240248c2452788c215c4681859d1c920f3427482c7086e149c0af81871f1e1cfc33188b9117a239444e88030fc646146ce81271aad149e1fb8e0f0a4e04c469f452781221b1c149899717061a2c29384509a0711b423484611b5238747ac8131079a340c804c7e30fba2274472882f10060b3c0d98d99852e057c70744158a9e11b423084151b9636146cc8efc9f8f0da4081906510993bf62308eae9b333f1c21b8ed3079a3f3c33188b911762394464882910a236640c384611df93ac623584611d6136666cc808f01753f3e230873f1d653f1e2368461086e3f3c7e38d2b1c3e379c711873f228a46127e7c46908c210dc81c90370e7e45146814fc788c213a472483cd1eba3e466d591850fc6227441782cf052e383c0af81871e0a3c427aec3cd08c210dc7ae815f030e3e3c39f8663117622f4464889d10a21f8c8c28d57024e47427c7cdaf1e0a3c527aec3cd08d6118421b8e0f0ad60a5c7ae873f0cc622e447291c69ebb1a4482044158a9e118420a8eae9e0b049c21a915d230910562a7846d08c210546e5846908c23ab421b866311762324428846b08c23b4c758919b030e3bf677f83cd1df93bfe0938e349dfb0da419c8e349da711847244d0388d211846d491851eb110ce8c28d3e882b153c235846d08d2118439b841508b6340c20a87370a9e10cc6c24ea78b9619826c2c46908c23ab2219c45b08d611846c28eb0882b1cdc2a7846b08da11a423084150866340e70e8e2109d23bf2219c54f082a1cdc235846908c23ab427485351b0a36b47ae83cd230a1f8c44e882f059e0a5c6818e0e882b11b42308dff08d211847f184611b16110c23584611d4e1ddc8cd856702be061c35184a708c210dc21a84331e76)))) (q (q (ReplayFast.packedGroup 6 0x21843e95035808609f4050503384ba020a818c491018940be84c8272a05b1ddc2b3502b8e6620ba06dc0d701b600d2813d069015940861f387ed0159407e0ba811f203b0d247e686d90da2404e2508536a02302cc8318272a01b0764139500b818a00d2804c73d0cc53fae14e8feb0fd202ba7f5d0930c960a74436801304e53f3e3e9886108213f1e00b80b69f273e4c1394fc39a26020a7c9c82310ed3e46024908e9f1f0bac4554f5d855209ca7adc7db01353d660ee80349eaf198c7a4c43d0a193c5627a91409e23419426e8f1102013c4e83284dd020a3c4600888409e1f17dc2094f0d88263c2e3418f07919621a2780c0411e013c16024806e9e0309540414eff8072025a77ec2b521653b4e25588d69d6301240564eaf856a383a711c0650179388604c8e1f800202ba70dc29d04e92d6e39783bd069123ee1518de691f305ac89d88eb801202b2474c64905461a12472c59f2349238e301841c91bf093c12f830c91af015420848d580ca02da467c0490fb641a405748c9815e23060058272914f016485148a188c211ea42fc703094109be047826e90ab133c5ad440f87fe103a209c3ff082510461ff84109097217c42547cb91be1f2a411c8551045204642a88108ff721543fd47f190aa1fc2436c8e510d900564728014901b239440647fd91421ff2452c8cf114d0bae47582ea913b23ac474489591d62292444c89d11f5221e46488f8910b2324443487591ae2212432c8d710c92106471884090e7238c460487191c62252367c8d50d9d139e44484e6887f21cc21f486f90e210fa436c86f087d210e43a843e908321b421f42ff90860bfa3e5c84105fd00563e580149c2f024c04881909bf304fc05184430235379e236907287b31f0c1ec49e9892a27a231dc3310c75377e3d890789b97024c867411d8126047208cc0930231047e049811e8243024c090441f880a107a20cc405083102f604880bc9b831014827411b8126046a24cc4070931029e04780a68153023c05440a1811e028220dc4050835172620485c8816f024405b40a5811e0292051c08f014536b63da910e9b571a142a988c71137232444d4ca389da328a6c2c4ab087e104443788e510c535d6156830c919722744654d658eda1a12333c5d10ccd34ae3ea87e900de02b4070815f039d344e02d805d06193446047845b22ed204e3248684863b0c744094d09811e116c0a68f009a07130403747d990aa1f623f2c7e510aa220c23d408d84c2022e0458017011933b621a8cd78e8a1432667c04f21813336073858b036d20fe027881a84b70bfc367907f107d084612d830c8413084400e82088173024403182b7017132960c1830c994713ac36e426384c60c3262ed0990ff1211617f885f10891fd647287f492ef024427a818712ed2fb611e807497371f543eec8e50fb92e5e1ea873d15d92e1e203845096eb0f547454b259c2e2ba2293c0390a4d2b867dd873d1f852b6e6e6812f1b8125f6274853092ef046c01180b691a71cb43c148b98e8a198a456c039047a026485282d0911f2fb45f2879117e1214e217848890a3172c10648318d5216ca417c3bb069520763ee88e50faa206e073806e8fe710dc21a86ef8e8a1bba3bac74515d9153e5778ae90f222baa219c5910a1902ee04880b70176009c783440d800a09ca0d7d1c9035d0f1e18182bc83470f3416740cb8a9e10342a7846d08c2372c0d1854f08d2118416380cb08660f1c0bf81731e1a328c097902a8867068c065854f08d211841638437086a0f1c0af817f02e640dc7868ca320561d1467643c78346032c048854f08d611a42308437233e464405b80bb0046005c14b8ccd103a10cc3ba83c71a2225dc6674433886e40dc81587f31e190f1e2a784610346032c235881d078e10ca3bac775205e1d0441744338a9e118404880cb034602dc00b8023199a02ec14b919f086e0b3c41488e5117210cc3ba8662886710cc19c8f108eeb1cfc3a2877520650f1e04880cb034602dc00b8023199a02ec15c854f08c211ac23483cf078e20ba3bac09120390f1e1e383cf068e0a5c16384370eea206c331482f812202dc030903f0b4a1ddc8de8f4890370f3c45b88b911c6239440d8829059a08f46848b751e291dd61ab836115462b1c14786910d1e07dc4be8ae115b62a2c56c87750c3608548e0904c9043237c456481d812202dc00b8023199a02ec14b919f086e40f48188f130fe71d144bb40cb8346153c23484610196057c0bf81731e1a36a4095843522bd032e2a78eb108d211848c880cb103a1fcc65e481d9a7e04dc75547f39d5a3abc8cd8eb30e7e234a20ac85510610f2e0e881cf06560fca065d1910a9e11847588469086e032c6528d0f1a220f2c8a78d0c8797464421b919b1a261cfc8a640cb8196153c2308469082a0f2c8158da9206e1d148c643cb8a9e032c20a84611d62024416383cb205e36ac04d87e3113a20bc42982cf05a20a5c1168233017a3e4c00b802523161d0444743cb8a9e068c065841508c23ac404882c7086e0f2c2308437086a1cfc3a28da72066026c7a487e30fb613d444e88e31e162c9441087f308bd10562308eb108d210546d49037231a026c39f87e32072227441782d1047a1a8c81a441588c23ac48cd8fe708c2024416384371f9e0f2e8c68663117222ec47288c91052) (ReplayFast.packedGroup 6 0x34c0678034a5f7119c0574979809225e405752f9829e1d5429952f783ee1c1297ac87908f54bce2e88d9091f34194834847111f14bc611a823319854bbe02a9298a5db182420f4c678956174463352eb8e060be2638caad1556130c5584c6b81ae00d2632cc6518d62d542618b5698d7131c2628c7098cb31945a984cf18d54ba683492e788ce02c2972c05508da02ca971c57b25c3118c23f524588ce11ea906c6e52419339642388e6991701540248ce4990b01240384c838256026a63ec0492531032e16780cb21ca4912317c62f0e212da616792331bcd21565b4885518fa13142608c8498fb320c2658c8a90ab133442a84c718f94b7e32484651081497692e847ca5bb061c8c852db82be15a296cc87b08f54b5e43d92cea5ab135c231886c8a73015420945338a66110c29c52d3877e0af2968c45701454b3e2c38478a5771f7483492bb012d4b3601f9204a5971db42a952c982a20a0405352c78ff2426413a52c58036028a8a2d14501394b0e0a18dcaa16b413c85a52c18846122295fc173016d4af60b99190a03f407c08d52bb800202b295cc64b04ed4ade0278410a40b117490252b5842a186c12252b3840e082c31988d0a173190c85c52b18d1e4abe113860ea55b13d408e4727806a088418647258e4a1c9c22847718ce218d42f543ad875a1dc2955c61920994aa600b8025041d4a9e15c92a582fa383a951c29f04e94a86212805f11c54a7e22d814d0a61490e01e85d124854a7637485070e914a6e03290b298ef1e3c1d183da98eb1a243c04bd58dfa2762417c10b105d2f4e63a8bd517a618645e84c7598ee187c30e8c7498ef31e430d8c76a533119c23d925f015d4a5e39187829b3f135c6cf529589d21142949c03d01314a46232847aa4a70ffc929528f809e4a36787928ba4962282924c1332492495a944c3c30f0d4a1e2c68476a50b210445b866284df010c13752839456159c1e18780a503076c10b8272a4ff206441c527d89d215a293dc14324f313bc29852778b3a40b212dc31104b549d601c8133012d20fe3df883ea4e71184938c595107e49be3ec8478a4db05348d8526b89de047a813d0270fa549a684987dd0c9621b404d809901f6001413b4509887e42742845267a2120822932c17f016d498e36d865aa4c3163c0b0846724b611e292fc7f1110549764208878a4b721e48348eb0a4b3058405652578b1e11e292ac64b0ba219849268811902222fa929cf0f0c9221ba928c87908ed493e01d91bf11421f663ec8882a49b07640f5524b90ca21f2924c8fd012d491e3308da111414916440847aa48719848308098a48300e491fc8a1247b23f404c523b89ba21b291cc17f1d5d48de75782b51bb20fb412982e2a46b0b340589233a0d2209a918c59d0a6948be0059212a45b0c94077522ba0d2487a914c7f110ed489e0058070a44b0a5c13a434b8e520d2a911c03b1f9d484632588770ff6208c90843a5874a0aaa8bbc46b22ed062e0c580b6a42348440805221946e210a90fc05508da02b2437c86510dd48763f891cc8b8b039c2e2521b8c9621b290cd187077e3f1290bc18d230d485615180b0a427192c13951c1823e470408d48a780be1074453841aa423003c139508f88e6423a907c45b028e028a288c73d0b221442906c3150e11482e1548de6a4130c2c15e51dba3b6372a397c5350a621bec39286dc877b1cbc1de8780a40f061c8c3520585060292901c2a920211066034860f0831480684e843ea3ff3d748318de69c6738cc04251d5897a10422e2c04923a9088e11185c503c147f606e84ba84c7094413151fb88de21026bac0b71aea42ca8fcc2b705720c328fbc0591e0147d60c5818d061935d61df8d74a3e7010402c9076a3e3125425c51ef852e42ca8f5d1eb107d3f3e41f804f08d212ac7e751db830a11448ed811ea3db13a429751eb8faa1f7477f51e9896212628f3c0e1036147960fa80348d9f0cfc42586cea3c70c040c951e182c6138c08051df8c9e09ca787c46b1e1d32960c28ca4a3bb2d6c2b7502189ba05848108100a3b300941064b9b973620fa8ebc405212d47560b2857f239a06c48e487eca3a701a418651cd88e247328e8c0ed147547360b280aca39701542368161024a02b48358096a38f192433051c58ca2422e049908aa3830eec7e651bf8472421a8dec0e71e0941be14e81d920dd0cf601f80a286770cec19e825aa36f11741448043015146c622e8283014d457637b915ca067010481951ad8dee0bda8c5c4ab231546ae2fb8c68a3530ca413351a788e205ac05851a382fe46428d0c0b91bb246428cec5ab0a69462e23585f7081d4606103820b0bd20bda8bfc4ab08213d7632781d91eb945f6327916f231e21da8bdcca30dba195422851778c9e21b28bac6db096d45ce1168070a2bf3e443f3806ca2bb0c9c387515784d22a3a8a6c02f0415450619382f6a27708cc89ad16f17364302894c4f70db92e1e3ab874b19462e1c36e45278a4e443e5cd916ea19f1f6c834907aa16b237c04148c98fc61f6c84c9069119141d601e81d9013a41d484250a38e060bda83fc3bd0e5e1e1a83dc29d1bcd0bfe45782fea0f30a5c1665073816e01841864f9188e63e42833c70313b1413e0759066a08312cc06f503fa31e025a81ec7db012d40ee2a8889b10cd40e637d8762a06f)) (q (ReplayFast.packedGroup 6 0x21e4834887b21260a74917932a875b23d41d64d039a061042695c0491a55145628a8450a627118c989545380924732a28c00b1035513e2288fcb880e3f2a8edc14709de115c04792d10036007c8ed544d851219ea92ac03b24a9512e01d8233270d512637a870aa88f0ffc26b84691081495611c9254a88b1efc43e92cea887013c8bf5441809e1f6c430917ea5af3bfc3ee92d6a4f308e401d9388a4b7119c92d9256a057116c93c4117822e40aa837c233009200ec8378070a87f119c92b506f8fa641a43ea909320dd41b614e906d265550f602a9252a8770704042543989ae47eaa13c0591df9147e28f849ea1e7509c879920ca86f11740544fc79f8e4b427acc40500d23d628bfc46922fd50d63c289e5076e0e62799c69508a1217638b885d18ed3b560498ed49d9f3b3c0b58f32a8671c6c3a454318dda0ba2a17c6e30c3e50b618f8708906f1d2441b88eca1731bd485c542b86361b841ab871b07b6217642e8746a85318fc85f54278dca0b9aa12c32105eb1bf417a54238f720cb48414dd7812602446f083391bad50860a79410a83f0954105541d8de21c2a41bc83705d150060499400a8370f043c247738f1e1c5c3b9541987720d3aa0bc02b0032457485f820ca82b0a7448a541386061c42082d0a120ca09d4138843d001e04129cdc47327354dc61e09296a25b13749b8912d013550463aa8534a81f1c7c3b9540d8e064342a05c3230e0207fc17c54098842238aa03c6f7280d014e02880530f95501e1938710a80b0c9c37b82f4a8071c0c87b540187720d1a5eac093011e054c0e3815b089e111c192814f05ee2f54381852ea7ff1014203932291e324e449a80348f5b0cb43d688f0900f0cac0e28806a7fb05cc6fc93fb804602da9fcc707162d4fde16890a501354fd637a8bdea7e71de40c0856aa7e3449478753ef95f64fb685b90bf0115227e3f8889ea6ff137419c937f18ba4a8a9f5c32f06194fa61c283f6a7cf235c43c5233816248cc16753e58266026a9f1c04105da096410353e1807e4de29efc2cd062e0b3a9eec151277d4f6e0a380a8a7b302143208082a7af0764842538588ce012411e9384a7ab02649e9c7dd10f64a423adc75b0db94f3627493cca7a308cc16853cf89e2159a999c04b26654f362cd856aa7933e4415193c8a5eb4cac83492f4a60f11c498353cba6564f2691982cca77f010c9df53c7853a0b329e2c043050a02926ccc4dd06724dfc0078d98a787112c34c53c1879a04d466653bf850a02a29dec06305790da61e78368a547193c95153bb8fb212029c3c04f270d4ee603288d50836057c2538550a76f168c2445387a70e22829dac7bd03a94ece0bf919ea7630c94179539ba73602ba9d7c05f010d4eb6253841ea757015478753a98672193c78953a79b9214329d2c63501e94e8e2558b08a7433f6c802939f856a4a6a9cec6f713b1409e813806ea46f02e491b4997802e265a9cdc7ef11961a129ccc02507f610728dfc03b237d3c2e2358f0b08254e5e3419395904623329c9c4232723017c20e538f95f64e362438b16a717057c070857103a54e26233804908f64e1e3ec8070a70b11ec3ec90c085570e841555383802e417a843c03f20bd40de0279087206e3c3a853d0a701350da63a08368a1af0fa486b47f98872004421d937f06721fe484c8276a703052c14080a0a6ff0ce40978104a6fb116c9bdc147067905c605f817102354de60a580a0a6ef04d46ce537580ca238a9b9c24b03ba081a9b8c12d02014dbe2f485e10db936ae05b90b302be0a5c6d552e18aea4b829b6c47b02de12029b5c46508c63fea9b4c32501e14d9e10a93658b7617f29b1c3870ec94d860b28bfca2b7119423e4345812613e41a2915a91af11b446b531d8b2a039c98e535f91ea1dca21fc20b0412077c17886dc87cf192c19c843f10860f9c84c8105001e4ae29aec45d0516029a9adc3cd05a14d6602c93579c66464290eced300aa4874435535588ae09ba9a9c04f095640ec208535189ba04a4080534f826a15e426b8cd69b33419485081031b3209c29a6c64b25b711f46d0866091af2184834805511ae02b425392daa5034a048264413809e104a9a5c23300e14d262cd8488a68f00e409991eaa68b037425b53438da6128a312c62521614d060b988d4a583115c9604df38846021420d80d51be540fe286903f11254c9e2ca80e7264e12021d2c3a504ed4cfe8d78e52a67b05fc46a533b88ae0cf28e9c06723a549e60a39278a67303442b453378992313223fc59308fd4cd609588f8a667013441e53319846133460b532f8b2e15f47b4532d8b2e06da995c29d015d4ca62028450a64f1f6403a532580ca106a991c0d509714c86184830101e5456e8ad811ea63f29b453284bf14cd4c76024846724df49bc03751d9802e476298dca6d099229a298cc461262f165423c5315805e0832989c58308f14c468ec8082a61f1904134530d894e4c2e23688d6a613119c23c407780ee1f7a983c16b1d614c1622d814d014d4c0e29086fb0ebd4c062ae92ff87861e12604cdeb1c0e17447024bf788b605440544bf5896e21525c1cbf517ee2dfc1a98b8297ef2fd41aa835917ed2ff6024902700e12fd65c08bf506be2ff2601c14f07312fee97f8c0917f60d4c60152ffa5fe2ff41ad8bf6a5ff0d5c1b08bf4a5fb) (q (ReplayFast.packedGroup 6 0x56cc0ea55b59e221f6aad9c0d103a156c61b08aa0ab5f0aa4464c8c9013156b68948120ab5302643f187db213241a4ad455ab8fd6219476955a9a45e02baad3c425275d5696233923cab47413c7e14105867204ac082903cab4304cc219c73d0865567e27781490a69340e0278d02a3db114c2cd91ecaaab0164a5380412346555203bc23300ee4a4aaced22f103554162bf9504ab37016483855998d463b9aacbc3390209533e02c94a723413f3627a94ce86e70ec41b98fcca28b1cf48a24ca5994a388aacac40903be00d2326c1530a65138632684e11081564e32480990fc61f6c3ee88cb25be21ec340853f08f9564637c85f0ab031194ac0558f86ae0b3aac6c321061941c60209070a6f3010c9bc558b80ca1074abdd29b044e4b4a9fed57b27f9562623794b6ab0f167c2749154ab0b0ce4951558382fe02f2ac0c6490d0555fe1479304aafb21e4970557b802e4afaabcc5872a4a11949285577a4365282abad2e3249645faab9cda108ed55c626e85872ac3558423b556fa09e098c0415379850a4de2942c4dd250955b614f956b8c9e07647c9417d883a2354303817d02f255a6131904f0115559e0bf919aaacb1cf486955638e8a04bc2865561a43621ea3d4c7a90581557e0b992c2aabb21f4971555b8e020bdaaacd06705ee1bf4299555789221282aaac091080a4a6c46a817d1bb21c9c113955393d2107aa53c04101d6529aaa8c21b04cd553e1d983f2a9ff0ecc15e516383ae458aa57c6492871202e09394af101653faa96d085238654b2313c627083d55363e383f6aa974394a9655498e8a4a12aa3c3b70f09551614b94fa9b3304bc6cc55438e620d32aa0c60b083d54fe09394af867252ba5e8c43117a1489e91381e6aa7b1a8c2dc553b879a54b2245c48b1f1d54e62c38480a46313a49185537a1324032a9ac603083d54ce3a295318c92198a7abc745026a3d5aa97c77b0e6954b614f82ce8d2f1a5c20f552b85d622ac6be552989ba4842a93c76b0d31549626e92deaa4721e4971520986124822a90c8b7000a4284909551f8db617aaa8ec36121e54b1e96380feaa37424c9095519817e00d2a8bc635041154561ea859903693ec62c78fb0aa27054414755118bee5372a87c47b2a1b45a4166550b86160c0c0775509885238caa83c25904960c32a82c4ab29c9540e005917eaa03034418654ff82c653baa7ed09929f7192c80654f98bea53de44088cb29b90f9e26e812f07cd53d62c1913ca9e70ee415e54dd8c9e5372a78c4e325bd53be0938d9ca9db063415c8e22a7f7061c9fd8120a9d70a5c94d52858c924a129edc45b27b553a626e925725be21e2108c24d0421539e92b8f1110f11816302822aa9cb058c2718550a2934d3c3a29148a9c70f340938339059e041441354e1850a5262a6fc4ef02394b4e46a92d32535537614f8682a9b705140c954d987aa0b42a3cc45b28f1535e43988b6a1bf0164032842ea1b3436486f8e36a3cb08148f2514d803645328b9c04722e6265aa6ac091080a019446a929b08a242c42b0841ea9a7415c210860e831701840c554d189ba04b428654cf830e02f40118120a99b1014216892aa9970fa41cd54c980c635d2a63c2b11c1d531603288d502f235d2a61ce4b026e390aa60c46508fd52fe158817d017952f6635808a9a3715d42c68d1aa47b48f423d4f6d8aea16347b64c6ba5360ac446a805904be31ac03f841d0836037482d4c6b84be098494d82b1055a2354202942700b2229ca47841f07f631aaa5dc429010d477e0ec91dea2f711648bd54b988d64adaa5bc4e3108152d616b90b2a3f7135c32791faa967013c78754b184a65262a57c4e302c6040aa56c4651d3141262c18599209152ae0c380b6a953050c0b993fb1b95529e12c8082a25313e489454a58886528e226867aa94321ec970549f9046220a498c931012d5276218841ca93705fc707549985da0822a4bc39502820d3aa4ac6d10dae17baa49d48f083d41ce6ec9072a3df011c8f75491a91e107c217548f81ba0c32a46c39502160e6aa45c4590eba053c4ab548990e621e26b2c46f1ac931ae02c809111be01fc6355487885247caa42c5af03a1520ea238878a87b11aca1e485d8f1e21729d4c12f275140860949020963b235458e5435a21650d2710c4671c4144b6096912ca8571e64a15535388d24d4a90ec46d24394d862389360a82f118492b528788ca4a1a840c427210143ce18a90f2a81f42bca0b53f38b4a4fca3fcc0130ff13b4e2368ed2a083019c82053f188ba4fc29b9c04126e51dce1d187728a7311b429c43a98752503a9b3c61b26cd18be37a862ea5f316ac97c52c988b64b22a40c457014d3c560bb8f149afb186c6be53dd88b64f72a3fc381280550961c19424a5d70c94975463b8de618eaa3ec64f04ed51ee5908aef0f322c8aa3cc4ef265141de02f842320ed51de27781430a6951d60e092c2a8e721eca38c595261151863ae9460a8df0974045546d89ae1542a0fc041283d51ae0ba83df03a151a621185fea8cf344c042546589d2167c298546390f2495a209c4610825518627781490a6d517e0bb84f50282046a9f8c28b0149424602a846d27e2424283bc04120ed51768c892d31f89516e2f2820aa8b30ccc38748fda4ae23f49f2545790f6515623392ce9be700fc02f8df291eb) (ReplayFast.packedGroup 6 0x3622840c0d51c6619746c58fd304de09f422d83e31fc24524741500b849e38cc462c46b0816192406a91f308523f149aa82971b2217dc34188c3118a424c432922f1e1d38ce06a804100b24204a8b8d8a90a3067484991c710a2484a127c24f1c6611d406a900b18563a5a805c4650c924a4443d90931d1a4a6c14b840d2479093e719824f081611d406a91f32c4210a2127c3ff049e38cc2328059252221ec74994ab24d238c2127ce3325c621e4430917f0002093a719ce3301aa3a3c83b8e8c9c67102c719861720163f1414b86b91d2e23062fb846b0c921a0c46188c5212621944608f0ea017521c06a4e33ac3e3a5270ace15036131ae40886609853192c2e892da81ab035460cd4271d31267e01e809c91bf16c49d14897a16e323a12fc57f09563222127c46b2479035602c80d5297e097c01f824f133e020a12fc05901aa52fc60c8fc523220ab40bc904f11be022c2118e8d08d60ffc7e2829701aa4af48d18e5b1d2638c4271956a81ab396c06a961d04be03549668e9684bf097c06a8897007e4b3402c9427012203d49ab9509080a235463582ad0106156406883331c6652ac1698c290c1e0fec36d900a9c6700fc02c8c6b010623540689509055a1014a1380911c6645d401a810927c545d61fd81e122ea107a44bd2cd1ffe3f942328649007e3d04a8481d9052e165444b8272a6af00fc02c842926ad035660c80d525bb1ae474b51df992a42dc5b84fbd9e22222a70cc0830606156260cce8f2c4634ea608c64f272e477a1c9c8652ab9035606a82d71f890356b00825f01aa3a3c23283931d2a304432485d1238e22dc85095f8872703541c98fc4982348f46b8439384be3a3c23296010cba03d472d842905a60e4c2e88c10872748f46c840d58cba097ca138fc523220ab41588c1908464e4c99294bd0c1e0354a4786db0da61b5c1958325096e4b742ad834f09121b04169845302aa1d7c1c98b831dd62b846c18f2f024a2e2260cc25f1f8a396ca1382ad0c26197407a8e1901161b0416984871d2a17446148b37184251242658c189c3346442ac833304be3f1472d9427055a184c32e80f505a63a54614c5d11851321e5e98e949327264c0f289a297f31b643b0425f80b20984b12803f0106097ca5f899fa09e0ab47e2425fac4a4b3474b82612c4a386402c803f0106569c840825f05024b240508123028a461c7e2815f0ab20a5c19286bd0c6a16e47de8465190e44fc23b899f17f221e4a928f8497f32fe45dd81e51841321e6438ede9f7b3f4c7f08eef07fe11aca94425f80b2589412f94ab1f8a00fc7de815727c70b4c0504fbd88b60b4c0524c8788ca3b442ca91df112f527c23b425f80b200fc84082612b4e386404193b11d1e11943249627190e225c9be8e451d1a39fc12f8e30990f3ef49f186bd1ff9225e2d8849f25c621ec44b8f391f7245247ea489787fe1af431a863d25aa3e1477384ab112e321ab13c0d509755896b128d3aabf357e494d56258d7e588c747547d83b251f2b11d60127a958863598e96ac3f1afc74753178fba4c5ab00cd3b187300f472d48999b42471a12fc59504bd225e2558bdb03ca30e212fc4ab02c653942718127112e22643fa88652c020402127c24f04be0164a5f907298bb121c64440ff98ba03faa8bc2611c3200fc02c8083230e1564192827d2a2d587684382d31f89586e0ab859b032538cea8482b100b238cc0c9842901a231ac041550980b24a6ca8480bca9ab0cb442a4c2b8d6609fc8f9842929aa4a6a614cc29177a18746155619a91a0552600c339180155560bc9554abd305ccaf4510d8daa4432875d0eb025604dc71b56178eda2c6a428c1d710a1535612a86b323ee0ac41568059284e024421488d501a20c341928209216219c4334841f2c2e535424984b6ac2f10a40778405064a11443348208ac2b232c340561381a2064ab08c121023605041a4560f8eba567a3adc55b096d1d3e3a7875aa093163c824560d8ec2582e369865a820703fc081800f087a09dab04d3512299581e2d181d0ac0b574c103535184a6092418648eb82c223ac9a8560380be108c20d5601801245fa112c727044a0c32a11c1331d09346e0738e509a33447ca1181d49a2b346c68a85811a311da63b4811aabff1d046cf55fd895632362be876d191957ee22685369c53119471455f9852e403298bc87b262d25f62cd897cabef13c42b755f5884a106aa60c75d08b219ea965c47309c605ac96554b182ca487a9f1d5e51b4253022e0d15d0e1e1bcc10642b3a0c609d2157c2af05650f8e8fb88d52536034415880ef27c60bb41f194b10b8217ac36886f9291a0d3c1ca53af88464eba159c2b3061957ce11c924c9b9709ec0a4914d1b9557c60738597024a57be0d890ef012d18160318604abdb0ce495c800f01fd43ce3c590f2abd71dac2a787930f2a2c5aaf4c1410399579e27d8450abcb1cfca9855e384f652c2af0d5812bbf232caeec881252145461f49150abb711c442055d98e7a54c2aebc15f255957562f88644aba71c044ec55d184ae0104ad355cf8b964532ae6c6d90ebd572e3b6939aab93474c259841eab8f16a42298534ab8b192432f50278092409aae1c467248a497c05855c1826e3af2adfd15d041956f68498272ab7721ec0ce90d2ab731e3c3c58c4eab6f21ec0ce9530ab67))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c5c18e7e86271afc36090b6848b0c4c1224c6188aa115c15f8291232206e41cd4c5f98c2317c2618c62a1db1be487685f09f33006c0118086858707943c68f98803b009400e808680f331940758457052e08b403c821b05ae554435294670586429e1d983bf03a2048c69d90a71cdd519eb1a82bc98cb120c162808b04360b5c77294670c7e1a9416191a3232205e425d8c64a8cf120c1628ee52cca519c18284bb2346599c0455467811655440209466accf086c77282d705755996241808b2cca1aa4a148c64accb3b94241808b2cc70b5c6b94ee587660efc0e942c5a726108c02f841b058a41c4020914b010a021c0748ee5077e0f0424284430ad64ac4b30c6db20a10b16162966127261a3c16982beac5b1e2c3c88c58a66f4cdc62742c5acc2108c02f841b2726110c162966306120c041d983bf07820ee4b1681c70ad61a3c82886db25621afc15f562d8846017c20d845508a6115c221808503a6006c2d685a3024212dc0ad86d50db20be4b165663858a59849c982270846598c0dc808b05ae1a3c1615663acc2114c24f84232726598c04596650b5a59a49f69666acd3089c13086030585599e6098c0b099a2cbab32d0bd0c5a5542b31d393044e413ab03c2d50652553a162d6612726108c02f841b2cc61afc3568227058a183c18483b3077e1b6cb0384b6acc74e4c34782beacc34e4c113842300be106c8d191912c6a05e425b86db209e022c13192b0acbf362402a8d28acbb016415d565b832e42f2aa8c2d72aa1596622e95f88d271a4c1139396acaf15ec23c924b1da546763a8919cacab1a643bb86caa5474ab419b92a2ab530a74ad4565385162fda475c7f520d223aab28c14512ed593ea55818727f6018ca798e0eac9b1bd4388564b830e15aa7abc58f24ae21ec8da819d1ead59269f287e30fc228dc84e9009087a5682b23d4271c45591646a84890ab64c92b21c32b01e11a5e2af8696ac831194967563f828a4efaa8ec161243d3d267a48664a07711c4255903b261504ee174813b0ffa20ea93fc7992a390916173927f048958f6314870b0e261b4c181860eac7718cc857552b8b7654aa069c0d101a602dab1cc78b15d958deaf58b1a8b93194c2e4503181ae0424818551baa361fa2683c4e91a0d58d685983bf016d58ce020820b0646541c6899518ac6304b404b5021809205848108003204d58be24a80d901891fee37a870e88bf1fec411845eab4b00f4ad2528ba516104a39ac44508860edc1d88734ac5b1d7c1ca52698fba02640039268ac57019420e5629a52221ec91e90932c4b00148425623a4be482ab10c14b26b9587e948925f1f214bd6233804925e9587611990aaac2b194422c9294ac1f099c0414acd95ae2b341ad8b18abf304fc19e55dda10a0a7caecd1c30599388643d88790fba41a471055c5a5320004ad255b788ce23d423e5589850e0e526e4cdc924ad55ae01f80a4aabb00fc9f8555988ce23d44505529a0c653ea9c3c23d270d2b4614e8ab895932b24568835b15d9549614e92eeaa2f00e491e550982c20494a3892bb90f64aec43c54bfa97e539e43c943ea8c741a4a3151b38fba46caa5fd06920ca23aa915d22b0fb552f683494b990f24b3aa50c45923ad291e19c80e7148d521e0b184e326a54fee27a93fa97272e7c1ad8b92a8fb16545745437851650da96fc8812311178e2f1917aa0c341848e351e1824a47828fac12929cd094e00692de84930194124825323e947868329589002247828fad1f5016d509e0af8ddca7c712dc9eac6d924c54e8e2f68536a72f170c3075357a10234ea98bca3711024b3a659c58719654b6e0989317013549c63b68869ac2a21a241fc83f103d407622d8147241e13bc00d811b023e0eec80e481d903a3912929d2d5294147de2e891f3a38e28dcaee481d81aa3a3c40e8cb19972013c450887d0f7e32c472d4cb3ab6e11da658c03b10352076722881d04de116c2219035218e3a3c06a91f308d60ffc6628cbf0c92163c23b887b10f24b544309525198232c465994ab094e011c20851f3903a431c74b8e8f103a09bc22d8443206a11ac1ff929110f22184a5c84a71d2247eca748e931c6232ce0a2818723ba4fea40eccb3103a34fa8bac3252ab132f60c380bc903b32cc06a8cbd22ea00e4027881d013145d67248cb3996634ea8a4c7d11146176a659c0d5196632e4235803924e132ce659908180724f5281bc4592c1d36869438da12bb10e4e1c99442996703546594c2b807630aa805c33928f910ce26e8129086538ce0278d7588d6494a615c239206d30661ff84d7118b21bca2148518e7a57121f1c281028a5202156c6fd05f5093e65c80d59832093c06a91f701d20164a538d74849f39147198475049e035415683e30ee3431c74b43e381aa30ac6c942ad81aa010412a824f118a1974719847523ee47cc02c942710a240d4137827d2a2e116c7e280b724320ab4068830d08520c941f182070412055c0ef83fb0ee252ac20f86d520a1214606a8255008247dc6c488d52536156414b83250b2a456c428887a918b093c462824f01aa545c69d4e33849e03547198f3b26aa3582719c24f1c6603548058c2b1fcd402e06a93550d72364a719c6490cba093c06a80591c66402c8a48d8b1fa640d4137827d08b60f8c0ab94ab21023f8a8a4d07726aa) (ReplayFast.packedGroup 6 0x29948ae931aad2713245364f25864a0f8407745798af215d4792554d8396553278bc3252d4a3c5a89ec57b22793b46b498ed11e7a049c77856939f763bac0948f2e9da304d40978ed0a2eb048c8ba93b1255a29ecaa090eb015207cc01a84490ad53c5e091958d076a5a5cb4f89a92d0e419c19282f7221245d436a96831e2e4ab482885431d693c5e09191752d464ec4aa090eb236e59fc02180a3014211040f98e0f006a011c78b568382465a4cb414f1794f639d471b8eab1d6a373475c84e308ce3faa588cf170e0e3c62541c4c9163d29ee221856a8a875a742a18a830a8229ea2a3ce8b1d0e160474145438a86151c588569787665632aa0c3252d2d25be19296a492cf259c4b7496980d255024b3c967099225a2b54c45b04dd5a9e06a8e04ad4b072c077569b83ba082a875d0eb2d3634e2b4ad6951cfd5a8e049808f2d3643ac6c356a188e61924ad755fb888a57eab4ecb1b1612153453e4ae1ad3a2b84744569d8e821cfc7f849a9864a556cb4e419b833626a2b4fc3b72b195a7619280f1064a0b7c9d8941f03ba56341ef80eead3743ac698812f1a815a663c58be6ad2f0bdc36a80c4ad2b04dc74855c1ab82352a5d5c61f18452df65d5861b16f95a4e283850516055a4625f8932ad1f1db464b568d87620d22b45c063016d5a2625e8932ad0f0c941d882f70da20d22b42d68314d21404532568394de2c1c2818b188433087410c5681a55e107ab3fc04325a159f639e8afc94571a4415e4695889a15bc5158695078216843c054d1807a2522925c5890e7a53426cfc73d1b3d3c3e02a924b1e1d539e35a8e88a7d7119c0b09227815a41a4a73509782ca31ba7d9c05901720214043963501a64faa17ac1f705e93de624384288433086401a4d178e561dfa678c091212d339e46a80b700c212ea0f6c03b105220ac40687bf244d01b601d806c83d307b400281e899bb339c7bc8cf119b9339e6738fb30466345a673c2350472339ab3dc5d11fdd480e3279202acf30aa41ce5677880a10bab3acfbf2ce70ce477a4ecf9efa0ce476f4c599d9e3d0261dcc3b06a63162b38c55b23f959be36d86d709f53d268da819d1e9157ce01d95f2abcf0ce47684ed99d120ce476c4c198c9611a460c45c78066078436d86d70b8e579a9a1c6db26853c6e0b281611e353b3eb368f429bc33b3c6f0566d8ba23c82079c06b01e53c7674583391e3959ae36086bf0e2559960b58bfc98f3193c63c524d88be22fa408d24d102241f2449c45f112552fe23394bea89f1d2c3358757289d59762d1817f0316383cb2e966509714c869909612acd300e47e7524ba4964912a43c57f290d226644c915a9e0f013c78356678df643429dbc457276d0ae615c80bcaccb1b642788c610ad559762b4856d09e631823a3c71b0e8e3396672833ea4ff187c0f2927e85eb0c8c17a4edb86723b6a906c323061944563729115241947368e6925f2625422601d908899b33364b16c23319e308f47324cd999e208d466c519d8f2658b2302c459233909361268604a8f3024ca3c54f5833253d27b6c58f1ed9534e11394d2a8570e7ca15517787fe45da474c47311d150ee2cf943a83bf17840ef534988a64d22ac3c1812b0d47c600b920e81b303648f840cb8cba032a6d5c46f1b551cbe226872eacaf1cac22856438d1a159aaeac13f25a1515e9c9803f0c5a4eba81dc16b09c615ec81d543b89d24a7a8eec177027e13d48ee92aca697057c961533788ce595a996c0b9254e41ca979c5a11d0d49be43d9538a42b1f74a2b506d80020014836512180b244848d051c780be41c2475c87b11d621e22f1c03b2695177e11e93268b93177c2f141df83be18242e4511d84664c9a853c47b0fb23c12785c03b26393c1e230926e990f192491091c698f317dc14f8f0a98df11cc90a4c6987aa039c99641af835e1fb2312c68f0c4931960e7964303a1317e39e87451d15304e6058c13097e30325c1d19100b250ea42dc48500f1205e14b9212873b4eac162cf070bee1924235868280f301e416b822d08ae0a5c85382c486273b847d1816b1bdd0b1663280790436413a03cc2c5170601e4020845318ca127c07484830886021c02c8313057e1aa49f6839d077e455425d8c5f15e612f457a439d80ba5972189c0790082120c043801d1706115416290e303c6114c632849f01d6066403582c705a60b64189941f040e1c042f589d90db60d446899323073a317c5ed9337062e0f5c42d88170482085463c8c69098631ba5c1c07909061afcacd86a5057d01e663280eb09060b1422a844300f22e0c64386bb0d4a4bcc387911d20ae575288ec6db0dae4472979c6d50da244769918c610acd321e22a80f5058a438c241807918ca115c14b8d3b223a0c4c643511d9d2a396c8ac8e6e98c31a441e08780970731940748483058a115425d8e97170603d46304c67a5e635c2630ce951d263a346338e5a9707115c69d86a50d7e1aec22b960108aa3a5c24180791f32114c2218b8323223184091811b21db44747484c61813a1f8c4658dc71d263a6c7378e9908e61db44744b838d7e1a9435d8c6517060b1463280e901d61a94241807908aa0efc63181bf0d7e1aec25d845308ae191486d90ed18c20a546384c63844e0c325c1c0eb22ba447c38786d1057e06fc0dc83bf08aa115c95e829118c2)) (q (ReplayFast.packedGroup 6 0x121c31a84289a7304d469c48eb88ce23ac23e532b9fe259ec7c25063879e54b2366c3cd02624fda2eec29d2b52192c002800104e6418c99545d98bb21b342ee56c19f8a086ca2e4b7f86b62dfab5fc44309115af62338948ad77220424054118b565042b5ccb170f322ba2b5bc58109015ad63c387c8a9671a343e4527188c616044a44079891201e47e24c898bee32228c5d0690c922104006908e858b0b148c542298c26438c11490b290d317dc43494b2a1570a74855517f8eba1d543614c97809e45fc23485f724e1316e64a8c970f32316a809c6d90da21ccc8094f0989d23c22b59c32106520832b58c0fb10815abeb55828b109547068e090ccad5b5aac143884aad571d343ac8fcaad4b10f432f4a7994f20b328cac72523294d16183830104d9090e2b093448427084c1648242ad470f3c167450989ae11bc284542189d25082913c467244d49762ba84d724b95a7668893052d2f005cb43c2d321655a1601d9272ad0713d408d51ff855247fa583c255160e0074b02808aac4b192423382a9119200140008a952425582632492428113017c2128088abb339b49e4c23327914e2e9c5806cab4f487c5d6d25f11410996194821b04c92e96278845097332e8c5ce8ba10f222e625d1cba5175a1e545d14ba58f261e745d25569847a4f22305d635032501a6034860b0839556e2fb9529853e3042a80d395210953f6aec93d6a947012464287e7211d516615188b7117e28dc38e8873082a220447482cf0f2a456aa19c58712914bf697e80eea817192c45c539dac4a02629b4c43126494c6e05f96088a4b010c05145158a4a1452916c1bf0ab14796196870ca3870edc46943bf877e54028dcc6eb06c20b9a8d6c6f528b1450627985668def1bdc8a051a5821623ca17cc6f7064e0be21bed2fd00f50d2e1be834a843b08740fc517584c2569a897c15126b90946128805d00b655a2128c085010e0944827449d8a42127243bc64f08d621da891c64908e621da88ac2a9007a2322887c64b0bea119434150dba9fa1f8a853d10f213542560e180b6a0c30194a4e50538b3e05fc8d248cf919e45ba806c661116e42847ae4f7f80920aa494c4bcd979a223c3c787990f363252562cac115861e445624f3b8c92198445b88bf20d2463c847800101313ca6830916e9e4f4f5c84c87ef11f5344e22b93c497630a8c23993ca8e3b119445b8873117e105483482a311d2423c05882cf27be0e8c129854b00a61c749af4b7b88ca41a415188e9211e02c416793df0e2e0e8c129854b00a64d7a588c5bb115722ac44a85da95bf4f5c56ad1c305952b3e18a9114952f1d148dc4a95a0c64bea541c463247929e64149093201925be54c8a970c322a52380c46711ea11ea2afc4630b0211f48918550892b119ca8b449188ce00e4ad44447959e0d4c56f435d853a54a483d433f8b1a164479d42058abe234a0facb1716321e2c58d407ba6d225bc541833f07020e0c192922d07ba436ca05820503ea0d7403d8a7886bb14cc38084a1080e13ac2488535088e47920fac49f067e2a0c5d8896f245a0fac19290db03ea08141ae940b07ba06fc1c0836d070623b453c849516f529e66898086892b01ec7938a79125e2c145818ad501f218d401a84c3162212545804f279e4e2c5c4788ad714fa12fc31a80f9161212545884f27897a13244a18b0d006a58bc24ac495255a41421aec0290042127c1ae45799e5215e47934f61884e03d278bc78b15393b5e1d982d907f134c65e28d3a988b43646228d40975f1cb484a4a83a6d20cfc1bf8baf25d60c945418b7d80822df2677ce45025238c2672d5b71c09311669981291a61310e01f80a0978b3a440998e44975f25bc5d74bb7876a0eccb494baf97620cfc1bf8bae960f09545834bb18dee0cfc1928bb10e1d07b60f682d0976b119c8534bb187d603ba5d7caad156213245544ba989de13ac0624ba7807e2fda5bec24b2d352a0e54180ee93533d844d48d5902663b5a4d4c9a91ec12c1e0208997010d2a0e1ee904e935304a40968d68925b327c6c082391add23b6b41968491cf3af40968d4a90971104225867a908f29eca51856a8f63111c2208218867f0c9478b833f2762092c078435d91e224fc264892c867f442419291ad067e0d74b438add064a26a478b830707e2072cb4384c915ad0d7619f832513523c5c18383f103962df41f98789037e1ec428386e906ba1c6c5d488ed11ce237442382f70e020e9c42584c9176250bc5db484b93520c9478b830707e206fc54043a7874e44ba3d8c32513523c5c18383f103962c64541833fa0ce2c1c19289a91e2e0c1c1f881c50396419c2998b0316fa0c944d48f17060e0fcc3c483f1037e5a1c83385050f622ed462283a701f20d7438d833f109623bc17b86df17511ec65be8505064a26a478b830707e61e241f881bf03965a1c83386e1174e2ebc30f8bc506ba39b411a823d1efe33bc689804105ee5a8c36a870120a61ec48ba4bc5a0ce0c94aad8c42975f1e2428286e1285a236c44e8ad517530d74a194ba7975e2f141d380f906ba1c6c672943296fb4e744d48f17064a0c1c1f881c50396419c5bdd31b14d12de65bc8b7d17512de65d38b790c322dea5d3c61d0c3e2e9ab49c05901794c6eb498a649e4b29bc538878b14d93c5e78b89a920ce3c941fb81cb038a) (q (ReplayFast.packedGroup 6 0x228c454883d0fa24d9c06384af0972281a4c4c501017a1a6c1648dad2602009c05b82bf1231099674d8265128d25fe3cd879d145d25864c48a2f0f3a285a31bc793136626ba24ec49d1b5a258474d449dad5639fa05ec63701790aee37d849c817b02f42808e9b057625fa4eeca350f1e28ba4bfc0bd0a023a6cb71863d130518de31b867712fd26ce3cc87930cee28e2160c3c30581269632089d2934742a4154829f1bdd26467d0829d1c0125861e78e6e8c6f0b2c28043fd85aa3e6c1ea8f2e85ab0f3c1e88f228597190449542bb8c8218fc4e942658f32250a05ec5011b5a3a6c4868329132202f41f983b70c8218fc7f040bd8a0224344c88637078a36b422483fd00621014143838506de047c05e8f771f023b7c132869b1f160a7c327846b059626cc4b096b1104d02f60188501121a264431b836f08920e1408f82871b5a101405e8f9d1dc20764132869b1f520aec1c18dee857711ac3278055055240444d980f912c1099619483b304360b5415d8265234235ca05ec501121a264431b828b06520f146d68027134a0fe416a83b5017a1a6c4d149a58d360f7431b828b078a35cc1c189a3934636548558e0893474f5c14f8ad48c6f18dc4254991921a0ca42808dad13225aac1f949919b5a009c1d983b7076a02f420484050d3619dc88d89a5135e264433f90a893131e643cd8a108a030c1c74a4383804e42ca183cdad0812101430b8501134646e433b89a7060e0e0c30f89f3043e260a1c1d1b90cee140430b8dad08121014183861f070626944c0c68d0c190e0e33786771d3627743c98791130228744c48a0d0706121c9e186c887070ca4019801f0706083caa84a1d8812101430896ab13bf0c0c86149dd88121014514821f131d2606204840513be087c4c043078cde3a6c2048405143a1834308868d2d560c0c1838a2307e61e4c4ee51b9880a185c2048501134646e48e0860d0d3e1a3474d84291fc1470674d8405144a289c30f8797143a27cc9fb8a0ca373268c28086171d3624f420484050c1a1024202821f0d1a262c4c6878b131d268e30b8409080a268c30883030e25444e4c6878f131d28061e783611eee28840f2898c9347140449e49878e463f2a31dc31123711876b038ddf2785140631d8501127618644a14501a85218ec30b8dad0066007c20289a30cee261c30d861d143e27c44689449041a10a430d8a0113e2288422484410d3e121c8898a0b0a5e08d42808f84930f185c00f8027130e18644c196d71315268e31d89a30c3625fa31dc6170ce618ec8e096d893eb18744fa54cd928e250c3cc89248c77185c31d869f25671014b684fe193ea27e43c589fa8c7718ec33786730c2e36b474d8fe10d91444e2028fa90bee3e727f0c9ab134e26643cb8487134136b600f80270d661a8435c8dad0cde4acc88982d71fc2481485994cca22736b433986b30d42470488956e3adc22632b6cd6d91219444e33986b9080a102430696e522254ace35c84050d661024350860d2dc547062048033003e4acc37985ee9b5b101435984090d4218348e08dad0d725b8e202842913e5470635c9113880a444c06a91c1085a2662889d6a712260b4c48c4dad8d721a8422584412dd236b433d827f23825b8a6d6c6b32dd21ae435086771b5a00cc00f8405283e082c21691132dd727c430c89f4add3007c9024dad9346101430c861b2dc6035421689f51b5a260ab53d00105523812a66d6e32d4e5332b71c4052dc65ba42fb8f811fa656946fe56e99fd23824b73d5a51f155b7eb6f8a26adc710146c48d952dc634a2b72c9a7134a18744bf56e3acbe193c15485f71b0d5a9e7f28e651b225694b5356e193021e644c556df944a1e644ef4fe19d36101412a863b05c210b44e9c9d313ea1e644fc433f867e3f842cc8f3cadbb27043ca89c6a64711b42ee48ff880e10144a184cf098623fc9918932adb70a8c324939aadb318744a156d7a16e020cb3b4979807225e2b43c6fd04194706013968692cb1124018896506ca47044f356d58e060beab69c441003e02941c280a2ada310a449556cf845a038404156cd880a10ac49554a3847a528ab65c14b25a15b260f98201006944e61829138abeb017cafa56c790f241a415492e697272e4c5cac35306c22e52b62c09309de52825fcc6d517f1530e24f8498a84718ec959529da4be4a42061c0c326dd34e62c08eb49837306c69c8131026a35023dcc7b923c942d6279936ea1533ea414e8e089e1b11c426b8fea97632ec415180012151361e2358f0c8f4b1c8c37887a50ec1357e3c5871725390e0e1c187bd06420b64aa7471d8e3a54c260dd4c31a652ce659c84cb099e306a4ddc30106060c1485a49b993761e644dc4bf18f321e4c5f847a78f4e0b0269ccd5f284634e46c34d5fa986357aa8cc09300b65462b25c4f52c9510362068098ad870ed41d98e0e8dff1bfc86842d587660b541fc475b81ba1d6ab3dc64b14f13a862948ea0a9af1a2c94d4ea18f7643ea1a5c10b07760d2a17ac38d05e90b6e19482db07e535f60e28ea08bfb0ca416d83f08baf0c841bf83f085cf0c5c2dd821503ca1bb41738833107222a445288191afa17f42eb82130c9211ac40994d70cc556a627485348fcb1f9404d48498ffa212263ad65718e915562aa91c2aa5b0c841bf83f282771bac1b2813aa7ef) (ReplayFast.packedGroup 6 0xb9c482813b005a3a6c2048033003e1014106820f043e176c3cc84a312c25b7c51082dd0c321b2c7d285a907aa3d02251c79d0812101410f85290722128c50682dd0c3218fc7df45db8a020ecc019801f041e08342ec82e7120a00b474d84490bb614a4295839105ba18ce1fe929f0525176e20484050766007c2808033041a087c2f88a25143e16ec4e186ed041e078c2ec802d1d36258451782dd0c761b2c41c8487114a5bac2ed45018bb214042f8c3b3005a00cc00f94292b7e179e20486f30c6617aa1d9c3b305f20ecc2ec850185ce24140168e9b12861e644a38e9b0a520e3c37e90f90c6d0ece2ec82e7120a04ec0168e9b0766179c2f889611d2e1eb451789c313ba1cfc4d385010c863df40f287a52dc5190e202814f02920544b0086432dc207947c08f211dbe35c48e58dea8f5b17c474d87158bb21e644a3464385ba0a422f8ce9b0bb2179c48282e70a5214ac1d9802d0812101c3a786430f3a270c38a81e50be2269c3d2c2dd052a05341fe47158c6e11047be83d106a63c844e6927b20b1190e4ff8a11099a12fc4a993ff140d18fe1e78fa48c6f18dc50d8793142118de3ce8795146917c64c2879d1315179e2ec82e7120a00b474d85e70a521bc42f886370f4a1f144c28795131d18de173861d8812101c3a745f18bce24141738529076617640168e9b0de21024203874f1f961e9439496dd03ca3df41a989cb0f2a27422f3c3b30bce27144fc85f1225626322f8c2e703ca17c431e8e648be311242208617289217c429745e78766176474d879b0bce184418389c08c2317c449545e78bb23a6c3cd9429130a17c44c143b38bb20b9c482802d1d36179c204852907665644251ca0b0f3a287a1d9c409080e128c50587950766288a2f3c5d91d36179c51087990f36287c50589f10be3101431e8f788bcf3a6c01680f5027609922ecc13b12491756321820c85cf3a6c01682e7120a251c01687650722244a280c027016e42cc34893008947102425144afa25627e2251c6f30be1127601683c985ce3a6a1e3c73d1d210ece3a787a487131bd425043178066007c37c968685cf3a4439e8e9685ab110400f80a2827704ec16a813b05ce0fdc224803112264fa41d942d58882007cb6980a5048f0b7c1fb413b85aa00b4220801f02760cb431e8629048e0b7c18b96d301461eb4aa79137278612243634317848e00b409d82df052600cc16a8633003e18fc86a424785aa04ec31e89988277244c16f802d0276091c3b2801f1a220a4a123c2df02760b540168441003e0c5c12381c901460a4a123c2df1d361104019801f048e0edc1f984890c6a5acc147431782760b7c16a802d1d3600cc00f84070d8e0c5c12383b71bbe0fcca96830506560a4c688828f041a179c7e584a30ef62fd218bce970882007c01384052a9a072405193d9128e1cfc7dc8d831d064904675413b833200b474b8e9b06fe0e141b78387062e070c4a18905128e248448e89090e7a0c5407c813a862f00c41c2844906de047c1c384410a6a0f24b6980c685ab00b474d844900620b54b698825078e0fa4365838912260dbc1c3811f2b8e0c5a1e4c97512e21e5c4b54389870a0e240e489a713561e5c4d043c785aa0f1c1c28912878f0b5448996d3089200c41d9c36f023e445c48243838aba279218bc0c712090b5616a82e785be244a170c409080a260216ac02d0d860b54348954f065a0b84149891285c30fdc74d8441003e028c68891370eca091a16ac409080a277c308802d0d860b5422586990f5a0b84b6c893c85c300b416a801f004e112c3618409080a277c3088699076e0fcc19580831d2e3a6c0198fbf1f4a33e439f890d128e58b439190f52d650b562048405043e187417086c2818f43b469d40bd8df61282016c501005a1a6c6d68316805b00b41e4869b05aa36b405e838307660f1c76b40bd9d3602f40638247848e0b9c50d878b142d0b9e3c887971471091e5178a350f1a2842063c027212902f601392652a8d00b6358869b05aa091c06380bd045a3a6c2248441005a19dc33782e7284a264c7c18f8b289e3e14943954b11010f2631e892a862f0afc4d18918860f079472d42e78066007ca2d42d5818e2492123cdad1cdd031e1838dad1d360f1424e80c71f4a09942028dad018e3e741838fa5093a112c22086b11f3e0f24a268d7b248202f4116801f00660f2410681e3018e36b474d82d5093a0c1c7d2869b1f521ac47cf82e71f360c5c32e8247102a457444a85d50bb228821e4c0c71b5a3a6c16a849d10960c1c7d2869b1f521ac47cf82e71f3602f41168449006228041e484af280a17545178a1713664c045ad89cf02420ce477045d59d361e641ab89dd16b62732257ce9b138a1e3c1ab89c716b626f21e4c79b12fe50144e242e7880a3e7423596af2d5a35ec7bb94d10b1a16047d0948b1f450b566d680c7080a3e741838fa51d360b547918f9b05ce5abcb56869b0d6235ec7bb8fa91f3e00f4235859912910b9e74d8dad018e0c1c7d2849d078a099631a863313a5031e280849d1d36031c31b89dd0c7a27e43c789fa818f1dac28080bd1d360f3c24e830704ca18a431980c70f36289c51082e722ba2712063c49d128e140405e849d04ca18cc3148e9b07920b2418b83070cba101c2028989136e28345058c61042a1b9c2dd87150baa)))) (q (q (ReplayFast.packedGroup 6 0x3d7218ed199079e45aa153c04908ce21e443e90690f7e02bc0568c851e0a0a9c15280c90639176614f823329f91686443882c8ad701549f542fd989e31342618c4a848b2374410824505fa4aaa2aac78f0f262c7a1d3d25f212d04f61ad835914dd03e607c813d10920e9a283c01f07820892281c01f11a6595c3c1444987fe135c6c24409846a336a203cd1d046a337a202c06525360a5c887841e863f013c26b8d74857758b47db823d04723dea0f2c0c720e906864d18de682771924a2c8660805b1b84016408193465602019c22d176100b618d870903421dca013c145286d007e0168611004e007c4954027806600b200fc405005a121c214801f004e10ac9ec93ff027500b60408e9b005a1ed4281413b92865a44497408181020794492813b1271079601686f103c9091e1c890fa83cb079449c42458dc6186438441e5810224940168795130e252a09dc79d1285020601687bd027500ce0168407057500c63de8246805b251c0168081003e009c2aa8083010e01ac9ff803300621f043e184490c7a501c5ef86df063e5a244c28a0b1382276c10a861b03ca091218fc081003e009c2aa8083010e00c431e93f5125d09161b08244806300c44a140338102007c0138555010e00b449e8409080a18ac30686a9085100c618f80810aaa00cc018801f004e23c404193ff098624ca18fc081003e009c2aa802d010e10143e3848727ee10a430b862b0a0e24940168789128e1b84a1688e110320c7c040801f004e1554041806b127624f4489856b24fe4ad4482891d03c60e2c9d8456b86c61e24370870911b6227420387af1296357c4978acf10be24722aac02d2d9a1aecb3b892a8a0f020448644498de6007c0138087010618e45ef439f873e1d1a040c405080e00b42aa8081090e169c2d084b5005a1f044a189ef097e127c4f64441860a0c2c1364081805a15542208489010215ac28384488ad715ac85c85db12a217644a745db8bb6176426289fe8bb7281c26589fc8ad715ac2ed8a07099e28222b5c95312aa130c4a844498892101c20284b5059712e406e856a810311042aa8489059602022f3c06b085d176e26384c51421176626084bd12a5155616592b28a0f1eac281c033003e009c01888ff11e1020604096768a03360c3a28d8c89c31134941407980f24d62257c3c11455128e1af8b94893b0354b60444b829e50421ebc40717490f262ce9420878f0ffc43b43b388ba513203ccb8300f10e8e234950487130e447504377865648b21a2c0cf2a810c5e229897c849b0adc12643078de21ee2173c7b30aa9090e249824285c30edc3d440cb88ea032a16ac1bd2c35095e8328d98843f0c14ae44213888a1cba0fdc59d1a0d04e623784e0817b0ec4190836d07e502a62ad8192805b3a6c01681fb024602a405e821304ae3a5c09c83c7147104e601680a91d36084c2ec85e71d2e07ec0918257043e112401884050f1e0e8c4e28a2106220d7c16a8959034e39147469431107620d43fe885905c20f5c07b811b02e604e49918dc685ab00b40548e9b017a084c2ec85e71442087c4e28033003e0ccc25785c1060e444a109c21301521bc40fd812308921104204801f080e00c40518fcb0e9e1ca408f82659cfe38c40958d3a842702a437881fb024600b42258441003e1d943af83450425090674b8e6f1d1e56dc6e340bd843e04ec12080bd13ce02a40fd8123005a3a6c204840704ae2b841cb8a310dea27542838e90848302a43788986817b02a40fd8123005a11242208241235a14dc1e481fb024602a412091ad0882112429b8a031d22140c50b80bd05c1090612081fb024602a424e82578892110420383890a6d09060fd8123043e00c409d844112b227140d3835f1cfe39141cb89e528be255c170421fa2ba02a674d80a90276533205ec4490062047c1c1811a815307ec091802d1d361124018821f017a1bf4120811f130e02a43c9863704ca031c12b852112b61334502426582460b52054c6fd130e07ec091813b005a3a6c220801f13d61e444ed826501520e343b289d90a42253426689d484cb04ec74d86fd130e27ac3c889db006207ec0918449005a090408f8407080a031c88b82570a42167c4a689d5096a13044eb40bd827602f44df8265093e275426684bf129a4ffc4eb4265827607ec091861d1cfe0d644b289c8817b3a6c2038793017a09940fd81230882007c109802d0eca07ec09184490882007c018811f06820dec0548d3128be4a5c4d742e18246110400f821284cb07ec0918e9b08921104298861d1cfe0f441af83551c8a271c4de859f13c9087e0fd813b0812101c4f1821f05c2270c1af826485c307ec09d89e3005a10242038241139a0d54132c74f1cfd095e37e8409080e1d3c4ec42418dfa1ca41bb8760843f00b43b281fb043e0dec4d3421f82461124220801f0062047c109c0a3018d07ee09d802d1d3611242048033003e101c48282e70bb20ecc2f8850103f6084c294852b0c6e1c8c3a78fcb21ea0c5c10782570c65084e019801f134a099410641fb8a0217c41d981e30bb204ec0168e9b0812087c2f586d10df2258425189c3145e2774188863b05c2318441c96df1372206410996e303f6269a109c217080a0b24109824113ea01ac243842c894700b474d821f081217ac37c8714843f14042f883b30bb2) (q (ReplayFast.packedGroup 6 0x1549f580e506ba13d435584750b724f9ca2a435d8d4e3562072c4d908ea01549f5858f05220d7455694550b6216e4072922686bb0d746a844d980aa4fac23a8e651a9e4874a2a8d7710f213d4a9e88d6874b038c42f856b09b20e9226dc745026a3d2226cd1ff1a910e962728d7881cb21e43bb815f09ea2184986856e81c7217c2b584611c8a17ec461858f01ca399469780e3194e035448c8d8081c734bc2c78475009e505c3ec803b10f621e443e8d811e0e424c43087bf103a038a072c85f0ad634a442f856b01ca3914461858f0bf6118406a88dd1af50396722885f0ad6039464c96851a4d039672288c30bf6217c2b580e5074a1a9c49c43a58b1e11841ff8f5708fa21ec1d284d919390e962c7846108fa21ec33e83ff2516136c99340e58b1e11d449582c7103a32a46bc804f282e00ec43d887910fa3c1c84988610f7e038e07280e3082601c410a83a4925724ac49ccc9f2d0a35ba495c58f08c223767ab88dd1a69230e42f856b1b191ceea9e8c0e8bf7217c6c9856b9d2e17ec46184611c8a1cec732856b1dea24ac70289211f4a24147ab8fbe8ad724ac2b58e049257163c23080d51f4a24667ab88dc8e773a5c72285fb1186118448c892b1cb624e439d8f5712751cee0a2890503b2192c39d8fa328aa21ec43c909320d24ae490f83372bad24ee48c8e6d23fe1a9c7e049399c8a246402a93eb1dc2391402a93eb23fe1a9c77c492b9c8a24862c795b69233118448c891d124224ac49c8def120a37dc6e4934e9273135c230893387fe0764325892f9f260a5c7e2492b9242371c492c0d5240e3e8a490c92108c20ffc6f78ddb29d21a9c704492188c20ffc06a80591dc204a426e80b702be3f1414b9210923b37ac06a8f769233163c2308f5708fa21ec72d846107fe1362489c03f00b23f148c3829702be0b34b6781b0921b11f443d890989ae486a482c28111ff051462148f1879a4d6cb6781b691c3381c06a8fa68bf717ec75b8eb90e0239847d091ff0d4e3fca2fdc8c31f0a3fc42308e011f8a0a5c2fd94fa91bb11841ff847d09b221ea46dd6851c89230e6588e448e7711841ff84d7245252c2367c74523251366849819d03b2192c83e90d329f6486c95c923b0b9a174c39d829b09b21b3a45ec81d1b8522ae00288951cad1c6623083ff2436137c849819d08c20ffc9a690d30c96486c94085cd0ba61c647c74895853e484a443c81d1a41217e42f8887259a1acc6c8488790be39143598e652d0a330a42fc85f1d2234ec72288870d36117423a84291096381490e94bf1fee1fdc77a48879c8a221c4558f76910f118492b887790fa1efc72d90891971217e722889510be163c6ca8d711af616f4240485f9c8a217c23092571102439443b8e6f08c2495c43d909327ae3a6243bc03f1eee3e2c9f8888690bf391443b885f11575a1465b485f9c8a118492b887b21261f6442f48779cae3914230887724ad22a62de91ae912b22548d748a5879a2dd2451d4bf1dc1227611180348fb3505c3ec908883430684704489590f6424c7f98fa127ae3e1243bce5b10fa1efc43d909310ed221ea9d8f7c90ef422442fd3d719f921669f88156909700fc7d9447f88fe212639f95ba8f5301543d4483b8c96417241cd09329f520d62bd8948905b1c9427d401f803e5b22410c01f2a31206600f8c74902b007c8ca421d803e087228ac01f0a29036e00f80da844b007c112437d803e0df23ffc01f25f9086600f82188ffb007c67847f7803e47123e8c01f2c651f2e00f96148b93007c2e447c7803e45ea3e2c01f1e651c9600f87248f87007c94a4727803e1c9a3dec01f21151a2600f8688894b007c2524451803e11420fcc01f03f100d600f80348f73192ca7d87f720b91ece2b185028f5f3db47b247ada52221ec3d5c7dd21264e723d4c2a90c9e361a3d2cf5d0fee54c23b9c29d020d1d3e43d88a08e2b0a5c94c44e5a53a482a0b4d5ab20f5041e19c84e302d6469c3f487f521261c5408340538c9e0a8cac290992142424c3f78843104e230c637908f234e139416793df0d0a05a402983cf26bd10ee009843b18d607aa3a3c87b10f2424c834908f00164212397d06910f25152391c8f910f11c6e3a0858d274e4c22007d37f09ba1fe40078f928e2b003c1384709a62e502a37cd21b25b11bce00f937d2432016401f91870172023c863961503260c14069869b2c1d1bb600f918708ba33c4086833c8dbf1ccc1a6464389ae15d4286463f8ff20f9a2fdd49f08f516f643d909327ad0eae32784dd0672117c1e34217809e13a48cd859d205a057c25380ad224a4ada0b6c28117ed033601d804f08c20ffc43d887910fa41a443087bf1bce487c20992b700e2085c1d580cd046e1f2c42287ff116217ec2de886d25aa13740b6463b89d249da31bc357257116ee2dd88ab2501122e450928b10f621e40ce909310c2192c869907d24364a0495b87190dce16ec2454633879e0b4230ec03928650e960ec864b074a53ea26dd21b09b2067490d90d320fa136c3a1952a8c2300ec9c3460da88a42222f8c7d925c1123609b8cd685d71cf42c6918d08f903263a286630fe655ca00ac04908ce00ec9c48bb508f64a64117823710f621e40ce909320d202b406483ab117a076432592b90cc6198438d86e70b9a0bac2008015091a486a2edc2a9152a) (ReplayFast.packedGroup 6 0x118411a935b0c4207a431182d1059a17e4372831505d20e84419883d00ae12b42084409951e08f420447219102439422e823526b61c846fb46119bd637bc3088cac901708d49ad473baa4a3e9a390c33d02461b3a066c879019a41a483d8f768c8b110c3be81810add16fea4192e08b7713cc228448b9f820f9c77c43ab95c23fd21d2c12f07550e8e8b491ae836f03ec1d183a51a75016e12a8879110641a46f28de7052e0b8c1e281b701c23c04012805b00ba265c10385bf2d3e1a621d2c3a508271a9c74a43a58916391432283a508c2505c47a8e6e874b104c2dd80d5074916ee23a86a7085a09f455344138916191423083ff1c8a495c43d85bb0826192c91d92d51c0a3bd49038ff68827118492b867d03c6104c67c45bb89163914230925710f619141ff85bb0c96486c91d92d50e423b847d192071bdd1c8643d819d0b1e434c39e84ff0d9e1c663518e0a8d9f220c6f2888121ca244a2ddc48b1c8a118492b86451eae39142c7867d03c611d42098ceb050a10ac39d441390f6192c0ce907d21a61d0c43c886110f6424c2dd8412891719142458eb70d4e1c0473a448b9fde1914722848b0d9e03546e646cf84ba11847008fa1230e3f1402c90330ab20a5c2ca91af269a22042e590e529c2068c7dd448b8cfa11841ff848b19e91986279865908a1191674a869b1d2d12a634d8e2487470e8c7228dc70952163c74c962322b512a66e384e51d750e8e722866101f60e8c2548d951a86135c2c786450901198607d83a31a8212a672284a90ee20ffca0b88790cc247ec7494661a82e21ec23083ff12123fea322d17710f517968639004895312a472284751fde3fcc40e8fed0b064c4c43d888110f2232c43085e519ea0164819962711bd17967d0846107fe4adc14f921b0a92204a254d0c71fe10e8e07d8d3b1c8a0e8c2548e910bca11d440e80d5198d17962308f5708c2495c43d909307fe3a64a7484e71c62481c0c381452546338a273cceb240e3baa254c3a31c8a12a4a0b887b2126139c93980051d32225473744e788ea17f2254c4611c8a11d42ca927308f23fcc002887b103a424c44a8fa0881f1d14b5286ce87473a54722859508c2103c254845d074611e467d8883240e461c02c8de51dee057c819812923cd12a623090c719f640147f8920724ae4f1477b887927523a22207ce4501ce3a5c035847508560a242f28e91282e21e443e88610f7e104c03a85f5045a191410486af22b90e8e22e8ff081f7038c69d40e581ca038c722947110f241a49058d4881cb038c69180e31a6a11d46a4881d1a6e39142de931881c7038c72280e501f6093c1d1921d28e25a1443c90692a3a33049be8e3887474874731424f895203ec72284e70cba116c23085952d0a11e443c8871081e3a4c1d1824f26f6376a127c45b049e176a207c59508c211e443c886110f65a1433e8cf709561c6420744e781f639142308f870b2a11e443c886110e2510c1d18cdb26fa3b7a254c0fb1c8a12a490e8e92895303ec72284a90b2a139c7028ff72446202a273c4e724461984163869b11c1198627392230d3622aa273c69b1ff112a6732869b1f1103ee72280fb11ae396c22d808f0f86191c29d867d09fa11841ff947110f621e40ce909310da41a4430951d261614e425481d925721c8427388af2502198246bc08f0f963a5a07dce451cb603ecb42824f074b1a9c70240fb9c8a0e9472d968508c2165423c887b110637946e3845b011e1f0c32387cb0bb6424c0ce846107fe338c0ec921b29f6198c95c82970e6e0cdc7848fcd19fe332c1ea80fd01f606ca1d2c3a5011e1f2c72288d7058e236c470c8e119f5235e04787cb2d0a22ae22d85db19f50e96047853b074922a63fa90930205202e22d8cf901aa0cf49be81511015221e19e8cb88fb347c477e43a59cce1f2c73140e581c60e9474c84e51d321f64072485f8b2a22623ecce452d0a32e42ca915b1102220c8728de5007e116c23a8dc7103a0cf402c8e6f024605444788e7e81cb3a64722865d0fb2116c23a80e50bb6336a3ecc475114221ec8498dc324e62074455456b8ad651c22edd56b2a260cf21d2c0e3074a01543ec8ec90bb6399a3ecc0e3074a391474c87d910be4b3465c485f80aa176c7bb88fb24be46ba3ecce451e16396a2b5d25f2a390e9672283a50ad6236c70384750fb2035444347d98fb2401422d828f02a20cf44548ce88fb3116cab58cc48ad7399c1d2ce451cb60e942b582830516236c2ca8cb90fb24df446186af10173e947fb8fbf10163bd22b5c85f0d6e15ac3578cc28ad7391446b803b1f9e15ac7fd48d781da39142ce8475085616540738b54917b229473e83d11cd91f666f788a91c110e961d288bd05060a2c1fb8e4508ea1f6446b85b711ba39f4736859907a22ba246ec8a528f9235e14188c31baa4c6443d909327ae3712461c03f011e485c02c8fc5057a35cc18182210ffe020a3ecc28b05061f6245ec3a508ea22f496688c3103a33f2461d2cd195922f61d288bd174e32e245ec3a50fb2217e22d956a8fb333f467f8ceb19c6076483143a5809e391423a83a51b8e17f640e8e988bf7116c04787c28bc719b4228456b8bb23e8a26ccbb70bf90e96737835d0b321764803435da776178a072c8bd1f15038e722885f0ad6038c2fd88c3074a039490e8d8e81cb))) (q (ReplayFast.packedGroup 6 0x185c32e846108ea02aca5892ef0a720a5c2fa89a30e023e8c38496551cda1114b1f41e980ae07a420788db1d2d103e0f4805704ae11843848e7f028a40d20f4c0570ee2015c04a840b072606dc12b840b1c8a505c43d84750c2e10b423083ff1eae39fc142814503d10e4e12b93fd1b8e085e3808e6e8343135c2ba93a725c103365ad811c80af3a4406680e308c211d402b82c71cb6085c30b81a11c8a163c92b887b10fa1efc8df839301aa207467e86a1185223821c9ccad259a24146048e0709b637da0d0c0cd0342038a02bc0cd01c6118410b8e5b072600fc0d08e4524ae21ec02b840f08263e9c49286ed09ae45dc7d444138b1e00fc74b80270e41103e230858f1851015e2309257110243940718def046a015c9ad8e07004e37da1c9ce5b01c6118430893fd1c8a495c43e87bf237e32e210bc0cd01c6025420581b703434ff46e340cd81c6025420580cd1c8a06dc10b81a11fe211741c984e50826103a272cfa121223fca1c9c095081603340db82171c8a06847f8845d00aa038c3fb91cd1d69068602a928d1d32068402a928d239a038c1c996851d2e11743fb92cd19ed0686230925710f241a402a928d01560684230925710f241a402a91cd01c61cec22e87f720f63e8a1c9c055239a038c733845d0725104e75d8c2b0fa5103e02a91cd251a3e543fb8f96872739a473387f71cc5085e04a840b019a06dc72282171d22228443d819d236a038c2c783931cb617442078cb907cf241473f43938b1e118461489211cad0d9e6148e58842f025420580cd072606da066c0e3019a085c1b383931d22038c450887b033a20ec2308cdb120a1c2472c4367827e46c474b4217842e139474c4217882603367378701019a085c93c8e5a842f1cec07196592a4a338a066c0cd06ce39ec06682171ce90d9e0358367042e23d21b3d06f1f09085e03585f8819b033422e873a819b02ac07195f9019a32fa071ce3107ce085c1b3884f2d52066404a840b01c60e4e9278e5a86cf0f9c22d83670726085c2b5826f0332025420580e3114221ec0ce85fd01aa188e41d8dc28bfb0664205809501c6228443d819d107632d21b3c56b042e0e4c1b383e708b6118465b8dc500b20cf409181511cda165423c887b016e1fd4849815f2bd915ae2b582179c8a085c1f383931b8e4ecc74984e3115e1d3a10bc3e71c8a053468483930cba116c230884f2592344401b8cb90dca3a4c2cf8957042e34ac39b819d2a623a6210bc14d08b6023ca1d8217085720544ab43938856213c411839307ce116c2fe8cc5007e035419e816d1ba6048c3118e888bfb066422d84750bfa374c137881d1cce4b2476491bf1d123abc3ea81270672057c45445fd88c254743f487eb20d21fd43df886510f246fc9d591971cce3b2476593dd042e3a24a9f8ec08857213c96688230726066423a842b0d4217f4655928f1ba9213e1b38e6e90470f9c1c988230816066404a96a901f5208e1c981990816025407d8367218e3e9a215c56b072739141c9836707ce10ac73696211cf510ae964926d1d110e4e722836707ce10ac1c98877276637149368dd287270f9c1b38393109d0f1e41183c688570f9c1b3840b1c8a0d440a68d0908b611d419c842b207621dc4ab90cd15a521de73b926d1d81213e6848cb724da331202bc46108f621e443088810f9a439443d880d00ad0d9e23088f108f62204872887b109e424c0ce887707ce24e471893dd0086391473f83cd26b6049c116907d0672172c95c916306cd24e643b840b012a038c23088f108f621e443088810f9a439443d880d1c8a015c72d44098c2e0b1c2168269081123c63b888f110ee01ac23a840b012a038c30b842d047a0b1c035861722ad24ae1638351079a0fdc5e4491982a20cf2478c8f11232431c71d48f19232332c77b803f10ee102c04a80e31c8a0b1c1f3845b011e594c4958ddb00b20cf437981231dd623c42c188c31de523c62408881110643946f288f09257015484891cd1de61f2c77c4919923221dc1f387711972371c22d833d02a255ac205809501c60b1c230828f0de6396caad8e98923321dc2b58e4490ef0f9c6848877008645e4a928dc690ef118443b847a91eb33148378e668f5317dc3d443e79d22095e48c82571c8a38c426e846124ae23d443d42579c62095c48c83ff08c224ac9bc83e71d2d24ae23083ff1cb63a5cabc892b197200fc9c083e787ce39fa495ce99249e104a48cce3104ae246423a92cd0816185c2168283154d246604a840b036e588474a8e7f074a1a6c74c49138b1e3912484c14b286d1cbe18082f284af095c71888a110f611841ff84dd218e1cba47ac3ff0e5f486c74b42578e5e23d412b846107fe3a5cab88e3084af38c401f846127e24b3c43c8e7f04ae371a47ace6f08c232e4967887d0f7e422472d48dfaa4a39ba391c72325c11cbe397907b1cdd236e22e826e91af00fc22e93f102ae028a457c46107fe486a455d62d1dd1204e2168a8e8fa73ae49668cbe8dcb2eb4983462382c2547419c88a90fd1183687285832d75040e0b08339024e040a2fcc095081606dc0668cb91cde58849fe8e5b1c6239fc84482570fa503360668461195a37bc3068dea819b066465c84e508c2033423d44ff995a493c6f543a387464d6a18ac7091bed07a60ce921b21a613fc5c240578ba2) (q (ReplayFast.packedGroup 6 0x21e4872906910e2154c743880b1f45154e23384d5011e19440b292e70aa60a5c3b5869d0d3222f41fb8bb3022a22720f4c96103d212b46f189091bd525860f48d228fb3002492c41e992861f64b6292a112c225940f487cb12d63bd47328161024a00f404e87db20d24b9c14e89718d423e924b5c4670d42065449e95091dbd07a64a187d912ca258423396c503d2119c7c38edf02ca4c4c09292ba92cb250c9508d4512861f644b096c508ce35c46a981610d4235ec11a895492c312b471f95a5095a34ca4adc03d08c64922111c223083d22862c788a092b322f453049478b2a12040b0829d25d221e2484c595129918ce01f8026874708d41d145a1824e23e4a9144ad895a117401f833d024624246849659259a250c950869d1cb639bc2d08ef11f763fbc7fa8991046a18ccacb88268b433a5473f85a11d35250e14d8e8c895b12b4747493b88c607a2256cdc712861f64b6292a1095a1a8449d948b08ce2564ad28f77128e3b7a49dc6a1291624ea4a3d2e310f241a414e91a69277363c6b88d911af615ec11a893b090112b64a187d90d425b1495084ad128e1f2c2cf9587068e0a3434e8995133a3b3c2c99003127a39f24a3c46712b21a74ad28f7d1dbe251c7c6495983d23e1a256cd711b22360c6a98d7b046a25646c787cb2b0e12b24acc46702d6255614e923492a746247fe47d99a761f647008deb12a3161c4a6d18325251f6669d86a108ce25340718f770fb251524a3c12b128d253e2c39182929b07a47c245a1846a16824a5d0e520f1250e34d8942928f119c2c088f924a112b614683470959250e14d86a11b1237f47ec8f811f3a24f611a90aa9277220487293c69273056c8758900909b118c2338e1084cf0164b1a830501a6099c7e14369867204bc1b4959710992176373885c925b525ca65423b88b2050c11d42198432099a490c287293123fe39290e891eb116427787fc811b413c04648f182a62402470c42d17851bce68486f291bf059488248db825638d2458c18122a91bb62bb8dae8b8f1bb446b803f121211742e387fc915f052c8d848a182ca4dda443c29d27951e8ea4a87a280bb0c2c181805d018a1c9a3d1d66f09f61b542f745a1879e1d042c487070c6616843d1487799b239b214dc69f0535213e54d8a8906b62a2a2e3c09100b23f148c3803f067a0adc0868157234605e42e380350fcb125c06247d58046046238ac707271d1786b16892c85373a3c02bc29b2482015a2dfcbaf0ad9015e65c829b0bc21f542df80572c4a0a663538e98826309548a8405785361f5414c82550082015c23a840b0b7e1f940988715297639fc1328023026e3a449a595a682631f942df829b0bc21f5414c825500ae39146989117026239fc45095a710f6057c325819d1d4e372a38ac7d500aa0a6412a871522a11f5673785bf2ab217822dfc5bf0536118491e80011b8e0164932884e8b7f1f942df812300ae445c6e3829b0bc2118491e88a1000a000443d90930faa061c427d5751d251f56a6f8337257116fe02b8d310bc20a646e38e910faa016493286490b7e3a4a3f2c29b08c21f922f0ce970bc2213c2f0829b08c258a4737484f8d66035474a8f0f1b8d17862f08e970d423a62422d06b013120e62d784da9047519c85945e18bc23a5a3ecc29d1c4117862f08e988fa704dc73f45e18d363a5c3e98e6f2a4a0a6c14c84610bc2391414c87d58faa3a622f0c5e125b639fa2f0ce990ca218442f485e108b2371c65187fc8fa7237c14c804108ea102c3e98e450fb238247d48059114252eca538881045a092c6ec90e520f25a4a3ecc2990fab533c6e347d38536228443d87dd27ca3a423a7cc9b2886350a39dc8cb2a211c8622c94608dcb2aec1648ae28c230a1ca6045cf8e86173c32f45fd8e823a222fcc4c715f516ee26e95628ad711d4362453980364c5227fc6550b75139e24984b489cb536434e8d9689b7164c9fc44ad86722652209c5d1081f21ec0ce907c88130fb48394393907221ea18ac4ed08a10a6614c829b80ae34ea14cce5b007a48fa12bd4392af9094602c963504a107a601e923c81f704dcaff40e5a19e4a4a071d2152525015e02b80e501c6010c0f440e381f6015c0a380e281f7102c04a825701f60a6407180e500ae116c19e847509fe1f6440e8cfd249e3e2a14cc05701c613bc22d95a702be4b1408d425781ca015c071824f9a22006c22d92c9047713bc80f41e984fa4f6c07140e59cde015c071937d00ae038c0a3845b0a4a08ec071809508ea102c0f493fd0812039211dc05701c6051c127845b236e4f7433e84ef011e095c9fe8e4508a2191c4438e7f0476228411e888121ca4d6a11dc05701c6051c22d84610816221c73f8e9711420f34440887901964a2c92390e510c20a6414d904d05a24adc458823b095a211212bc8df1b8d093e02b80e326fa237c02b80e308ea102c0f493fd0812093a0f4c8df1956512c6e141b7827e40d202bc0571d21016e345845080af07a41c992cd1d2e07a41c98057206a02542058257120a04fc72281b708c2035418a846124ae21e443086170b1e010c13e80a5088a40d4091840b2756016c3848fc087270e4c3b88056872707a402b809508160e4c72281b704ae103c23080f700d60ffc7ab8413050a23fa209cdf709ce192c92e8e86881f228443c886120d2) (ReplayFast.packedGroup 6 0x1682405c3f71d7e202c79a8e2d1ede0ce41e78bc09017160c40542719cda39f47748fb708c616040ec833908f221ec84994eb04e1204e3998348901722f48b646cd8d9a11ea18ece5b063a250a374c7590db90c7607b8cb90d3600ec07b86a1063a1ba411c93891b8d1ba601d8dd11cf24bc49c4431d81ee065418e845d0ca2023c4058450863b03dc3748cbf01ee065418e86a10dd21a7434d8ce319fe33dc409962119a9204e66192e11102439411a94d88dd33a440ca831d2c42065418e869d0d3603dc2da869d1eda1a8414582690dd22eea38dc3cf22d90aee4268e111f560aec19fc049110d0c7614d831d01ee33cc14d831d0d4203dc34d82691f3a08cc409431d81ee1a840ca887f11421a6c19f8ceb08ba1fdc04791d709aa33d4671869d0e3608d418e8cfe8e3732bc6688d1f025e1c6a450c0f7032a21fc047845d23ae1a6c21893250ac2235243fc69b067e03dc67580f7086233d434e8d150b5e33fc60787410cee31ca19fc19508ba023c350833f10fe475c26a80f70d3a1a6c13488a10b41228e3cd83571d152286b168cdd047222ac43b8e7d025e1c6c6fa45c78b8e2f2a44ec78b1e3921fe07b869b106b4a6c3479060901741843478e230ac24da219fc69b067e200674a92791b8d0cfe07b86a10d3609a434e8195011e11748eb84f527fa16d41fb86e9067e2f2c45e83fd1e8d1ba6b1682391f490cfe824833f1e8d18361e192968bc344a48eb435395422a8c1a98aa48b8f2f943c78be6832b065474745a188622a3a0f4c7df0f7e32120cac29b032a39740ca8d350d36065407b8cb5032a39940f496c501ee1a8413485a10bc2171c3e5890b2c5a3dda2f0ce6508c611ec43c90690c1a3b749838de88b4300e404887cb15063e1a254c3cf0b0245b20cac1950b421a6c0ca80f709521a846718cad127a33e2254c1e9032a03dc04887cb127633020cac4a90536065469e44a98d36178425481e9032a118cb62803b1a8a08e469496651aa5178607b819509524e7c2f08d7b0d3a365cb5b86cd91024394a7582cc895312a40ca81e901ee1a8413485e112161f2c6bf906f1a5912a60ca81e901221f2c6a1419589521a6c0f486a101ee1b3413481950472242c3e5916f0dd21f74233887b0d3a462471541959002242c11982bb032a3cac487948b051920063e58ff68de71f2c21889268d9b12a436646e9807648f2366c1e901221f2c8b787dd10f61a744a944a988c600ec41a41e981ee07a465a81e91a6a07a414d8e5d03d21a84254869b1cca3ddc306d3851bd5171e7bd93851bd912a635081e90d364a6c14b8e6521fe395a0f4c0f70d9a33d42e386cd03d2012489d86a11f4107a62e386cd0d4212a40f4894d0d3a164c71341e98b8e1b340f4929b052e45647d044a983d2171c36684a90d3a43c2254c60d09511b364a885c68c67159420f460da5360a5c2f8c03d03b245bc4a485f10fc5171e6a085c70d3636422e3c5870b8e07a42d08239273e4a6c14b8d370c17543424045f1886e40ba2e3c6a10b42171c2f8869b1a5d17c62e380490d3a1a6c6c08dbb0b1a0d722e3d2791a45168607b8c9a83d307a414d8e9e83d325440f445538d3a3f7a1cfc049214d099e2f8909a826b016406a80b904ce142a07bce8f026a03542a980f70b4204d41cf8f850c1618342e38f208c1b468c8c88f8702be35c47c28edf08c615d40968931000644b2305d2bd1e423e142e3d1b327ca35c22d0c29b01ee39721cfd2a100b202448c8839f216503de09a80d501ee154e37985c681ef34ec48480f68a17182c05b40f79a7600f407b81350122142c8d187cb1c5a3cf44a796308a1734ec4a181350aa6168428592a100b202448c890b31fde0e7ea508243073d168669d8135007a03545418fa28aa734ec4a1813509ca4a4c3ee887b0a164a849708ff68a1753ac8ac44e581aa39ba256c0d51a6d0e7e97692b1083d07a614d8d3c81ef07a409a88f501aa0a6c07b81871c1e0a5c74692a11d2a0e7c11a915914f20b346c6843711390e7e7d08d7b026600f404b92490fc610dca9b40f783d204d447a80d5095a4a8407b8d911fee256c7f740f791ea03dc32e8553046a139401e92930fc61f843ee86cd21ca426484e887b05a253649898fed0b1e04cc47e8435086e40fc28581d90dd20e7c13b44e591ea154c11a8d8d1b1e4b8444090e509c9154e7d18fa112b635ea256c8f5053636247eb895b1fa907a609a92bd1c8904d67478dc7128607a4047803f259a4a8425681352d8a594c3e585530b423e9477a8fbf1fee3c6c093858311f22004a7745a1811e1f2c01f96532d8a16844a38ef30c1a202a2d0c08f0f9600fcb2996c5259a3e8c73685a11dc1154e2338f211e823c8c79f823511be255209ac1e912864a842568e450aa63fbc2c7813511d63bd209ac58f25424b347d2845d0c661fdc7fb8fbf02ca04d46ce91c910fe50fa2a9c4ad03d239142a986331d221f662c788eb1c61154e256894303d23914328845d011e4ca426a92cd0aa63b4423391af10f6220443c87f521ca41a4450880b02c21f64080480b9dbe202c77548a191463e8244ed16924ad154e0f4845d0fee12b472292cd113a220c6f285531f0a3e1c7be88a11eed154e0f492cd095a250c722845d0ca2023c994803f00be154a44ed43f26263fb22a9c45d0fee16c4a7a84811102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d1486280f7021604749568443294a140c0fb8555088e3a2a08fce8b2b82296a085d34501ee042ca52811f003600bc10783230535042e9a290c50cf207dc8eb8447022a1ecc745821d13c21552033c6a1130e1a7407b898500ce42dc47f810b100e06fcaa683cb06120edc1d8807b070614e408c410b81ee1a7403390b70d422614085815b038e06e417394a5229a04845ad88470aaa2ab44c08a8485cf042c0ad80930cf2475c08986510f7a1a8407b80670d3a26140e381231156254474d82e70f3a1e5c57642e795ae2ba41ab8b188217019c07b86a10d3a261408594a50412453437b8a5b21d6046c08f81c102ee2d6c44395c11261042e03380f70d421a744c281990cba19e408590eb216e24044a386df23ad042e33c80f70d421a744c286510f7a521433c809323ae1a8407b80670d3a26140ba8117022a1ecc085832523a6007a085c0f70d421a744c28067038242dc4c4406781ee042c033867724cd019e08583c501ee1a8434e89850ca20b9c091815b037644dc04989390cf2019c8eb87bd0dee044c4558acd109e26042c68fe50aa63e7c4568d0f0aee34324c0ce7d1d8e08f468a8eb29157151c4554939a94a08248a680bd0241019e35080f70d3a042c173815b012644dc328867923ae1ef408984f7238624e4088940300ce2fd249cc69d13010b9e08580f70d421a744c2898b039e260c49c898d041219e48eb86df05ce20941c1498d8dee0c8405e83f3076e0e0a4c1c98309ea16ba4c5c0f70d421a744c283b503860fcc190832d0412476487e867923ae045c1028989870605dc4c0c89d1dce2b3244ece8b0a8e07d209eca6914be297409e8546870743ac44e410b81ee1a8434e838302b6024c47f810b13025294104914d132e048437b8b5b0aaa39f4218841d0d1e2a9454282c9153d260607b86a10d3a26141c1810b03a6056c3288679130122ae4558e82821703dc34e815b012623fc35089850ca206f4085810d02ee4ca433c82090dee24c44a88989154a1e645594989955e2a1430f8ec692633a2c2a38930870703dc34e838311fe261e049893887071a8407b869d130a07540e689890dee261ca52914d14b643ac08f83831315261e35080f70d3a261433c898721d6024c0bb817523ae234c4c5c5552b823a2a4c4c0f70d421a744c281d5039a08244c390eb02ee16ba4c3c6790d3a24048eb85570b5d26161fb8c1b02ba298452c8a6b120222f44c288ff14de0d8452e86f714da1e6430f8f6e91ff19dc33a88ff041126167368cd3047a3cd24c1c11b023a02f429c49818f7a16ba14dc43100d20a6a0d0ce831d0e06847dd497f803200ac105497d89023a0a49ec49f02b61a7407b8975022252948a6812116b6211c77388eb127a3b1a088c0930ca219e400f8111265125d604981df0ca20824382867912e344a4994496bac5e00d24b2cba1173e1e2c5ce49619d063a2c2c988aa8b1b163469c495b823a047c0c195070a7125565c98b8b17220d5c5c6495195ba2c7c1ab8aea8aab51ec2aa963915d5253e0e6856f017a23d436e454d96422a042a68b0c929b2a6c78b8a98913b29645358a5f14da29bc538861f1139251e52f8a6d14de50ac530493d97762eac6104931984a308c3cc8c0491fb223cb4c8be28ddb017c34690ad083d0f0e1e185028adf12c4278841f0d1a15ba318cee50d3a03dc0ef86510dda377c0dd8699108e18c42a18ee7159a3a1a376c1d3234a0f0c37648f589e654ba455c48110f61f7404d8d82840b1a34102841e8c671a3431946ed888e22aa18ece8b063a1bb215cc185057123ae62d919d19261e3c62b48e18e0a44a2455c8871d15228694d80b90d1e524a443d5eb28f51f9e3f38e8290ff21fc443835b18a62d342608c54910f2cfc61984c1186921fe61e8b43098230fa426c84d1876311a426c84d06c20d6c620484d985e0d5c61b480b9d0e3a2c2c096368fcf3a1c745858115e9111e564844706ae0d8456347af861a1dce21880688ddb297409e8a5e863b1bb418e8db48ddb04dc0958f188c0b2e4c5c78b8d172250ac5c545539b4e1bb46d444a997122dfc5c043598e4638ba18ec12f1ab90aee1e28bfa8537523c138d1d3083507b682487ae832b0a740248471190a1f9c05740f79d1e1a6c14d81ed1cba07b40ca80f7053609c43508269085a33cc1458e9504722ee2138c1ed01ee0a6c65d829b032a0c740f686a1011e1f2c01d827106b212a411c82bb109a3eac77196651be112a67e490191e06384c3b98fac86b30a6c0f68195011e0c743e5827100761a8427781471d4608e41ac82bb85760a6c7dc84a90aa50d667d58df126c2321472287bf0c0a21f4b5b8e7c84e303dc14d8195063a07b4350826908ba23d43fe86df06b208e440582711f71202e18e88f503da0a6c7764359832a11743fe831d11ea1b7c07b829b03da1a841348fc91e063eb419c823311c109c619c88e083db1a6c72d80f71972065418e912f04e207b411c8195011e194418e94790d421f2c1ac880b0d3a41bc70184a91c15202e8378df686b308e401d8def0626119c5fe41ed832a0c741388971046603dc35082690ca251e4047845d23ae1f2c36f869d1016053443f843104662ddc5e1835906aa07b243fd06f1bf509c607b86a104d209c411c85a084e31a740ca808f0ca20c74a3c80f70d4209a43e582710466) (ReplayFast.packedGroup 6 0xc340bd9041005e030410786dd039a1d341a941a185e21d64382410fa6622cd2067c0670ce2033c14d80f6819f033c07b8067050e1a742da8aad0342043a0c4c1891c063cfc0b08ef28313237c6f181631bb5045636c90bb17e9033e07b80190bd219c403382870d3a0c7438681f1019e0f7408a865100f60b9ca83932902f600a4820411587ba0dca067c0f7050e4f840ef85e90082033c0df81150cde194402f82e7265200a40ff828707360e540e381bd208215bc0c44115850e1a7432882e7265200a40158207093e47a49b7874d11ea1dec1ba897b022a25720dfc0f7050e4f840ef85e90082033c32881bf03fe092c337830f05ce0e549b788b114624504259830c837f0a1c34e865105ce4ca40158207093e19bc18781bf26de045447a837512cd0dce020805f050e01ec041431da15e0bde12c82ed07ca03ac19a421d89660304a614189a6de0d0ca83411f89664ce203dc0e900f64dcc827401981ee019c14381df0ca207c4350818905ee1a74138811f0cf61d643a6821d031e006210ec6dd096213c44b4932904da25fa00cc65101ee0a1c33d874d0eb21fdc0ef82ed0dba4aa4278856f265200642ae9118823f1a740c4831d0b7203dc0ef8067050e0bdc35081f10312047c33a869d0ca210c4034826d043a08244cb84b30ab60bc4078894f0dba0d4e1ba88f4823f0a1c258896904da047a18ec0f700ce0a1c17b86a106062484864869d04e2127c0fe42f783e219c407b8431124e0b9c8eb418983e203dc033828703be19440c482f70cf61d643a686dd061f12c427885692652159c010863285370a1c14d42f783e2062407b8067050e03dc14dc65105360b9e27890b48537243c99441898d4207c403380f7088619c434e829b0312063c1fc83b522a9063e194892083130a6c33880f700ce11740f88443050e19d40c782e722aa06241dd81550731063e182830105da4aa4a4e868f0d1a4a6c53d948d031d0a6e033867103e2110c33a88b105ce0f9414d42e7a3a60b9c2b486330acd0b9e25987ae8537066407b828706a21974187892105da42f4954863308622bfc57e8af710ba2b8a138c8d1217e082210ec645086209c20f8c69d0b5e03dc03382870d3a087200cc65101ee0a1c33d869d26520064015808f041e04541c7890083db153caf596370f3a2c820dfc0190056508c4b941a1837e068475641bf8b323db42c08f5e834315dc755411f8886453428f849882374d14220826d20b6086c34c411591ce38f2089c5790b063ec2088c3e91259019e07b90c700cd043e0f68eb280cf03dc03385e903be19c4067815b21d6019c3398a5a8217247c48d835b1289033e04985e0819b0fcc0e640bd816e58d4450406780ce017c07b80410d3a1a8432e898702261bdc085910705ee1b5438180cf017a05740ad8199019a07c401a88210fa2043c0848111022a071489b884717e904562aa8e8b12a22a94559942b15450446346877d2aa5033607b806700821a8434e8113130e033c05e815d00be042c88386f7010607140dc81c7127902f6088811503e2017c0859107294a1bdc4c387d1019a068405e83b50239033637680cc8223017c0859107294a2df40208083229a044408ad0eb14b504463b485590235033e07b805f02160104328867903ee07cc00f91d701060df41a280cf022a04443de948501dd044e03380f70d3a1a843288113041242fc08f815d02b6127c0df86750f7a16bc10ecee7155906fe07b8041041e00bc104825900be194433d8705037e08140e283f30e6a44dcb468631010908162aa829a837f077c3768b5b2b59047e07b8041041e00bc1048259130e19440df86750e4a04f481c811f2c0e0fcc1b98699076a04648758a63082e4c7a08fc11f040a1fdc17342058b5e3b9cb1b41bf81ee0104107802f16fa0824328867b294a03dc12c81bf07ee377c1f987352d1a1da48758f25063906fe07b81a10dda2d6c08c835321d62582089c98700ce017c07b869d03be19e433b91d7022605740ad94a72252127c389870482271a7403389870cf204f48eb867700be03dc0ef811303f2125c85f81a105b60c2424f88e1018906862aa81be827b017c34684a5083d044e33b867901ee019c020805f0d3a077c041820d0056127c85b91d712ea1c1487586df07062ebc2d7813c8217010412c83250105019e34e810b0d42261c33a872521d2475c33b873700ce431432882050246056c08987bd06a60682102c6a100ce4d144c3810b0cea475c34e867701ee1c9487492a9040a42fc862811f043a0b9e8758a6114da1e4c538421d8d3a1a8403390c5021619dc4c386750e4a43a408f934523ae03dc95482050ec61b5485f86510f7a087417381cd219241444b442e7983616d45cc421d822e0d4c74185af101507f65208ab1099a2aa2085c6a10d3a019c85f90c5130e03dc328810b02b608740898b5b021e4ca42aa867905360c8c0fe87b104d90a6e7458aa52b622aca10ec10b02b60574350869d00ce42fc9a290c50882261c07b821d294a0a6c090801b005e083c3b9920c8537048c0de810902ee0a6c223832303e207f48e9803485373a2c2a396b903410876328867903ee1ef422385030aaa3a2a085c6a10d3a019c85f90c5130e03dc32e81bf0aaa2d6c08590eb12b2251a0dfce8b2b82047c5308a6f03ee0d8452e410ba17e)) (q (ReplayFast.packedGroup 6 0x427c07d40b388e605ac965889f016507fe02482a925f5043e59c810e823b050408e41f190260d1c049845083bf12e442a41cd81aa51720dfc13f049d0686b168406833711ac434418fa15e09c2016c793005900c61c38030823f118cac9411b80822c1a085c0192ca903de3c48ae081bf192c20640cf86165322060c473240501ee99e965c80cf071c045402987aa3912010c059016e58d40488041060a034c06d81ef1f85006600c8942803f309c602878f1849006634d8019003e1f2c07b80210e961d5c01484e908b2077c32886dd23d2148418740218d3a006400f87cb01ee1a8401089450182503c491893f0f32019c45e8f4680cf0a1c4874021803203dc00f802100be5b14a53869d2b0e522c35083f300cd007e01080f70082006422c81df0ca2007c03d87570eba2e1c015866f0cee43dc107407b803e1a8403d869d018303dc00c81df0ca203041fb407b8d3a03dc010804100be0064684801f0d425b1422c8651019e5284014807b21ce529c41283f306120edc1da80df2a9a44dc04193a3021607dc0df410b833626b47438e8b0a9a1e2c4a240df80be529c1f983b7104a439c29a852f113a51fc085407b808211641438611029e0f7429b853500f6070c04186ff01be541a067c01f0d42008402f80f70082006422c81df0ca213b42758ca326de184433d8825019e553428992f70105033e07b80190042007c02f84ed09d64dbc41286a10ca21844a5383f3061212dc1da954f2386533c2a18ffd158a07d40c78593053a387200fc021019e03dc00f802b023e01043378677041e082c1919106819f1a7400f844f011e047c07b801908b21944067811b0cf606840fb81cd1d16248c4a283611235073607b940f011e0064b62897b16b606fe08581f0834303dc00c84590042047c00f808f089e033c08d802b00be0104106808317aa419c29b413da81a14ba067c6a1019e006208dc01f023e19cc07b85e90e1600ac010805f00325b1408d81ff027a2fec4b18e8a827b4164102411ba94e01048c0401f823e03dc00c96c508b2077c3288b87265213b42758ca326de1a741d986df003e16dc08d81f102a609944aa401f81ee008400c84590ca2077c5c393290d3a04f4651811f0d425b140cc845909da017c275936f0cf61b7c1d9865d034207c40df8703003e0d14b1781cd1d66080c240887b0fba352c04d812b1df507360e6857110a907364758517039a0f3c1328964839b39cc240887b0fba07346bd41bf8e0a146c2898605109a06fc71e812b1a9506fe2c988db0afa36a20d0c4ed09d64dbc36f83b311a21c4ca2490b7060a12dc0df8e8b10fe3acc0d082038af63ff20dfc4eb0e260c1425b90b7289223440df81f1079e21fa0f8c54712fa21ec3ee8d83039b099404d41bf89d61c4c18284b7216e51244688e6d10fe063c0d0c84d0a2e2554251835506c630c20c7c57d0b263eba08fc0f70032077c32880c1850e18442f480c080430064379802080cf1f2ca45859f2b0e24d41a3891f1246251434e88a280431a7407b80190042019c32886a107ee18442f4828703be0306651890f2941019e34e86a100420064b62845901ee077c328806701822e1c0488e17219a241c491891f117a375c7168de102d63b52060c0f700325b1403386a10042077c32880c10766033c65186df0b6e10c43f3844702371c0c32640bd80ca02f2067d6c508b252843fe8e171246241c45e8e2d1a4a378409588f0818303dcb62845903be17a465194a10ffa385c4838945124622f46f083611236080c4874067803203dc0ef86510c2217a403340218032030434e811b01ee1a843288611218a033c36a843103420fcc18484b70836005c010802523b20df43818af115e6130452540cf8182194400c80f70d42184434e811b218a033c0ef8ca321ee43f4a50411b81ee030406780192d8a1944308869d0332046c3ab90cd031d046e08d83010032030434e871301ee1a849a280cf0ca218440cc96c50cba047c368834d086206fa08fc0f700325b140ef8ca3031e528482c940112f624544858923059239f208dc0f70182033c00c96c50ca2184422c86a10d3a06640ef81cd03ee110485f811f089e13ac65188d3170e12dc382811b0862144c992965a823f5b141a3865d023d073607b80c1019e0064b6286510c220d1c34e81990cba063c3ab843103421c4c0dfcad315c62bf4a158afa83431b5418282ef096e476420d418f81ee00640ef865d19461c2c08fd4a1127e247c491942b0cee2512067c0f70032194422c81df0cf6243c5c340c181ee17a400c81df00cf328c2188019124e528200cc0f703be019c14380190082017c067869d018207c42dc811f031e068412a83f9076e0ed40df88470ade1ba20d0c2870ca208248a6910906da127ca5288f523d210fa08fc0f70d3a16e40ef811f0efa06fc0d086dd09624f3a0d0c28705e21d641ca83bb108d047e07b869d0b72047c12c828716fa077c18684b3043e06843ac874d0dba13c410e41a1a94a590a08fc0f700820a1c02f81df12420824178808301de156425985bf023d030607b80190082019c14380cf16fa1a7402f81df0ca21a840f8849f04e20bdc0d081cd209e0c34060817b208200bc10791090702253a0e6c77d030206fc36e84b12bed06fe328874d068623d2060c041050e2df40ef8651209e) (q (ReplayFast.packedGroup 6 0x1740838057063a0f846c44107801e34246c58dff0b6a37fc0078d091b16017400c92a10c0a3a5a02ec00f1a12039431985ab00ba083c69482151b2a1b14151845902fa1d4415f8d8328ee354c08383391b1e13a49f9834717e626c42f14215801e3424346420f80ba003c31985ab01ca083c362845902fa1d444d194772b8a37dc6ed812b2b2e3d6a107c05d0032178474b405d801e34246c58dff0b6a083c6ff800f1a12362c31985ab00323a5c10a814f25f20fac3aa805d03a217742388fe3079218ec3bb8445082e1f2408586f52826359a10ac0191d2e003c6848d8b0c663a0c13885dd0fc611c46418fe31e2a3bba107c20f1bfe3f4c2368fe50ab23fa439d87ee841f37fc7e9846d001e34246c580190bba3a5a103c4630ab905f622c8751050e112c27684eb26de5292072c00f01ca05d66848d3a81cb03940078d09040e4a6c0be88d5052e05d495e88f3051a2a8c76791592ce9081e0728e8f081a083c6f582071c11083e072800f1d1e10344d18467042a0d1435784971c423e2c803847d041e16047e0948b1ff50d1624b8f8b22b2400210ac0e5001e3424747840d0d8a3a5c14886c7068a0852206c01925423a5c32583231c0a490c6f5439b891e14ba1a2c5ab084a053c97c83eb0eaa57d49c8848f18060e6c31486010e0628c43e440e5801e34241a280e523463a3c02b8f8112763f5a072c0e500ae0f866fe84670bba125c74b83c780323f72072cdff1fa603947c141758c661d541f592f9029e16ac8d181d501d64fd497591a102ea1f221a2c3831b150c8617d940505e60c8436896b4842b1e242128d092c020264b5e821509d24fccafa9391096618a43168607061a0f84827833505f61c0c59c42158fb641a43f188cb146e119c128918b2a6223a4637854b042909462bd8ffa839b022c7cc947480bb017c20d9391226252ca007c685001e468c9fe805d1de23fb427181cd1f0a0ed49bc94cf1faa0f1c7dd41cd8d0a003c02e803f1d1e073400c845d067a15e434e41cd9d1e003c8d1805d1fda118c34293fd1de2138c22f8ff080bb1a1400793fd00b200fc047805d218e4de4a5391a10d8a4f64acd825d01d23f1431a81cd2c6a1c9a0e6c3450a710176342800f27fa468c01f8e8f00ba006422e93f126d60cf42bc856f0383015c7ee405d8d0a003c9fe91a300b200fc0478e8f1d2e1b2436286c726d60b9c9ec8fc50d960facb1a9191039a09440e0805d0c7a1b643c387c90e6e32cc17391a31fba10347fd46cba6d63a341ff856f09151b268d18059007e023c95380b9230e3f140bc868f224255bc214841f13d212dc029c0350db60782007ce8f0d0a1b2400c9659007e4fc40298dcd1d1e1a1436480192cb200fc9f8800e80a70afc23389a3122e003c7f98fbb00a63bc2364cdc71d2e1c0474746858d0a1a841da929b02fa0a5c69d8e9522b2396a350c3b71d1d1a7602b8e9e8d3717d4a6e46858d0a34ea346c0190e02364a342cdc70d0a125c74c46859b8e006474b83231d1d1a0e02880988af315e494d464d8f764ed2322c96913d23d62102c76d040918ce36580190d9101463f180510fb518c6151839c887b42dc8ae90bf215e4c42064c0c90fe610f49d384768b7737dc2dd8dda8c2330a47c24605a6463f4a2f4c7011a5117861918dc689e337f423384f08b7f161c12043dd87ca0f7418645b988364e644b545b5892e3fa20c9c74507fe137491d884110c6222c0c94141828207422accfe90ab23f4a2ccc2a30fd21fbc0ce90e52a620d8c167458d87fe0a6a2bcc05f057e235496981b90436020a007d4ad1d3238c473f864f053e003a2b7c56f1d0e135c7408e5907fe55b22b7ce8d074a38c20bec059084a05f22aec4671c51125e15184730c9e1eac46487e9092d15667cf88fb1bfd154e43587f125c9153e915809a8a9b015c7384547a23a3b7a29bd11d1f01004e325846325c621ec37c9093002609da290c3cd03460a5c711815f0fad0d561aa887a8a3f4a6c14b967a8a273e046fe93c91fb9143e77694f11fb9014687288cb20d20142278c5dd1bf9129699a87db1905022612e8088894711a446244999a1234fa24bc001211d0f1e7f983c72b09117e325849707fe3f54173845f0f723fba24bc1d9125d117e14b929b1321113eadb8dfc88833d1488e8f8a881b135c23183ff2aed101e19b82e502960e5a1e5c2e7254238221ddc7e9000e21b21dbc0571d190a6e14d88fa876b555446a43af875e462a1d9c06525a655ecaa98f5887631bac41b43af91d2152c637438380ae34f21c0d1fd19cd05d683f8396823b05d41a0811c86fb2edc6be437588be21aa1b9c0491e190db623885dc86c30d4c7fb4355801656f21a9c5d11f0d0d0e8c1916e8647119c2ee431d884a471a187c297046659ea17fc8b91d0d0bde3808e0285932204164887885e31654adb42ef85465602173c03f084a229a164c71d21ca232c5bd42158fc6232c87287db1c062dec7fd40518c920a8c2398f3b1762423c47488fb18de4f7c341821526ce01441d782fe832716ec8ea850e8043461cab5921926fa00840c94271a13243943258271053a563c70d429b8fe2448a138c64b21a60a74a909152849f345c3bf872d08a1087600c8e98840b0a7c102420fa5264294b5142058c9e08149eb4207a5261f8c84c93d6840b4e543424203a526) (ReplayFast.packedGroup 6 0x1e0415e82270d5e4182146c4631f4509e62648a5284270ac495241fb88b605344ab943b011e205410981fa8447019446a850b01ba088c06d421388b6023c3e18657029a50ec2cf895704262054258863a802b00547374167829e519200ac015197103f619b922481430aa4324846725224a6443d88790016424c834825304f203f40584015876e0d1c0b3828d068e0284748845b273e09bc6e380151cb50e4ea8d80ae86fb1b7caa19328868f0edc146834701423a441be929b01da0b4c72280e714810df694d82d326090d1e6e38f7f1d310d0601d8e60851b0edc1a0939f068234ec01c834701321f7443d918905190d1e24a8d3a868b019404885c90962189c9924341a6ae3a6219dd10109010bae0738d328557577c20242a7a0fe50d43a98398854b0ee4088429989ae118c032847511aa4ee40af843101c6180c9d640a1814239ba138d57b083d095e0738e4084930a5ca93423f8e8a199a11bc64f2229085632482a903b23e4c006901083ff527c7ae41f18e62085208ed2e1110221e44658871080a129c071411186921cc40f840e388c615d4a3640bf84f613d408e931b28bd028665c80bf01c6028408881ff08ca08dc3b8823f1cfe396c26e864f201642643fc8842847f4ff47184237822207fc9fe846504920baa0ffd3fd115e4e0414093790296005c74b864f21660a5c0ff8e5b29f642648508881116e198c282915a83ff193c859829724ca119411b84dd1cb607640ff42379dbe3bcc0ec84d703ff257c7c940a1817e038c05081ff08ea20746778e311d1a193c23288d502be3c44a5c41ff9c8a02fc6e381ff08ca518a050c0a1046e11d440e8e970506481400b94ab047e11943278e8d03b24a6c14b8e9309ae24447c9423fa18e396a11bc4651b8e52f40ff40a182220284722846524ae21ec0ce940b1cfd05bea058f7c8143192423282812ca2051481a80a1002e42cc14b8e5b02de3cfc488925282df0e4c92b41119efe371a05fccb91d321a9c05f80e30222200205fc0bf1d32059e23a8298817f038c088816f046e3a640b38e5b1b8e02fc23387091cfd02fe13e8dc7028a39143258d4d24b621ec0af819d0d565a0c9568e9b017e0d0439e93512b9e197a0b3cdc702ce08fc30b84671c5a192ca2a887b054e001c91d416782ce08fe9308e3082cf01242338e2d1e82192c63e82a508f621ec43c819d247641a42e7800708061004056938902ce08fc19d8cef1e2505be23a8271022205ba105cfb90c7e3bb20b7c25702de082c23382ab05d71c2477542ab88ce092631f8e7e82df13f46f58ddb26f209bc26e864b1bee092456d833902de224c6764237846e11d4138c2710533006474b42718bca3e2a11bc111046e3a4c6e38049239a3912133d5e71e5d08de088823704af06dc72d4237841608dc7758edf1bb63bcc3a2827d206a135c32589110246576c4458642849318fc6fb4237846e118c31f8e591bee40d40918722846f3a1c70184670c7d082e9bc8e5a822332e4088805708ea0d147ee820b24aa1a9c7ec420b9fba00649d04111846e015c0888e4504ae0a648638057274209f4021847504163f7475786ab1a9a061c7ef887b1dda46d4219420ba73e4a6c124906107f642c41054257a06a431c02b93a10532015c23a82571fae10b4325892924a5095e9cf88d51e8a4dac0af864b0e1247d47e081451df108de23a93fd046e0ffc23082571f163b7c00c923909ba3e24abb8f8684af4ff4863937904fa48dc2459004846f04449fe90c726f209f49d092371fba3f0477c933d26d618fa071c0e31a7508be01c8deb263a3c82088cf8b273e3e02071c111045e336c11b8cad01c6336a11bc03d00ae33cc11b8cfd08ca095c9248cd484af4d0446a8ccb02be04b4b18864f2b6908de02b8270845f08dc117811108ea095c00c8e091f160e7c359900084af45bc3ee887b04ae45bc3ee887b05d6099c9678467051b1aac7054267a2de1f7443d94551c1108be088822f046f119430e422f88ea099c11b80191f1649d43f091c90fbe1efc099858f015600e4706881b199a08bc2f8423784ce49d43f091c90fc64264099858f00ae0d1c15a82372c8e3f6a11bc2670156015c1468f8124ea1f848e487df0f7e1f8c84c8133007253ec706881b199a08be11b822f00960aaa146c2b504ce49d43f091c902660a321a3c58f00ae3f747c59005284e5514711426788ea08741338f211e8a3d0c94987dd10f60bac3558f4684cf015c74c8efd273e48e435380471f023f5c1338fd884af515470341119a76044412b8cb90fa63bfc3ee887b28aa371a12bc1111972095c23287d325ad095e65c82570fa6015c93a87e123923a6415a8e8d051b163cb23425780ae3a6412b8271a73e33ca12bc7d300ae3bfc3ee887b25c24e7c72292391fad044669d8111197249d43ee887b1a99044669d811104e23914146805704f63a5c746864b267a244412b8e9284e3015c1388e8d068b4e7c74c428d9d2e58946e342719b8e125465c411189fa083c0888d3104e104460888dc71efe32e2138ccd527a63bfa088c3e904f602441db94c506020bb4af186710cde19a4ac48111042b1ccc228420f88ea08720bec05909b20df4041410ba40e235a083c2970bea042a072c5990135003e0078e6e80bb0104a838082801f039400783b50d41003e072800f1a12)))) (q (q (ReplayFast.packedGroup 6 0x13a422d94d708a1076e99e801500ae0d1c0ed8f4508ca0cfe07c929083b716548d7887b1102220c0ce909321ca232c6f28015068e015c29081db1f81093600a83b7267a084430b833f04ea0194a9a84a7049a0c3e119830e849b4cf404784e908b611441a38f210b2a46bc073887b110221f4441819d21ca21d46f290d309a2093439b849b02a257ea19fd33d045d0c3e9938e44849b4cf400a8f210a423df2117c01500ae0d1c2ec829f1e4246bc99395e1045e47ca108c015068e1c04108423188ea16fa108c21104620d1c700864b2a7221ec0ce90090e3108c612681e30422185c00a82c7134631f470082311c110936108824d05760054119803b27120054119803b068e380432581d90b0e54e48b6887b078a067440690931172434c0f392b91bee1cdc20342bb802a0d1c3808dea849b084410fc0151cb608cc19f821e848b103400a421fa64e378a108c3b7002a019499e82bb0c06238ca76821f048a0934108830d061e0eb47dd90dd1e7a12041e3c881110643946f28520875b0d1ca9c887b033a192ca0590090d463a2a187c63529c109161db82bb267a396c00a823300760d1c1db80652a6a12c447194ed0c0619f4b3d8811052e388c65e875b0aca1a6432c86410c7a0d3c89f8be3178e45b45f08be70e3e1e4c12283ac85770edc99e8617002a015c1a382bb03c63a64232830f21ba03e4240430f88ca078c30b801500ae0d1cb2080f990f622040ce9093119603e215dd33d00ca005413a82bb04660f1cb20830f1102252c65e43c7a64e3cf2187d64110f200541198347227e4c9c1ae8e2d09ba094a15dc2311f0909d6220801484e7005402b8dfd1fba144c00a8f910fde232c3f49093033a119c02b834703c603e2118c015053e0d1c23280572a7247cca8795e1045f21ec118822f033a1b9c86940cb802a015c7dc83cd068e0a7c06541db88ca03e683e90d30dce225407c94dc823f119402b834703c6047c9fe93790415047e489964110f622040ce90931196119402b8347002a4d3414f90d3242653743a180f983b608ba03bd0a323b101c623a95988027005402b834700ee078c0098d8900e203e42784071a2de1f8c4658a370072015c30b8fd7061e118c7ee86491e5201c4a9882a10dce08bc08f8681080610043b7914881f3015c0098d8921023f748b787dd10f603e48d78e4481f345bc3ee887b00ae54e48c48fd52ace3f7a009c015068e004c2f48013210245bc3ee887b248a38248c4871880e33ca48b787e3146e54c437388cb21ca015cac082cd00b708c41174013868e016c0098d61253646bc14b887b10fa192c84987bf04e60014a28401380ca4d5c02d8d952a6a129c3018015068e066413a8d8f0d4627a423192e30af6365c43d888110f221f40ce90e511121efc1248d830c964d3486990090dce1ce46c6955f029e354c27194b70abe004c003800d080203e4038952b12d909d602d93571b2a0194a9a8603002a01dc1a3929b09661a8c14b91f91b2e46242c9864b10f622040ce909321ca2224869900904ea0b3c12487371b1a0cdc1e28d83029e0bb41cb405ba6ae00541a3916f0fc6439415d929b052e0b3c21688d525360194048916f0fba21ec9b6933f2a6a158402d42bba2de1f7443d82bb2a2e118c9b586a312a50aee9ab8347002a4a6c8b787e321ca0a5c167817f0fba21ec03280910cba0b1ca8b848126da463439b879b0576117c35188e50b0e3fd215dc57102fe401c2c38ff309d249f482983c928ee04f482c8fc105260aea117cb1126c901de00a8057078e01dc6c48f811fba00e48b782330fc61f6c3ef90e520d21efc9e883c5061e105c722822f09d637f220bc0570a6d0c3e7eb86a324e23f7a117d16f0fbe1efcb0e8297046600e4446958280ef00541a384d9061e01dc1178d7080ef00ec03b8d29263a358203bd16f0fba21ec922807701ce378a187d29b052e105c18791af1e41136600a834709b214146b884911bd5141611985051a520cfe233833e8a0b08cc8b787e30fb61f7c87290690f7e4f441e28dc709d700ec23380491d624e2cb5e44d9878e13646b88f8b22de1f7443d91890d463e3226cc015068e08cc28f442da2de1f7443d847b0902118c9b5918d0d461e6c7fe43fb88ea0fec3518ee709010fee7f992e11ff50f1e00a846508590d1e02b83c7068e33ca1e3c057068e3a941a383c707f6431c26c43fb802a0d1c1fd44d9868e0f1c00a834700ae1eb469e44958d261142245c23503b257721a3c347197111b614f843088bf1a5c3e2443181ce394a1a3ce970862431c00a834708da364c703829d08bd11b600a834708ea006423682c713460afc2458f7f1a51122e2328917122a45f454f84d50cda19e4228446d858e268c7048d9508bf012497d803910890d1e1a38e96888b53ac87f434788ea00642228d95007202643ee887b068e4dac128847c868f11d400c8015058e46bca9c8f45068e3fca222c465002a58a469d44319d2e396c00a84750032176474c442d8bb258a46b844179102439443d87dd22de0b341198d70881b37acb0f8f8a84931cfc1e78663059e1e843238248880b28dc86943fb80ae176472e43c780ae11d41e343e184661b3207fc3390013058445487e924b2002c00480ff04ed0d1e1a39052876b498c250439fa412142a1a3c459012213fc00c929b0782) (ReplayFast.packedGroup 6 0x34ec006803f08b6023c3e1864726fa05b4330834d067a048c06a8e4501424a84006845b04de4df401f816d01aa03d40048df71bb6302419c8ad88013003401f845b067a048c137937d02da39fc23380cb2ce6002477a40cba8e606743fa90931076040c76f40a180ae3ee46fe80ff1dd9012e09c80a10196012c0068f451f52230c1788e088097012c9ee800d118639bc10b8de31bee1654240888121ca268c0d1404b8096003422d89188277051c29a404b801a04ec02582e7084a4e442fa81d703b6371c0d2c46505460bbc46688cb082a1fc444082cf18de069423e41db9bc60a8caf041d79eee3c8c6f781c18b2a07fc8ad404b80ae3ee402b8f9d1c8a003446185951bfa1204a2c804a827700340e088c30276075c604885e83af0a8c232929123e6543caf088810c3643940d18fbe8277316409d8de283833ddc8fb8fa4819700340e08383063a352405080ca838302841c1856b03823652065c139220235ec0658d90838311940068425272217d46b895291af5028600680a11a7600fc0b640a1801a035409c84e90142075c047803f26fa116c8ba833d04de1144091864703823be47a28e0901fe3f020e0c00d01aa47cc0e08c0883af352409c800d01aa4404694915b10f20aa483490a1245e4bea0e0c2a90c924a441aa92988143003406a838326fa070402b8dfd01423bb20bac1dd283e574c9b9413982ea003208fc6bd1b2d0476921843729a1041e2338c2881ff119c07f40e380b202dc0c690b31ae6386415e40cb890222044658465053e53749a6861b0c1501d66d082c880b7016c971400d801a32e202dc88110f2232c026d069075d012eaf282c8802b58bc7ac40138c420b343238106801b005402b800d0026012c6c48fd9047a4e1487f913523de37f2025c015068e016c01c916f0fc61f7c84c87bf019608f44569517068643fc8b88075063245941d0800b009601340d6883d0f36215c31b83da819700541a3805b019600342488e048197032c00a805b001a038c222900081c7420402dc013002a016c97a8d2880b7016c065c00d08ea20d202dc0131b2a00341a384752536418414b85f52bc1004e02b8e8d002a016c00940718c7e3bd2009c0131b8d016e38083468027004c038805b0086084202dc05b002a08f40068347058e11d413480130196038c23186cc81c70d1c92a8f868197197407a933d2cda2f42038c05b002a08f41a380cb00e24cf494d8297059a543c414843708c6067417f8fec8197016c00a823d001a0b1c23a807126f209a42d040719c8a004e009805b801a3a52009c5df0029003600981db0c2e005402b834700b600347eb82730d463f7c2c0844e801b016c0ed8015068e003403886030d461c040658015068e382c2bd92e310f622040ce90e51112038c9ee82491bed038e70595651c01032e00a82f7068d01c6006805b03b6185c1a38015040e01c438081e3002a015c1a38e0901f24b8a038c0151c06587c7fd400d80b6076c00a800d0d460aec01d823300e24e242318015046600ec1a38e0b0af64b8c1ae871b22da543c43d800b07420f4c40681eb03ce4ccc2e9883305d101c600a823300764e24701400d802a081c122803b046601c49c48015046600ec1a38e090af64b8c8f9916d2a1e0d7443d88790b9a174c1d082a1001600340258253101a079c09c84df04b501c600a8e0327923fea02dc3b703b6032c35180652a6a016c071807127ba0d1c08e8f3f1e8e3cbc42492e2823b005416383f708ea16dc46e40e388b6023c8cf929b04861a2c994407188ea16dc253801500e20c3c7904071802a46bc2ca932701ce21e443e823310e221d47c384d108c6126ca72902b0a8d016e0ed80cb00ca54d44f484a70c0600541a386a30cfa023c03883fb10f6220443c8883033a424c872888910e2379402d8043006a075c08e80e3023e4de414c8fbb04923fd208fcf3d2aca3d1a071c015068e039c0718ff5023e5452071c34701c6047e0af88171c4504767f695651ff9016e00a8475068e19740ed80cb0d4616bc03893750c06185c02b8b15274a18f43208b13162e2a4c371823300b5032e0ed8057023a047c7eb8fdd03f6010c9ee80cb042345e472241fb868e005402b92e310f215ec7c0853706ba391400693fd0a1d047e0ed936b023a047c0f1804327ba45e40fd8617002a015c19f834683f700547fd82511e8a3f041e392e2823f076c9b581fb023a116c0478617068e1974117919f055605e412184b727aa114208ec61700ae04741088fdd023e3f52108c11d0086076c0478015058e0eca08ec1db002a015c1a3811d1fae3f747c08fd50af64b8c26b835d04a621e20fdc01507c23e2a08ec06503b64dac00a82c711aa55ec0af841f08f6129c43c887103f63a4446a815f068e047474941fba6d63fec7f9825128d9076e0098211043e4f7402181db08b6023c1db8015058e0d1c32e824d03f6483c076837d002a0d1c3808de31bee291c6ed424da7ba010c04784e908b6114412689a3057e483c076954314862adc0738266843f076c047821109d2116c2288647068e197413a821f029a07ec4ab844b0e6e00541a382bb007608cc3319389146e4b7c7054275811e0844274845b08a2185c1a3865d045e09362cf943b029a56a437d8725076908be117827483b708441db8617049a078c9ee81db011e)) (q (ReplayFast.packedGroup 6 0x134040800901f2242473240f98b2a002408e8e5a815b00243d6804c8103003423a82c702910136026805b89ca0032026cdc7004300241918e6f00120084325859508ce51c44a4887b10f2001400087dd212649a48348277015a4f9404d8e31066e057c748812329bd008601083b7009a3a64722800d00be095423394a71e0203a415786ab22a23a6c23f8e7e809b589400440218012119c61c923c8013016c07f8009010211d4006800f009a008408983b725420b9c6ea800d05ce4a84103840b03c6185c0818dcf01f24c4a081c1030019044e0408e6e8193116c06440ff80120204026802100b603fc23a800d001e391402b811302364c4c43d9093023e0f2c6fe95451f89047e02b81130b7a4c4a081c2e71bc503fe081805b001202040268021051a3e8c07f800d1bde3e8417384d712663e7208dc00d1bd60b9c7c04113801a380c1738fd682070134040845b0bb6003207fc91d0019023623a814880b70084040808d001a0edc950846700b6160c23e80ab001a4a840b2887920d2268c973405b88ce11d4006800f1e46016c7a240c989de04ea046c0090102008423a800d001e3e8c79f80571fae4a842128ffb034a17d49c84081809a040c010404d804200240068d8f08c602046b0808d1af64c4c02b888110f2362446592a1084a36540268d2901431a6cb15408d810235842c1800d01aa34a41c1816525423654b63915a8103003423a800f01aa34a499b8081063a3622040cd71010236340068475001e035469493371b124a846ca87a50e7a047a040c00d08ea003c0468d892ba20202046c00d08ea003c06a93371a5102066b8800d08ea003c06a8d2908c64a846ca80811aa6138c0b58214810310941308143039a4e44a358607011901d67dd804b9b3e3a2a010c009001a11d402582c7001e34ec047803f00ea00842d8808100b218cc362918710963f1490c84290d1e02f420f830504b227a425b805d2b2a1b5436c8377066617ac88194e10ecd02060108475001a0b1c007913d0481008603a800d08ea0b1c007845b00420bdc040858308ea0b1c120407588ea0034163800f01ea01d423180c9227a16c423e887910e2028402c8b130d8a4cac8c3884b1f8a135c0af84290d1e4eb42a840a188ea0034163800f019244f405080748193003401f8475058e003c064937d026a1b12064c0750af60286672857b08c656dc0eb4081801a11d416380a080eb003423a82c7001e3cfc7c38ff7082646ba025c009001a11d469d804b00ea003c0898fa31e460a347d085b108fa21ec8da819d269e39b40408285155902060b78fa480eb012c23a8075227a16c4040827d1559020623a85b1001a44f449b80d5010203d4589932b121a0d8203ac00d01aa0204025803f270201d481a81b7024611ec43c80ff0b0e020423d887b236a03242dd83591d0d03fe7008fed11f23bc203ace95001a035403a808188c6119c701407580ea003401f938108ee21ec30880ff06cd01d62c3857b1fd9012e737845b001a342401f847501aa09bc9be80a501ea06440c48a7f18b2165453e85b705a60b7435587c114ea29ccb53861f1501004e13e811a8013012c004801308ea003400781e70b0e01d402c80811c8a015c0ed803f05ce486490391871dda062c0af812904c6020c6a680e11c29076e02b800d1b124a842128d952c561194a7c915a8103079c03a800d0b0e14ec6bd892505ce3b847ce84dd07fe1184ab04075801a161c040807503b6017c212841d0bea56dc1e5846529ee456a03ac00d1a520e0c23392a108fa01d46ca4081801a161c02b8f9d00be4a84212841d1f5217d48ad8881119602020f3c475001a003c6c68fa121ba015c7ea805f25421094173841d1fe638042fa915b29120bba0edc057089d004e009804b0012076c0b6800d00b211d40078e910b0e12044418de51a76486490391870316057c02e80e10362048c76882851885076e004804b04623a42050c00f0e02378a009c04b0012004c050416f90763dda009c0131d2a05b42c3816f1cde120443d819d0c4611d4006800f0b0e481c67786ce83af30a46f5416f88ea161c055824082db11d40068149801e3912009c475001a003c7c28fef1e7a3e84995823521ba46bc44c887b11023fcc0ce90e50f9a004c82e40a188ea0034025800f001235846338d8d0b1e22646ca91af10f60674050413984de09f481a8255007e023c9c081b70236041c12a8635132d03f601f817701fa03646fc4107888626ec04180e9038e07140dc82e314f615a4b178506809734ec004804b001a041c18e83b6820f3a44006810702920f9c00680d5027105267488587206a048c064c7450191041e006826f04fa40d412a803f08ea4e0408d842900be3c044dd81c7038a06e40ba95a305c60f0453d404b9a76012c081c00d007e45d41db40fd807e4e048ee404b9a76002407e804b02063a5400680d5020e241409ccdc70fb23912083c587001a03546fb81071cb1040e2c38e9522ce03fe3a28351033a199c0b7404b81fa49bc006803f2702067402540fd801a0354700932b08ce103c23d404b9d2a39fc11f8e5a801304e402580091a76023c22d87c3001a085c08180fd08ea03fa081c00d01fa378a07fc595048103f63458fc4819732f40a4818701fa537a050c00d00ae36249508d91107635c2004c04b0272) (q (ReplayFast.packedGroup 6 0x62059c03b009208cc8af40af879a058409381af18dd0236964901c81130aa48468f5c80cf35ec6c98d8f0236365a026c46b2ab500ae2cd95a88043598482a401d8042392c0158021011201340468dcd0cfa02cc0218d13218e575415f801d197e3a1475c8e37009202ba00ec0432cfe1aeca2b842704ba452ca3793b7003a019c0e296270b82127c5ed86e51cdd02ce0598e611cea4f2465f40b3884e4edc22b95f928ae1aec74f8e751d6a38dc75e82a300aa15f4059408d8056008435f804c81133504010c0211c8901be2cd8317102a56a2010c02b011a008404086b11b8e053496880370b5211cc04482a3018201247c887eb0f7e01bc07081cf03aa057c1e2923281830224151867d029a047c98292d1003603fc2d480c124d60324815872906f61bec35d8760818333cc67b8ccb1da605ac2a940898cfa053408f8089260a4b4400d80ff2cfe16a46458e57051e0304935837b0191030618981d90181008601581130041047e07f84e90d761ac406f800c823b1924151805511f64e6c3f5876b10ca4c342b34113811a1afc6918113193603fc69e8d370e9e44947c8411b85461924ae54113993603fc35d86b1001a1dac0248d372db6351a07fc4210bfd037e2d495c705820b840e8400980123a0a065c0091fcd030e0048e34817f002474e40b18012397a057c64908e60aa419c82b3015d023604684270bfd0236004849880573a4472280811a760534b3f8d09005639940468e05279233e2046c08d1f4900ae015814d2cfe342405895691b8d02c62458cda811b0b1c015c08d005502b664a8a0f049d028622b808f007e017c21195f90b71026601f908705ba4eba046d4691cde02262d4814d260a023c22992c924da1b040df82df03aa0744ad980f1032e10aca1d408180123a3a02dc0091fc9015e6c986311a5101360048eaa805f0024724402b9a1210bc2ff4021801234fa006c59b08a613a49e6856702f6449c25c816717f247b2004c4750012006474c804d004211d4004800d00560354007802f00ae00fc22e956b067a042c9f8817d1c8a53d42d8805b15d21abc4524057811a003401584650042165402b847d1102232c1c184250141015e00684ad005500be046800d005603540108009010200fc173965326fa39bc02b802e8103023404c8595001a00ac06a8465004200246c78d7b00ae362421295f52c56129c2fa829f29ba020446388cd0082022444d84150be6539405887211aa50266046800908b211d4006802b01aa003c04884650042006446184ff1af60a7c02b8d89084a57d41a2962b096217d404094dd00820974466841501620a1c21f408d8056003406a808c804311d4010821d00110086010804d8f5a0132010c09900420134163816d018611d4006800f001202b401f845d0056042cab5833d0b624fc40be8ae9079a3df42458fbe8043008404cc0991a7502c6a9d8d8280430134163816d00ae11d4006800f00120064056808f007e594c01088c326fa088c017c29f005d008602680211c0a37ac1d18df6815b01346b8848b1b2102668638008809b39bc00680d50057371c010c009041e026424b800d009a00ac010831d0a990266004804d218e0034026802b063a0e0a017cfb929c63bb2015c021019600ac23380bf016202b40178098819702ac23a80090032268a058c00908b202ac010802b08ea02fc2338019134618cc3a8809910f200bc8348123016248c40b28e92817f02fc01580cb01861202065c0210e8e39ba061c1990b1e437205fc0bf0196008423a80c30c65032e010802b001a013402093db0b2a120406f81611c61030e010802b033202ac065910101fd02fe010802b0332013400482891af61d1c19d40ad83322f1204cd471005500be43d88790fba41a470f8096804300aca38802105523882015ce45022600ac27e800908ea0034007804d04fe095435b86b308ce063c2c3809900be3c04070847910fa21d474d8e950e0e134c26d84a70b5e071c0e58a6d05c61f4c20f90ed0c4a02fa015c00908ea0034007804d04fe1adc359802b005e3fbc7fa818f107100be94888791d2641a423a800d001e013400480190d6609fc12a86b7031e026402f94a708b200bc09883e9029e1d74153829718061554ae191a72026057c77d80c3258500be004804d08ea0034007827f04aa02540209181005e08ec13288f91c61026602b847508520262015ce91001211d4006800f009a1adc35980ad08ea0034007805f1e0203a4015411380120134081d0c71a7500ae0068f01001209fc12a8041294e522c8c08175005e00ac82783df03020b8c28388e48187030c6e540ff88ea002400c859d057e268c560404d809a083c004404d809a070472d40f983c200d206fc87920d231bc73740cb833235ec19d83a71b1d0086010800c809b0134065847500120064b7340cb809a119c11b8e5a815b11d4006805708524fb404ccafb1fb21c1c7ef404d809a3912040c475001200646b88c111b2901360068475001e008600492cd1a75002674b804d01fe460c004804d0042371c07c80ad0136048c04c800501024f948c28091001a01641db804108ea0b1c00780951d323a4488b8e7f235e0ae4277864b10f60674849907d0196037c95c85cb0c8a0a5c19b8ca505da256a07fc595010103e600683b701f24a840568e9881f3) (ReplayFast.packedGroup 6 0x135c3a2850d112228dca99405180a257647be40579fee55a47d140338042004c019808080ab052c140948080a31d1472d81671d2900ce0558199012a00749aa8cb90d8202c2010ce970066014400980208067014401980130102003c65080490d76019a028c14300671924009800f0066014402b80218042015202bc4731b1e32846bd8d9109ae3e441dd94a280ab125c6714051806604d40098081001e014402a827b0d82063c02b80210ae6135c324847319f233fc39e876d0e0e1e7c47b894110d9015e7fb8ffd0b121c5202ac051010200cc009800f00aa1b040108cff19d603ec8a395e480ab19248a78e8680a300cc32481350102003c239867d1b1e364426b857300a209ec3608d97031e1cf43b687070f3e23dc4368a2d221628ca028c00f1b1e15cc26b84fd0c92020423985010d82365c3b2876d0e0e1e7c47b886d142a121c4fb403380260664055801d006632e402d8e6e806700cc0558199003a04d4009808100a209ec360818f00aa3fbc7fa857d0e2901561f4800f08e619f42d48453029e435c0e880e102be058467c805519fd0146028803280ab1db42be87070159014604080ab0332007402884a51cfd014671880c91d2100ce0558199003a004c0078cf7004300e4b5040139d2e0204009933b024600fcb6584572bf202ac0cc8095003a342400784730c92008435d945700663a3426b864908e60ffca239549111601d2019cfd71de601547434021815606640098095003a020401f96cb08ae57e4007867d0142192499d81230042135c2b986ef01bd00867eb8ef3074a3a1a009ce970066004c09a800f00420c7474984d71cde16347464021826a0104040800f0cfa0144211805f2c064e4c9d780210109014600980330156003c02880c309ae047405f40519b12364402b8d7a8067004c09a8081001e41dc35f80331ff23f6c7ff84d70c9e05aa019c081026a41dc0198131052e01c2019c081002600cc324813520ee003c02884d70196037e7dc943d1f7d032e2b984d7091a222ca238e8c80a33a1c7eb8ff7275644cca9940338c9202ac09a9077001e363c6c4965f0399004e74b80130156066400e81350102003c239803300a2032c35d842728de589c2ee867d1f4239f42d4814f02925afc06f40cb833202ac09a801d00260204019811d032d030e23985dd1f4501460cc80ab026a0074019800f00a2047c2139071008e39fc3248e6f05463a342c68de7273616642a5854e8067010401981a4817f3e94a1e8f9c80a33fb47d18e8702360a8c0288fd701ca379a009ce97026a020483b801302620a5c35f80719d1a0e7474a4013810204d483b80131f721afc7df80c32879004e040813520ee1afc05f8081033202ac00e8013094a01c2061c081002604d483b84e300e202fe154808101923f541ce8fee80e304d483b8eed0d7e59e477a4013826a41dc0078fd70d7e59e47fb400f833202ac33e800f0026025400e80710102168c9db80bf0d72431c35a9621261e1ac406182a3057e03a406580fdac5a2a1a065c0cb199503a674588770b122efa065c3691991030e03880810d7239ba038c07101023a5c009800f0156066404a801d19723e449e487e91cb6067468995331cfd01c60e08013001e01c40408457017e030c0a580a7050239ba061c0ab0332025400e847301864d547368e970c7e3b82061ce6f0156066404a801d0d8202c474b40bf8b4605dc27a813f02e23192058ce5b1d2a174411c816f1d3501c60078cb8802734ec24b801280b700e4a518126802734ec0bd800f833202ac0748095007e007400982c70546003c2d192c12baa5b2c9db842700b6431c2398e97016201c47df40b188e60e74105405580aa064a009c0ab01d2016c86380130b464b049db9355084e065a009d379007e023c007826f036e004c09c827d206a0954214805f020d016e02d8199015603a49db8427007e5b2caea85a32582025400e81af1f7e3f641d28ef480b702ac0cc80e9012a007401f8473001e4e0496680090196192402d917501fa02fc0618055025e064a02dc0ab01d2003c96680cb0162192402d85d1201905f61c2817c83b70ffc25141d9808210f20ebc46b2a21033e18180ce818303043fe41cf81821fda00cc69f0031073623484488397066449541bf8cea513a0bdc0811cde4b743248473197200e4ad740e99a7604d40df82c70546003c2d1817b01d1047674690911d2903a602080e9058e003c019c033275d03a6163800f0b460a8c020867d023a072c35a843d057e2b0c56084cf098613245218abf157a03a489341cb9ffe42447ed411d9d1a0ffc14d84d5023906fe0df81c181021afc73741bf826a39bc0408e9520ee06be3d48e8c834b51a483b8fa0832f39ec73c96791ce10646392875e831316244754181855225e2044c473011105d60ba8e6e82f7109c244885b157504d609a8175892e34ea09ac1351cdd001e11a84730ba2321c003843a826b020469d86bf0d72396c09a8e9482db19240b6416f8e0e22cc428416d8e7a14220b5c47307fe21bc9d541678c9200ec23985d10472199421d922082c300e481341499f4657f47ce41438d7e020209dc76d14ad04d6b048e96823f047c74a41278d063ffa08fce6f21223a3208dd469001d044e35c80808193050c27785a908a6571c93d86fb09421b045fc40c188aa))))) (q (q (q (ReplayFast.packedGroup 6 0x294a056d2750fc247240564147890e31b20a1d50103ad04fe8c88059267600fc0dc849d010504e6210958a824f049c22841358086483a098c1910e4a582a093c4e1023a159a028c65d058e066427e876507ee22f45cb8050823f1b64279811d0596159a08ec4f30e56114208dc6db0cb60f5a083c3ff1e71040e26e9201086503f63248d6481f71c94b064093812625c2074c41908350396229852e8097012c74340df8c92325a066d2890f91032e4ef94fe8193539c00440c38e222de205fc4e306ea510a057c4e303b502b62c58ddc81570de49fd81548133019499e929b11aa59bc121968080a31dd4745403d829a59fa006c5f915e500060008e9900320032007d15d0ba9003674b80810d4a014401e82c7001a09a405580810d52003c27e87651cb63a6c978873d153501c61218493096e4144182830901990036040800d210e01440558070801f3a4405580510102003404c800e815700f40068081001e052c99d80511cb641bc65c403d807a39ba04cc6ad2afd01c6356828e80d301a42864051801a023c0408457001e344c02195d500ea3444354876500a239fc54b8e3080d310144484051801e003404080690086344402886a500e208f47f74051801e0034040808f08ae344c02195d500ea3444354876501321a947dd83ab1fde01440ec8cf48133003c0218d112baa3bc203ad5430dbe1142028cff506720142034d3551cdd017e36a95cc80bb192c8a9400d9a76003401e80810d4a0262006ce97007a003c04080ab0d4a1aa42d18d3b001a017403a80cb1fb23f7c2c4873d0e0e02ca02ec6a50d52168c02f84232c06127c03480ad27da12cc827805d0522043a006cd3b007a003c04080ab0d5251a400680af0d22032ca0a8f9c815734ec055803d017e030c7fc40bf819202fc065d3231cdd01d603a8fa081933e9c0b48fda8133026474a40c39f464c8c7eb40bf88e217747ce40ab9a76020405f80c30d5a50240238e97254232e40558e6f1e1a3a4a055c0ab1fda11c44c888ce8187030c35680c919f23ffc7fb8fef06e63e92064c6ad0186026665c80991cdd030e2118e950d524fbc3838e9a817f34ec040800f28d21ab435280bf19f63fe47d38fff047a00e40ca40bf8102003c35286ad28d234ec73780bf01320db47fb40bf86da33da059cb19283a2c5a038c29d00e102c622987c2815f114c2748689001902b62d196bf116102869c68c7a813300e48b7823d03d102269258e2c80e30b3441488271056424c83487bf20da3212007c00f1c8901b6354868900b6159c5fc848f23d9015e04984ef08a1004e4168450801f003c00c8013001d007600e85fc8093121c534402f90621222013ca4915ce13045724013810200bc00980271d22162c02480ed1972039c0104049858e4cec84386a91d364fa41ea8b24804f009c040802f0026012465c80e700e1012622b808f2676421c0a88056804f00bc040801308ae3a4c2bf8165004e32e402480e728a617143f587ed02461efc8e481b5079a39fc9df8e5b046601b2013cdf3004d00be044808100263a5c69d802f1d2259243548e9a805f114c2cd829d26463a343528e9521fe32e42119391005e1aa430492b10f863a6c2cb89b48113004c74b8d3b06da3a4a03ad3231fa901c6229808f0f8603b414e868b1485019e22983172cce00aa02dc59b09d234149e64057858e1f0c35493e9114a1a2c56840518e0e312201ec6ad0101001e2558006806f1744af9401d8e8a1cf400e402f8d0e4e4a013ce93243a3a32009ce6f01021ab4007c0011d31001e2088867110a134a000c00700023912002c03f10b24cea000c005000e0204000800f002632e46f990871d1a0a247938e5a801f004c1518001010200140038cb91d2e37cc0388e8d16d20f5435d8e9a800300040ba4005800e391423980e7001e004c7c887eb0fda1efc8e491bd006e001401791b7004e3a449ee81471cfe02bc718402781ce40849e08e7f004e38c2017c01301ce02cc72d400580263e443f790e50546003c002802f1d224f740d18e7e805f0204073806b000e162c019400580263e443f587bf237a00143f4909301ce02cc44a8f8880270004737400f9a76001c0178e448003000465c800f002600be073847303010006017808120ee000435c803d0d7e3ffa01ec7a91fb50006007847305525a840028001072500be04086bf010200bc01e86b91ffd00f60078e65007a5a82017c113001e3a5cb048e5a8027004c35c800f00a2001c01780130d7e3d02017c00f012a04d4003802f19aa41dc3d48f3880a3001c01c847305525a8468d8978801f003c69d808126aa01240448e5a806703b4010ca4b090e294200ed2f31d15004e003802e801f020465c8d3b259a026435f8e97055201c2003c0210026001c0818021003a11cc055867d057e003c26b8e6f0546245cab68e5a801f003c74940218226001a00ec0ab000e066400e80810d72004e24b8e6e800f3a5c01080810026001c35f80511a2600cc65c40518156066404a801d001e11cc65c80491d26135c2b980332cfe048c02d8feb1cd900ce72d93c91cdd001e05581990042025400e80810026003c33e803300a2344c13482bf1346001c07e8e6e800f33dc67c8ce319b6135c00340518156066404a801d001e32e402b84d70ae60144b3f812300b63efcab48e6c80b7) (ReplayFast.packedGroup 6 0x8c60008641261e437ca5a402d8c3e50bc46c914307522d1c1a5837116c600b45a5422f8002063403d80ed045e09e4528422f8122012422b84891a26087403d863d07b2501c11786c1050250740eb8394845f03b465c8e6f261e58b451f422380f64742024c0491a75050e0a18000809301ec722807b012a08740aa8e910266162c0248a62843b08740c0964f0001087e0c584b8843b000410e84f5043e1a2c0e0421f8002060410e8081056e1214257964a843b00040c38e0e830302043608001043a061c70782b50d72087c2428180843f0004048818709ea008c090806100ca07040f8811b09721a5210ed4ab000105fe000809103164d242cd845309d2108435d812702fe12e208dc0910db2046a02dc0910002114c0b2859b023e06bc32d811b03fe016c8f687790f4d085e140815725a102460488000842b108c65c42118ae21222036c59b09d2114c036420fa3c240f2105c453175214c2103c0f50cd21e8c22842058de21c420ffc6db0da612820fdc0e7006507ae0af80ac83d308f45f6880905a1079eb1a8727216505060b9814083c71b44b0541e18b361aec0d741d999225074647401f9846507400f41d783e20d3a0e8c6c10b361ab40d741cf8caa0702005c64f053e17dc00541cd8e5e0c820e0c09108a106de0e7964e822304440c283b91c1d03ee07d8514802b4b4c00a817080f701ec00041af88a613a4093811f023612e402d83090f0105fe5fc839a80f7020403d81b701024cf40c591bb27e61b04a4d817f2d1606bc15e41b7838206dc93241c18d8202020dbc5a502fe15b43bc81af277a526a0d7c0810d5201ea0d2c64b2289068e378875e8343039c72a419d8ce64e920cbc04326aa02441d941958c7a2152054c06511aa4c94b1a80dd015105862be816081cb02440df80e482c31db40b041938d7603a20c7c30b00c2208a0c0d3fb077a592a0bbc57d1b5505d60c694c68287115c0c393fb2ca20a94707400b8286002c6c3413f8f02063409f41619636121c57f410b9d9638f475e810186720402084c03d2afd03a60a784530b521b0c8bf844b24620fac27696bf019203340e840cb83aa0e1c29940c9829e0f640ea90b727ea4be205ac06b01d9023e90480b50a16208c0848221006901361e085028013000422e865d011e013436886d70caa03a427f817700123a1c863872508a21cb40ba867b0506032400c86b11cda3a2c085826910ee05847e0876d17d2060406589df23ca4a6c30a8bef0c322faa0c0cbcf17e21c2c5f74175809a05dc0ba800882ef195422e828b0e9a19ec0408175a18e1ac4a4a40e9809a1b5c36886d9011e1f1a026c0e9009a44bc004404d8d720004074912f23b6013401f805900323424071817a809b03a4000912f0d6a3a2c8638175009a45e48cf93050bfe16a40a6801700321ac498792890cee42cc41188770a66032c18187fb1799013635880190002431c074912f10ee09a435a83f702ea3a1c7368e8b23b61174047816f02ee11440bd801700ca4b4428e85170b8e16140268e8082f70e7c859417790ee09a47368e8b07ee05dc243958b1d02013445e8bc882ef11343358bcd289214ba0bac001225e431c22e808f0f9617ec9d9859b09d24d2435a86b10cd64c3c29781271d160fdc43b9131163a15945e640e981d239fa026cf371e3e013479a416fa5121e1c09fc3c11c1d03a6000808101d21944b10935d27e2051400b90b3027e142c35c9208827f03a4000808127e2005c05b90b32aba588414586530ca204fc35892af093e03b420f855b0d724b4c35a83030e26043a09fc0e9000202049f8801726ba051485994192c6a5574b10828b218e194c328844d08ba023c82b813f0d72208c6b9866906061ad4358866b10323b5c1ca82f902de39140d08ecd07aa05dc5e6416f9f6a05bc796413f810200049f88017216603a49ae814528321ae400093f1002e42cc329865120ae58d4aae96210516431c226845d011e208c6b983030cd21ad4358866b10323b5c1ca82f9027e39140b7855502e905de2438bc882eb3b1c0ba962d12dd05d6685804d19c105be73e8e790b222f4c24388ea827f33744a68ebc81d3020422e808f08a204fc1eb84f702de1ae40748e8482e3019413840e99cda3a1c24986db0daa000486386b500321ac48868e8b02161dfc13488770bde15dc0b08171090e03a4114870b17a505c647e91e50b8d058673281611fa105be000962127e2005c285830b0d720064411413f88ba023c2288019027e05bc742413f8d6211740478451003205c4085c001230e4cec96680591f8a04fc085810d073d05c622e808f08a200640b790c70d7209a443b81710d6a3a2c0ba83f71e5e22f42c88bca82eb00049fe807b09f505c6000845d011e114400c816f0d7205c49fe85a309f505c622e808f0002114435a8e8b1426431c43b82690b66155c05b8e0f2d16005c15e92d120be0c041c48713129905be000845d2aba4d749f88145002e13ec05b85570ac2122435c86b1085e09c400040bf867202fa003c469000d05ae36a951e82d312d425d86d5060a1c420b3d449283a47b20b2c0910f850406325940b09ba4932008c01108720402000c0011b8d0586237820481b3307460b84c1097e2cd485b8c2280a7036402984b882972b9457584bf15cd05260a48b05098e29320a4c4c1097e)) (q (ReplayFast.packedGroup 6 0x435f86ad000e115c24480a90452019c9aa80cf01aa166c09080f504d659ac5e9416d81224d54033802d0d5a1b0422b865d000e05b414082df1cb201d40ab81770302111a0b6c0010122019c01686ad0d7e1b049aa8457000e417c00b90b32c6a0b640eb816d1cb2055c0bb8bfb03030bccb6a91ed024105de04880010e4a14743b081e3038105b6000800708ae417c00b96352166033c06a92c9000a0524090949082a70be4870839482930004a6985c32cde070209bc007042e417a099c133010100ee076803a8267000435f80d51972495474a412f825e0402090c30523c50466000864900ca1db40bb40ef81221e1c39583148167000416c929a81272354000408d947629440d58a48800f001c04040339b22363c0198d9680f33f547f78fed01be3fca033c001016e383c00b82d320bd00ce6c480df1b29008e2b984d700cd00765a98b57097e2d42003c6c10d5a000409080cf00f20c340c080930702023401986bf0f0a1ae406a8cb9003a15f400380b302e60fb470782d30266121c01195e90eca1554a248c0b181a13045974023800201e406a8cb90d7206043c286bf006602340498381003a001c0598173257e008c2be83ed0266121407784f9090e383c16990b7064a071c08c881329964c0c6094133800205cc0a081d30eca42dc47540b38afa16cc099876d028e02cc7a7870723bd04ce7b88f5318323d8a059c0e10afa1db46468147026e2864260816d1e95001e000857d01aa32e40cc80e70b6604cc383800723be1db480a80b3204904ce00080d51972039c0cc857d0266585c8114133800215f41c080d5095603b45b3401d80021afc06780930c26023401981810d72035465c801d0b6604cc073859702a6052482590190e7a4d1c6db83e301da1d945b741498002165c06a8cb901ce033c30987070292060c2fb8ec283071c1c2cb901b01671cf40594153a086403c82387070bee052644b8b6a803b000435f8093030200cc35c81731c1e0a5c00e90452086403c4609046803b00040b98e0f05a60fb435f8181011a00cc03c87850d72052424381532bd21d9400e8c1482a7000403c8173257e008c24280ef09f2121c70782d305ae1afc06780930c2600cc0c090b7064a071c08c8813299644445e98ff6829300040b9814103a61d9485b8188826716cc7af8f4d1ed23dac7b3873d0b121c1c2fb81d88127000401986bf0302048435c80cf01aa024a046c00100661afc0c081210d72033c06a808d01274d0494d8093096e04ca049c0010daa1b6436d860f0cb658ac2418092826700042d98065083e4c94a69963d0db64d0c0768bf4811b00040c08ec500661afc35c80cf01aa184c1c08ecd011a04cc0cc85b302a6115c429413380020e040998da527fa3d52099c0011d8a04cc9fe81731b7a36ec7078297058904ce76284ab0b663d947b7857319110236000803303023b1476683810d7e01e43c286b901aa32e40468ea902663d947b7831f1ee504ce00081811d8a3b3475486bf0d7205cc70782971d8e0b14765408d9d8a0664b3485b3202e150c09981ea8067000435f818102421ae406780d5197252a4229808d00ae4e5c0a48ec502fa00cc6df8f752cd240a20bec00100ca4f8c20f41539b4a36ec6b684ab0bee46ac243825e806700040c083811d8a114c02b864729521afc06a8cb900663dbc7aa84ab0bee066c0ed91ab0a7e3172019c00103023b14a5480d51972039c2bf8032828f1db425581472bf9052e0768b58809f15f42cb8e4c800f013c003414980f206043c28001029215f4a5480d5197205840fd8f4482930004a5481810002035465c8f3f01ce165c01941378eda57f45b880e71ea104860008061030602da077c091024207c4b0840e3a1be0002053c00108aa13e40e7407980020ac40c28e0e80e704dc033c039207d00ee229859b01220004360803b031605d4067818100f613a40b281d102ce049c0f1929b061a019c86882d905ae054c8f6838f066900ee0488001031605d4067845726aa1b04002816702ca4b240e8803b03c64a6c18682fb05b20cd2029c00108ae1084b22402d8002115c016403b80020b5c16e9383216500b69689697014d00160488001005a0164024807b1be600fc0c5821d2676055c68980d501c602e402986a9000a421c1c5839102fa000403c8f61093e01640398083007644ac0a48b01099a2c32039c49f01de0ccc197814b00e62c3c5488b0d161649fc5654073893e121c039938d097a2c12039c4bf09862c0a01dc00100b2020c527912b029100b60008049043a01ec65c80ed005a02dc7078017052e4b4482f81570516344c0c6803b0002235474b80730b160082039c3411d3e398441f94fa8077000403d821d009232e40168e0f052e02dc00b905f25a2055c169818d1a260a2c0238e411ca238fc119803b00e653ea0c6c0e71c8900b665c802d01ce01ec722402d831a00b4111807b043a3b44000804908ae00b429284890462029c968801721660b4c0ce849f00f603b40c5935d045e2d745938b5f04721084352863d0236077a11bc4bd165100b6016818d80f603b42438a4a805b0004048849f0092087403d815706a20024689818d01da115c29d8489274a08bc5ae8b5f04622c9c11b823908421a9435d863d023e2d843c08b650f2200b211ccc590b16337211bc2811661) (q (ReplayFast.packedGroup 6 0x196032800081db001c73e8ecd0bb239aa06fc0df01da03ec5ec41018002087c1c040fd81fa12f42608a5081fb2c242658a4e801b003452540fb89822f7207cc229000102b60008007015903d62e88bbc81bf037c59540ed899613145eb40df846e2c9a06ec333077d0356000809103cd033e0008007041a47640ee8822817f0004003830305da476441140adad36265c4114077800202b403b963481670004003818e815b0004048830d00c65a2c11590310e4d02a679b8f6302023dc204fcf511e9604047984099812207c441740978002018c10d90b2809b024400083c3009a383a03cc2eb22de1f7c3df8079199e039c723408994a629442618a4e80f3001c12b823d00cf039c72740618002438c8594055966a2cdc59e8b2d16762ccc2a082c28077001c14840339de23fb47dd80bf1fa9001e0898006805b145c0dc8854803f000404893252c564a6c46a82430929001e04080011d2e001c06a80cf003e01ec06f86ad20e60c1401680330076135426b8ef108a617fc0e086bf272e05f4217403b8002001c77c8649005a035465c81db1dda04643608efa8067000474b801f0d5a00b406a8cb909c63a6432480af1d1a04643608e9a805b01ec749401f8d8200040168e97000e035465c801f21b200cc02a803b1fbe4d1c7a340558002001c01690d901aa32e401c8f3d23d63f5201dc001005a035465c8039013a000406a8cb9005a00e400387db0fbe1f8443087bf213a00ecad084330a2210d46818eec807700b4003808880670004003802d003e3a5c86c80d5197200e446a815f00663cf40d28f468067000401680d5197200e404b87e12392039c05681b10b2e3fd200fc0010122114c016800701aa32e400f8efb1c5a039c02a8ef32cd23bb49cf88d51df2093c990813a803f00040488e97003e057c46a8e0f056a07440198f3f00763d12019c001005a035465c8039024a025c5cd803280ab0004048845301aa13a40ba86bf2692166c0b38819085e02cc0f6401f812200042298e9701aa015403084e902ea1afc9a4859b02ce2064217929b01660a5c16980671e8e3d043838c07003e1e546164067800200b406a8cb90072049404b87e30fbe42643df959c80c3000401680d5197200e476295f11e7d015601d80550afe1ab47a240558002138c06a8cb9005a00e49a98055024a039caf7405580023ce49cf8f448077000427180d519721924057803b1e7204647a3403b8002035465c802d007200ea024c0910b3613a40934011a0ca0044a5b403b824a083a019c001005a035465c8039000e3bb47eb8fdd0c92083a016c0810d5a0204024803300760154182802d00021ae422b80cf000e1afc04c80a903824e5cb15402d80020204024845701aa00b424486bf085d00b601d8049010200b40de806680ab000401d80df019e41ca01dc00100660204024803b000e03540768137093e005c05b850b0242037402a86c10b650156b3588548067020435c80331d920004019804901025a7435c803b25923b0406a80ed1972346c3608457000e3b2c048800100ea3a24127932f0eda2dc45a480fb1db22dcc1e8835b169e2d04b6183f48077000435c80d500f6001435f803a809300cc0898d468067000404080490cba1afc01984572d3a00b403381bd02f202a4244403381021b046cb804900c200cc39e873f1b06053c6c6403380aa00cc04086ad0c960a5c03c406180aa00cc04086ad0c960a5c03080798cc6365445b887301f90186000804901f223540bc94c500ca00cc16982d9019e1cdc39f8d830002001c06a94cb07320bb4a0c8045013d0156024807b1b1d00ce000808100921afc36086ad00f6035465c90b32536005c030805505ba417c01940618002012406f80cf08110156000808121660184707929b009201ec06f86ad0d821afc00382e301ea5a7402a802d048e0b5409181030002197406a8cb901ee3a4c58c857700f1040e32e800702163a2a07ac00101aa32e404080490d824a6c07a40f98002035465c808100921b0407ac6ad00f61afc01940a181421e4c62840df84260002054c0010d5a01ec00380d521be10bc8598099029205f40e0409f81221b6436b80c501f1012604880010152020435f86ad026604a402484530d8203d4127809f000e035465c810301be356c6b594871b45037e65c876d01be358c2be870701ce477c243814a82670204360809f1b2e024400080810092114c06786bf0d5a03d400380650a1623540909635291e37049cb81c1264a121cb35929b077e02cc09486c1049e15f4475851910a904a604f80f51b1d040e6db8db902c236ea07ac0010102027c36080490b361afc0b380d5197235846c88d9701ce165c38380ed16d902a604086c1013e352a024c09f0102012400080810d5a1afc360809f000e035465c80f50c96363c09480a9020635746df84e31c65040e000846907fe027c00380d51972037c6ad8d6b020636ca094c0010d5a033c003806511aa4a6cb1a850b0242523c9928dc10906052207acdb71ad236e46dd8d591b6226a4324846f02c63ef46cf40a99aaa358c6cd8da302c604a4324846f1e22222c6cf8da4813f0004048865d0102033c00380d508ae4d5409986c10d7e1ab401680671cca05b424480a9045203d4002813702ae081c0908017013e09ac859963517a60b640eb815281eb) (ReplayFast.packedGroup 6 0x18ac31a864100ee215201bc0b30066005400e825101e604e4002849f0482121c0ca402f84a24b4422b80b3006602dc00381430236031406a401d80b2093401f81d103b61a94b318086802b00cc22b801d005e0164126803f016e4b44052920f01a20544117803d02ca0054345805a805f00740198457005e59fc6898135006e005403685e7091215c42d385290a2e05e40ba804d1e8e02ec09087130141005609a8043002900de00e802f026a344cb3f8043006e00560ef8014806f115c2f384890b4e05e41158ae2805f00cc017401d8066007401e8005006e00be0b9962d024e063405a8a3e803b00cc025801d000a115c01781df0bcd0076025803308ae00140cb85e7048212240ba87c1003a02d42f38a4b01ce10c412d8f38803b127c05a85e700ce0072025d67f008600cc02c824d016e012c0028006809700cc35480b91a2659fc0ab8059016e093422b810d04d500f609b905f007e07bc0b9403788ae016401f80b703b64b4405280d129b500ce01e819b00f63a5c22b864b006e02bc2928d130246032c019817d009601a426b84dd1de5012e689817d18be115c2928123008605cc0cd807b0422179c31a86410d4a434c06788bb05ca473c84e804b025e0dac1e78efa82fb115c2d684890d76179a034cc5f00d1032e22b85250086016412681e9016e076c0658108815f3a5c01b8457033601ec057803f014a5b2c09b40af8c963a4c71880af1d1900de22b8139031e007c14b817d1cb653ec40f880f006e3a520bec07b03be065a0a4c29702250426b3181b90105032e22b86a9017222d429280430336016412680b701f606e404181490fca09aa01ec457033601ec74b810902a2344401e85a902fa17fc06b9305002e00fc0af80fb0bce044c0b986bb0d4a0a5c12880cb00d6094c0ea816d078a135410c81ff1f0e09a47fd42199f0209a47ee41ffa8864d4c431857d212653ec7c641efac5a049c54241af84b2020a08fc5ff01ae179a065c113062e02cc128806b045e16a406540db88a605942cd811f035e196c3aa81ff23d9035e07f81df01d1034618280d701a2036c04181ef043109ae0b6816f0d1605d2134c29f04662b7a0efc1df031d058e0b1834917f5099e02c80b702060816a858487011505fe102964d23d901b69a4806d0bce1ac40bf425d9b060ce46a9425186060c040b341e9808207a40e88086849b016408940adacc602b200fc215003d03c603d85a900320934128406b80d603c2022c06b008904a60358128824f01ac0934085810a32e2043c0871971020e0418cb88117022c65c40eb81d632e212cc2591971092e1258cb883d3097465c407f80fe32e203ec07d197107462138cb8807f00fc65c4041808232e202cc059197105de2968176819318f406441af8b3606ba036c1d100d905760f48172805b146c01640ab81560572007c639001d01c603d8070839b0ab40e640f5846a03d2037c45300dd098e87f8172823b047411c40618c560182024c4530091098611e8e0c8223044403a41938d6a064a12fc52702e504e60c581388057114c015425b98f205ca042c0590109021e02c808681070164041410b80f6042c716423d847a05ca12bc065083d0956194815284a7078c9ea84a0827f019409f41df8d16077a126c24d0125094600c80e502e202cc2f641f1890e007a0efc18f01260194347813f83be107c241824303e1047608e813e849f4bfca0d8124849b090c0b8419f82be024a0c5c421031505be0608248828306640b7819f15d20504528416f94ee28f40a0c2130656054a050caff2b720282048c16f0e5613e40b6408f89d2139a036c09100d900060a08000800f001c0008091011d05ee003817b000105be0b7800082e3001c0b8800083af02440eb41118222000209fc13f000104e60038139000109260038823000100560488001000e0052074c00701d1064e003819282cb05940004109800e04220cbc1970001091604884fe81cb039400041af812206ba0f0c09103c106de00381b70001047e048811e823b024408e4131812204c2120c381000106460488190815702ac0004071800e01c203ac09100e9004e048801281630244058406f812201ba11fc00729fd08660488007043108ee00391a8847302441274237800e55ec0004231a65a000205ec0bd000108be28580008457001c45e4229800e0ff2112c0072271088e003917e843f024440c421b800e175a10bc0911029084eb61800081b7024406d420f81220892103c0910ffd07ee95f80008183030400041bf812206fa0fccce7000107c6048932883d75a2c00041e7a9520002069c0d30001077eb15800083b758d400041d9800e53ca0e8c0910f95073eaf48000838f557c00041c1800e4b4c00041b1a0e600020d2d1db000106767e3800083374ff4000418fa53600020c5d3750001062600393e8830f02443924185a54e000205cc0b9000102ee05d8000830725dc00041819bb200020bed19f000105e6003913682eb001c361406380c600020b9c0071cdd05b6048845082cf001c15e4163800e0fc20b0c00707ed054e00383f88297001c1f94149812207e209dc007052504de003828e8267001c14a4129800e09b202cc0590001049e0038268806b024401a41259c1e000205bc0b70001044e85980008217061c000410382e6000207dc1790001)))) (q (q (ReplayFast.packedGroup 6 0x16404080b701f6076c12685a901d606e402b805d0416035202ec6fb2aae083a02bc03500b2002c04080b706ee03ac01b824d08a601ec0ed802f0b5201243e4823102e900de01a8059010202dc2d48049010e00dc9fa81b90a6500de0058081006a012402b86a90bfe16a4064824d01060cc401b955080af42dca14808280930204022c03503a217fa01ac081006a01640ed824d03a21a94124966300e100d602c8453006a034c022848900ee542c1244035806a01162d3859b00b2076c05b824d08a6002c243808502ea1a2c02b4035849a01640ed80b708a6002c0078489003e00d4120804500760104068808300ee598a022caad14821314555403588a6002c00781650d164f5412880db020205fc09d8c70801b2ab452081ad1549002e005803501021ac42f386b5008a006422c811d01f24d2457c8aff048202cc0068251157619fc05a84311495003638980f3001900d604086b10142002c0248019006a05c2022c08100c6002e00c8459008a01ec04086b100ba05cc0488fd71fee002c7fd4091808a01ec22c808100ba090402c81db003203bc2d486b51d1a3a64afe8e9a808b1164022808100bb1ac400f404580b2006402e80810d6a09340ed8249008a598c102903680e3542c045405d80ba01c4047c6b5010101c60408161036e13bc02c801908b2093404f80a7012205b40b781db04a219b433580972a16099c44380831d160104179816280bb016404086b5008b006402240498032116404086b50d6244bc0d2807100b2017400f8045816e05ec022804880e3020489781a508b2044435886b5218e00240b981272c5a01c40b0808f0bce072c5e18bc9079e3b6a047c081225e0694863800900321164032818f012605c411b81db02f60944121813f048a0bcc0df866d02c501c6040912f0d621ad400c9305029a17fc33b95c700e205c42f34085ac260484042808b00825542022d671011e040424780e4806b01940ed8093031e006422c824302da06fc09e86690cda0704b3185350a5e08241109031008a00d2050c45903e1027e358824d04a21c4a003c113016e00fc968905f000e0344060810d045d021e3da941c80ef077c22985e701c6093434580b100ae08ba03ac21302a501b6109825480d300fc688403783a200da033c4cb098a320430d8c7e80c71ac42ff80f10bcd017602c80b703b6093401f810925a1011e16690c1052e011c089405b848607e2028c21307de06c2021c097025100de007813b010201ec071811303b60924b3181dd003a179c02080832c0a02b200ec1130492089c05b80b302e24f8c09f4003810216a4229807b001e000c06b8241003a363c6c480371b2a064c11c95fd1b2d00de3528231023e005200ec081000600740b9803703d203a411880158082005201bc14f0bfe16a408f916f0c821a9431a87e3017e02cc872806b03aa0f141bf82cf23b2052200ec003010201ec06b82410b5217fc0648c70800702040f3845300f6003c09d8075003a016412681e9003e02dc0ed82970482057c013802f00663bcc743864b020a04ac19c8003258d00ce03d824103ce16a40198c1f184e14f401b403380f609040f385a90086266c60e853f0a8a00cc325921b1f26218ca8140438a9200de25580339dda45847dc402f8d2203ba013cd8f04ba36242558bfe803b34ec22981e700ea16a45568aa302e645bc3ef87bf0fc6439451b803900ba41f42e5917302260a5c13182cf06ae228c35d8fbe801f003c040401581d606ba007c0150d4a005400e803308ae003c00b80430226076c1289663004e00bc08e8153006d00f61198ae3153a1e3c3c98a9b1532061c0d14037816603cc0b98037046638fa01bca9d147e2a340d087930f1e2a648418a9a805f1aec00a4027802a1aec00a801d02e600cc00780b3002e044c12880f303b6010c0a98d5707aa03b2007c015003a05cc007802708ae029496880331d2e00dc017803d1a260e141c88b970d7603b201ec033002a00749688027001e00dc01781731d2e1aec028403782e61aec0a880b502c208ac524846d157100be00a86bb004e00cc00a801d001e00bc0b9816104562ae414f8eba805f05cc6898e610bb23fca007d2d1002a05cc09c8033020e003c01780371a2605140028e2d1e7a13747908f3f1e8a11a4ab64037802a4b44091800f006e1aec02d4037805e003c01980150272041c01381251d2e042c7218e4b1c9a11a426b95491ca500be019801502723ce2007c027024a00cc059920f002a04e40f0812108ae02949688151026e1aec120801d016a044c012802f001e00f2017c033004e049490780150272078409084570d760134968815102c2007405a81770912292c2b88517034205b405081e30e1d009e22b80a525a202cc00a801d00660944017806303b208fc0b383c1006e122435d85710712009c033920f02a2145c079816d03c61c3c0508e8b03423b6c5a24067804e115c05292d1006e12241c480150d7600cc74b8f472cfa3cf202dc033002a04e40838e970152027c2358f3d18be4a12013c45725a200dc24480150d7600bc031823f04a202cc00e81390066009c025c0050b65009e22b84890d764d240a8852301e609041158026806f00bc012825108ae02949688015027200cc01b86bb02a2078409b800f02720904968815101660074079803d890e) (q (ReplayFast.packedGroup 6 0x155400d801300461b4436a878900f601340138afd15fe1e3c5714027800601ec31e80e30e26044c0fd830309f609aa011c78900161c2c01180810d62003c09d402380061e24387833106661c2c8ae801b00f602040268173001600c40e7963b0d6218f474b84890116031c53181bd016e476401e80031f0e3e146b8873d0045004e040801b00161e2400980030de2091c33b8d19090a0642009c0030f12020400d807b006a002c123867721f6017c018837b0042009c02c824d016e03ec25b8013090a120c0638ba305f9004e001867700be004c3458130804f000c00d87890016091c87d837b0042020401886771d2e017c03d80350e6e009c00986470cc622dc45f8861231e45bc6c68d531b1e510c26e8d8903be04646ca4027810212140f6401b801600ac00d800301020014013401986020c0c00c8166804f000c040845700621e242d9804d005200ca00dc00300561e2400d80270b66013c1148ae88053000c87d4027800608740ac8028803700ac005802f006e006c02280b5004e0932022c081005e1e2401b801b009a093c34886a50906077c022824c806f00dc01780810f1200a4026824f13ca11541cb803b040207cc0fb82ed040e02f435284830106011603c8a4a8053000c0144037800600bc3c48391006a00a60c18c45005100d69b8860d024900a6530802902e500be00180810f1200bc1c8804b0f1205cc72283d503da2984574911f03522922017c0030f1200bc2d9803380662bbc576878d15d100ce0198b230f362c6a019c78f0f2a2c62017c0030036060c6228a7114c21e3c537402b801602043c4818902c201d41c3832d005600b401740318516003a017c003093e1e242d981f511da165c725402d80060014040402b80060014001807506560cb411285b3022a432a013c7890d22093a005c08100562ad40058aa50f2a009c556400b80562ad400580810f1201d41968aa715621e442438aac80571e24016802b009900b60408483154d00ae08e877d043e1a442b181248017000c040878900f6002c55a89e5049e01340c2823108aa4a5c55980f707ca0e5455283270f322ac2005c003010201ec3b5802b155a002c2c48fed0d4a1db47f9402b8102009e2438aa68043040c3ea81fa8037000c03d80aa80172ab455a87910f2a1e345588aa5060e2aca001c0210016000c0a88d3a800700bc00d80e7004e00bc001801b016a00d2013c02f0036039c01081730102009c6c183cd02ba1aec6c8402182e6006c8b787e123921f7c3df802f0016048c0408c6904c23a6c00fc6bb1d29002e001801b016a00b4019808108a6000c00d800b006e00ac0c3801f148a0e3417a86fd147e1d8411e86bb1e81007e0158a3b0066000c00f835f0062292200fc02b006e00cc040800b008a007c0378e8b1d0e15f4010401f803e01141c38a491496011c31e8a52808f020400180210f3a3d1a00fc0450006507452980470102006c525801f0445011e74587071e69011600187551e5d00ae51d80330102114c001801b14aa00ac0228a4506ca011c2d386bb091214d429980e30bce13bc02d80b704ae04843178088808f020422980030036013452b80491492011c0b040498e2e13f4188878f07610116040802b14aa00dc51d803308a6000c27e8049008a0d441b1816114910126040802b08a6000c2d386bb0d52122429a80e3280e13b40ed80b72512086c3e44045809a457452b8a530f161c5c3708e8b0e920dfc4778a490f9e0c6c63b4037803605cc0018081006600dc01a8453008a29442cd804d14ae011c52483d51d35011e1a8817300da01d4196837f070e28fc5298a4514aa08f411990f2808b000c01b8035147600cc04084530ae206ac0468141006201d4ad4959f024100de019808108a6000c2d386bb0d52122404680e3006214d4ad484ef02f500d60b0822b149100ce520802d805a00be0018e44805b039c00d40278016003a001c00b004e000c74b402780163a5c005800f0102006c0b9800b0bfe4e940138d71005a049c08f8d91026603d2016c01b0bfe007c6ca807b1b1e114c07f86bb0482362402681471b2d009e00d817300f645bc3f187db0fbe439443087bf008e08ccb168f8701fe510c7c0401f83be1a942f3401b8016016401a807b00d200dc00d8041038e020422985ff049a011405b81db003e3a5c9d2829702be47f4017802d017203a40eb813b004e00cc73f8ff706a63004779402d806a01ec03480370036071c00580810082016405b804508a6007c8fe80fb0bfe01f40ed824d0b5200b40ea83d910aa01441ee958d042e09ac1328117026612a473f402d806a01ec01b8081008a114c00f8059016e47f42ff807d0b5200b4043852b10a900b601a8069006e002c04085a9029e39fc020813300b202dc2298099037601ec0168bfb0d520732016c00b006a01a401b8041029e04cc0408059016e114c04c824d00f6076c0178045003e47f40af82970bfe01fc03e93a500c23a5c2d4801b038e09ac28d802d004e037c06c9407006601540338ff6806f00d403d80590092020422985a9049a02dc0ed801f23fa00bc01b80570106025c02e806303aa1f24016826a80c7002c01a80570106025c74b8049000608ea02ec057006a01ec040804908a6007c02c80b723fa16a401b88550106025c12685190a5619341354057806a) (ReplayFast.packedGroup 5 0x600088ac808b014c040400b80163b1201fc18b0101000e00180c6807b000c5e2403b8912020201cc001036500de22b8080806b0004574403380163d1a018c0031fdd00be001800b1fe900ae00081b48053002c803402780163bea012c00b2005008e35d808080431084040400d8b5a0202004c00b011e3a6a003c00b01023a5c35a8e9a80030004040400580063632000c0190d7600040028007000606646988d3b1d2a3bfc3ef87bf04c1001e0008173079a0022002c00103320164002800d000e003a006c0190d6a003200fc0031d21003602c801900020664006950b0d520922006c003001a127c00f803b03f9003600f8059016e093400c80010332008400182f9000206641e2803b02e60f34520800d034e1edc52d96191cfd0086a8580dc803f00040cc8041049a0064354805903b60924b31950b01050076001804100b202dc0aa8c45045e034452d401b8016352a000c00b1d36000c00b80951c8a02040b9807b078a16b40008059016e006c0dc849f003a08b4041808b008208540e882411d2a03f411a8b031f0a15cc7c3401d800601640fd815b093e02dc0dc80fb049a16b403d801d012e06041988bf5021e1b641c891030199007604580df042a090200dc00301023914000805903f6005c04a85ad018e127c35a807b14ca29a435486bb099212f4536801d02d2299a000c0031c8a02042d68017078a007c081800103a65a5400d401f800602040b98017012a031c77f87e321ca007c35d8e9504be0b3414b818f1d19007e040823d003d006e72280171dfe1f7c3df803901c2006c0dc8d01016d006e069801b14b20cbc035401b8006005c7228081120600e435a807b047a027435486bb1d2e1f6c8008ff7295e3fba00bc0811a76005c00cc00b1d35005e35a800e800f1ac400340098012003a002c0030009004e00185b28017000c0058789003601ec0098213093e005c1c281bb038a07240a581f929a9005e009801b001600840018081042605cc03d87890062115c292819d0146052c16d804d0386005c01f832d0052044c72d8233003203dc44740219a76000c748801b00f63a4c00185890036004c0b9800b00463a5c01283e506de0a1c11880211cb6079474c402589ae004c109801b0f12052c73f874100e6080c00a8e5a8047000c2c4801b0026002c3c4865d0e7a4d8c01183e50275008e109807b0f1206c411881eb049e3a640e1968e8027020401184850006006c040878900f6004c019824f0462008c22b800b08aa00ec0c287830db21b4436b90bb02760bb4182824f08aa1a443528113002e009438585eb041a0cbc5fa40238026006c03d8789009a))) (q (ReplayFast.packedGroup 3 0x2c0b98005000245bc7ec94411fed0016003865d001e002c00380051b1e30646c4400b82e6004c006800b004600ca005c0070cba0034007807b0046002a006ce9500260044002823d0002011c699807b001a363c2b98a93006a0ca40214011800e19740128001001e006a005c03f002601940038005001600cc0fd80930052006c8b7802702be192423787db025a0042009c0070056200c3ee916f100a1efc32e8013001e09846c840138056200c3ee916f0332004c011801a8027008401b80450046004c01d402b800a162c073819f00550016002802f004600c2023c0070cba003a002c173000e1974000800f0009) (q (ReplayFast.packedGroup 2 0x396c008801721b6267a004ce45002e004c2c5801b013500060238001001200b400e40098016003c0008047001a002474a804101f600540c0820f18c6092c04180c5000606e436a816b0185006e87780388027057c0064011852e002a007c00503b5003600280b680170004126400580b2000600c802d0046) (ReplayFast.packedGroup 1 0x3000200f400b4003803e0024000c001000a07ea000c0190046011c00180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35730 : (runProg 6 (evenMask 217) (s35730,get4 s35730 0) p35730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6193 u10 10) u34 34) u74 74) u98 98)
  have u89 := (R (R (R (R Z6194 u10 10) u34 34) u74 74) u98 98)
  have u59 := (R (R (R (R Z6195 u10 10) u34 34) u74 74) u98 98)
  have u123 := (R (R (R (R Z6196 u10 10) u34 34) u74 74) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R (R Z7764 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z926,Z4600,Z926,Z926⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5448 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2623,(R (R Z7131 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨Z187,Z3694,Z187,Z187⟩,⟨Z1135,(R (R Z4781 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5791,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R (R Z7239 u10 10) u74 74),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3978 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1379 91),(R (R Z4868 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,Z6848,Z2341,Z2341⟩,⟨(R u121 Z2981 121),Z7365,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z760,Z4272,Z760,Z760⟩,⟨Z1538,(R Z5090 u22 22),Z1538,Z1538⟩,⟨Z2443,Z6978,Z2443,Z2443⟩,⟨(R Z3259 u123 123),(R (R Z7522 u34 34) u98 98),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3524,Z7791,(R u65 Z24 65)⟩,⟨(R u91 Z973 91),Z4688,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1850,(R Z5488 u22 22),Z1850,Z1850⟩,⟨(R (R Z2670 u36 36) u56 56),Z7150,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R Z294 u72 72),Z3763,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1155,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1155,Z1155⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6721 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2889 120),(R (R Z7260 u10 10) u74 74),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z670,(R (R Z4004 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1421 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,Z6881,Z2367,Z2367⟩,⟨(R u57 Z3124 57),(R (R Z7401 u34 34) u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z783,(R Z4344 u22 22),Z783,Z783⟩,⟨(R u27 Z1558 27),Z5147,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2469,Z7006,Z2469,Z2469⟩,⟨(R Z3288 u56 56),(R (R Z7646 u34 34) u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z7817,(R u65 Z64 65)⟩,⟨Z1010,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1010,Z1010⟩,⟨(R u101 Z1890 101),Z5656,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2692 120),(R (R Z7190 u10 10) u74 74),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3818,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1198 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2227 44),(R (R Z6759 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u120 Z2905 120),(R (R Z7284 u10 10) u74 74),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z700,(R (R Z4039 u8 8) u72 72),Z700,Z700⟩,⟨Z1476,Z4990,Z1476,Z1476⟩,⟨Z2388,(R (R Z6911 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3174,(R (R Z7449 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z810,Z4444,Z810,Z810⟩,⟨(R u91 Z1597 91),Z5352,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),(R (R Z7037 u10 10) u74 74),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3307 120),(R (R Z7695 u34 34) u98 98),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,(R (R Z4757 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1959 37),(R Z5754 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z7209 u10 10) u74 74),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3862,Z565,Z565⟩,⟨(R u120 Z1245 120),(R (R Z4848 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z2290 37),Z6805,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2947 57),(R (R Z7333 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z726,Z4136,Z726,Z726⟩,⟨Z1513,Z5026,Z1513,Z1513⟩,⟨Z2421,(R (R Z6936 u34 34) u98 98),Z2421,Z2421⟩,⟨Z3206,Z7475,Z3206,Z3206⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4542,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1642,Z5398,Z1642,Z1642⟩,⟨Z2574,Z7071,Z2574,Z2574⟩,⟨Z3376,(R (R Z7742 u34 34) u98 98),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3473,Z7770,(R u1 Z9 1)⟩,⟨Z931,Z4640,Z931,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5462 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,(R (R Z7135 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨Z191,Z3738,Z191,Z191⟩,⟨Z1140,(R (R Z4786 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R Z2059 u72 72) u103 103),Z5818,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u120 Z2834 120),(R (R Z7245 u10 10) u74 74),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z645,(R (R Z3984 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1388 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),Z6854,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3074 u59 59),Z7369,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z766,Z4296,Z766,Z766⟩,⟨Z1542,(R Z5100 u22 22),Z1542,Z1542⟩,⟨(R u44 Z2447 44),(R (R Z6992 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3264,(R (R Z7528 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,Z7796,(R u65 Z28 65)⟩,⟨(R u91 Z982 91),Z4708,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5494 u22 22),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u120 Z2678 120),Z7165,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z298,Z3784,Z298,Z298⟩,⟨(R u21 Z1164 21),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2172 44),Z6729,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u120 Z2893 120),(R (R Z7264 u10 10) u74 74),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z675,(R (R (R Z4011 u8 8) u36 36) u72 72),Z675,Z675⟩,⟨(R u91 Z1425 91),Z4944,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,(R (R Z6891 u34 34) u98 98),Z2371,Z2371⟩,⟨(R u121 Z3138 121),Z7429,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z790,(R Z4362 u22 22),Z790,Z790⟩,⟨(R u27 Z1566 27),Z5180,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2476,Z7011,Z2476,Z2476⟩,⟨Z3294,(R (R Z7650 u34 34) u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z7836,(R u1 Z89 1)⟩,⟨Z1016,(R (R Z4740 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1898 101),Z5705,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2703 37),(R (R Z7194 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3823,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1206,(R (R Z4827 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u44 Z2235 44),(R (R Z6763 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u120 Z2910 120),(R (R Z7290 u10 10) u74 74),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z707,(R (R Z4046 u8 8) u72 72),Z707,Z707⟩,⟨(R (R Z1495 u85 85) u89 89),Z5001,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2394,(R (R Z6915 u10 10) u74 74),Z2394,Z2394⟩,⟨Z3181,Z7453,Z3181,Z3181⟩⟩,⟨⟨Z819,Z4472,Z819,Z819⟩,⟨Z1615,(R Z5363 u36 36),Z1615,Z1615⟩,⟨Z2537,(R (R Z7044 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3313,Z7701,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,(R (R Z4761 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 Z1969 37),(R Z5763 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2780 120),(R (R Z7213 u10 10) u74 74),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z596,Z3874,Z596,Z596⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z4852 u8 8) u72 72),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u101 Z2304 101),Z6826,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),Z7339,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z738,Z4162,Z738,Z738⟩,⟨(R Z1524 u22 22),Z5033,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2430 u103 103),Z6942,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3210,Z7480,Z3210,Z3210⟩⟩,⟨⟨(R Z905 u22 22),Z4550,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1646,Z5407,Z1646,Z1646⟩,⟨Z2585,Z7083,Z2585,Z2585⟩,⟨Z3384,(R (R Z7746 u34 34) u98 98),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,Z7783,(R u1 Z16 1)⟩,⟨Z935,Z4664,Z935,Z935⟩,⟨(R Z1787 u36 36),(R (R Z5467 u22 22) u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2644 u123 123),Z7140,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3747,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1144 u85 85),(R (R Z4791 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2100 121),Z5845,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2841 120),(R (R (R (R Z7251 u10 10) u34 34) u74 74) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z651,(R (R (R Z3991 u8 8) u22 22) u72 72),Z651,Z651⟩,⟨(R u27 Z1395 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2355 u38 38),Z6860,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3102 u108 108) u123 123),Z7374,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z772,(R Z4316 u22 22),Z772,Z772⟩,⟨Z1546,Z5125,Z1546,Z1546⟩,⟨Z2451,(R (R Z6997 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3270,Z7538,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,Z7806,(R u65 Z32 65)⟩,⟨Z995,Z4726,Z995,Z995⟩,⟨(R (R Z1870 u98 98) u108 108),Z5596,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2683,(R (R (R (R Z7178 u10 10) u34 34) u74 74) u98 98),Z2683,Z2683⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3792,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1182,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1182,Z1182⟩,⟨Z2207,(R (R Z6748 u10 10) u74 74),Z2207,Z2207⟩,⟨(R u120 Z2897 120),(R (R Z7270 u10 10) u74 74),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z685,(R (R Z4018 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1429 91),(R Z4957 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,(R (R Z6901 u10 10) u74 74),Z2377,Z2377⟩,⟨(R u121 Z3149 121),Z7435,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4374,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),Z5201,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2483 u108 108),Z7023,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u120 Z3299 120),Z7673,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3602,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,(R (R Z4744 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5715 u36 36),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u101 Z2729 101),(R (R Z7199 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3833,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R Z4838 u8 8) u72 72),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6775,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2931 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z717,Z4092,Z717,Z717⟩,⟨Z1500,(R Z5012 u36 36),Z1500,Z1500⟩,⟨Z2404,Z6920,Z2404,Z2404⟩,⟨Z3198,Z7458,Z3198,Z3198⟩⟩,⟨⟨(R Z827 u72 72),Z4512,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1622,(R Z5376 u36 36),Z1622,Z1622⟩,⟨Z2554,(R (R Z7049 u10 10) u74 74),Z2554,Z2554⟩,⟨Z3341,Z7728,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3665,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4767 u8 8) u72 72),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u37 Z1973 37),(R Z5771 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2791 120),(R (R Z7229 u10 10) u74 74),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3880,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1351,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1351,Z1351⟩,⟨(R u101 Z2313 101),Z6835,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),(R (R Z7356 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z751,Z4180,Z751,Z751⟩,⟨Z1529,Z5041,Z1529,Z1529⟩,⟨Z2435,(R (R Z6949 u34 34) u98 98),Z2435,Z2435⟩,⟨(R Z3233 u59 59),Z7486,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z911,(R Z4568 u36 36),Z911,Z911⟩,⟨Z1653,Z5417,Z1653,Z1653⟩,⟨(R Z2592 u98 98),Z7109,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3390,(R (R Z7756 u34 34) u98 98),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,Z7787,(R u65 Z20 65)⟩,⟨(R u91 Z964 91),Z4671,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1812 u103 103),(R Z5475 u22 22),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2649,Z7144,Z2649,Z2649⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3753,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1149 21),(R (R Z4796 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2112,Z6713,Z2112,Z2112⟩,⟨(R Z2858 u103 103),(R (R (R (R Z7255 u10 10) u34 34) u74 74) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z665,(R (R Z3996 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1400 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2361,Z6873,Z2361,Z2361⟩,⟨(R u57 Z3111 57),Z7387,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z777,(R (R Z4332 u22 22) u36 36),Z777,Z777⟩,⟨Z1550,Z5141,Z1550,Z1550⟩,⟨Z2455,Z7001,Z2455,Z2455⟩,⟨Z3277,Z7560,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,Z7811,(R u1 Z36 1)⟩,⟨Z1005,Z4732,Z1005,Z1005⟩,⟨(R u37 Z1882 37),Z5625,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2687,(R (R Z7183 u10 10) u74 74),Z2687,Z2687⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3811,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1194,(R (R Z4815 u8 8) u72 72),Z1194,Z1194⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R (R (R Z6754 u10 10) u34 34) u74 74) u98 98),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u120 Z2901 120),(R (R Z7280 u10 10) u74 74),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4024 u8 8) u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u21 Z1455 21),(R Z4963 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2381,(R (R Z6906 u10 10) u74 74),Z2381,Z2381⟩,⟨Z3160,(R (R Z7444 u34 34) u98 98),Z3160,Z3160⟩⟩,⟨⟨Z804,Z4412,Z804,Z804⟩,⟨(R u91 Z1590 91),(R (R Z5317 u22 22) u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2487 u108 108),Z7032,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3303,(R (R Z7688 u34 34) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,(R (R Z4752 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1939 101),Z5736,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2740 101),(R (R Z7204 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3858,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 Z1236 120),(R (R Z4843 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z2281 37),Z6795,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2940 121),Z7304,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z721,Z4116,Z721,Z721⟩,⟨Z1506,(R Z5020 u36 36),Z1506,Z1506⟩,⟨Z2414,Z6928,Z2414,Z2414⟩,⟨Z3202,Z7463,Z3202,Z3202⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4526,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1628,Z5383,Z1628,Z1628⟩,⟨(R Z2564 u34 34),Z7056,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3359,(R (R Z7737 u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3689,Z175,Z175⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4775 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5780 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2795 120),(R (R Z7234 u10 10) u74 74),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z621,Z3890,Z621,Z621⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z6844 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2977 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z755,Z4226,Z755,Z755⟩,⟨Z1534,Z5082,Z1534,Z1534⟩,⟨Z2439,Z6957,Z2439,Z2439⟩,⟨Z3247,Z7506,Z3247,Z3247⟩⟩,⟨⟨Z921,(R Z4584 u36 36),Z921,Z921⟩,⟨Z1657,(R Z5436 u22 22),Z1657,Z1657⟩,⟨Z2604,Z7119,Z2604,Z2604⟩,⟨Z3447,(R (R Z7760 u34 34) u98 98),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R (R Z7765 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z927,Z4616,Z927,Z927⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5452 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2626,(R (R Z7132 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨(R Z188 u72 72),Z3696,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1137,(R (R Z4783 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u120 Z2049 120),Z5793,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R Z2829 u56 56),(R (R Z7240 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3979 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1380 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2342,Z6850,Z2342,Z2342⟩,⟨(R u121 Z2982 121),Z7366,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z761,(R Z4276 u36 36),Z761,Z761⟩,⟨Z1539,(R Z5091 u22 22),Z1539,Z1539⟩,⟨Z2444,(R (R Z6982 u34 34) u98 98),Z2444,Z2444⟩,⟨(R Z3260 u123 123),(R (R Z7523 u34 34) u98 98),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3525,Z7792,(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4692,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1851,(R Z5491 u22 22),Z1851,Z1851⟩,⟨(R (R Z2673 u36 36) u56 56),Z7151,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z3775,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1158,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1158,Z1158⟩,⟨(R (R Z2168 u74 74) u98 98),Z6722,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u120 Z2890 120),(R (R Z7261 u10 10) u74 74),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z671,(R (R Z4006 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1422 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2368,(R (R Z6884 u10 10) u74 74),Z2368,Z2368⟩,⟨(R u121 Z3132 121),(R (R Z7424 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z784,(R Z4348 u22 22),Z784,Z784⟩,⟨(R u27 Z1560 27),Z5175,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2470,Z7007,Z2470,Z2470⟩,⟨(R Z3290 u56 56),(R (R Z7647 u34 34) u98 98),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,Z7833,(R u65 Z67 65)⟩,⟨Z1011,(R (R Z4737 u8 8) u72 72),Z1011,Z1011⟩,⟨(R u101 Z1891 101),Z5674,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2693,(R (R Z7191 u10 10) u74 74),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z450 65),Z3820,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1199,(R (R Z4823 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u44 Z2229 44),(R (R Z6760 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u120 Z2907 120),(R (R Z7285 u10 10) u74 74),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z701,(R (R Z4040 u8 8) u72 72),Z701,Z701⟩,⟨Z1477,Z4991,Z1477,Z1477⟩,⟨Z2389,(R (R Z6912 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3175,(R (R Z7450 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z813,Z4460,Z813,Z813⟩,⟨(R u91 Z1598 91),(R Z5353 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),(R (R Z7039 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3308 120),(R (R Z7696 u34 34) u98 98),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1960 37),(R Z5758 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z7210 u10 10) u74 74),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z570,Z3866,Z570,Z570⟩,⟨(R Z1248 u72 72),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2291 37),(R (R Z6819 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2948 57),Z7334,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z728,Z4146,Z728,Z728⟩,⟨Z1516,Z5027,Z1516,Z1516⟩,⟨Z2424,Z6937,Z2424,Z2424⟩,⟨Z3207,Z7477,Z3207,Z3207⟩⟩,⟨⟨Z883,Z4544,Z883,Z883⟩,⟨Z1643,Z5400,Z1643,Z1643⟩,⟨Z2578,(R (R Z7072 u34 34) u98 98),Z2578,Z2578⟩,⟨Z3378,(R (R Z7743 u34 34) u98 98),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3475,Z7771,(R u1 Z10 1)⟩,⟨Z932,Z4652,Z932,Z932⟩,⟨Z1765,(R (R Z5464 u22 22) u36 36),Z1765,Z1765⟩,⟨Z2639,(R (R Z7136 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨(R Z192 u72 72),Z3742,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1141,(R (R Z4787 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u57 Z2076 57),Z5820,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2836 120),(R (R Z7247 u10 10) u74 74),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z647,(R (R Z3986 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1390 91),(R (R Z4877 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),Z6855,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3099 u108 108) u123 123),Z7371,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z768,Z4304,Z768,Z768⟩,⟨Z1543,Z5115,Z1543,Z1543⟩,⟨(R u44 Z2448 44),(R (R Z6993 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3265,(R (R Z7529 u34 34) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,Z7803,(R u65 Z29 65)⟩,⟨Z985,Z4722,Z985,Z985⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5496 u22 22),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u120 Z2679 120),Z7166,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z300,Z3786,Z300,Z300⟩,⟨Z1173,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1173,Z1173⟩,⟨(R u44 Z2175 44),(R (R Z6731 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u120 Z2894 120),(R (R Z7266 u10 10) u74 74),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z679,(R (R (R Z4012 u8 8) u36 36) u72 72),Z679,Z679⟩,⟨(R u91 Z1426 91),Z4945,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,Z6893,Z2374,Z2374⟩,⟨(R u121 Z3142 121),Z7430,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z793,(R Z4364 u22 22),Z793,Z793⟩,⟨(R u27 Z1570 27),Z5184,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2477,Z7013,Z2477,Z2477⟩,⟨(R u120 Z3295 120),Z7655,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,Z7843,(R u1 Z90 1)⟩,⟨Z1018,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1899 101),(R Z5709 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7196 u10 10) u74 74),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u27 Z524 27),Z3824,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z4830 u8 8) u72 72),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u44 Z2236 44),(R (R Z6769 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u120 Z2911 120),(R (R Z7291 u10 10) u74 74),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z711,(R (R Z4048 u8 8) u72 72),Z711,Z711⟩,⟨(R Z1496 u89 89),Z5003,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2398,(R (R Z6916 u10 10) u74 74),Z2398,Z2398⟩,⟨Z3192,Z7455,Z3192,Z3192⟩⟩,⟨⟨Z822,Z4488,Z822,Z822⟩,⟨Z1617,Z5366,Z1617,Z1617⟩,⟨Z2541,(R (R Z7045 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3319,Z7702,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z1039,(R (R Z4762 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u37 Z1970 37),(R Z5765 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2781 120),(R (R Z7214 u10 10) u74 74),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z608,Z3875,Z608,Z608⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4856 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u101 Z2307 101),(R (R Z6829 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),(R (R Z7343 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,Z4164,Z739,Z739⟩,⟨(R Z1526 u22 22),Z5037,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2432 u103 103),Z6944,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3211,Z7481,Z3211,Z3211⟩⟩,⟨⟨(R Z906 u22 22),Z4552,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1648,Z5411,Z1648,Z1648⟩,⟨(R Z2588 u98 98),(R (R Z7085 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3385,(R (R Z7747 u34 34) u98 98),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3508,Z7784,(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z4666,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1788 u36 36),(R (R Z5470 u22 22) u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2645 u123 123),Z7141,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3749,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1145 u85 85),(R (R Z4792 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2102 121),Z5850,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2845,(R (R (R (R Z7252 u10 10) u34 34) u74 74) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z654,(R (R (R Z3992 u8 8) u22 22) u72 72),Z654,Z654⟩,⟨(R u27 Z1396 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2356,Z6862,Z2356,Z2356⟩,⟨(R (R Z3103 u108 108) u123 123),Z7375,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z773,(R Z4320 u22 22),Z773,Z773⟩,⟨Z1547,Z5127,Z1547,Z1547⟩,⟨(R u44 Z2452 44),(R (R Z6998 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3271,Z7543,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,Z7807,(R u65 Z33 65)⟩,⟨Z1001,Z4727,Z1001,Z1001⟩,⟨(R u37 Z1878 37),Z5599,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2684 120),(R (R Z7179 u10 10) u74 74),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z326 u5 5),Z3794,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1183,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1183,Z1183⟩,⟨Z2214,(R (R Z6749 u10 10) u74 74),Z2214,Z2214⟩,⟨(R u120 Z2898 120),(R (R Z7271 u10 10) u74 74),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z686,(R (R Z4020 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1430 91),(R Z4958 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,(R (R Z6902 u10 10) u74 74),Z2378,Z2378⟩,⟨(R u121 Z3150 121),Z7439,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4376,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),Z5261,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2484 u108 108),Z7025,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3300,Z7674,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3603,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1026,(R (R Z4748 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1933 101),Z5723,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u101 Z2732 101),(R (R Z7200 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3835,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u120 Z1231 120),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6782,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2932 121),Z7298,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4096,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1501,(R Z5013 u36 36),Z1501,Z1501⟩,⟨Z2406,(R (R Z6922 u34 34) u98 98),Z2406,Z2406⟩,⟨Z3199,Z7459,Z3199,Z3199⟩⟩,⟨⟨(R Z828 u72 72),(R Z4516 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1624,(R Z5377 u36 36),Z1624,Z1624⟩,⟨Z2559,(R (R Z7050 u10 10) u74 74),Z2559,Z2559⟩,⟨Z3351,(R (R Z7733 u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3666,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z4768 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u37 Z1974 37),(R Z5772 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2792 120),(R (R Z7230 u10 10) u74 74),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z616 u108 108),Z3881,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R (R Z4860 u8 8) u36 36) u72 72),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u101 Z2316 101),(R (R Z6839 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z752,Z4182,Z752,Z752⟩,⟨Z1530,Z5056,Z1530,Z1530⟩,⟨(R u44 Z2436 44),Z6950,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3234 u59 59),Z7487,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z914,(R Z4572 u36 36),Z914,Z914⟩,⟨Z1654,(R Z5419 u22 22),Z1654,Z1654⟩,⟨(R Z2593 u98 98),Z7113,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3441,(R (R Z7757 u34 34) u98 98),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z7788,(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z4672,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1813 u103 103),(R Z5478 u22 22),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2651,Z7146,Z2651,Z2651⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3754,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1150 21),(R (R Z4797 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2117,(R (R Z6714 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u120 Z2886 120),(R (R (R (R Z7256 u10 10) u34 34) u74 74) u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z666,(R (R Z3998 u8 8) u72 72),Z666,Z666⟩,⟨(R u27 Z1401 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2362,Z6877,Z2362,Z2362⟩,⟨(R u57 Z3112 57),Z7388,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z778,(R Z4339 u22 22),Z778,Z778⟩,⟨Z1552,Z5143,Z1552,Z1552⟩,⟨Z2463,Z7003,Z2463,Z2463⟩,⟨Z3280,(R (R Z7633 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,Z7812,(R u1 Z38 1)⟩,⟨Z1006,(R (R Z4733 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u37 Z1883 37),Z5636,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2688,(R (R Z7185 u10 10) u74 74),Z2688,Z2688⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3814,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1195 u85 85),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6755 u10 10) u74 74),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u120 Z2902 120),(R (R Z7281 u10 10) u74 74),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4028 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u21 Z1461 21),(R Z4964 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2382,(R (R (R (R Z6907 u10 10) u34 34) u74 74) u98 98),Z2382,Z2382⟩,⟨Z3166,(R (R Z7445 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z806,Z4416,Z806,Z806⟩,⟨(R u91 Z1591 91),(R Z5320 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),Z7033,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3304 120),(R (R Z7691 u34 34) u98 98),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,(R (R (R Z4753 u8 8) u22 22) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1940 101),Z5737,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2748 u85 85),(R (R (R (R Z7205 u10 10) u34 34) u74 74) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z555 91),Z3859,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1238,(R (R Z4844 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u37 Z2284 37),(R (R Z6796 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2942 121),Z7306,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4120,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1507,Z5021,Z1507,Z1507⟩,⟨Z2415,Z6930,Z2415,Z2415⟩,⟨Z3203,Z7465,Z3203,Z3203⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4528,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1629,Z5387,Z1629,Z1629⟩,⟨(R Z2565 u34 34),(R (R Z7058 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3372,(R (R Z7738 u34 34) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3690,Z176,Z176⟩,⟨Z1132,(R (R Z4776 u8 8) u72 72),Z1132,Z1132⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5786 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2804,(R (R Z7235 u10 10) u74 74),Z2804,Z2804⟩⟩,⟨⟨Z628,Z3891,Z628,Z628⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2325,(R (R Z6845 u34 34) u98 98),Z2325,Z2325⟩,⟨(R u121 Z2978 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z757,Z4246,Z757,Z757⟩,⟨Z1535,Z5083,Z1535,Z1535⟩,⟨(R u44 Z2440 44),(R (R Z6972 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3251,Z7507,Z3251,Z3251⟩⟩,⟨⟨Z922,(R Z4588 u36 36),Z922,Z922⟩,⟨Z1658,(R Z5441 u22 22),Z1658,Z1658⟩,⟨(R Z2616 u59 59),Z7124,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3449,(R (R Z7761 u34 34) u98 98),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,(R (R Z7766 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z929,Z4620,Z929,Z929⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5457 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2627,(R (R Z7133 u34 34) u98 98),Z2627,Z2627⟩⟩,⟨⟨(R Z189 u72 72),Z3727,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1138,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1138,Z1138⟩,⟨(R u120 Z2051 120),Z5799,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R Z2830 u56 56),(R (R Z7242 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3980 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1381 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,Z6851,Z2345,Z2345⟩,⟨Z2998,Z7367,Z2998,Z2998⟩⟩,⟨⟨Z764,Z4288,Z764,Z764⟩,⟨Z1540,(R (R Z5092 u22 22) u36 36),Z1540,Z1540⟩,⟨Z2445,Z6983,Z2445,Z2445⟩,⟨(R Z3262 u123 123),(R (R Z7525 u34 34) u98 98),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3539,Z7794,(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4700,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1854,(R Z5492 u22 22),Z1854,Z1854⟩,⟨(R u120 Z2674 120),Z7159,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3776,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 Z1160 21),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6723,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2891 120),(R (R Z7262 u10 10) u74 74),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z673,(R (R Z4008 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1423 91),(R Z4906 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2369,Z6886,Z2369,Z2369⟩,⟨(R u121 Z3136 121),Z7426,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z787,(R Z4352 u22 22),Z787,Z787⟩,⟨(R u27 Z1564 27),Z5177,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2471,Z7008,Z2471,Z2471⟩,⟨Z3291,(R (R Z7648 u34 34) u98 98),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3579,Z7834,(R (R Z87 u74 74) u98 98)⟩,⟨Z1013,(R (R Z4738 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u101 Z1892 101),Z5677,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2697,(R (R (R (R Z7192 u10 10) u34 34) u74 74) u98 98),Z2697,Z2697⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3821,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1200 u85 85),(R (R Z4825 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2230 44),(R (R Z6761 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u120 Z2908 120),(R (R Z7286 u10 10) u74 74),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z705,(R (R Z4042 u8 8) u72 72),Z705,Z705⟩,⟨Z1483,(R Z4992 u36 36),Z1483,Z1483⟩,⟨Z2390,(R (R Z6913 u10 10) u74 74),Z2390,Z2390⟩,⟨Z3178,(R (R Z7451 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z815,Z4464,Z815,Z815⟩,⟨Z1606,Z5354,Z1606,Z1606⟩,⟨(R u121 Z2529 121),(R (R Z7041 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3309,Z7697,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1036,(R (R Z4759 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1961 37),(R Z5761 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7211 u10 10) u74 74),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z582,Z3868,Z582,Z582⟩,⟨Z1307,(R (R Z4850 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u37 Z2296 37),Z6820,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2950 57),Z7337,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z733,Z4148,Z733,Z733⟩,⟨Z1519,Z5028,Z1519,Z1519⟩,⟨Z2427,Z6938,Z2427,Z2427⟩,⟨Z3208,Z7478,Z3208,Z3208⟩⟩,⟨⟨Z898,Z4546,Z898,Z898⟩,⟨Z1644,Z5401,Z1644,Z1644⟩,⟨Z2580,Z7073,Z2580,Z2580⟩,⟨Z3380,(R (R Z7744 u34 34) u98 98),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,Z7773,(R u1 Z11 1)⟩,⟨Z933,Z4656,Z933,Z933⟩,⟨Z1782,(R (R Z5465 u22 22) u36 36),Z1782,Z1782⟩,⟨(R Z2641 u123 123),Z7137,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R Z193 u72 72),Z3743,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1142 u85 85),(R (R Z4788 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u57 Z2083 57),Z5822,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u120 Z2837 120),(R (R (R (R Z7248 u10 10) u34 34) u74 74) u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z648,(R (R Z3988 u8 8) u72 72),Z648,Z648⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4880 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2353 u38 38),Z6857,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3100 u123 123),Z7372,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z770,Z4308,Z770,Z770⟩,⟨Z1544,Z5116,Z1544,Z1544⟩,⟨Z2449,(R (R Z6995 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3267,(R (R Z7530 u34 34) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,Z7804,(R u65 Z30 65)⟩,⟨Z989,Z4723,Z989,Z989⟩,⟨(R Z1867 u98 98),(R Z5507 u22 22),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2680 120),(R (R Z7173 u10 10) u74 74),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3787,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1180,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1180,Z1180⟩,⟨(R u44 Z2179 44),(R (R Z6738 u34 34) u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u120 Z2895 120),(R (R Z7267 u10 10) u74 74),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z680,(R (R Z4014 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1427 91),(R Z4953 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2375,Z6896,Z2375,Z2375⟩,⟨(R u121 Z3143 121),Z7432,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z796,(R Z4366 u22 22),Z796,Z796⟩,⟨(R u27 Z1571 27),Z5191,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2481,Z7014,Z2481,Z2481⟩,⟨Z3297,Z7656,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3598,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,(R (R Z4742 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1901 101),(R Z5710 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2714 37),(R (R Z7197 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3825,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z4831 u8 8) u72 72),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u44 Z2239 44),Z6770,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2916 57),(R (R Z7292 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z712,Z4080,Z712,Z712⟩,⟨(R (R Z1498 u85 85) u89 89),Z5010,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2401,Z6917,Z2401,Z2401⟩,⟨Z3193,Z7456,Z3193,Z3193⟩⟩,⟨⟨(R Z824 u72 72),Z4504,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1620,Z5370,Z1620,Z1620⟩,⟨Z2548,(R (R Z7047 u10 10) u74 74),Z2548,Z2548⟩,⟨Z3326,Z7703,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3661,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1040,(R (R Z4765 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1971 37),(R Z5767 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2783 120),(R (R Z7227 u10 10) u74 74),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3876,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1344,(R (R Z4857 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u101 Z2310 101),Z6830,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2955 57),(R (R Z7353 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z747,Z4171,Z747,Z747⟩,⟨Z1527,Z5039,Z1527,Z1527⟩,⟨(R Z2433 u103 103),Z6945,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3219,Z7482,Z3219,Z3219⟩⟩,⟨⟨(R Z909 u22 22),(R Z4556 u36 36),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1649,Z5415,Z1649,Z1649⟩,⟨(R Z2590 u98 98),Z7090,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3386,(R (R Z7754 u34 34) u98 98),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3509,Z7785,(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z945 27),Z4667,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1789 u36 36),(R (R Z5471 u22 22) u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2646 u123 123),Z7142,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z247,Z3750,Z247,Z247⟩,⟨Z1147,(R (R Z4793 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u121 Z2106 121),Z5851,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2847,(R (R (R (R Z7253 u10 10) u34 34) u74 74) u98 98),Z2847,Z2847⟩⟩,⟨⟨Z657,(R (R Z3994 u8 8) u72 72),Z657,Z657⟩,⟨(R u27 Z1398 27),(R (R Z4884 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,Z6869,Z2358,Z2358⟩,⟨Z3105,Z7376,Z3105,Z3105⟩⟩,⟨⟨Z774,(R Z4322 u22 22),Z774,Z774⟩,⟨Z1548,Z5136,Z1548,Z1548⟩,⟨(R u44 Z2453 44),(R (R Z6999 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3274,Z7552,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z7808,(R u65 Z34 65)⟩,⟨Z1002,Z4728,Z1002,Z1002⟩,⟨(R u37 Z1879 37),Z5600,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2685 120),(R (R Z7180 u10 10) u74 74),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z343,Z3799,Z343,Z343⟩,⟨Z1184,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1184,Z1184⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6750 u10 10) u74 74),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u120 Z2899 120),(R (R Z7278 u10 10) u74 74),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z687,(R (R Z4022 u8 8) u72 72),Z687,Z687⟩,⟨Z1446,(R Z4959 u22 22),Z1446,Z1446⟩,⟨Z2379,(R (R Z6903 u10 10) u74 74),Z2379,Z2379⟩,⟨Z3155,Z7440,Z3155,Z3155⟩⟩,⟨⟨(R Z802 u8 8),Z4394,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),Z5282,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2485,Z7026,Z2485,Z2485⟩,⟨(R u120 Z3301 120),Z7676,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1027,(R (R Z4749 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1934 101),Z5730,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u101 Z2734 101),(R (R Z7201 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3841,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1232,(R (R Z4840 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2276,(R (R Z6783 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u121 Z2933 121),Z7302,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4112,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1503,(R Z5014 u36 36),Z1503,Z1503⟩,⟨Z2411,Z6923,Z2411,Z2411⟩,⟨Z3200,Z7460,Z3200,Z3200⟩⟩,⟨⟨(R Z829 u72 72),Z4520,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1626,(R Z5379 u36 36),Z1626,Z1626⟩,⟨(R Z2562 u34 34),(R (R Z7051 u10 10) u74 74),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3352,(R (R Z7735 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3668,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4770 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2011,(R Z5774 u36 36),Z2011,Z2011⟩,⟨(R u120 Z2793 120),(R (R Z7232 u10 10) u74 74),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3883,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1355 u89 89),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2317 101),(R (R Z6842 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2975 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,Z4184,Z753,Z753⟩,⟨Z1532,(R Z5058 u22 22),Z1532,Z1532⟩,⟨Z2437,Z6951,Z2437,Z2437⟩,⟨(R Z3236 u59 59),Z7488,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z918,(R Z4580 u36 36),Z918,Z918⟩,⟨Z1655,(R Z5431 u22 22),Z1655,Z1655⟩,⟨Z2594,Z7114,Z2594,Z2594⟩,⟨Z3443,(R (R Z7758 u34 34) u98 98),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,Z7789,(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z4676,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1814 u103 103),(R Z5481 u22 22),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2656,Z7147,Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3756,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u21 Z1151 21),(R (R Z4798 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6717,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2887 120),(R (R Z7257 u10 10) u74 74),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z668,(R (R Z4000 u8 8) u72 72),Z668,Z668⟩,⟨(R u27 Z1402 27),(R (R Z4896 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2365,Z6879,Z2365,Z2365⟩,⟨(R u57 Z3117 57),Z7394,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z780,(R Z4342 u22 22),Z780,Z780⟩,⟨Z1553,Z5145,Z1553,Z1553⟩,⟨Z2464,Z7004,Z2464,Z2464⟩,⟨Z3283,(R (R Z7643 u34 34) u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7815,(R u1 Z41 1)⟩,⟨Z1008,(R (R Z4734 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u37 Z1885 37),Z5654,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2690 120),(R (R Z7187 u10 10) u74 74),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3816,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1196 u85 85),(R (R Z4817 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2224 44),(R (R Z6756 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u120 Z2903 120),(R (R Z7282 u10 10) u74 74),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z695,(R (R Z4032 u8 8) u72 72),Z695,Z695⟩,⟨(R u21 Z1467 21),(R Z4965 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2383,(R (R Z6908 u10 10) u74 74),Z2383,Z2383⟩,⟨Z3172,(R (R Z7447 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z807,Z4424,Z807,Z807⟩,⟨(R u91 Z1592 91),(R Z5321 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2499 57),Z7035,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u120 Z3305 120),(R (R Z7692 u34 34) u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,(R (R Z4755 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 Z1941 101),Z5745,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,(R (R Z7206 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z557 91),Z3860,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u120 Z1240 120),(R (R Z4846 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z2285 37),Z6800,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7308,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4130 u22 22),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1510,Z5022,Z1510,Z1510⟩,⟨Z2418,Z6931,Z2418,Z2418⟩,⟨Z3204,Z7466,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z859 65),Z4532,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1635,Z5390,Z1635,Z1635⟩,⟨(R Z2567 u34 34),Z7059,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3373,(R (R Z7739 u34 34) u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z182,Z3691,Z182,Z182⟩,⟨Z1133,(R (R Z4777 u8 8) u72 72),Z1133,Z1133⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5789,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2806,(R (R Z7237 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨Z634,(R (R Z3974 u8 8) u72 72),Z634,Z634⟩,⟨(R u27 Z1364 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2329,(R (R Z6846 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u121 Z2979 121),Z7362,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4250,Z758,Z758⟩,⟨Z1536,Z5085,Z1536,Z1536⟩,⟨(R u44 Z2441 44),Z6976,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3257,(R (R Z7512 u34 34) u98 98),Z3257,Z3257⟩⟩,⟨⟨Z923,Z4592,Z923,Z923⟩,⟨Z1659,(R Z5443 u22 22),Z1659,Z1659⟩,⟨(R Z2618 u59 59),(R (R Z7128 u34 34) u98 98),(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3456,(R (R Z7762 u34 34) u98 98),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R (R Z7768 u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z930,Z4624,Z930,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5461 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2630,(R (R Z7134 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R Z190 u72 72),Z3729,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1139,(R (R Z4785 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u120 Z2054 120),Z5817,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2833 120),(R (R Z7243 u10 10) u74 74),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z3982 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1387 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,Z6853,Z2348,Z2348⟩,⟨(R u44 Z3069 44),Z7368,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z765,Z4292,Z765,Z765⟩,⟨Z1541,(R Z5095 u22 22),Z1541,Z1541⟩,⟨(R u44 Z2446 44),Z6986,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3263 u123 123),(R (R Z7526 u34 34) u98 98),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,Z7795,(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4704,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1863,(R Z5493 u22 22),Z1863,Z1863⟩,⟨Z2676,Z7162,Z2676,Z2676⟩⟩,⟨⟨(R Z297 u72 72),Z3780,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1162 21),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2170,Z6727,Z2170,Z2170⟩,⟨(R u120 Z2892 120),(R (R Z7263 u10 10) u74 74),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z674,(R (R (R Z4010 u8 8) u36 36) u72 72),Z674,Z674⟩,⟨(R u91 Z1424 91),Z4943,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2370,Z6887,Z2370,Z2370⟩,⟨(R u121 Z3137 121),Z7428,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z789,(R Z4360 u22 22),Z789,Z789⟩,⟨(R u27 Z1565 27),Z5178,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2475,Z7010,Z2475,Z2475⟩,⟨(R u120 Z3292 120),(R (R Z7649 u34 34) u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7835,Z88⟩,⟨Z1015,(R (R Z4739 u8 8) u72 72),Z1015,Z1015⟩,⟨(R u101 Z1893 101),Z5691,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2700,(R (R Z7193 u10 10) u74 74),Z2700,Z2700⟩⟩,⟨⟨Z512,Z3822,Z512,Z512⟩,⟨Z1201,(R (R Z4826 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u44 Z2233 44),(R (R Z6762 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u120 Z2909 120),(R (R Z7289 u10 10) u74 74),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z706,(R (R Z4044 u8 8) u72 72),Z706,Z706⟩,⟨(R (R Z1494 u85 85) u89 89),Z4993,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2392,(R (R Z6914 u10 10) u74 74),Z2392,Z2392⟩,⟨Z3180,(R (R Z7452 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z816,Z4468,Z816,Z816⟩,⟨Z1608,Z5356,Z1608,Z1608⟩,⟨(R u121 Z2532 121),(R (R (R (R Z7043 u10 10) u34 34) u74 74) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u120 Z3310 120),Z7700,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,(R (R Z4760 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1962 37),(R Z5762 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7212 u10 10) u74 74),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u44 Z583 44),Z3873,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1329 u25 25),(R (R Z4851 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2299,Z6823,Z2299,Z2299⟩,⟨(R u57 Z2951 57),Z7338,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z735,Z4154,Z735,Z735⟩,⟨(R Z1521 u22 22),Z5029,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2429 u103 103),Z6941,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3209,Z7479,Z3209,Z3209⟩⟩,⟨⟨(R Z904 u22 22),Z4548,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1645,Z5402,Z1645,Z1645⟩,⟨Z2582,Z7074,Z2582,Z2582⟩,⟨Z3382,(R (R Z7745 u34 34) u98 98),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,Z7782,(R u1 Z15 1)⟩,⟨Z934,Z4662,Z934,Z934⟩,⟨(R Z1786 u36 36),(R (R Z5466 u22 22) u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2642 u123 123),Z7139,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3746,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1143 u85 85),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2093 121),Z5844,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2839 120),(R (R (R (R Z7249 u10 10) u34 34) u74 74) u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z650,(R (R (R Z3990 u8 8) u22 22) u72 72),Z650,Z650⟩,⟨Z1394,(R (R Z4881 u8 8) u72 72),Z1394,Z1394⟩,⟨(R Z2354 u38 38),Z6858,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R (R Z3101 u108 108) u123 123),Z7373,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z771,Z4312,Z771,Z771⟩,⟨Z1545,Z5124,Z1545,Z1545⟩,⟨Z2450,(R (R Z6996 u34 34) u98 98),Z2450,Z2450⟩,⟨Z3268,Z7536,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7805,(R u65 Z31 65)⟩,⟨Z992,Z4724,Z992,Z992⟩,⟨(R (R Z1868 u98 98) u108 108),Z5591,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2681,(R (R Z7177 u10 10) u74 74),Z2681,Z2681⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3789,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1181,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1181,Z1181⟩,⟨Z2185,Z6744,Z2185,Z2185⟩,⟨(R u120 Z2896 120),(R (R Z7269 u10 10) u74 74),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z681,(R (R Z4016 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1428 91),(R (R Z4956 u22 22) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z6897,Z2376,Z2376⟩,⟨(R u121 Z3144 121),(R (R Z7434 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4368 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1572 27),Z5199,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2482 u108 108),Z7015,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u120 Z3298 120),Z7662,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3599,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1021,(R (R Z4743 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1902 101),(R Z5714 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7198 u10 10) u74 74),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z4836 u8 8) u72 72),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u44 Z2242 44),Z6771,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7296,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z713,Z4088,Z713,Z713⟩,⟨(R (R Z1499 u85 85) u89 89),Z5011,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2402,Z6918,Z2402,Z2402⟩,⟨Z3194,Z7457,Z3194,Z3194⟩⟩,⟨⟨(R Z825 u72 72),Z4508,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1621,Z5372,Z1621,Z1621⟩,⟨Z2552,(R (R Z7048 u10 10) u74 74),Z2552,Z2552⟩,⟨Z3339,Z7704,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3663,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1041,(R (R Z4766 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u37 Z1972 37),(R Z5769 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2790 120),(R (R (R (R Z7228 u10 10) u34 34) u74 74) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3879,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1348,(R (R Z4858 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u101 Z2311 101),Z6833,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2956 57),(R (R Z7354 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z749,Z4178,Z749,Z749⟩,⟨Z1528,Z5040,Z1528,Z1528⟩,⟨(R Z2434 u103 103),Z6947,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3225,Z7485,Z3225,Z3225⟩⟩,⟨⟨Z910,(R Z4560 u36 36),Z910,Z910⟩,⟨Z1651,Z5416,Z1651,Z1651⟩,⟨(R Z2591 u98 98),(R (R Z7108 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3388,(R (R Z7755 u34 34) u98 98),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,Z7786,(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z4668,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,(R Z5474 u22 22),Z1799,Z1799⟩,⟨Z2647,Z7143,Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3752,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1148,(R (R Z4794 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u121 Z2109 121),Z5852,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2850,(R (R (R (R Z7254 u10 10) u34 34) u74 74) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z660,(R (R Z3995 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1399 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2359,Z6870,Z2359,Z2359⟩,⟨(R u57 Z3106 57),Z7384,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z776,(R Z4328 u22 22),Z776,Z776⟩,⟨Z1549,Z5140,Z1549,Z1549⟩,⟨(R u44 Z2454 44),(R (R Z7000 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3276,Z7555,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7809,Z35⟩,⟨Z1003,Z4730,Z1003,Z1003⟩,⟨(R u37 Z1880 37),Z5601,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2686 120),(R (R Z7182 u10 10) u74 74),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3810,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1193,(R (R Z4814 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6752 u10 10) u74 74),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u120 Z2900 120),(R (R Z7279 u10 10) u74 74),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z691,(R (R Z4023 u8 8) u72 72),Z691,Z691⟩,⟨Z1447,(R Z4960 u22 22),Z1447,Z1447⟩,⟨Z2380,(R (R Z6905 u10 10) u74 74),Z2380,Z2380⟩,⟨Z3158,Z7442,Z3158,Z3158⟩⟩,⟨⟨(R Z803 u8 8),Z4396,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),Z5292,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2486 u108 108),Z7027,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3302,Z7678,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1028,(R (R Z4750 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1935 101),Z5735,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u101 Z2738 101),(R (R Z7203 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3854,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u120 Z1234 120),(R (R Z4842 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z2278 37),Z6784,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),Z7303,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4114,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1504,(R Z5018 u36 36),Z1504,Z1504⟩,⟨Z2412,Z6924,Z2412,Z2412⟩,⟨Z3201,Z7462,Z3201,Z3201⟩⟩,⟨⟨Z830,Z4524,Z830,Z830⟩,⟨Z1627,Z5382,Z1627,Z1627⟩,⟨Z2563,Z7053,Z2563,Z2563⟩,⟨Z3353,(R (R Z7736 u34 34) u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3670,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z4773 u8 8) u72 72),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5776 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2794 120),(R (R Z7233 u10 10) u74 74),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z618,Z3888,Z618,Z618⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u101 Z2320 101),(R (R Z6843 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2976 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,Z4210,Z754,Z754⟩,⟨Z1533,(R Z5078 u36 36),Z1533,Z1533⟩,⟨Z2438,Z6954,Z2438,Z2438⟩,⟨Z3245,(R (R Z7502 u34 34) u98 98),Z3245,Z3245⟩⟩,⟨⟨Z920,(R Z4583 u36 36),Z920,Z920⟩,⟨Z1656,(R Z5432 u22 22),Z1656,Z1656⟩,⟨Z2600,(R (R Z7118 u34 34) u98 98),Z2600,Z2600⟩,⟨Z3446,(R (R Z7759 u34 34) u98 98),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,Z7790,(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4684,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1817 u103 103),(R Z5487 u22 22),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,Z7149,Z2662,Z2662⟩⟩,⟨⟨Z290,Z3757,Z290,Z290⟩,⟨(R u21 Z1152 21),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6719,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2888 120),(R (R Z7259 u10 10) u74 74),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z669,(R (R Z4002 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1403 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2366,Z6880,Z2366,Z2366⟩,⟨(R u57 Z3118 57),Z7400,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z781,(R Z4343 u22 22),Z781,Z781⟩,⟨(R u27 Z1554 27),Z5146,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z7005,Z2465,Z2465⟩,⟨(R Z3285 u56 56),(R (R Z7644 u34 34) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,Z7816,(R u65 Z62 65)⟩,⟨Z1009,(R (R Z4735 u8 8) u72 72),Z1009,Z1009⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5655,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2691 120),(R (R Z7188 u10 10) u74 74),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3817,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1197 u85 85),(R (R Z4818 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2226 44),(R (R Z6758 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u120 Z2904 120),(R (R Z7283 u10 10) u74 74),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z699,(R (R Z4038 u8 8) u72 72),Z699,Z699⟩,⟨(R Z1470 u25 25),Z4980,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2385,(R (R Z6909 u10 10) u74 74),Z2385,Z2385⟩,⟨Z3173,(R (R Z7448 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z809,Z4428,Z809,Z809⟩,⟨(R u91 Z1596 91),Z5333,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z7036,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3306,(R (R Z7693 u34 34) u98 98),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1032,(R (R Z4756 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1957 u98 98),(R Z5753 u36 36),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7207 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z560,Z3861,Z560,Z560⟩,⟨(R u120 Z1242 120),(R (R Z4847 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z2287 37),Z6804,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2946,(R (R Z7310 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z724,(R Z4131 u22 22),Z724,Z724⟩,⟨Z1512,Z5023,Z1512,Z1512⟩,⟨Z2420,Z6935,Z2420,Z2420⟩,⟨Z3205,Z7474,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z866 65),Z4536,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1640,Z5394,Z1640,Z1640⟩,⟨Z2568,Z7060,Z2568,Z2568⟩,⟨Z3375,(R (R Z7740 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z183,Z3692,Z183,Z183⟩,⟨Z1134,(R (R Z4778 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5790,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2824,(R (R (R (R Z7238 u10 10) u34 34) u74 74) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3976 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2339,(R (R Z6847 u34 34) u98 98),Z2339,Z2339⟩,⟨(R u121 Z2980 121),Z7364,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z759,(R Z4256 u22 22),Z759,Z759⟩,⟨Z1537,(R Z5089 u22 22),Z1537,Z1537⟩,⟨(R u44 Z2442 44),Z6977,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3258 u123 123),Z7516,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z924,Z4596,Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5446 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2619 u59 59),(R (R Z7129 u34 34) u98 98),(R Z2619 u59 59),(R Z2619 u59 59)⟩,⟨Z3463,(R (R Z7763 u34 34) u98 98),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35730 ok35730)
