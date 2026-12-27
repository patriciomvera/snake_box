import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 1044923081460154400) (lf 57349)) (node (lf 7181033517) (lf 1144021520621748288) (lf 7181033517) (lf 7181033517)) (node (lf 8486430125394151096454) (lf 1117018059967332380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478821) (lf 990900775847247923) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 110512261177481) (lf 3178861) (lf 130857453863016) (lf 110512261177481)) (node (lf 132503030849681) (lf 963857191340261406) (lf 132503030849681) (lf 132503030849681)) (node (lf 51132995625029) (lf 131954818514988) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007219) (lf 8707709954294892953608) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 138551552508028) (lf 9445732872617296904260) (lf 14429659287)) (node (lf 12416524441) (lf 756688302966538264) (lf 12416524441) (lf 12416524441)) (node (lf 138553297895628) (lf 1080981572540874836) (lf 138553297895628) (lf 138553297895628)) (node (lf 9372081034554964132026) (lf 9445525676248111906828) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999887088878043286) (lf 131954482937896) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12819325087) (lf 1026907583170199580) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611234) (lf 12013928496) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002353) (lf 7305757414586021543962) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1138823) (lf 3506487) (lf 108863462883376) (lf 1138823)) (node (lf 33538393350157) (lf 131955758227542) (lf 33538393350157) (lf 33538393350157)) (node (lf 876611) (lf 9297969747952281223198) (lf 876611) (lf 876611)) (node (lf 9298240007368016167116) (lf 1112511168515915868) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95117487743109) (lf 3408249) (lf 8781532981377116962864) (lf 95117487743109)) (node (lf 8855301943827363070096) (lf 837764098355052588) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1108007568553951430) (lf 9298194936729743179822) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 9445723832432693313544) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393353) (lf 1026904287253135384) (lf 9445795924111591833670) (lf 12416393353)) (node (lf 35738222026781) (lf 7822131139562495524888) (lf 35738222026781) (lf 35738222026781)) (node (lf 1004422578034032798) (lf 806221308240166920) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 139105067180221) (lf 8707754992490189996044) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677910161) (lf 1116987274916986924) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691421857) (lf 837764092583575580) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394310) (lf 2023504) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195139) (lf 1062934181703188506) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122437) (lf 3293509) (lf 140750105870396) (lf 1122437)) (node (lf 7449485359) (lf 1144040762276560998) (lf 7449485359) (lf 7449485359)) (node (lf 1925259) (lf 8486276985408123666472) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 8781280757807751200776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97317584773261) (lf 3441023) (lf 8781641067768174051376) (lf 97317584773261)) (node (lf 1564857) (lf 109963243552820) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 9150539925943575281722) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 8559982881516640485388) (lf 991351) (lf 991351))) (node (node (lf 981871590588432522) (lf 13422911516) (lf 8707863122861712195676) (lf 981871590588432522)) (node (lf 68723570745373) (lf 7896017195049270280216) (lf 68723570745373) (lf 68723570745373)) (node (lf 1056861) (lf 16577036300) (lf 1056861) (lf 1056861)) (node (lf 9335178535360133824700) (lf 9445732841830971326476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766243) (lf 1144021519413788718) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595480224) (lf 131953072652316) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835915977) (lf 16577839214) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 122056528871456) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3293521) (lf 14764703824) (lf 13355901063)) (node (lf 26941189365801) (lf 94567664025628) (lf 26941189365801) (lf 26941189365801)) (node (lf 647239) (lf 9298185926231953539112) (lf 647239) (lf 647239)) (node (lf 141303419314353) (lf 96766150443016) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147957893) (lf 102264246198330) (lf 8560181070686570725444) (lf 12147957893)) (node (lf 3825639465) (lf 138551888052348) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 1144046259633373248) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 107761535320076) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1302559) (lf 963857191004717086) (lf 1302559) (lf 1302559)) (node (lf 1135012671898681516) (lf 9150548914451132366872) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 59930162520133) (lf 846761400327438362) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099733975230) (lf 108861986488346) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 89464347826477860678582280) (lf 1116999922454822970) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125908377247941) (lf 131954280759324) (lf 125908377247941) (lf 125908377247941)) (node (lf 9150666052578913616040) (lf 1112496872717058108) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391773) (lf 8707709967489032486944) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3260721) (lf 8191345248612301635616) (lf 155655)) (node (lf 1342104577880981538) (lf 125357748936804) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 110514274869385) (lf 136355548954652) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441399517228) (lf 135804450734160) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7379454313395251101828) (lf 3342701) (lf 140753461313646) (lf 7379454313395251101828)) (node (lf 106114751766673) (lf 1144001176435408926) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804051) (lf 1080989266438029356) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 8781532959386884407304) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 711652313336627224) (lf 9445804930211334963268) (lf 14429708439)) (node (lf 4094124059) (lf 837753097467166744) (lf 4094124059) (lf 4094124059)) (node (lf 8523604047) (lf 1080990369707769956) (lf 8523604047) (lf 8523604047)) (node (lf 70926889492541) (lf 8191201122429109239820) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 999903581552459926) (lf 1144021519011135528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 783718697226534940) (lf 17114325151) (lf 17114325151)) (node (lf 1099008067021611204) (lf 12617932860) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304358904001) (lf 8781496940485470027802) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1204363) (lf 3506491) (lf 127555160834096) (lf 1204363)) (node (lf 103915728511117) (lf 1035953271707844708) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679555) (lf 7822284265248361283614) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 1153057309863182440) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 8191246178216592326704) (lf 7527046280383705464964)) (node (lf 417811) (lf 1026915282704957484) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 900822192135553076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 9445777875628221857800) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044376608787) (lf 1116999920173121560) (lf 1071977664975962192) (lf 17044376608787)) (node (lf 68723570860085) (lf 9150296712871999160344) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 1112485874110955528) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719037) (lf 999876089399083020) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105563922088088) (lf 1144021519279570988) (lf 105563922088088) (lf 105563922088088)) (node (lf 141300197744801) (lf 1026915279751708700) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 16577691740) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 8560280126788628873242) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3227975) (lf 122058944790596) (lf 1613957)) (node (lf 385063) (lf 138554572824700) (lf 385063) (lf 385063)) (node (lf 13758931085) (lf 8486313014205142695976) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762365821102) (lf 7305604282303086018568) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 96766755176584) (lf 102263910064186) (lf 9445795912016963928112) (lf 96766755176584)) (node (lf 1564851) (lf 954865385248292922) (lf 1564851) (lf 1564851)) (node (lf 8255135771) (lf 9150611983537613340730) (lf 8255135771) (lf 8255135771)) (node (lf 2040055) (lf 87970325725196) (lf 2040055) (lf 2040055))) (node (node (lf 33537319477275) (lf 117657073008668) (lf 9445777921807710224476) (lf 33537319477275)) (node (lf 139101174472891) (lf 900822190256504856) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657805345) (lf 1112492471449255948) (lf 8657805345) (lf 8657805345)) (node (lf 115457138711704186634747998) (lf 87971265249306) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11745419427) (lf 131954483036212) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 864790088797028380) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 1112496871911751728) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244303) (lf 140748226822176) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666164741) (lf 3178845) (lf 15972810832) (lf 22541666164741)) (node (lf 11215908654132681343016) (lf 13422952476) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14966972615) (lf 9371981909726180720680) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011731837104) (lf 9127460872) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 116558434287748) (lf 13423370384) (lf 990899676335702084) (lf 116558434287748)) (node (lf 4362543129) (lf 1135023663994601556) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605853) (lf 1117010368754810966) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 122055186694156) (lf 8389615675) (lf 8389615675))) (node (node (lf 6375612447) (lf 1144021518340046878) (lf 6375612447) (lf 6375612447)) (node (lf 4362592287) (lf 9298185917435860516888) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280644) (lf 135800021450778) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841401) (lf 127553684439066) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 101716705222793) (lf 954870336271843392) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 136352864600092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8255283307) (lf 999902477677985843) (lf 8255283307) (lf 8255283307)) (node (lf 3408159) (lf 8560172043696106668064) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 9445723845626832846880) (lf 548883)) (node (lf 1342130966965370914) (lf 136352865214584) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 110514207752328) (lf 1144050653250650140) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057873069) (lf 129754385449040) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155211) (lf 3309935) (lf 8707709976285125509168) (lf 1155211)) (node (lf 132504104607913) (lf 864783497096069160) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443482325) (lf 7822257252446690033710) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 990866690986868744) (lf 1859763) (lf 1859763))) (node (node (lf 2214797321) (lf 878296495538143256) (lf 1062958370958999622) (lf 2214797321)) (node (lf 855787295844221082) (lf 1035911484024258584) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612375) (lf 1117024664285020260) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 882782498147827724) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214846489) (lf 864785695783780396) (lf 2214846489) (lf 2214846489)) (node (lf 70922862567457) (lf 954855485616750620) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214755541699262988326) (lf 13154312260) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141303956250817) (lf 8560172040397571784730) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597587) (lf 3408193) (lf 107764756545596) (lf 1597587)) (node (lf 103365905588364) (lf 1117018065000661092) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695939) (lf 9150539910550412492830) (lf 1695939) (lf 1695939)) (node (lf 13503584176538450182222) (lf 6936606350433440595976) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5301985311) (lf 3391869) (lf 999895880608383024) (lf 5301985311)) (node (lf 1466515) (lf 810743600102408238) (lf 1466515) (lf 1466515)) (node (lf 991319) (lf 1144024268595511348) (lf 991319) (lf 991319)) (node (lf 16712114357) (lf 5903651734897633214476) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738724379) (lf 94567328481308) (lf 1071978764487606352) (lf 50031738724379)) (node (lf 35738221977645) (lf 8486258962213521129496) (lf 35738221977645) (lf 35738221977645)) (node (lf 6376103969) (lf 990866692798906376) (lf 6376103969) (lf 6376103969)) (node (lf 139104664527069) (lf 1152998479011381260) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 109962840858670) (lf 319523) (lf 319523)) (node (lf 141300197728417) (lf 1135001672419213340) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500738601) (lf 15570722920) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178761) (lf 9445777885523826507802) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 140750642741316) (lf 2617319431)) (node (lf 131404458762415) (lf 1144050654123114616) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062970472097415308) (lf 9297996775047603634216) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419363565) (lf 87970057289736) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 86871083409438) (lf 8707746011679214305340) (lf 1204243)) (node (lf 1564823) (lf 1135009370343440442) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 1117024661466447930) (lf 16846135515) (lf 16846135515)) (node (lf 8658034793) (lf 720652911562194956) (lf 8658034793) (lf 8658034793))) (node (node (lf 51131384569883) (lf 16107724828) (lf 9445795937305731367006) (lf 51131384569883)) (node (lf 106115557138605) (lf 9150422813661565763608) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657707041) (lf 1112497969007476748) (lf 8657707041) (lf 8657707041)) (node (lf 141304358985951) (lf 720660608143589402) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15503515783) (lf 1144021519816441908) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 1116991671687872540) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 135801497845808) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408153) (lf 8117360113933724549152) (lf 3408153) (lf 3408153)))) (node (node (node (lf 84122371432583) (lf 3391845) (lf 129757136912476) (lf 84122371432583)) (node (lf 97318524526761) (lf 126453501706268) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1080959579623637036) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 129751499767816) (lf 958563) (lf 958563))) (node (node (lf 116560313385092) (lf 125353990381668) (lf 1071964470836330564) (lf 116560313385092)) (node (lf 8120639513) (lf 131956697333860) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 1117018065336205412) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 140746884644876) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614550798358) (lf 878307491728326696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 9298275989428408090648) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418583777348) (lf 12013797408) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023808577) (lf 6936768489915630878746) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 828759099802173576) (lf 1035935129564659776) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027664488512300269574) (lf 1144030862041055260) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909419) (lf 1112516664463523908) (lf 909419) (lf 909419)) (node (lf 3408169) (lf 891800692518862880) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 9445795903220870905888) (lf 1138821)) (node (lf 7315267629) (lf 1026937272601968724) (lf 7315267629) (lf 7315267629)) (node (lf 127556839309448) (lf 6862999530218191224862) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057823917) (lf 140746078945331) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 147336437276676) (lf 3473779) (lf 8117450194722365145136) (lf 147336437276676)) (node (lf 8855301943827497320616) (lf 131952670801960) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839151175) (lf 131954818531374) (lf 5839151175) (lf 5839151175)) (node (lf 8389599349) (lf 1152996279988125704) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893321) (lf 109964250251288) (lf 8707854103567829532742) (lf 10268893321)) (node (lf 1126004372998078618) (lf 6420178589958019465240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122609976598687) (lf 9298276032309361573990) (lf 122609976598687) (lf 122609976598687)) (node (lf 114852675792886373586534460) (lf 9445615748240659480588) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346525) (lf 1026927928967725100) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 1116985074618007580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777063) (lf 16577511494) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157564759124345024) (lf 8781541976481743814682) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 872488965) (lf 3178821) (lf 122058407919676) (lf 872488965)) (node (lf 129754989961356) (lf 1144039662764933220) (lf 129754989961356) (lf 129754989961356)) (node (lf 1794243) (lf 9150620975343705309214) (lf 1794243) (lf 1794243)) (node (lf 140203907735783) (lf 8117197971152999383048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 148439304618014) (lf 3539325) (lf 1153018270220681264) (lf 148439304618014)) (node (lf 16443220149) (lf 1035923581471342638) (lf 16443220149) (lf 16443220149)) (node (lf 696345) (lf 1026930678686318650) (lf 696345) (lf 696345)) (node (lf 16443547861) (lf 7305604284502109274124) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426501156891) (lf 98965375057948) (lf 1071986461069115472) (lf 10404369013426501156891)) (node (lf 68723839311917) (lf 9150359763266782461976) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657821777) (lf 1112473779751305228) (lf 8657821777) (lf 8657821777)) (node (lf 9445872513900345131228) (lf 8781641047976964751372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 131954482987054) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 864786790262095900) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659625) (lf 15839158380) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178765) (lf 107762877497376) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3342667) (lf 127556637229126) (lf 581639)) (node (lf 130854635831471) (lf 963853892805378072) (lf 130854635831471) (lf 130854635831471)) (node (lf 7449747535) (lf 1117002670025932840) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363505) (lf 8191075019440519381000) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 107213927612460) (lf 8707854098070271393852) (lf 10403111059)) (node (lf 2023575) (lf 125357748519012) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 9298122889031309770816) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284712) (lf 8781370831999322030092) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569869) (lf 139647305891868) (lf 51131384569869) (lf 51131384569869)) (node (lf 864795044787683500) (lf 1117002668952191000) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15504007331) (lf 1112510063635562508) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824415) (lf 8781370839695903424538) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 57728185999369) (lf 954870335869190202) (lf 57728185999369) (lf 57728185999369)) (node (lf 1459212463387459588) (lf 1026922976333217820) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9150666052579048063144) (lf 1153019922709741616) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277083) (lf 9445525687243228184608) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261111943) (lf 3359079) (lf 129757271130206) (lf 110512261111943)) (node (lf 97318524493969) (lf 139647641436188) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430134419) (lf 7084387488397454164012) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 8117360100739585015816) (lf 2023669) (lf 2023669))) (node (node (lf 5838725143) (lf 16107724944) (lf 8707854102468317904964) (lf 5838725143)) (node (lf 16711622837) (lf 136355549151352) (lf 16711622837) (lf 16711622837)) (node (lf 121510666338508) (lf 1144040762612105318) (lf 121510666338508) (lf 121510666338508)) (node (lf 17114816731) (lf 792710505600253964) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326807) (lf 1026913083346157608) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575599) (lf 864777994168942620) (lf 12953575599) (lf 12953575599)) (node (lf 134706081112293) (lf 990879885126164512) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658067521) (lf 8191147086930162090010) (lf 8658067521) (lf 8658067521))) (node (node (lf 8560118009301034123400) (lf 1116999922857476160) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023060679) (lf 1135024762163740700) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943843) (lf 1153029268759904324) (lf 16040943843) (lf 16040943843)) (node (lf 3162411) (lf 8781541979780278698016) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 1062937480238071840) (lf 155653)) (node (lf 7181131821) (lf 116561655914580) (lf 7181131821) (lf 7181131821)) (node (lf 8486466154191170060422) (lf 1135032458745249820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930565189677) (lf 990900777659367494) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 110512261243017) (lf 3195245) (lf 140753058660456) (lf 110512261243017)) (node (lf 106114751766697) (lf 131951999713310) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241820741) (lf 9150539918246993887276) (lf 6241820741) (lf 6241820741)) (node (lf 2056439) (lf 8781496930589865377800) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 139647641542782) (lf 8707908145663846449220) (lf 10671546515)) (node (lf 16711622825) (lf 774702701744455704) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 9150548947436481200212) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 7231970430594467725324) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 1116985075893731368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 1116979577059786780) (lf 17114325179) (lf 17114325179)) (node (lf 1062977070778040516) (lf 11812134960) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 141304359002305) (lf 8117414153830718210074) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1204359) (lf 3522871) (lf 11811815472) (lf 1204359)) (node (lf 59927477755949) (lf 1117010364661170262) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 7822257243650597011486) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 1112518865097424988) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552868493) (lf 3424633) (lf 9445615768031868780592) (lf 112711552868493)) (node (lf 434227) (lf 864785696119324716) (lf 434227) (lf 434227)) (node (lf 1108007568553951382) (lf 1117024660661141550) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 8707863076682223829000) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349897) (lf 1035935126880305176) (lf 999920069864292432) (lf 101715631349897)) (node (lf 68723839311931) (lf 7895918115857467949080) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144036915530088606) (lf 12013600776) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067049149) (lf 8781541968785162420236) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 106113677861009) (lf 1116999921515298860) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744829) (lf 864785690750451740) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076870068535266394278) (lf 14764703795) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227907) (lf 1071941381092147226) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 108864805060676) (lf 13221568645)) (node (lf 3288719399) (lf 136355549110392) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478226382986) (lf 1080958479843557416) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9372026984762366017742) (lf 9445363544462503018504) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97317584773257) (lf 3539327) (lf 9445723854422925869104) (lf 97317584773257)) (node (lf 1515687) (lf 1026919680751468596) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 9150548933142830039098) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 8707556834106585333772) (lf 1040503) (lf 1040503))) (node (node (lf 981886983952621706) (lf 13423370268) (lf 8781650099156684619868) (lf 981886983952621706)) (node (lf 95509714830349899919622172) (lf 8412526029114077249560) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 761889) (lf 792710503654096908) (lf 761889) (lf 761889)) (node (lf 9445872510601273245884) (lf 9445777877827245113356) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11745435815) (lf 878307492533633076) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933327044768) (lf 1116988373152940060) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835915945) (lf 17181335680) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326221) (lf 127554087092256) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 14898937936) (lf 13356032135)) (node (lf 35737416622125) (lf 95667175669788) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 1080990365681238056) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837160) (lf 103363220307976) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295441541) (lf 105562781081664) (lf 8707755023276515573828) (lf 14295441541)) (node (lf 3825639449) (lf 139651399680126) (lf 3825639449) (lf 3825639449)) (node (lf 6241869909) (lf 9298276011418640646208) (lf 6241869909) (lf 6241869909)) (node (lf 2056315) (lf 108861046964236) (lf 2056315) (lf 2056315))) (node (node (lf 2214846491) (lf 131954482855966) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 9298122867041077215256) (lf 1564735) (lf 1564735)) (node (lf 64328745951333) (lf 882803943590625306) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881518900173848766) (lf 10335420442) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 97318121824393) (lf 1135009370007896122) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 116561655005212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 990895278289027123) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 8781496943784004911136) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 8560280130087163756576) (lf 286727)) (node (lf 1342130966160048162) (lf 126457260564582) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 128106595147913) (lf 138554572242972) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590572) (lf 122052099571763) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7379454317793297612932) (lf 3162479) (lf 7231970450385677025328) (lf 7379454317793297612932)) (node (lf 132504104607917) (lf 774711504548495400) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 9150611975841031946284) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 9445615746041636225032) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 711652308504789016) (lf 990900775847329862) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 954846689523630104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523603999) (lf 9150621013826612281444) (lf 8523603999) (lf 8523603999)) (node (lf 70926889361469) (lf 8560136003903971360780) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1318945) (lf 783720902490964012) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 810740295393411100) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 12617441340) (lf 1892455) (lf 1892455)) (node (lf 141304224751857) (lf 7305793443383040573466) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1335435) (lf 3309885) (lf 129754184122416) (lf 1335435)) (node (lf 130304812916909) (lf 131956697292900) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794253) (lf 963880282023968798) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 5682227753418909384712) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891648401546) (lf 3187075) (lf 8707755012281399296048) (lf 918828891648401546)) (node (lf 1482931) (lf 131952939237420) (lf 1482931) (lf 1482931)) (node (lf 712789) (lf 7822257255745224917044) (lf 712789) (lf 712789)) (node (lf 16980582645) (lf 8781713103371979554824) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 86870746972188) (lf 1153042459476590672) (lf 32437673631771)) (node (lf 33539064438813) (lf 9297870665461944008728) (lf 33539064438813) (lf 33539064438813)) (node (lf 778333) (lf 98415418146824) (lf 778333) (lf 778333)) (node (lf 141304224653533) (lf 1044912086343876620) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 105563922088080) (lf 837765197531136046) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115557171361) (lf 1035922479140667420) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 14898937907) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 8707854079378573721626) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3293511) (lf 127556503011396) (lf 1105927)) (node (lf 909359) (lf 139654084452478) (lf 909359) (lf 909359)) (node (lf 15906611405) (lf 9150395800859894513704) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762097385646) (lf 693629114774667272) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 96767761850508) (lf 107212585435160) (lf 7305793462074738245692) (lf 96767761850508)) (node (lf 1466535) (lf 1026922979286351930) (lf 1466535) (lf 1466535)) (node (lf 104576584825608357357961242) (lf 9298185936127558189114) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089207) (lf 6493974566855176880140) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521691) (lf 117660831105052) (lf 8781713149551467921500) (lf 51129505521691)) (node (lf 103916399665325) (lf 7896044216647034552344) (lf 103916399665325) (lf 103916399665325)) (node (lf 1056849) (lf 882803942651101196) (lf 1056849) (lf 1056849)) (node (lf 115457138711704186634747966) (lf 6493974574551758274586) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503515811) (lf 1116991672963498036) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 963869282075574300) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 96762392371248) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260687) (lf 7231916398394055458848) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 17180917840) (lf 9740061028098481635332)) (node (lf 1369121227842879528) (lf 116557896908828) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16040714439) (lf 1117024660258488360) (lf 16040714439) (lf 16040714439)) (node (lf 1153054011731804336) (lf 120955406614536) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 116560313385106) (lf 116557897359444) (lf 999906875724660804) (lf 116560313385106)) (node (lf 8120705081) (lf 131955757809750) (lf 8120705081) (lf 8120705081)) (node (lf 8389369941) (lf 1144031966519083094) (lf 8389369941) (lf 8389369941)) (node (lf 8523833435) (lf 127552744914956) (lf 8523833435) (lf 8523833435))) (node (node (lf 52228882915351) (lf 878296496611885096) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523358271) (lf 9150620972045170425880) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418583777378) (lf 990890334647713818) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 8658083965) (lf 129752707727386) (lf 8658083965) (lf 8658083965))) (node (node (lf 128105521225897) (lf 963877535526600768) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670172895966150788) (lf 138551887888412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 893035) (lf 1153024867290284083) (lf 893035) (lf 893035)) (node (lf 3440927) (lf 8707745996286051516448) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 8707863089876363362336) (lf 548899)) (node (lf 1417261) (lf 138551888470140) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1144052852273938460) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639781) (lf 135805524607056) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1269899) (lf 3482023) (lf 9445579739234849751088) (lf 1269899)) (node (lf 132503030800529) (lf 109962438246440) (lf 132503030800529) (lf 132503030800529)) (node (lf 16443416773) (lf 8412553062806469427246) (lf 16443416773) (lf 16443416773)) (node (lf 1728691) (lf 999873890375827464) (lf 1728691) (lf 1728691))) (node (node (lf 3825410057) (lf 810731505138958360) (lf 1071965570347958342) (lf 3825410057)) (node (lf 1126004373065261234) (lf 1116976278524887064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245099679) (lf 9298276031209849946212) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658288700) (lf 8117450174931155845132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346527) (lf 878307491996762156) (lf 4362346527) (lf 4362346527)) (node (lf 70922862469153) (lf 1026913080728420380) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777123) (lf 16577495108) (lf 131407277777123) (lf 131407277777123)) (node (lf 1157564759124410608) (lf 8707745992987516633114) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1597603) (lf 3440961) (lf 108864268189756) (lf 1597603)) (node (lf 129754989985965) (lf 1135032459752079460) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794255) (lf 9298122870339612098590) (lf 1794255) (lf 1794255)) (node (lf 13503516619794991923246) (lf 7231754255613330292744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 148437157003270) (lf 3416479) (lf 1044931877553176624) (lf 148437157003270)) (node (lf 11363716799950966136882) (lf 864786795630952494) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 712729) (lf 9150620987438333214772) (lf 712729) (lf 712729)) (node (lf 16980549861) (lf 84671790792716) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738740763) (lf 107213926793244) (lf 1153043558988234832) (lf 50031738740763)) (node (lf 35738221977629) (lf 9150341748868272947224) (lf 35738221977629) (lf 35738221977629)) (node (lf 778321) (lf 1153019920025387016) (lf 778321) (lf 778321)) (node (lf 139104664527037) (lf 8191345237617185357836) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 811043) (lf 109964250431534) (lf 811043) (lf 811043)) (node (lf 106115288670369) (lf 1144008871808172060) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789404901) (lf 15570231400) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211529) (lf 9445795899922336022554) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 13288210502) (lf 4764803079)) (node (lf 104465417232550) (lf 1144050657881211000) (lf 104465417232550) (lf 104465417232550)) (node (lf 1695823) (lf 1026930677478359080) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 6936696422425988169736) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237139) (lf 92368641548328) (lf 8117459208518689669180) (lf 1237139)) (node (lf 2023615) (lf 109964048859200) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 9298276008120105762874) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950943288) (lf 8117288045344570212364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537319477261) (lf 136348770959388) (lf 9445795942803289505896) (lf 33537319477261)) (node (lf 139101174472885) (lf 9297996766251510611992) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 98415686582284) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887647) (lf 8117288053041151606810) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8486285992611741450374) (lf 878307492936286266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 864793387331960860) (lf 1859779) (lf 1859779)) (node (lf 132506789159081) (lf 1112510066051481648) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490073) (lf 8191147090228696973344) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110510650499207) (lf 3424613) (lf 130856648556636) (lf 110510650499207)) (node (lf 106114751783085) (lf 16107307036) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 6862999537914772619308) (lf 6107619411) (lf 6107619411)) (node (lf 1007715) (lf 130851011411976) (lf 1007715) (lf 1007715))) (node (node (lf 1237015) (lf 125357412974692) (lf 1153029265336959044) (lf 1237015)) (node (lf 12953526453) (lf 1117018061578109028) (lf 12953526453) (lf 12953526453)) (node (lf 12839492372788973043740) (lf 1135032463845720164) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 6936768482219049484300) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357615255) (lf 109964250382376) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 783713199668314140) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132963) (lf 10738393120) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658083905) (lf 7231916395095520575514) (lf 8658083905) (lf 8658083905))) (node (node (lf 1044936280432255142) (lf 131954281373760) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12027736546106338197510) (lf 1026938369496236060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 1062957276212330564) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 8117459193125526880288) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 9445804910420125663264) (lf 1204357)) (node (lf 4094009357) (lf 1117009265149542484) (lf 4094009357) (lf 4094009357)) (node (lf 745551) (lf 8412526032412612132894) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 140749501890640) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 147337511018500) (lf 3506547) (lf 8191237171017337569328) (lf 147337511018500)) (node (lf 8855234388183685070992) (lf 1116985076229275688) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376054855) (lf 1144024268192858158) (lf 6376054855) (lf 6376054855)) (node (lf 8121131109) (lf 8560280116893024223240) (lf 8121131109) (lf 8121131109))) (node (node (lf 88520954929289) (lf 954870333587488792) (lf 8781641079862801956934) (lf 88520954929289)) (node (lf 1548349) (lf 6641539518842936737816) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 1135043461646352504) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 891789697402585100) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4362346521) (lf 1035935128222482476) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 1134999473395925020) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108608413863) (lf 655411) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157564758855909568) (lf 990876586591518746) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 127555966140476) (lf 4630585349)) (node (lf 1062952877965025420) (lf 131956831969382) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925315) (lf 9298194927933650157598) (lf 1925315) (lf 1925315)) (node (lf 132507192058031) (lf 8190984947447971807240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1216014783430770694) (lf 3359103) (lf 8191345257408394657840) (lf 1216014783430770694)) (node (lf 1098981675520925874) (lf 131953073455150) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120868889) (lf 1117002671233892410) (lf 8120868889) (lf 8120868889)) (node (lf 16443547829) (lf 693631313797922828) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426366930962) (lf 102263909990428) (lf 1153051255569743952) (lf 10404369013426366930962)) (node (lf 68723839311901) (lf 9297933715856727310360) (lf 68723839311901) (lf 68723839311901)) (node (lf 6376005665) (lf 9395658764) (lf 6376005665) (lf 6376005665)) (node (lf 9445872513900345131196) (lf 9445723834631716569100) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154452519) (lf 1116988374428614702) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 954858784151683100) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136905372803303) (lf 15838666860) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195149) (lf 108862389141536) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 129755660517446) (lf 10134560903)) (node (lf 1071961176731410598) (lf 131951597060120) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 663631) (lf 1135017068535447592) (lf 663631) (lf 663631)) (node (lf 141303419347177) (lf 8707583853505326350344) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161240211) (lf 95667176431662) (lf 8781641074365243818044) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 126457260146790) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 1080989267780206656) (lf 14698569883) (lf 14698569883)) (node (lf 9445854497302812360888) (lf 9445453618654073847820) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478020867438799962124) (lf 109961767116830) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1135012671898730676) (lf 7896161310237346398232) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8634112179769926238370) (lf 1112511163147206668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140203773386943) (lf 96767358402586) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10920724719606218145800) (lf 1026922978950807610) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1459221259480481796) (lf 131953878056988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8855486620552901755048) (lf 1153018270221000752) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293467) (lf 7305757417884556427296) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110511187370117) (lf 3408231) (lf 130856782774366) (lf 110511187370117)) (node (lf 132503030849705) (lf 756691608480841758) (lf 132503030849705) (lf 132503030849705)) (node (lf 8043744303020015894674) (lf 1080966176693501996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 8191147077034557440008) (lf 2056437) (lf 2056437))) (node (node (lf 10268893331) (lf 136349106659448) (lf 8781641078763290329156) (lf 10268893331)) (node (lf 12953526441) (lf 138554572406908) (lf 12953526441) (lf 12953526441)) (node (lf 138553297944788) (lf 136355549610104) (lf 138553297944788) (lf 138553297944788)) (node (lf 17114816699) (lf 8117360102938608271372) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365609119) (lf 1026927928699289640) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575583) (lf 109961766223900) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132933) (lf 990879886938439712) (lf 130307766132933) (lf 130307766132933)) (node (lf 8658034753) (lf 8707655920994969059354) (lf 8658034753) (lf 8658034753))) (node (node (lf 1044936280432255112) (lf 1135012668542779456) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 127007083520135) (lf 1144031961552699420) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846282987) (lf 1153057307447263300) (lf 16846282987) (lf 16846282987)) (node (lf 3195179) (lf 9445624766435030515744) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 1071944679627030560) (lf 286725)) (node (lf 3959808035) (lf 117661167542358) (lf 3959808035) (lf 3959808035)) (node (lf 8486466157489704943750) (lf 1117019159478976540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792429613) (lf 120952453726259) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6198790635083801870468) (lf 3244397) (lf 130857722298476) (lf 6198790635083801870468)) (node (lf 97318390276241) (lf 1116979578671136798) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262509879364) (lf 1080981569856520236) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023651) (lf 882780299124572168) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 139651064135806) (lf 9445777908613570691140) (lf 14429642899)) (node (lf 16711622809) (lf 783709901133414424) (lf 16711622809) (lf 16711622809)) (node (lf 8523604055) (lf 1117024663211278420) (lf 8523604055) (lf 8523604055)) (node (lf 68727732019261) (lf 7305757406889440149516) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 999903581619609754) (lf 1116999921246863400) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819226783) (lf 1134993975837704220) (lf 12819226783) (lf 12819226783)) (node (lf 1099005867797004484) (lf 16577331248) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 141304358969585) (lf 8560136011600552755226) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1335431) (lf 3359035) (lf 120958090969136) (lf 1335431)) (node (lf 59926672416781) (lf 1117010368419266646) (lf 59926672416781) (lf 59926672416781)) (node (lf 1486246157188972610) (lf 8412553054010376405022) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8855504637150434525356) (lf 1153057309192093790) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 774698310208405636) (lf 3449251) (lf 891809488611885104) (lf 774698310208405636)) (node (lf 483379) (lf 109962706681900) (lf 483379) (lf 483379)) (node (lf 1108003719927611542) (lf 1144046258425413678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 8781650052977196253192) (lf 8389566517) (lf 8389566517))) (node (node (lf 828750302635278472) (lf 131954482806808) (lf 1044956066809086032) (lf 828750302635278472)) (node (lf 33539064504365) (lf 8412426949922274918424) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144036915530023070) (lf 16577003528) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304224719085) (lf 9445624755439914237964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 864779649745617040) (lf 1135001673426501676) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691323553) (lf 109962705862684) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 14765416540) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3252619) (lf 1153006175592775706) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155205) (lf 3162439) (lf 13153992772) (lf 1155205)) (node (lf 4228259887) (lf 136355549569144) (lf 4228259887) (lf 4228259887)) (node (lf 14832738501) (lf 6641611585233067819048) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762366017710) (lf 84671522357256) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 792721505079361672) (lf 3277185) (lf 8707863098672456384560) (lf 792721505079361672)) (node (lf 1515671) (lf 1116991673299042356) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 8486529196882861523002) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 8781343810401557757964) (lf 974951) (lf 974951))) (node (node (lf 981886983751221386) (lf 116557561364508) (lf 9445732885811436437596) (lf 981886983751221386)) (node (lf 106115557187765) (lf 8486313005409049673752) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657805393) (lf 806241099718197260) (lf 8657805393) (lf 8657805393)) (node (lf 2089087) (lf 9445795892225754628108) (lf 2089087) (lf 2089087))) (node (node (lf 11342766215) (lf 1026919680415924276) (lf 11342766215) (lf 11342766215)) (node (lf 9445602263833815416992) (lf 1135002771930857500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136905372803301) (lf 17181892736) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162383) (lf 129753110380576) (lf 3162383) (lf 3162383)))) (node (node (node (lf 891803995751907463) (lf 3490133) (lf 15570108496) (lf 891803995751907463)) (node (lf 35737416622121) (lf 102264245534748) (lf 35737416622121) (lf 35737416622121)) (node (lf 778319) (lf 9150620980841263448104) (lf 778319) (lf 778319)) (node (lf 9445818464107210014896) (lf 107761266884616) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295670937) (lf 107215269789760) (lf 8781541999571487998020) (lf 14295670937)) (node (lf 8120639541) (lf 1026937272937513044) (lf 8120639541) (lf 8120639541)) (node (lf 6241869853) (lf 1135023667752697940) (lf 6241869853) (lf 6241869853)) (node (lf 8523849851) (lf 9395896332) (lf 8523849851) (lf 8523849851))) (node (node (lf 52229017165851) (lf 1116979578335592478) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 8486529178191163850776) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971973) (lf 1112496870435356698) (lf 59930430971973) (lf 59930430971973)) (node (lf 9408965512754617893054) (lf 120956614574106) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 128104984289447) (lf 1144021520219095098) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 125357748158492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449976939) (lf 990895284127760444) (lf 7449976939) (lf 7449976939)) (node (lf 3522845) (lf 882793493264105504) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3326257) (lf 8707854082677108604960) (lf 548871)) (node (lf 1342130966965370924) (lf 16107765955) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 128106595131529) (lf 139654083887132) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639378441399468076) (lf 122053777408080) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7379454317793767399558) (lf 3211631) (lf 8117414165925346115632) (lf 7379454317793767399558)) (node (lf 132503030833297) (lf 783718703803252776) (lf 132503030833297) (lf 132503030833297)) (node (lf 134705007206597) (lf 9298276000423524368428) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 891787498379329544) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 878294296514854936) (lf 999907975236288582) (lf 1253401)) (node (lf 105016045559963) (lf 963853888912588824) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938719) (lf 9298194966416557129828) (lf 52232909938719) (lf 52232909938719)) (node (lf 68727329366109) (lf 8781496932788888633356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022470681) (lf 878297596391964716) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221944865) (lf 837761893560287260) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029942616135) (lf 13153894451) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224751809) (lf 882790194729222170) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597579) (lf 3350935) (lf 130853695766576) (lf 1597579)) (node (lf 130304007577741) (lf 131956697751652) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925325) (lf 1117002669354844190) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 5903588682303826657288) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 3219847) (lf 8781541988576371720240) (lf 918828891447050372)) (node (lf 1532083) (lf 1116987275252531244) (lf 1532083) (lf 1532083)) (node (lf 8120885333) (lf 9150422829054728552500) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 9445795890026731372552) (lf 16712114405) (lf 16712114405))) (node (node (lf 50029859676187) (lf 92368305192988) (lf 1044957166320730192) (lf 50029859676187)) (node (lf 68723570860077) (lf 6641584554839210524696) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376104017) (lf 135798813491208) (lf 6376104017) (lf 6376104017)) (node (lf 141304224653501) (lf 1062926485121794060) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 864779649745617040) (lf 878304193596047406) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115557105825) (lf 131952938418204) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273498665) (lf 14899142750) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 8781641055673546145818) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3342663) (lf 129755526299716) (lf 73735)) (node (lf 7449468967) (lf 1135043454868357240) (lf 7449468967) (lf 7449468967)) (node (lf 14832738445) (lf 7822257249148155150376) (lf 14832738445) (lf 14832738445)) (node (lf 9372022478413690945710) (lf 8117261021547782684680) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 96767761850504) (lf 9664815132) (lf 8117450201319434911804) (lf 96767761850504)) (node (lf 1466519) (lf 131953878761530) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 9150620990736868098106) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 6936696424625011425292) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 125353654517788) (lf 9445795936206219739228) (lf 33537051025421)) (node (lf 139100906021045) (lf 8412553050711841521688) (lf 139100906021045) (lf 139100906021045)) (node (lf 663585) (lf 891789696731340812) (lf 663585) (lf 663585)) (node (lf 115457138711704186634616894) (lf 6936696432321592819738) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11745419399) (lf 1116999922052169780) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 1026919677798285340) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 98418102501424) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293455) (lf 7305703374689027883040) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188963496369373188) (lf 3318163) (lf 122060555403356) (lf 1188963496369373188)) (node (lf 1369129474381430828) (lf 117657408552988) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040845519) (lf 9298275998224501112872) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011597586608) (lf 122054918258696) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 954862087250788484) (lf 116561319952468) (lf 1044942872669454404) (lf 954862087250788484)) (node (lf 3825541145) (lf 1144031962760986710) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 1035953272043389028) (lf 6241820701) (lf 6241820701)) (node (lf 8523833403) (lf 129751768203276) (lf 8523833403) (lf 8523833403))) (node (node (lf 4228112411) (lf 878297596123529256) (lf 4228112411) (lf 4228112411)) (node (lf 4228341807) (lf 9298194924635115274264) (lf 4228341807) (lf 4228341807)) (node (lf 13134568226422340206660) (lf 1112511164086730778) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023841345) (lf 130852219371546) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 128104984289417) (lf 1026926277485690944) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 1117009263874179100) (lf 1630279) (lf 1630279)) (node (lf 7449960547) (lf 107764152664132) (lf 7449960547) (lf 7449960547)) (node (lf 3490079) (lf 8781532972581023940640) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 9445732852826087604256) (lf 9518817198302440767492)) (node (lf 4094042157) (lf 139651400097918) (lf 4094042157) (lf 4094042157)) (node (lf 1044945627757707400) (lf 7822176178857304195102) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 130853897093200) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 3359091) (lf 7305793455477668479024) (lf 1155085)) (node (lf 132504104607889) (lf 954855489643642920) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098999269653364932) (lf 9150422825756193669166) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 1044909887320621064) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428900450345598984) (lf 878304192119652376) (lf 1153030364848586822) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 1134990677302804504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612319) (lf 9372063007504822370404) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672121417788) (lf 8560172032700990390284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 35736342732825) (lf 109964250415148) (lf 35736342732825) (lf 35736342732825)) (node (lf 96716463925156082222497824) (lf 1035920280117379100) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108608643271) (lf 13288128563) (lf 128108608643271) (lf 128108608643271)) (node (lf 9482770506747171700928) (lf 9445615755937240875034) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 12617121852) (lf 7158066364012550996100)) (node (lf 129754184654988) (lf 1135032463510175844) (lf 129754184654988) (lf 129754184654988)) (node (lf 1925327) (lf 1080989265498505246) (lf 1925327) (lf 1925327)) (node (lf 13503584176538449985582) (lf 7305541231908302716936) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 148439304486918) (lf 3441021) (lf 1062946276331094064) (lf 148439304486918)) (node (lf 1387172460663054386) (lf 109962840899630) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8120885273) (lf 9298276004821570879540) (lf 8120885273) (lf 8120885273)) (node (lf 16980549845) (lf 6493947545257412608012) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404224882845128286226) (lf 95666840125468) (lf 1071984262045827152) (lf 10404224882845128286226)) (node (lf 68723839311925) (lf 7822194189957278826520) (lf 68723839311925) (lf 68723839311925)) (node (lf 1056863) (lf 1153057303420731400) (lf 1056863) (lf 1056863)) (node (lf 139104664395965) (lf 8560280119092047478796) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15235080355) (lf 1026916381881040942) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 810743593928343580) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835916005) (lf 16577790056) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227913) (lf 96767761055776) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3260747) (lf 120959567364166) (lf 188423)) (node (lf 1071961176731410598) (lf 1144052856904466556) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465223) (lf 1035937876733116456) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363561) (lf 720650712538939400) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269907) (lf 107213659177000) (lf 8781541995173441486908) (lf 1269907)) (node (lf 1368215) (lf 1026926277821235264) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 1026930679088971840) (lf 14967070931) (lf 14967070931)) (node (lf 141303956283625) (lf 8560009903114404757516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129505521677) (lf 136352529055772) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472877) (lf 9298023787849274884120) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023779) (lf 135799081926668) (lf 15504023779) (lf 15504023779)) (node (lf 141304358887615) (lf 8560009910810986151962) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1384489) (lf 109964250529850) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 109963645501468) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 1112518862144634928) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162395) (lf 8707655924293503942688) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92919001325703) (lf 3457381) (lf 140752253354076) (lf 92919001325703)) (node (lf 97318524526737) (lf 136349106503708) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 7084360466799689891884) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 140746616209416) (lf 1007699) (lf 1007699))) (node (node (lf 2080579607) (lf 126456924602470) (lf 8191345268403510935620) (lf 2080579607)) (node (lf 12416622761) (lf 1135032460087623780) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 1144039663100477540) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 7231916387398939181068) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014166282395) (lf 954855489308098600) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 810734797835190300) (lf 8523341855) (lf 8523341855)) (node (lf 128108474425541) (lf 16577200160) (lf 128108474425541) (lf 128108474425541)) (node (lf 8658067577) (lf 792718202181648410) (lf 8658067577) (lf 8658067577))) (node (node (lf 1044931881915957384) (lf 131954483134528) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 98531217821735768159698950) (lf 1035945568885194780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 1071964475467087940) (lf 15906726115) (lf 15906726115)) (node (lf 3457321) (lf 8191246169420499304480) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 103365904662576) (lf 1335429)) (node (lf 7315365933) (lf 1117009268907638868) (lf 7315365933) (lf 7315365933)) (node (lf 876623) (lf 8486313008707584557086) (lf 876623) (lf 876623)) (node (lf 132507057627309) (lf 140746079264848) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 147337511141389) (lf 3252619) (lf 8560172052492199690288) (lf 147337511141389)) (node (lf 8855301943827497320592) (lf 1134999474738790440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631495) (lf 8486529190285791756334) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 8707854069482969071624) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780617) (lf 963853892469833752) (lf 9445723866517553774662) (lf 10805780617)) (node (lf 35738222026805) (lf 6862900447727854010392) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699514015) (lf 1144050660901109880) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304224768189) (lf 8117459182130410602508) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88521357598865) (lf 131952939196460) (lf 88521357598865) (lf 88521357598865)) (node (lf 96718788228421268019740704) (lf 783720896249823260) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526599) (lf 1466448) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157563659344281792) (lf 999883785980477466) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 129754989428796) (lf 4630618117)) (node (lf 1433647) (lf 1117019164512288870) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 9298275992726942973982) (lf 1925339) (lf 1925339)) (node (lf 140203907735759) (lf 8559919828922833928200) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417976457) (lf 3383707) (lf 8560280138883256778800) (lf 88520417976457)) (node (lf 93696104730989123072213014) (lf 1116988374764159022) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 991257) (lf 1144024268998164538) (lf 991257) (lf 991257)) (node (lf 16443416757) (lf 8117261023746805940236) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426501148690) (lf 105562444922908) (lf 1153052355081388112) (lf 10404369013426501148690)) (node (lf 33538661785629) (lf 6862972505321892069400) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657821729) (lf 12013633548) (lf 8657821729) (lf 8657821729)) (node (lf 9445872513900345000124) (lf 8707863078881247084556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6912548903) (lf 1116999921649516590) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 963865983540641820) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132506789404873) (lf 15972810803) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244301) (lf 10738073632) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 130855172161606) (lf 11208302727)) (node (lf 130854635823270) (lf 86871082516508) (lf 130854635823270) (lf 130854635823270)) (node (lf 6375989319) (lf 1144024267790204968) (lf 6375989319) (lf 6375989319)) (node (lf 132507057856689) (lf 8781370829800298774536) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147957907) (lf 107214061830190) (lf 891820483728162884) (lf 12147957907)) (node (lf 1515577) (lf 16107765904) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 1117024661869101120) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 96766418878476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10478164998020239958042) (lf 109964250300446) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1135012671898730668) (lf 9150539907251877609496) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1876069) (lf 10335182874) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 103364428267546) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10920940896786848227366) (lf 1026927929907249210) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 11953940565910645915652) (lf 1116994970222805020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150634525732254580904) (lf 1153057306105086000) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326235) (lf 8117414157129253093408) (lf 3326235) (lf 3326235)))) (node (node (node (lf 92919001391241) (lf 3457383) (lf 140752387571806) (lf 92919001391241)) (node (lf 106114751783057) (lf 774706006990356510) (lf 106114751783057) (lf 106114751783057)) (node (lf 1744981) (lf 9150422824656682041388) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8781442887394336833544) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 136352529252472) (lf 9445723865418042146884) (lf 10671562903)) (node (lf 12953526425) (lf 1135043455203901560) (lf 12953526425) (lf 12953526425)) (node (lf 138553297944780) (lf 139654084493438) (lf 138553297944780) (lf 138553297944780)) (node (lf 16846250171) (lf 8191147079233580695564) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606218076311) (lf 1035935127954047016) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114341567) (lf 954849988058529820) (lf 17114341567) (lf 17114341567)) (node (lf 134705812644037) (lf 1153057305031344160) (lf 134705812644037) (lf 134705812644037)) (node (lf 14167680482238421467200) (lf 9445525683944693301274) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 3154485283) (lf 1135014321366990912) (lf 3154485283) (lf 3154485283)) (node (lf 8486466157489772093634) (lf 1035953265466703900) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1126030764565946594) (lf 108857020432435) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3244331) (lf 990879885126402080) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 1153009474127659040) (lf 548869)) (node (lf 7181131823) (lf 125357748478052) (lf 7181131823) (lf 7181131823)) (node (lf 128106595147973) (lf 1135033558256893980) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639370194860933164) (lf 120954265763920) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7379382255801213173892) (lf 3309933) (lf 140753327095916) (lf 7379382255801213173892)) (node (lf 132503030833321) (lf 1134993977180651550) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510330785989) (lf 8486529189186280128556) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 8560172030501967134728) (lf 2023635) (lf 2023635))) (node (node (lf 10671546503) (lf 83572212072472) (lf 9445795923012080205892) (lf 10671546503)) (node (lf 1531963) (lf 810731499300290584) (lf 1531963) (lf 1531963)) (node (lf 6376054815) (lf 1117024663345496150) (lf 6376054815) (lf 6376054815)) (node (lf 70926889492573) (lf 8117414146134136815628) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 999903581619609750) (lf 1135014319756378152) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325167) (lf 1144001175226662940) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260036) (lf 12616958003) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304358969537) (lf 8707709964190497603610) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597575) (lf 3440955) (lf 122057602613296) (lf 1597575)) (node (lf 59927477723149) (lf 1144031966183538774) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695949) (lf 9150422816960100646942) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 1153049059969204328) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918813498284261508) (lf 3473785) (lf 8117459201921619902512) (lf 918813498284261508)) (node (lf 417827) (lf 954857688666898476) (lf 417827) (lf 417827)) (node (lf 1108007568553853078) (lf 7084387492795500675124) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564565) (lf 9445732839631948070920) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 1116976279800709144) (lf 1062970465587003472) (lf 1269787)) (node (lf 33539064504349) (lf 8486213926217247342616) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915261587614) (lf 806241099449761800) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304224719069) (lf 990868890010124300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521290481808) (lf 1135014320024813612) (lf 88521290481808) (lf 88521290481808)) (node (lf 141300197744817) (lf 954857684640038940) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 14764925020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 8191345245313766752282) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 120959433146436) (lf 13221601413)) (node (lf 7449485359) (lf 138554572365948) (lf 7449485359) (lf 7449485359)) (node (lf 15906480325) (lf 9150368779262130241576) (lf 15906480325) (lf 15906480325)) (node (lf 8855513644349823500462) (lf 6936669400828223897608) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662154376) (lf 9328680988) (lf 9445732861622180626480) (lf 87970662154376)) (node (lf 2023609) (lf 109963646206010) (lf 2023609) (lf 2023609)) (node (lf 6107586587) (lf 1080989267377553466) (lf 6107586587) (lf 6107586587)) (node (lf 974935) (lf 9445426597056309575692) (lf 974935) (lf 974935))) (node (node (lf 18143888236557) (lf 116561319460892) (lf 8781695135152958406748) (lf 18143888236557)) (node (lf 106115557187757) (lf 9297969744653746339864) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241787937) (lf 792710508217499660) (lf 6241787937) (lf 6241787937)) (node (lf 70927023726687) (lf 9445804899425009385484) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503532199) (lf 1035935128759353396) (lf 15503532199) (lf 15503532199)) (node (lf 1597507) (lf 837768490630152220) (lf 1597507) (lf 1597507)) (node (lf 132506789388489) (lf 882803945067020336) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211535) (lf 130852622024736) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3490139) (lf 15838576720) (lf 1122313)) (node (lf 35737416605737) (lf 105562780467228) (lf 35737416605737) (lf 35737416605737)) (node (lf 909391) (lf 9298194933431208296488) (lf 909391) (lf 909391)) (node (lf 1085498367919587504) (lf 108860778528776) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 98966248243332) (lf 13422952587) (lf 9445624786226239815748) (lf 98966248243332)) (node (lf 4362543145) (lf 131955623592020) (lf 4362543145) (lf 4362543145)) (node (lf 51133398294557) (lf 1144030867007455316) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 120955675049996) (lf 8389615707) (lf 8389615707))) (node (node (lf 52229017165847) (lf 1116999920575774750) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592303) (lf 9150611964845915668504) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918533) (lf 84667764465690) (lf 64328745918533) (lf 64328745918533)) (node (lf 2105473) (lf 122056126218266) (lf 2105473) (lf 2105473))) (node (node (lf 128104447402121) (lf 109964250579008) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 16107765788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742819) (lf 1112510066856788028) (lf 7315742819) (lf 7315742819)) (node (lf 3359007) (lf 8117450185926272122912) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 8781641058972081029152) (lf 286739)) (node (lf 1342130966965354530) (lf 136352864755832) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127556839325892) (lf 1135043453861691420) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104396091627) (lf 135805256138832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7379454317793767399556) (lf 3285391) (lf 8191201142220318539824) (lf 7379454317793767399556)) (node (lf 106114751733905) (lf 837761899331797032) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804037) (lf 8486313017503677579310) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 9445624753240890982408) (lf 1859795) (lf 1859795))) (node (node (lf 1677910025) (lf 774702708119928856) (lf 1044943972181082182) (lf 1677910025)) (node (lf 138001394393243) (lf 1026904284635299864) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451359) (lf 9371981942711529554020) (lf 69825364451359) (lf 69825364451359)) (node (lf 68726792364093) (lf 7305793435686459179020) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214846493) (lf 837764098019508268) (lf 2214846493) (lf 2214846493)) (node (lf 70922862567473) (lf 109962437394460) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214782563847118798886) (lf 13154803780) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224686273) (lf 8117450182627737239578) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1335443) (lf 3375425) (lf 140749300564016) (lf 1335443)) (node (lf 130304812884109) (lf 1117018061242564708) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679499) (lf 1144024267119116318) (lf 1679499) (lf 1679499)) (node (lf 69826438291503) (lf 76974940848136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3154370567) (lf 3375485) (lf 990888681219424304) (lf 3154370567)) (node (lf 1466531) (lf 1135001673762045996) (lf 1466531) (lf 1466531)) (node (lf 5839167513) (lf 1026930678283665460) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 9445804897225986129928) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437539397651) (lf 107213658325020) (lf 1062971565098647632) (lf 32437539397651)) (node (lf 68723570860061) (lf 6862945483724127797272) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657821789) (lf 990866690986631176) (lf 8657821789) (lf 8657821789)) (node (lf 141304224522429) (lf 1071933684510752780) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 105563922038928) (lf 878307492130979886) (lf 105563922038928) (lf 105563922038928)) (node (lf 141300197728433) (lf 1116987273641295900) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500754985) (lf 15570108467) (lf 66527500754985) (lf 66527500754985)) (node (lf 3383707) (lf 9445723842328297963546) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 130855037943876) (lf 1543577607)) (node (lf 131403519221927) (lf 1135043458626453624) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480269) (lf 9150422822457658785832) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107241) (lf 8707556831907562078216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 792721505079361672) (lf 9664225308) (lf 8560172059089269456956) (lf 792721505079361672)) (node (lf 1564839) (lf 1116994971833925690) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 9298194943326812946490) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 7231844329804901122060) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 126453166161948) (lf 9445804943405474496604) (lf 51129237069837)) (node (lf 139100906021037) (lf 8486340027006813945880) (lf 139100906021037) (lf 139100906021037)) (node (lf 1056801) (lf 891789700019830796) (lf 1056801) (lf 1056801)) (node (lf 141304358985967) (lf 7305631313796454940698) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15503581351) (lf 1135014320561684532) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 1035926877187244060) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 96765009854512) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326223) (lf 792721500716531744) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188972292462395396) (lf 3514795) (lf 127558113624156) (lf 1188972292462395396)) (node (lf 1369129474381414440) (lf 125353990062108) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 22549241934) (lf 9372080988917983051816) (lf 22549241934) (lf 22549241934)) (node (lf 1007733) (lf 127552476479496) (lf 1007733) (lf 1007733))) (node (node (lf 116560313335940) (lf 117660831580246) (lf 1062957271447371844) (lf 116560313335940)) (node (lf 8120639529) (lf 1035953268285292644) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 131956697792612) (lf 8389369885) (lf 8389369885)) (node (lf 17114833147) (lf 130851279847436) (lf 17114833147) (lf 17114833147))) (node (node (lf 6375596059) (lf 878304193193394216) (lf 6375596059) (lf 6375596059)) (node (lf 4228341791) (lf 1117024659184746520) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170628) (lf 10737836064) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 8658083961) (lf 140747824168986) (lf 8658083961) (lf 8658083961))) (node (node (lf 128105521160329) (lf 1026927930309902400) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736550504854511682) (lf 1135023662652096540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255299691) (lf 1044942877702815812) (lf 8255299691) (lf 8255299691)) (node (lf 3375401) (lf 9445615759235775758368) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 9445777888822361391136) (lf 1106053)) (node (lf 3288702989) (lf 963886881576763476) (lf 3288702989) (lf 3288702989)) (node (lf 127556839325832) (lf 9150341752166807830558) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104396091621) (lf 135805658841168) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206988891270258692) (lf 3391859) (lf 882802289357127728) (lf 1206988891270258692)) (node (lf 7084346957107568115856) (lf 1026913083681701928) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1761367) (lf 1080969475362652206) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1062924286098538504) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 878307490654584856) (lf 8560280150977884684358) (lf 10805780631)) (node (lf 1126003273486450842) (lf 6198817661073102192664) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579599) (lf 1117024664419237990) (lf 140202699579599) (lf 140202699579599)) (node (lf 114852565098911132447113276) (lf 8707745985290935238668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214830105) (lf 1026915282369413164) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241712) (lf 131952669949980) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777095) (lf 13289021510) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124410560) (lf 891797393983979546) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1089541) (lf 3547567) (lf 120958896275516) (lf 1089541)) (node (lf 1062952877965025420) (lf 1144039659006836836) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695883) (lf 9150611968144450551838) (lf 1695883) (lf 1695883)) (node (lf 140203907735787) (lf 630578719991365640) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 148439304617990) (lf 3473789) (lf 1071953475720052784) (lf 148439304617990)) (node (lf 12685090997) (lf 1026916382216585262) (lf 12685090997) (lf 12685090997)) (node (lf 991317) (lf 1080969476167958586) (lf 991317) (lf 991317)) (node (lf 16980549813) (lf 6936669403027247153164) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404368998033204142098) (lf 107214061027356) (lf 1153049056546455632) (lf 10404368998033204142098)) (node (lf 35738221912093) (lf 1080958478769815576) (lf 35738221912093) (lf 35738221912093)) (node (lf 778273) (lf 806229005090111500) (lf 778273) (lf 778273)) (node (lf 139104127525053) (lf 8707854071681992327180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 124256760676515) (lf 131953073414190) (lf 124256760676515) (lf 124256760676515)) (node (lf 141300197695649) (lf 837765192095219740) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608659657) (lf 15838576691) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326217) (lf 103364830920736) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3293515) (lf 122059079008326) (lf 319495)) (node (lf 130853696299174) (lf 109961364504600) (lf 130853696299174) (lf 130853696299174)) (node (lf 6376005711) (lf 131954818482216) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074417) (lf 8117288043145546956808) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1728659) (lf 94567664803884) (lf 8560280145480326545468) (lf 1728659)) (node (lf 2023591) (lf 131954281414720) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 1144024269400817728) (lf 16846151899) (lf 16846151899)) (node (lf 141303956185273) (lf 8707583855704349605900) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384602653) (lf 138547794247708) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100905971885) (lf 963880281621315608) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 990890333708189708) (lf 15369789603) (lf 15369789603)) (node (lf 141304358756543) (lf 8707583863400931000346) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 57727649128457) (lf 954865384912748602) (lf 57727649128457) (lf 57727649128457)) (node (lf 1459221260487139394) (lf 954865381221548060) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9150666052579048063176) (lf 1153018270220443696) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195163) (lf 8781442900588476366880) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110511187370119) (lf 3539301) (lf 127558247841886) (lf 110511187370119)) (node (lf 106114751783081) (lf 138548129792028) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 9297969755648862617644) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 792708306576998408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838675991) (lf 16107307147) (lf 8560280149878373056580) (lf 5838675991)) (node (lf 12416622745) (lf 1117019161089736806) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703500) (lf 1117019164847833190) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17114816747) (lf 7305703363693911605260) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606352326811) (lf 954870334661230632) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575611) (lf 837756396002066460) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681093) (lf 882803943993278496) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889590849) (lf 8117360110635189665818) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1044936279962468488) (lf 1116998270033264704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127007486189767) (lf 1117010363385823260) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846266603) (lf 1112519962998456388) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 8707755003485306273824) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 107763951239216) (lf 1597573)) (node (lf 7315234829) (lf 1135023663659057236) (lf 7315234829) (lf 7315234829)) (node (lf 745539) (lf 9150395795362336374814) (lf 745539) (lf 745539)) (node (lf 139104127590573) (lf 140754065293392) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1206988891270258692) (lf 3375481) (lf 8707746005082144538672) (lf 1206988891270258692)) (node (lf 8855301943827497287824) (lf 783720902826508332) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 122609976533143) (lf 9150620984139798331438) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 8781641045777941495816) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416458905) (lf 963877532842246168) (lf 8781650087062056714310) (lf 12416458905)) (node (lf 35738222026797) (lf 900806797093486616) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144036915530088654) (lf 1144052859924365436) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 139105067180253) (lf 8560181039900245147660) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677910169) (lf 131954482970668) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421873) (lf 810742494416699420) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 974928) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162371) (lf 1044919782925271066) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 130854501072956) (lf 9463472261)) (node (lf 401455) (lf 1135033563021803622) (lf 401455) (lf 401455)) (node (lf 1794187) (lf 8412490009113151242280) (lf 1794187) (lf 1794187)) (node (lf 140203907735727) (lf 8707493781512778776584) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316510998665) (lf 3408255) (lf 8707854091473201627184) (lf 97316510998665)) (node (lf 1515699) (lf 1135002773273673774) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 8486457139288823463994) (lf 1794139) (lf 1794139)) (node (lf 9298276040562678857908) (lf 8191048000041778364428) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 837756402512576650) (lf 107215269134364) (lf 8560289170271767347292) (lf 837756402512576650)) (node (lf 68723570810909) (lf 6862999526919656341528) (lf 68723570810909) (lf 68723570810909)) (node (lf 761937) (lf 9396215820) (lf 761937) (lf 761937)) (node (lf 9445872513899808129212) (lf 8781650055176219508748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6912598055) (lf 1135014320159031342) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545760) (lf 1026916379263352860) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789404841) (lf 15973376110) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260685) (lf 120957017227296) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 140750776959046) (lf 13355786375)) (node (lf 1450033) (lf 92368640737308) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1080989266169593896) (lf 7449731143) (lf 7449731143)) (node (lf 141303419347121) (lf 9445453616455050592264) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295441555) (lf 107214464483380) (lf 8117459212916736180292) (lf 14295441555)) (node (lf 4362543157) (lf 136352864796792) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 1135039060378615872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 103363488743436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164998020239958028) (lf 954849991749959710) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1135011022429913260) (lf 1080981568514342936) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 59930430972003) (lf 12013748250) (lf 59930430972003) (lf 59930430972003)) (node (lf 9445881521099734106302) (lf 107762474844186) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10920940896786378440712) (lf 131954483085370) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125908377215173) (lf 1135009369000722460) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150666052579047833768) (lf 882808893070671932) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375389) (lf 8560136014899087638560) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187435657) (lf 3539303) (lf 129757942218856) (lf 110511187435657)) (node (lf 132504104607919) (lf 954849992085504030) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933445) (lf 9297996777246626889772) (lf 5704933445) (lf 5704933445)) (node (lf 2007251) (lf 8117414143935113560072) (lf 2007251) (lf 2007251))) (node (node (lf 10268893319) (lf 138548129915004) (lf 8781650085962545086532) (lf 10268893319)) (node (lf 16711688377) (lf 711652306021744664) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763703500) (lf 1144052857240010876) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16846119099) (lf 8707655913298387664908) (lf 16846119099) (lf 16846119099))) (node (node (lf 855771900802187414) (lf 131952670761000) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325103) (lf 963857187447488540) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079493) (lf 11811577904) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002361) (lf 7231970438291049119770) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3959808045) (lf 1144019867797536832) (lf 3959808045) (lf 3959808045)) (node (lf 7896134315035445444742) (lf 131956696973340) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 108859637760070) (lf 1941613) (lf 1941613)) (node (lf 3309867) (lf 999887084515360800) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p34813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256e04580c8918f1cdc27e4207918e24d449d80b1040e07fc099842522f20272484c09712b602440648ddd00fe42e4484853f097a12cc25c90c312ca25844af86af0dba122436c82c508161292912c0910191488e29f90b892b7025c4ad52218196234290fc37b07860b140bf4097812e26828d8d16d0f71428e1e4893d807a24f404c4fd98baa46c26edc1091bad26864d088cc9baf11d425249a181263df40488f01087e10bc0a6814f243e424c8618737239213e43ea90c9214611f410f89498792026c49ec3d90e931f0c4168842812f024c7be80911e02377400c8029012e1d240a68147029e424c7ec90c30e6e1cd40ce80e721920d5c15b821f0dba268425e890e8e9305846ed8dd70a12062c0d0819d120e24f41748749115a1f1c91280b50172015c02a91a68fab0244780843f085e00f48e490a28e93024c7be80911e0210fc21787bb0fae0264001803d026e428c26191c92185142604880ca8737212444e87c8812f487c3ea8ddb087e10bc4ac84fd12ae1b94861894902121424281809708ce1d2445d88bd0a8620bc7ec81a1033a24f4483836b05d20e7204bd21f0faa25644a481090a12140c0498f7d085e10fc27e90c30986024478089570dca231c0b08ddb1bb2025c21285f10e9222ec45e882f244224ec09c83810fb20c440bf888f0636062c0d087cb127a02e41b3839aa443487c46380911e0210bc21f84fd2186024c7be84c3012e10941838207244645cc05c450981263df4217843f09fa430c26180911e02487c4638161218e06242848381070a025c49d9221040e10924a4c959087e10dc28f89490a0a431a90fc0931efa0244780843f085e487a3eac7d5244b116c85c47d582c2024478087d511561ee4912800701311f560498f7d087e10bc3e287d5016a002409b84c309fa430a912c0911e02024c7be8161012e20649114097909e214442a88ab115a223c3dc87c70fb202e405a80010012025c0ff8134a447024c7be80911e0210fc21784fd2186053c261809d1276080c212522181263df40488f01087e10bc49a921f89fa053c861521d88c2016404e9173016920d641a88371171486e04880810191204e4528812935722f4412436586ca0d9c4d552198386094c16081f2a42f0e1412952158b7e483a909c093069a474a908c6b701dd483e0e385a48fa31f44159520d90620e52905c27704ad48262b98694a40f1b242e686daa3c71b248f147eb854a0dbc09586c105e203d43f551f5870e191a8dbc6b323e9294617d837d05220ef24ffc9ff14a145f60ee82bd22fa1fba3f5c171057a46dc3f549ff8ede27fa900c77512ad20661c192008f5b1eb440c42b385460aca902c6cb0dde1d72523c28d046927ce523877713e51fd644987f4a4070f0c1618252a403024c8ffc2ad0df60c628fec091051608c24ffc77b13fd228e45288a2a3f7171c33651f98c7e095a8fbc09323d30ab48f451f58c2e1cea8f9c0911f6e086c76449fb902222820c2c7750ef627ea0c0c18105a206128f8c28d0cd9477e1c491dea3df1adc39e51ed8f5a20d28f5cfa91e6a051c80551e986ee0c428efc0930212477a43ec89310f9225636486b105f21b6a3d7c7af112a19da3e8c8110fa1479e2aa85a4902322cc40851e58df61d8240dc7af10360af23f9c833114a1fca43cc8bd10f1478e35586daa3c31bbc39c822b0e791f4e08582da8f571eac3e951df8a3606228eec2ad0d961bec34a51db85560aea8ecc09123af40ac10f8edc949b1de452651d5843e2ce62f5860884b31bbc3af425784ae0b3c12c4b35967212dc59a474389a6050239fc7430cf61cfa8e9c2ad0dea0c5a8e8c6cf020211d425151cf8d921ab45b051cd855a0c424c1c6c9239925d64c184b712e9469e1b3839d057a45f441745898d92469a2c1c6cd039615642d143c58b0619f42c443c1878a0b041e05179a2f2213a8e6c3030d5e1b7a8e5c2c1059e07da68dccdd1a361db468e51c9891e13e28e3c047014d46ee04891baa38b0bf40cf8124876b0ed41d382daa387466c8ce91c1910a20f644e883ca37f0b3c1de51bd889a46ee02280a6a3730bfc370515d808e45728dbc8a5103910061e78400a36b1b248d851b38122011c22480a8a3630c0c3704a5194a21dcc4fb51af8d9e18dc22184770a221be425182d10ec146b633d868b092946ae080812483f70c0415880fb22c107d60fa82c303f52d8618186de96bb2d6c5ae84ab16c146a618286e0a34f0c1436f4b5b896212dc5ad51a5839e15542d151a38d5a1b628d0c26b233f1eec45688048ff322ac3fc519d8792159401d83da8f4b026c3de87a5107a0f6a8cdc5650c0d4666447886a8f4f1e9c3ff5197823a039a8cac4d50d291fee45687faa32701648c8c247016d463e05b9169a2d21fea8c6c4d90885462e029806ea31317c4120820aa30f1aac36e5185860207ca8c1c2fd078521164558844a30317ac303517f857a203c8bec8bd103545ee3fc917991561ee28bbc059016d45d620e820aa2e71ee48b8c8ab0f8945be08d82daa2db22ac3ea516b8fae45a645687c6a2cf221c43687c0a2cb13ac3518712a2c711b432551618d9a071c16d515f87061bec18a515d88920f9a8adc2fd034604928acc6cb0c82345e0e785a698d7345c2d68c6aa2af071c2d141eb8202128a0f2c1eb03ca0b6a8aac5530b1d) (ReplayFast.packedGroup 6 0x223c3ec52358ea61492919c04301151c7638e87290d2948c602f8409080148be129864ca45b10b421386550b2e190a915d1e5013548a6387822702b218248b3809ca44f0ea41db82daa4470ac41578034a3cb459c30451df8a7e153480451a78b2e101c200508f8e06182273cc3091541351e436880a9a87290c6a185330a7e45126a1ca43225614ac8994a438a6a152c2a0912293e700a400d844f015926ee0f78121011524760248445091e0f92487c1bd22a9221e43688868a4f112405645238a4e10cc29148ff886a10f429048e38c7a18dc22148c9820a128a3b0c6cb070647921a5c6cb0ec10aee156834b05751d3e0498311855a0c42058c8c9087e10bc04880190052238c84780b1056e039c08f84fd244d02c6058908f11a2232421f842f012213f491381a903561b7608e80c8830b1abc07740b1a11e238c46888c90122488c91388ff13760ae40c282d301621d3c36e80968e9f02c40c283891a8502c647188d1012223248479223244e23fc4dd818507020d7411a838905a60ae4058865b0dbe23443cb40b191a2238c0c280911192423c911922711fe26ec1c482d3057202c20c2c8e311a20244464908f2446489c47f89bb05721d3c04b89a103091b7636e89f314851d3e47188d1012223248479223244e23fc4dd890f06ba08d401480190126062408b80e905aa094c08482d905720aac220842f086e351c48e86211cf2191c3a785550d2a122c2c285b50f3939e622088e311a20244464908f2446489c47f89bb121e0d7411a842f01260624084811705aa094c6a3891d0c4200a400c80e905b20ae43b291ad0af6469a48ec7850ca224726a3c8e311a20244464908f2446489c47f89bb121e0d7411a80930312045c16a825302120b6415c91df1a8723443cc490f91fe0244464908f2446489c47188d113761104217834b121e189c8ec899c921f234447180911192423c911922711fe26ec049881903120b6415c890f016302c404b490f91a2238c04888c9211e488c91388ff1376024c1a58189022e0b54129810905b203cc15c87671cf2351c6a1890f23b2477e32d8651234f1b7c48e4e79829e4092487c991121e262c1748249234d26ee049801900520d6c0738381022e062247fc0911192423c911922711c62344049817b11fe1a0433d82b906320d6a47fc0911192423c911922702f205ec46888ff033a39e40c280970f3a1e5c8fc91df0ea62476048891d1376053c29f8ef89377430412584bd137539e600c802901ce0aac36482db0dba1b2446886df0122032401580190042079c04585cf0b821e640e9875304ad23fe04888c9211e488c913816111a206bc086811d11fe13bc77d8e79215e013401c845b149b02d43ffc06d0f8b1f1445587b0830b1ffc0c28a4ca44f3b2c0a78fd0a44710fc21784fca4430b141608188a43f0134861c09b0f7622b43d9806ca11f024c7ad4f7988b63dc604d89598f8620b4431846e90b32164212490390762172471c43f085e240c27e88e292771f0c4168862920710bc21f809109fa24ea188c3810621234621f842f012213f448188d111c624ee49d8151029e3bca49dcefb029a4232471c09301223dc2468c90323ee238c46881a10346241c49d90c3012e25643c384bd12a52566495843f012610dc29289590a16423c1848f78a187255c3b3920121860bfc901c37d0779268636486dc9207238c1d88097085e10fc27e854120490c2e15286e906de04ac1858825904a22f43ef815c91a323fc4d0809711c610fc2178093003200a4901876b05fe240c47b881906fa47e447083bd11b613f446684ef1eee07fc46888d7033e0d440734fd98d923f623dac89d0f69480e3ba88faa40348044a946e18d920bfc2e786e0a1271b243704f719ee23ad40ac8f769263424c49d832d1261424e1978341131d268647183b123ee26844704f7d8462235a4d0c8ff087e10bc27e88cd09de0cbc846490984a6073c32148d191a2238409588cc91c73ed4464cf7d2406238c0c589091342238c0c58783218e2322484d093087e10bc4848956934326844684f7d831e3df2901c18b0a11431e21f84370a4a431c28f51878f8e45e6456888291c7062c04888e2924f1b248c3491d924e2472864c305230d249e2588926a18f024c1bd810902fd430e3b589588fab1abc2e887d4a1730df43c483c29193062c04981811191424e048818b01961c0c21f842f119a242627e890891c7032c471819911993df60c5809101962332780c37924052426049809112123ad40aa8f769bbb0a94095830a9bb30a9418549ff812627de16282c102fd2686049921e92cb01f40624909828e052c77d482f905e22ee45e88ba919323240c5809124412326049816902c63de23ffc18513ed1f5636483030db51906262816f026d081e16883c281631b744ff409792ca1f5404b8437087e024c7be890902de431c292881901223c0421784fd040e04ac0a6812d1192424c39b90c9043e17ac04d87c10f8621b441687ff10b208340588424840f377421f8097086e024c7be890902de431c290842f12ca13e423a8dd90a4a13f437786b50d2a1c0c3ea881901223c04220802d005624ec04c83090f82424c4368737110e432410f85eb0c16081c2ae82570c82156a4b2d2232185242648489a092c31d2404d483b915a20ea4afd1c107b5)) (q (ReplayFast.packedGroup 6 0x4c1055305809a02d2981c225247d045e08b811f05b54c0623583fea5ff16642ec52fd809a4bee12580b6a5f3013405b52f7848231c297ac0d501d14bce2cc81d2a5e3026c00080b6a5df08fc05c52b98bd64a1611f820ca4e71bec1c18312a4d3091c8bb526382de1904924c009016948d62f282470c6946be266846d0a49469e2cb8400a2fb078c0f482daa2ab01641f84b5b809a1ee48b880b6937702dc005820a921f08fc8bb48c5847e02da45ec03922f922ce31e91ae9163115495c48ad88aa11ba455c3c925091fae0c687ea914b01044dd489d88da48d244dc46d24d12266362890e912f12f45ad48938d8a45522c8c6c50b21163e362858e87b30f241ec43dd87920f721ebc3c907ad0f6e1e483da8da71b04369474d8d861d323a5c6c30e950fd61e583f487df0f2c1f743f387960fca447c5ab19f50ad615182b487e30f2c1f8488b855a498a439c45524e521be23591a6906f11b492447f7906e1fda3f2c8370fc91e8645287a0905b229443947a9905a1ea2400c82d10011f7641687dc8f9f20b43e7484f915a213a00ac8ad0029132e43784ca90cb21bc43247e390de1f8a43ac89310e921c6459889690db22cc4584867916621c23f0c8b30fc11f9e45e87e6905721b44154857911e23123d1c89d0f45212644e8848903f22ac40f479f91561e7a42ac8ab111519de44d867690a7226433b44cb90ce132a212c855084921464298424909f2144212482190ae109240fc84f08490af641082bc903b207c15e47a1903a0af200ac7a100291ea63d480148f471e8c00a479f8f3e00528bbc46122ed4bb602183e6a1931b2486445278122149a370c7910dc1486e149921aa41f1b3490752158d9a4852464c479119109663658258a40f0c0c90351e78d9a479a528c78914a11d0e0498742a3531b248d451a38d92468a8dcc6c923712d863648b60a34b1b348d241438126050a09fc093027d05160498144880b0f3c20243fd879e0ff23aec6cb0eb90c661568318862f0ab418b47658d961d923afc6cb0ebd0506049814088f70f4423d40ab812202aa056c0910159029604880a48dbf1b2436f46db8d921b6a36cc6c90db10f961e683e48ec71b2c3b145a58d9a169268bc6cd1a2d169e36685a68b431b342d051578d9a455a2d1c6cd0b45100e1e7840287ff0f3c1ff455b87a6156a1f1c3cd07c50fae1e683ea87d30f341f443e7879a0f9a0dbc2af036d02a604880a8814f024405341eb8d9e07aa250c6cf094112a636784a889471b3c25144a78d9e129a8e7c5cd239d45761e6915ca5d711f427c52e990761eca973c46b08854aae26892aaa5cb1b4457c52e382e60b6a970c427086613e296fc70309f522464368890a5bb15d42be8694a5b70f3420b83e6a5b31d1c31a52d7823a06ba3ddc8ad0f754b2e08e92caa5ab0ecc96640f780b20f2c3d987c7108e01b403780b5016e0fc407b8371037645f23ddc7bb25a14b4e3d987c700da02d40868161034d4b3602d92cca5a3087c04d52cf874a094414f52bd817a4af2966c05d05b54b2e96080e8a5930244060844d014d4b1e2f28634a2fb48dc03682ed22f9471e22280910182471a962c46d099a1482961c21f01394b060118084a57f470430352bd8122113401f80a6a57700f495a52b980724ad248ec3cd12391ede41687b6a56f02448e352b592b20262047c1ed011b023400b808ea567014c91b52b180a63af2957c2fd01cd4ab617a80e6a557133c34a52a9801e04ea3d2c03d0f494a2693a864283df07bc16d4f4d9e9a054c9444f4d9da205347a84ecd8f4e1f6a411c2bd106e208a3ebc8ad0fad3ade7a68ecd1d6e052c7834f4d9e9a051c0aa8f829e9b3f740a78f4ca54f1ecc952c8ad0f754a8e1e88442a48300e4949515f81264902435c2ad22bd20fe435888f107d3e9e25c84f29d7f3e9c79981511d7d3e9e0a681591f4d4a8637c834aa33f1c3c3044c6fa33e09ba636cc6d0ede31ba94fd19f04d94a76020808495470e345514315855a0e0418a4f538f7622b43d98ebd822201b2758ceb102a605240ab8ebc9d633d4c0ac81511d613d4e769814d1ea54a6e4b5899304ca263263dc30918f54a6634a927507a6110a252c6cf07a2129294bc0050415495e2309256901b20b4406529588ea1a52949c1d72315225e44b8676a51b4a3409d5291808a0354077528f86123e923f6c86f0fd94a36007820ea5170014107528982923aea943c3cd081a2472942c03d0aca1e92441c883115a2172941c1592503120c85151bd812246f24afd19b0aca257a93fc48d090e49d293dc3cd24f549f624784f6a38b03f48e2527b80920faa6edc6cf1bb549e60e1825486270ab41895277899a13f26ebc6cf1bad49d62fd85f90d29202e436880b24bd493e9279052954708dc551527388b2115c88f527184321822937c48309e549b60188442a4d7043407452698eb61492933c7530c91499622291c8a4c71bd4189526187a61a5292fc23f04d9497624780e8a4971074925525b8ff2220292cc11d010d495e22d9052a4ab11f427952538446088479047c3905a1f0a928c14d0139493e22b9056a49b1b3c252524b86120832924c4cd2469491e2668524a48b1ad439d5243812603543a1524181aa13640a0523f8072026a91ec41d245548ee36786cb0a5148e636786cb0a3d48de01c806e8fb3) (q (ReplayFast.packedGroup 6 0x4f760bb93169e1314fc2998f071e12423626692649bcb40d422d8417082200e4a5e809b0426087c29f8de49bcf1b242ec4de5809240f42bd931307d642346f38de50926122c32e862b0c4a1bc49ee54c78f461ef2a62c57b25d1530e39584fd298310f431054bf8bee17d424684870d2952f602987b90f7a21143da94bb80da12cc1f854b987720a82a5bc8870c0d52d69b9885aa9671f3c43154b1818246eaa57c163016952b63db8862a317462c1f954ab8e5613daa54c84910bd529e30394a5910622b2a51c5eb22f2181aa50c607293f221c430846ea93b459c04d549b807224ee456893b01355266261884ea31716b48c55497843e3c2aa4ac26b0172524e8b88802a9230f3c2ab8555006a100c20084691191523e11f91710ff24644a46c00b28bd522e2cd82daa91311a4200495f8792257aa43c0230115521626c8186a66700ec99954838be61922a40c7cf10b14a460239290a8ff1aec8ed547d8bfe08caa3dc41722b950de10c9436a8f3075414d547788be4f02a3ac7b700dd51ce2aa8694a8e3135c26a9446a8df208c454546d80b2118405a485190922142935c03b07b201b423e926aa8d708fc9f553518f9e5072948c0d526a24a42a34c5eb109d519e2aa81cb036d4fce20693f2a8cb1d4c3215463848e02e2a30c23f0411517e2f58219041551762f5820aa81b0514a068140a323119c8c8545b85ca1b4aa2cc24b22ed515e0b081368df713f427c86b50de21a521c1c6fb07061d7aa2ac1612609514e1c5829ea8a30e040a2544f90da1c42a26c0bf289708b4054544989ba136ca23c5770afe1a52a22c4ab07e1510e0b19304a883072c2ac81b6a87f102448e543d8082123c98980e901de1aec09091daa877058498b54398212129a0f7c1e703dd50de2f5919aa86b4f8c04f543392e616c4508543189124f7aa17c00b231111e623c924ca85b03540a2542b8886051437e8312a8531ecc9529314a84f035c24e847aa63f117c98f5425a7be110a7a9c04d1ea5508e261816326e204da9f6c3cb27d94ac609092cca54f4a9c95853f9879e4fe2a10c7b122e25072a0fc06305b5507623281690169506e1e993bca83301642308163028e505e05a9173013150562f28606a827112c398849109fd50462f9918d81264632a07c4ff028a50361c0888aa8174f3434a54098812012424780e901de03f4a03c2f702495016088931aa80700f42b29401a7c602629ffc21f11554ff627f93698aba4da28d3c46b234d4fee02280aca7f317cc97353f7889e030411680aaa7eb1cac49353cf8d624f3a9f9c4470af64bb29f8d3e122ed023e061808e87df126c1f753ef85f607ca9f6c48312794fae232816f01714fa607386bd01d14f9e37a831487df117c2c683eea7cb026c9f1c74907b54f863e392a501354f7e2fb93dd8bea1a529edc03d279308fc9e49176a647039c99180e8a7b30fcc11e858b0c8d4f5e24d83f0a7ab4aac34a85f708854f4e2bd931281e300e407853d1879a111c22153c18be2213a920d3c1248145be241916ea61317cc235864f26114ede23293b6a79f0be44d053cd81ae11ea9e5c23f279645da9dcc3f3073645da078c48307b2210c3e193b881d703c400d80eaa79700e49e4c7c7278f4a949e2c2170135184e22385770afe0f7c95584ff0c26110a9e1c4db0d294f063d992a527714efe43d88670ad54ef6225862125471cc438f92ab25461a529ddc37f11154ee610b923ea76f05bc05a53b58f724ece8b892fca6f7010c9bd53b1a2fa02129d7c44b275b1cac31049bb8f821ee43d3917113754eae06193a9808604749bd53a7921e4e963e392a501394e8e060822d23654e863818620a73f1ee404f539d8b160fca3b2c3830df61d92904c57924114e6e2aa85a290a715ac43a8852a73345d497c53978efe1cf297ec46725f94e5621384350c494e4e43e881ca72311d4251538f8be6194c312538d817a02a29a2c46726894ba62f9864f0c4945be0eb806f25d20f62091c12322dd4e2e08e8084a713111c2bf86290d6a0faa9c3c6b50e794e16223865d0af618929c1c0470466149a9c0c23301494dfe00580b2a45b1d4c916537d808a03ba9bdc40900be021a9a1c655113a1d4c9a153798ea6147a9bbc2db26eb040c0838034a6e745c405a53718fb21f2c05a536f897e4db627c936b88fa0f629b4c7030c154d9e11980aca6cb1c1c30653638046021a9b0c59707f94d7e05e91baa31b11b48c6535d87ca4d6e35c8580a6b3017c01a53578e0e18229aad1d107fd4d4e11f93070f8e02da983c7fb0bd608fc983884ea6a303a49a7c6bb269b0bdc8ed518f847e463c95c534b903e22029a3d34704154d269668084a68f200442c52b788924ada9a2c04d23214d0e21e8642a6830ee406181aca67f21c443d533d90de101c00b83e8a67700f424183dca673030c0f6829ea66f1ee404e43f58c9a148c2c5849707e94cd601e933389060f62998c4c302714cbe2458694a65b0ee432c829ea65711f4074532989b22272993c7530f314c96021805f08120222990d16d09864c8409b53238d7a476a990c011103d4c7e2c683f2a63b2244425531b809a01b298cc307041d4c5e06a8140a5ab0e9496a53158072026294ec11d25394c4e2228049091e0faa988c03d07b14c3e24d9154a61b101c48e530b88d64c262cb8646a60f) (ReplayFast.packedGroup 6 0x10ec01a55d782c204340d455d59e2e086c86855d3909a1f3ca2c55d18f9a224431a4583804a160c20055cf80be1002ae6c5550b41572e22d804d08de5726a56806eab8f11bca569236a56722b4a5692b2a5f71ec48b892fa8fb7091c8d0809c88430ec40d7441f875a06ba008c41f00221084ae083090fb657163d3820eab8708a405255c18612054409d40d981b205cc0a055bf87620d82adec14f026d56ee1d883ad0cd5536621594d8ab73010c1f455b785ca0ad2adac2a506de208aad9c1bd24db154c2c8518b8076217442d885f107621143da918b07b5455604984dd061e49b2429c46122a917be2f285ef10a555962f9844b29ca4a8422148c191821d32aa4d5492ac94f6602c9171108a4f6405b55b18bd60874184842510421f643d3813b2b5f003c96f40ab889e08bc05555ad871a09ba9a8d30f00b24d4442655ab8986052c09b55a980760f62a96c40d25d94556422917100b2455405a84972a59569e225843d0c1e13faad2c05307e5568e112809aab430424251559f829e4a02a55c72d0c45507e26694aa80c30184a0f559d88920f92acdd2630f7156660a69262ab2f011c1f5405180a2206aacad4db05694b9e1e792e6ab27051c3a5536188d64d821dfc2fd077d5646080924cab1f0b441608124a4db49b40a2558d807e029aac5c5970bb1430e02680392185562625b8a74ab0f11141f5558587e652a4237558385120f02ac0c5d303e955fe02183eaaafb11848aa515188b64aea7d9d13b22a23ecc22d957b82de4c12a44c44507c54c662d58ada994f11340554c73889a02b2071d24d2912128a06fc0e301be00d25d1c4a3112d0cf619b833d0656329a5cfcc7318ea2e7c18e8ba298eb31cc190832718e931fe026931900dd31de1558c7f2af631dc1978b9e98f3165c129864698e72e84639833318f155ee63f8329064e2ec263fc2ad055631fc639833f174155ae15682ab2ad555a6abd9545aad25512abdd57b043e0874779557baaae3bfa616c86b0c9103fe61684b1185503ee07f80fb006955e6247804901dd55de01d806caaeb00f404d557388b602daab8c45b0fff01343ff80b6a6fb0aac158937caadf00ec6c7556d8e5e13eaab5c3b10e5e0d6aab4c2252aad559e42d846ea4c745b48b8846524c555962b283daaac71944a7655618ae64aaaa00c03d2801557e02c94eeaabb164c323555b8b3a1012aacc2272039555e815822120795516aa28eecaaab1c9c35c84faaaa701340594ce990da22fa0f0c36704ca06ec0f04b5796ae12cc2588b5896af2d5c25e8ce8aaa3116c05c554f80820114064554d80b2118405d554b88b611baaa4c90308dd551e48183d6aa8b08941118edeaa8708944a4545b8d3e516aaa0c7ad117154fe4d588ae929300f44a4553d8d9a1b2c321553b809a01baa9cc061080145ae02694ee80cb10e421f82cd00ca488a681c5651b1d2d765c28b7506522dda320d16b0c81225e5ae8897096612e46815537a59a022a67dcc5719de16c467d55358a8e3f0aa99c5e508b2207aa98c5e5245148f691e9064aa5f0894304552d82c21482a95c7b925a154a601f80bd010d549e42e846eaa4b14fc832523da47a548e29f906ea47b4194225907f088a412c2268eeb043e48f2a90c7bd107a0f64a8fc47d09f5140602c83f289f713ec2158500a6ff086411f826d100a200c3fd917126fe517aa8ec26d100a200c9529171013600040595503a54a45c4a818098820f041c07e8086aa3700f4a64462b807e18aa8f2d1e5013d54661d6829caa2f13640bb8520aa2b048c9d8483f907e13caa89c30910b220041065511823a01041d283ad07664c8c96680d32761543e22791baaa1b00e402692f9016a48dc036837101ea09840dd88bcaa17048415b80e6aa133f0ca83c54d20c94ec606193b0aa0b1f043e6809b2a07000405a52df8bd6083a91ec03d01364a9442e87bd107a10ac1ec846f08fa4b7c91e550180a60fc2a26c90307b11fce0a7874b807a02620f0c2e703c11bce2ff82348c57113ca2645d58baa2d82311c623085a18aa1cec4d90285072601a922303920b6a0f0c1e10fe60e72378c6f10de6110a1b9c3730e9553fe120820ca9fb102c02f91a6a9f7113427c4983a39e260c1f454f98f361e643558b608f4b0f243d254f78d4613c438954f58dca1d2aa79c6a305d253c619a82b299ef1e041c3863f04b133c63b6836b073133b631c876298b30da41cc4c5599da316462a85ab18a533b667885b10b5e33b2678ccf70b5a33c28e1d19d238620f420e885f08dd53be22d846f296602daa76c5f30c4d53ae377834aa9d305bc26294810169539e06080aaa9cb13342368442a9c7116423751638ea6458aa70c05329bf4c7ca6ed4a9115937966f283d5082123fe21a88ff0a3e0e243af41b1836206fc10541b3836606c43f8541b8be6506c22154db8fea2052a28d451262d1fc60ee87f10ad5138e27183d8a9b310f431254d789a613e23f8c8670fe1535621e84f8a9a717dc2fa94d189264cbaa67c047045a02b26f2cde5299b153481a54cb807253260aa8098a6f3134c0a24de59bca4de47db54bd91fe191a9bcd4b120394dce2369378a6334dcc3d84de59bca398a945c7fb254a17ac10f884f013612fc002931902893c263fd92a50bd6087c427809d013604c49454de5a06640d46f28f091e05)))) (q (q (ReplayFast.packedGroup 6 0x597c35590c90db2173c4ad4097885e110406281e10c4a265c05888f10a120e644f6877b012e281c133921b12f109e607a87d10229078613c8a2f03c227b40628997016223c417c962513b60e64780966085f307844f688f10a12006401481a301cd09e60f089ed018a265c05880912caa0bfc9e788d1134219ecab482f9136a098413c42f981260de418c835e83c303144cb80b103c228bcb1e826704f325e4b2f8a2a83c303144cb81e10ee228ac51b881923f259844ed41e1818a265c05888f1012e099cb2740c5818a09e405880c503c228bc19c89ed06ca28cc3bb80970d320be44788441085e17fc310837f136a09945b0437f84ae47e43168a3706d61b94a7a8ce90e210d960628091046a186c51541e18162006401493cf03c2432407341e1867227b405893cf138a0b7c17c80c511e2024c0488a3306fe597c4bc823503c21b648d490930cf61abc490963105860b0450c818b0632094ca798365136a2044132920c83c325e404885a90c9e095c06580c9136a062c033877903c10dfe0628441085e02443108234867302c41bf8339145e0bfc4d086af003200a4077433986fe271417c833906aa0d1c51989db0dd22534519869f05ca0e5e3ba84ef0e26592445a433981620ce4478437f816223c49e78351145e0ce61cc958285f302c4478831b05f227b4ac191f7034625344ed8921064e27149e7966485f30c6c06280b1067227149e79627145e0be44bc4339863a594a17cc091063608dc515861b14660c8c3bb89db012e587413289b4818b0be447840b191e202c441a80c485f30a345154279812208d2062c27913b602c40498091132e03148fb91d32c3a27b451989b50672098c17c8ef3043e424217cc27913b603148fb89ed132e024c8e98a33067223c41bf827913b6024c06283170cf6473416091da818b02c447880c5244a476413c89db129a0c6c3b38819146e484c51986e511e202c4062825f075e27b41b5883312f20b9c1cb883110da53dc50c86bd0532198417c8796906720cc47851d984f2276c47880b1018a0ebc18d837f86fe20ce1498a2a86ff097c4f68819146e0dac3b389c505be0e5c4198813012625e4b2e82b3145e1a9451986f50f160c641bf8298818b265c048963d018a25e413389ed0762032a062c9972c7a02448ec89ed07622534b2880c500fa065c49051d984c628ac4da82570caa4862523c37f04a509e613c89ed016223c40488a47051208d2523c27913da02c44788091132e291c8ec83af0195593e5158b6196c225e28ecc997012255a4b27827d1369291e04883b9076255a22eac6af0ba909e65238997016223c413c897904ce598c8ec5665897a28bab31c1ff136a48961408a2a84f3291c13c4b61a436281a13ccb61132e23c491282792cc307fc4da4b6191e202045034a47816223c441ac091148e28aa175c6a5056502c6515876711e2024432f86510196095c0c589b5016228bc5b0966113b60bac4f68399834612f449042eb86da17fc1758a330c36593a175c2eb0d320c8c3748399106a1c42b30c093103247dc8e9879696c3197c3288257136a062c32d85ff0ece0c6c39695bb146627b434c82eb06ce0e64418886d0e221ba437289db103228da058c65f0ca2095c4da88f10122032c0c5865b0bfe1d9c220842f0f221e143c589ed146e28cc31483670dca598418d966316c225e413280b0acc71a5c3588711138a22e416f91ed073159860488230acbf17448da565d85de2714b2dc69f0565596617996578d6e476ab2ac78d05fe249ab28c0912ca23b22b29c33513b658dc5195651ac9a265ab27c1ff132d593610f8fc4ac971aac36c564990260acab0ec0932c39591e3748dd8ac8b0e1c3b156438eda5906372874cac7f0dfc18c563d8122476411a8996ac770dfc32440b181622532b1cc17902f64ec2b1bc093069e474a954c7f922da08341048423255158d638995d190da2282adec4672ba146c626195bd23620272b19c72f09f9497600c802924b958c6048828d019550a601c804d285201bab17c6b105f11e8602a80570f41570626195c1001223129ccc7b922e21f043d3939885f30be436f562d85f21ac48ed562b88c24f62b14c34b0c85589e220842f01220bd4118823923b60a1c35d86b70c4158961a291f6ac47197c3968626ac43220c304561f8f061492b0ec37f2399586e0a381631255586639b8626ac2f085c11f88c50172002c0958208ac2b10fc21788c6a74f085c9d34a1fac2a13b42778a1eac2b25142758956ac270f3c1e895908eff1dfc493520385fe1e1c90156118d5e1622b07c1cf04b558363ab817b0a494c7e1cd931eac170b442515609a35246d4046560789860c24ae08ecd29fd5816237885d10b64a948b8823f25e1524e05c949304d9580e42e88acac03055404e55ff84d60b9c13650d1a1a2088478b55fda2e257ee42d88acabf3021c2e98084a78f22b49e3885cab8f116c02681d72b8d57de04d92a52beb2174a7140518e6a1a52027c04f00a156fe39795beabd74d1412395eaabe72314af8d1712acd55ee232957aabdf08fcaf6c8c52bd7524c13555e98d2a49d41e994e4abcf08fc135406b80d6099405955e588761932a7fc5f129fd572602995c91159578e2d58a9aabc306dc01a55d1aba202daaefc05f0111577642d917128b1576e02c931eabb3) (ReplayFast.packedGroup 6 0xd5c07552718bd649c2b57c215231111ce239933ead5b165c20256ab84461c3cb54c5e50c115a9e3ac8700ad4b113427f56a38482085413653bf8aa64efc2c756a183b6229e43e88a6ad3f1254076569d91020014b4dc7f928bd5a663a9879aad2f0ac415580ecad2b151c85d56938082046406980e8856f048415b80eaad031634b405691a4863ad2b47c0fd05b5042e08c80d30215496e8de90249b4715942f5821924b600146d155b189860544ad8568d8906402a92dd43724b6517ab45c53b23bd5a2623e83d6a917102c452948b08015a062f89680ad0f08648c05685aa66216ab41c4d302855a061208632acff0dec1dd47cb889a1f2ab3ec855100559ee42a8880acf313ec2989124acef134ca16567582a605647fe5673879e104c4745671875a0d82b37c42b087a189a86dd0db029a05647d650db9f12053c86d55a78896188cad386288e93027c3a483d8a07f086c81f566d8a5a1514753566b875a0ee482056698456599e39b8622accb397c2a28e56acc7116422a8ff8acc3112c39b95b32ca5597629685452029596e3668404acb3103c04456538456240a9eac44b27a9594622586212c9f10f427b412d884e04b28c5c45500a6462a0b2c4c502ca04e2b21c2ab055a0d7ab1ec2b1055a0512b0ccfbf2c0f053c7a451458a7615448a255c5807a3dc2adbc48312912f6e8e68bdaa78713749e155b3887a13f290cd3e3243156762159597887a18a2aadc427086a18a2aacc67b0d121612a85c6cf02120b6a6f3c6cd1bcd53a610d9040a577116495d54cf88961cdc93b52d988c64b62a48c6b30b091a163429490a9871194a7454238296508aa04d4091239463e10c918ea60f08649834367a40a0d9a978c45b25e14d4610a9606a363053c8d84c7588c24d4219ec33d18e951d622594c2a5234a443fe534388da4d0a34dc03b1d79004e172869a8023004c008530f88c24c3a928c22724a14dae1129558a6530104a8540658596019295fc44f299d4ae610c92b88fa30dec3e8520786d6590a8bdc0c12b85140623085009bd716b4ad94de98d3e56da6f1c46b2ab536f60bb9328913316b444c4da3a57e0f6a6cac44d27f5361e1a996589193011cace47fd8892565a3cfc1011bad109636788c8854f1ab4903412d886a189a057cd870f3e04b42f98dbd087a178c0578737089600f415282a7049608443fe883d26d613fa096c0af0e6e112c115803d07920a9415386290c4e15743298dbd08ce092c2f882110ffa1e9c41e87c10f9a20841ee874b017204b423e830d0849361e8bd8d7e9acf22944d04d5d88b60aa6154846e9207112cb0c47d981860eb415047cb89a64b9a212d4f31acd0aa648183da815f1e7c154844b1b0e02bc01e82a5054e36546ae809309a6086c9fc809b1b7a1f042f895c48553361c01e83c905520a9c02c84248f3f51d46d144258f3e1ee410d809a8403102c2d393cf0bb102be01e83c905520a94057814d1bc637a4232816f098a04f43ec87bf0f96109404d820127d5378ea3a80af029a378c22592770e5637aca17c54b206902be1e482a9054a0a9ca17874b0f821ee43d3916d026a04ec0578423042158c6109855d0c514bae26984fca2f700f4975917b278958961c9826cab4b085c4a4556986f2096aa7bc737061953ce1ed890329c552369f48494a8f3010406a9259023a030c04580e705ea07caa3ac53f1b355186020811d25e950be15482a7007a531c3a551f5a3ea190aa10c5550b72455a9ebc4cd09f14ad622d92b4a5d7085c9eb4863a5d64c423d4c45b07920aa4153804d007611bc3d488628a4f011c293540f88124bb29eec4d1288d4f5e15282a728c14eee0299576a63f1154ad2430d89a613fa0bac30d02ea04fa96dc17725a713640a0525980824962930c4e9103d464e02c8461263e464a912c3051341486e42e954aa43300f49e2521381b20b6a906c0412595431e01e954b10ba4a948bc883b0136431c1ed51f7a85e46428ecc4690885467642d917110ba1fec11f948d118945be01d916ea2eb013496950c78c0a4752848c0dd00693c0623e89489de7055494047af8f5e22bc3894eb7844a22aa5b0c443146f0f449304a33809a508475e4a2f83ae20cc8ce4a2b81aa134ca07931694331abc36c4a07ac561ec24fdc45913db11bc3dd885c93b708f4a3c49c5843e526a4dac4071bc9265e02492da92f313649ee495b888e49ea4a6d1711189248602983949213010c20483e491e308fc22d846f29de217400587fb28bd20d611f9175118920cea3a8842903311d425047d1833e0efa325c34f2775191632584350c891a6eb2d89fb28b5142622780ac8733035409f439588ba4f5a1bfc585088e16021b3c7630ec20df41ae43658dd21c4a19cc6a905650be6049809105273ac475b42818c0a1c420f0c43f086e431c0cf852483b71a6c2d880c585de1b4a058c441086e242412b409783b6031404b8997016223c4220842f03c24e3c31290890502092c4da41db83b628bc04b88f114560a543bd89ec83b7076c51541e18122421c10f8ef083b702c49e789c5012e097c062899711e202441498295050225e44f689b505ce0cc41b381bb03c228cc35282b3102a20443fa883103b60e54033818b018d078605886ab0db2173c5034097818a02c44788441085e024400c802103c218943148097145e)) (q (ReplayFast.packedGroup 6 0xeb445e8e709edf00f41ed883b012a031ca008f6f015e59b4b729061029e39a46cf8f632a1a25e42329062adcb116c41d853f1b4d1a1e3438494acdb1974b304f6f9076431c7b75553829e3e827b7d06708b65b92059c2130aba02cc7b7865d0c46599c3969757075a554a7b7d0c7007a419c22d8099254a5b92059cf6f0aba084cb36865d0c46599c39680b32eaf3ef47e485451f7d02ce1d680b32eb959b6863966d1f895b966dd8db72a1a39c2b36d6e52eb13dbe04a80c7075a157410990c71ede5d5cb36865d0c461cb4aa9d5532ebb39d473485451cd5554e01e80990f7a1ed43dc91712636575caa9566da50241c27b7c095018e5d5c01e90c72eb2157432e82130c461cb4a6c83ad1ede25e406a9317028a05840ce834d01d611f41ec8839108645c43db95531cd259b47355553809a554c037823d03aa0a627b7cf6f2eba3d9429f8f62aebb053cbadc54b20c15d668339071029e3dac4bc852d20f15d5e2ae82132cce5b96863803d1b7636dc738906708b65b92baac14f1c895b96a86883b07b211f42a596e49edf3dbc0a790749b4f39ac6d3950caccf1974b3344cb8e6e569a24cc49909955d1e8b89746a563010404492b101195aee2c596baaea7120c885575185b65b2c14f974f86fa19227a8c3431ea15d36255957cae9708e414d574388c211b49ec56cb849e5d0a2efc6cd0d92177a863c21f2d965d2c2d4821f218e00f41e4809b0f7245c42a685eb2e1641a4b74941908c251b47b1881f02c212fc98b570b807a5c2aba5c21f255200f47bc8fbcae930ebc150534982324d22ba3d2432e8b0584a36574384a20b6aba0c92713421abc27f56d985565b62b9fc55d07b6210c3db869a8323026c3dc917108b6487c0c89304ae735ce4aa5573d875e4f3ab99c30925be003c09a50c7a18e39a48639732ae7712e44a4573988b6217442d885f254a45c43da9315260a063498d5737875e0a724f6c455007a27b2b9ac54d1cb95cce954821f007a487c0888fbcae6305640a68f9aa317462c456572f8f5e224443094e2ae5b2484831572b8aca420aa4ed49d0c195ca62cb93612a72190c8fa84a30d160d2ab8ac16107395a1644396a8a46f017c20148bd809a4c6c91b810d03aa069445e8296949b013452652a9a5525c52960c6cb0c89180e01e83c908b6552491e8f792a96217442d92a5107602641ed83d90c0611f440f84bf09ce13e483743b3823a01040d783b305064b0499152a9843e4aa2ac5d68529c554363d987c72a194aa6ac580c325515c9e2418e90ab17087cac5572588b6552ca5980b8ae4720ec1ec847d25955c762418e6aab1700f47bc958b03da5c7481a9721875a4b5ab8ec31b023a0104b7dc08500465c72a29d6fb225120ae4bc8f9a868705341a1408f823a023a1a1c09f0f8220ac4318309047a514c1a1571f8ff6082ab8ec0e726460bcc0d7571b808207b408e8085004603a407393e9092a0aac3439511035d562e10f92a98b52097cb7e92a90cae39a401e923f1b36367c1269068a5534aa4b7e825f1cd216a401e804d247e487c3d289490f721ef40868d9b1b3e157423e88450f6a12bc126806f2afa41a40ea80eb20a64f3cac553e58aba4f92b8cc41d0c115c5e2cd85d88f371b24365879aae2b087cb65d6fd2d955c4e02f840e816706b410982a1053a075411e80b2ae23087c91f424d88ce01343dc87bd22e21ed405a80b7049a01b2a4ec03d293902ce02692370f6206ac8b880b2835b00f491f804d0f721ef48b887b500da01bc08681d503594aa6954970f8772030c96b570d8e8a1e62954d6f9218e39a28d3c66108d6165c8d3953925520792b85c4672e13092c4ddc9bb0135469e33091a6ada7026c3e087b90f4e45c4b69533f8dd64cfab83c47d289b513423757058f92212498756d3ada602dab81c5db2e03162c280554d82c25532b7fc1610355577e20595deadfb00f47bc56fb807a5bea8e0c5eb23815bee241874982b21d22b7cc21f2de95bde0a79428adeb013401e923f12921ef43da84b900d95bce2419060ade3120c89451a788d6165c8d385df2a72018c36b82db255309443aa8644835b06b414f88bd82c208f4aa9424d81ea0dc412688bc90c70c240a692a9273d1b0e41d88628167058405946318d861b1431856efa9fa40b2b76c03d12755bae25084752d255ba683294fd20a55b9e27d9074adcb55b484356e386124aa2b70c14d028e3f82b6fc3b103510d261bb834911155b2eb6587a4a86f08d45545167a78a459ca1b56cb8aca41928d0d1a12b451ebe22c96ca898f132426387aeadbb00f4aa4511d864609b22f7cff30aa244722f6c5ed0bdd5b6e184814d02715b6617982daadaf16fc33356d5890620fc99956d380165172b68c0d709295b3e266889aa9ff0c24a7f56cd801e4d1ab65c5e50c655b2691381aea7834f0442e56c78d9e1b2c291460b8446182ab62c1ef02460232b61c53f1dcd5b060e181f2ac930de41de4f3d8a663cf2305c70f0bd6182a413d649104d47061ed91c10c155afe1c79006ad7b043407547639a8e5a8a33bc37d0ec5132e2658676ad7708f432255e98e361c9caf446fd8dfa0c5ab5cc59f080905961848164ad6f22b4b5ac85d107656a442f87b510b6211422a9501095e4eeab59c83b266546ae21280ef01d20bdc8d5508f9b2a5a94109908ead63) (q (ReplayFast.packedGroup 6 0x17ba100d4fd12925bf48a896f082cb07b432e8de702c906b601e97530e92442a0b2c0c303da010408e80850096577c01e809b12921ee423e91712d2e4b5499c823d22ee02dc22d9752816702bc01e93e51ede047c0f6844b015e06b40b280b30cba56acb34803d01361ee48b882010be6188438183f708c20164b7693d9206a11b41428343283a3e721fbc03d07ee153481a83431f2d0fde01e8fdb06863d3a100c03d01361ee48b883f72dda516480294191f4505960578f6f023e06b4059865d2b5659a422581ed0082431c01e809b12921ee423e8845040209d40b2812100fe176c2f0858b27ea140431085f307ed05964a4803d01361ef441e83db0d4e1ee4422917108fa379c68b862d1ea205948bb8501037e4efa0b2c03d01361ee48b680952492153481a8f97221a3d340b252499fe214cc7fa4f51889617ccb4b84cd08da191ca0d8593005a4b2a68bc03d01361ee48b883f72dda516483443f7a2a2444c2a68ff884031974b34844b03da188c9ca8625271e110421d85f50402176c2f08d172caa0a62100c72b0e62379c020807f2d2e4f5406b80ed2cae0b0c10041ad8cba07b4205805f0bc222944a4847d27ea5942059c0c30165047e08f8f6f015e06b44a483f72e4d357602692f9016a06ec1b8881a87ef00f490f8949247e1ee43de87b5107a0f6c2ae953b05da0754422865d218e0fdc1ea84112e065d4a1fbc6a7247e1ee48b8865d04be4bf4b7885f3261608f40d99398835b02bcb7e411f9ede02bc01e8095023e031c9f295b30cba0254ad581ad206a3d341fb87c10f721ef43d3917122da1ed46ae8e4b1caa397e18481630836492409a4d5d8896197401e921f2a76357431085f302224bf48024d5d83aa00f490f90350cba1c0c0888285807a3d420d6c65d129211f4b28872b2dea15342a58e5e823f02bc01e93e5015e3dbcad9865d007a0f54ad59643206a0fdc3dc87bd22e220f41ec847d023e0a146ae828326da0fdc3dc916d097e06b40d58e4b02c25b6a9b6c44b007a56cc81a83f70f7a20f49b64d5d8cba112c6ae43f7807a48fc04f814d1c95047e32e8de7023e17642f084110b2a165c1fc83f72cce502c21f843d2779502e225941309fe1c7ca0556679a564bf470a56439ede1974a3a80af0896252423e93d71d4f252401e85330972152c90f8ea6ab67112c32e822b0e6e59bc78084fe8837106c20e928c876707b432e822b0fb102ce020811d03da021401180e7055619746f39669076602caad5c44b2cee490c1c096690626222c2fb8620823f1974a3a844b2a1a047c86494c12e81543632e80eb2c5a4f3ca55c22b29550a1622582851ab94b2eb4b80e90052035c9de93d5087a504a8a8c5f12e153f8602080c325953dbe0578ebd807a431c7bc9066815f086c05749db8e6e59a4b29966f0bea504c2c2412d81aa039a057c0af025a53344ed8f6e9d43120c89249db93b64192740c1632b55276e10989db0a8e41ba4edc03d13b656ca096c12d29993576a6c84f8825b35741e4854d025a3a04b79893c9d030554830412d8cba084cb3387370896594c2b985792c8659bc0968441087613fc2448da127a9384e1a680ee9abb431c2a69066852f102c1ff40af815e0a5c6ae903a9b4f0474020808d2e2602126aec2a11f85276e2ae8d5c8543030cb904297842607b414b903508b60a8432e8fb7008200f4061811d0536021411e804b016e5c8c3e342a183da01048638fe101860474b7d429783da084c86382a1052e19743ec8fbc852f01048018e111c26030c08e83ad052e02140d2802300ba016c1c2932905b50a860f68213054219743ec966d09cf14fc7df42a1842607b415090c71f890a86061811d075a069414b8161047a5c92059c08525aa0a82057c0af016641948a884e71cdd02be05980af206a02540c580c7042600f422d8da70cba3a04a0080990aba1ee43de862322e21ed44ed85471cfe154439590409d03398c273c45b007a139a6d3d035218e543474040af812a062c06390c7015e419c734865d042600f41e4804d1b4e500404c893d285215743de847d03aa188c3da82a126360d4cb5e4da782aa4184109803d2e7e599a6c5c8430f6e3af2057c2132cd619740578d8b28021574b3386230e5a151c2a88ea09b170554b368e6a815f084c057865d08b600f42a38d8b07b6139c2ae80992cce4a946d3566ba18e39c4a86c03d2e71139e0c78197149902ce059903b0166139c7db4d8b9072210c8b887b713b5139e059903509ce398c109865d08b600f46c583db1072210c8b887b725f254ec11e81d50532152cb354d8b815e5b9422d803d1b1640dca8692a51076026427683d8adcb157432e94750a964102273d0c7207902ce059803d09ce0f6c8329665907a217caa555d7809a4ad698d845b2bae02d2273d065007a4ad4109855d1ede56cc737845b0aba084c057803d079236cc91e906f2a1a4e3c41d908107b217c4273884eab671cdc22595b311793dbe863907e917b1cdc2258628816702cc7b796e5117a00f41ed88430f6e20e48b882131f7a197401e845b2cc2276cb3283af0e5a1e7415085cd0c45276ea9d89db25f122f67b782130cba0eb414e823d007a0f6c42187b7107245c445e8e6908b65bfc05c56e5807a0f6c41e885f218e5b94aa59002adcb00f41ed88430f6e20e48b88213218e) (ReplayFast.packedGroup 6 0xac4abc8d629ad745e495280b3056253046b59261a54a116c9688007251535ae22d80b31ad6087c2f592d1013a18240039260a983116c0598f09a54a4b440038f08826f1f5c09b4e5f8082397a157c045237a36e2059c0b3055e363a6dcc6810d260aac158849501dd357ea71885d1ee21fec20dc00523110d6622d92f8816736e405996f306b2106ca6095b6883736e405983591b1236e405996f304363694b79803d013652443dc916d0f821e9c6af8309029a106cae243599ae20ab415583ad04560d62b79cd7127ee34f290cc03d0aba48629bec5f329c902ce8cb8db91ae20aac15896f31a7a113c9be91bb08fa348c02280e7007656a40d180b2ade700f4b798f78ae07075cae555ddabba538ab7fd4e329664d12b7ac21722a157ce22d804d2be5465e0209196a65b17cc22594e4a32f35c472fc2ab0562465a560c0bd2a1d2ae615682ab04525bd24c5c44929610abe6dc82af1a46013422d8d7113162ae4af98d8095734e8c69e498b9a4635c415682ab11b6084cb79821b2dea362246dc0391ef10abe02496ff088e35c416582c9055e030c05e8d8104a634f411f96f32abe365ca079359131618644db42afa7e60f3416582c915720abc11e825d0ca623dcb8142af91b6092c6df865311ee194c2f98d710d221a3416582c9055e0ab415582b1006a4d642d286470c8a11b41a583b91cbe4cb46c48079158e2b0418e8ad291b7236cb81d3592abe365a55cc6910d020b2c16482bf03e63604129823f11b62a3455d93590b4a365c55c91930b5e36fc55e86510db55bfe9f98db0adf7111c2bd840707cd5bd61d68358ade7085c6c052f190ba216c952917125e15bc611a8a9eadcb08fc55d56e1828e4e9aa90c03d2a42026ab6dc4470af61882b5ec9c9063a277ab4bd5f1121d5a361c68992ad134674456568583ae5722b36c23f29dd59ae11f955eacd3123c9be5667884613ca9ced39d0c8958f6048963caca302441e680472445590e10f80391ee1540e42e950310b5064601c8190ac7b00fc9ac55d784523652ae1c0bf237956ce024848f2d2d35c62a68d70a90b0b2416682ad056204fca42963cab57086c8a85599845a01142845561817e46eaa99c04900693dbe22384071edd543622593f8a983086c6c454b7a8d2211a9acc2af05620f3c9ac5453879e017ca2954a58d4a0d92a48c4d32c79514e0209222a89703a417b80eea7fb15e49ea53f5801a54ca9eec33b2d513d463e08f5126254f662ae847d07d10c3e06a830f02894efe8958531226517b6a5296a889031ee435384810bda207a9ccc55d2d114db69419034a67315e4ab052cb888e0f3439b891d091e4c4c30992b5886613fa953c48f262611149fe524980724a9c9685149808a570a8a3c7b50d352106b428840a28b08a48d950058cbe401289fc72b2ca1445e0ea85d89b6f112c6db50d9899e4f72802c72b0c453e1e955844509ee1e6424387510d293dbe2bd83e29eaf113ca25485187961304428892094b3542c52c4f518aba52da7a7c21f1dc1040608084a69d9b086c81848839106505269cc21d2e6504d676681349a6f34e469b82da9d7b0f4c214843b0c4e52443124c8b9e16052476a4c87990e30fc2d78c8a9d4f1c7c398861516c13a8610d903a9d3700f441d834293b708ac4ed4dbb845636ea72fc22b0cbe5cda6ddc65f2e9136de39b92ea80a31c8c0284d5d843e416a68bc547228915262a4912283b3087c0ec40d78912035c07447a3889613e209cc1350272003c211820e8e931d240a681591f551d267c3814f21b117beb708f8702a63d5a150d485028904a60948ebc83fb119c5264129a18e04a4833854d1f8904a609490c703b3086c81e412985420eb4863803d025202643dc87bd1ce245c43da95d720cd04a6094814f218e3dac4bc90790a5a419a094c0af218e39c418d818b218e00f41e4804d20ce116c0ec87df02ba552c42d885f22e24be405a81fd02521e8a0eccdbb1b6e013401e845b08de572c42d885f03b245c43da80b51aba03d498d434387b60f642ae847d2b4d0a1610d8e62835b112cb3784fc82cb086c81a40b3809a20e442191710f6e4ad2057c03d015e3dbc059816527ca06b2100c14f24c506b61008949035a3a844a4854d2d1906b610081ad2cd256ac01e809b0f821ee43d3917122da0a1480090351f3e054c72f4285929211f4b28872b0a9a152c80b4201840206b44a48ea1023a0104b76853f0186445c2a5853322a2017c8a4913f228e02141dc875329f108060d68f012cd2112c08e8fe101d607a48ed96572982504a0d6c03d0ca63de48a8913482cb02bc01e93e5016602bc0b2803d01361ef441e81ad2dea14fc74d41ad9d2a4ccc8924165816602bc7b7803d01361ee48b881650ca63de489a92fd1d2905964a4847d023e112c9eb803d01361ee4ad594751d4e44b481a95991f3d047e11584ca8167047c7b780af007a02cc9f2803d02ca080414285ef068640d4b3a809f0f7219740f681ad108a14042c585d922e211848bb823d053e5954a2c94530be64f6421386208bdf08040b281ed0cba00f404d89490f7211f442283432ea614042c585db0bb201fca8643f7ac5a03b21a1d6ed0a7e15347f94285840205940f6865d045652ac311803d013625243dc9171108a0a14ba991770a0208f42c582992caa1762142d6ed0a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c9b151d3a9ba03b28cec11d0349451e1cd957ca107120cad25081a54a568a83bd5db263a16342f2845f0c6541be31f83870ebd41969b59556a0b308948384cdf9a36337c68fc7711a3d337e3b48cde9a3f1ddc68f4693859a1a4c251503b84ee0becb244eeba0763baa825cee120771594776427b84f65b02814d1470f913f0e3e392ee824f049c832430f89ba0c3a7b4d40f0812017c34297389d4f4aaca054ea181aa5022093c1270a6641da709c04301aa123ca1e8e13061939e639584fc9b671ff4293861f09fd049e8329523024e3bac6d99029015e412c91e848f27ad049e6d99029024e0304a844db39b6641fcb9f919d20c939be236864d0c8e1d4c3364dbb844a08fcb694db58bee10d402f89092e4611d41ff4db3a0ca48f429f854b20de420c6d8c72b24ed36be26c8093079e4762616d1712e6d27ee1098526919f08bc6394743aab21882240c22f27f509368b89190824f41944678eeb090239bc0939081007227ec83f85f12e7e36bc6d9824b25fa09344dd87c9278a3a843da90292a76152c0ea8dbb21051206240904b024e4204616840920ca41641e5921b28ee12fc3a14c2d8902412ca92891d20dd276e234894d80be1004a108088918f351c1364481a0ca233c775812721025cfc6d78db3118e41bc240894c918f233c775803d024e42044fd907f099a231c4678eeb007a5cfc7b848c7a47a231c750494d9ed225e4a9a4481898612023a1c53f24ca41ba126c7b922e24d141264601a51a2162093d23d024e5d2218ac1770e85049e4a6906f024e0c548148db51b6230b47e1814702a63da481d80930c0241fc32992cb13b518060938c2d1f86051c7b4894d20de133498b81612e7e180410f85eb2096541444392a6985b253483784cd024e48f493b8c2d20761cdc83f860124ca412a616c14d2eb1253609388cf1dd60554bae8fc2919f48f48dd4127a0ca0c548148127210619645394127824e15148374127aea6049c83f821f013a4a9442e90652e7e11ba300c315218e40a2093c315205211b491e85f30ca6233c310855d024e3da404984d927a250048254127862a40a42f9923d0ca6233c313822b207611b409383090c022384b0e8c2c8c030c5481485f3247a194c46786210c0211b46da8db1129a39e4837937d2e26556451b4e79a47a02743de883d0e6a4cec221494d862a40a42f9923d0ca6189c115903b0612049c33d83171599233e30083152052194c467822b2076253404e87b91cf23da48e98309159939e618a90290ca617cc236923d09b24b9cb159058929b024cb1b88e106123da2467c601062a40a43298aaa8c030c548148653247a084ca76860121063a8439b854120dd18063968ea0862b11b491e8db51b62541c7e1831520de253477594732eba2334ab196151ed2130c30085f327a251c4467809d0426329c73c48cf8be648f43df919909e63a9c9d04601862a41bcb0a8f690986541c7e1894d1dd65d74ab18a6b119e097cb9f907f044a027453087b90f7e08ec40f919909e61c0c300870714de420c35c8753076206bc2c48796ac2b541c7e1831520de2534775975d28e60f3412f923d2ead558ea838fc3062a41bc4a68eeb2eba585441c95632eb15d760a7975992f23da2b0ad473079a2534775825f247a58547b49757a31a17cc11a821714c15856466847d28e60c54837894d1dd611b491e95630f720274b798225006e41fc1f585f326764f42ab1c31520de130c46788cd28e60f344a68eeb08da5cfc91e8db51b62207c2f184432ac61574a38907f044a02743e0888709d61832ab1c47d247a49eaa39c31520de253477595071f865cfc82583c9007a25e47b484c3029e1fcc3dc87bd0f7e207c41e91990906178c91e83dd09e61574381860120fe3a9c310494d862a41bca838fc32e7e48f49af92b71cde412c0269333129a20e299dcdb51b621574a38933b20953a9e3288e79a10615148324ca789aa135c21e846d0ea61944ab186250c861c94a394735879e0f34391c40f11d10c56a838fc32c2a1334236973f247a36d46d88315257a329c93b8e6f0e063a9c11f804d20fe02dc3e3917924e10c56a838fc32c2a133412f846d247a3bac10b8723207608c446c844326fa178c2fd907f0e6a420c44e8dbd062a39e47b44735a0761d9c3848aaf24562aac01e91b72626412a391d615099a097c236923d1b6a36c493b84f90e6e1c8c39a8235146e2aac22188e30bf21bec23a851eac2b097c0488eeb042e235c11a9615046146768ce846eaea746f47755749a3763baa6c5d333007601346c5527fa4fe5c4aba0c37904a55cfe22d9064ae73503c9ad8908a62b053c98a541f8896507a2acc1cb0ab21692b9bc16328d9384e06a8e132ced24f62478fe08903053c1e487f3127a1204a0056eb817a4ada253d6eb094d5cce159815d0fc6205aa6dc7910b8a1b6a5e9c2b329b6077a5e4d01f044240c2343c6790d0d2e7e606876f18110cf65cf833d17a62f1c18f8bc897a70cc41928bd2ae4f17d42ad5723a88e503ab90c6d11e15376e26693731bb620dab89c3cd088a5392b85c44b0e56558ab79c14f013155e60a68221013d537635789a0a51b1f74400928ca98335c46f65491a9ba4c7a945c3770e0135ae8ea91e51ac7220400287f925bd0ac622d8d7101664aa4aa5885d10b635ac78494910556) (ReplayFast.packedGroup 6 0xa3c13b8647111e23341dc875f03c2350a466c2f91199223e14782910b52472c041888e925b01d417b947f012e110421b91db0cfa19fcb1685a9055624b4148827722c25d3c8ab492d81ca25d42d88a1b141e12acbc68a228b47254c2d8892c80eb0bdc8ed867d0cf203846c3962d28fe16a418980e505562774b6c83b506fa252c1098075154a16942d183cf288242441fd8cfb07d20a5432980a52ea607648258c02954b310414a8aa515b633145fe8d0b1a1a343c195876920812b6e9798af2954b31448208aa50b5a578a552caf70b62319c3b48c6880eb0bdc8ed867d2c5a51fc2d48291051e07dc03a808319de223e4478ada92970bdc2d4894b05220a0c0fb8083190101d617b81f700ea16941e78aee929703741bd813f05ee476c33e80e11b0e58b4a3f85a9129616941e78aa519f60fec577d44121212a961e782950516510484883fb1549252e1d28c41052a0a2c0528c8712962bbc7db8edf028e3d72577cbaf0b562eaa4eec0e105ee51fcb1680dd055603941898d8723b619e433e89dd0dda2fec620829505160294167867b15de31b4665894b98fa16ac2d8894a98fb32345d7832f18f9332e66583b91a2b50bc8204ccb851613ec7db90371dbe0554bbc4c6d98a25d4c3298c6d0cbe0efa636d51109f60ee4820875f1996345463685b10b5a346268ac4ef206d332e6658ccf980a16b45cc4ccb8b525c842d8942905093146628832d06822e342d88bdc98a331441958b9b0b62303a628cccf0b5a3142577cc4105160a5475883b9190e2bbc601cc0306820cac6654aef990e310482097530ca61d7c68a92f315dd345668a876b1a254bce2d78a969d6331041458295077e197c27d82a11d625d4c55442a1854204fa758ceb11807300c5ec832d17512fee0e58bfa93bb0b3c4ee829122c245f41e683cf0b521054504888f14152776019802713ba074c13f8c4093bb0f340198027079e16a40e785a113ba0a549798413286628224eec43b0852188462f8289015a291463589dd133228d4688c32d2ea531ae2d8898098bf46ecba5431385ee0ddc18991da9883317c6358d1097f70744848494b972a31041a08c66928f252c4a384ad12a92e1e5c3850b0a0e2fea5c3cb7f0a0a2e1abcbd78f09d613bc535579581ca424447696132f2712ac47743138cf60c4abc8d78f09d629aabc7ca7709da2ba2979c1d325e6167cb2c578d87f24932868d0d1044608947815779976213ac5d3572385ee0aac16d81c50382424607090908ddb0714bbc43738dda22ec1208372a99357c4abd54a9915a52a4abe52ad811a476495694c893b7276cb9142038072080abc5c63f04a958deb1b946c9f4f130c7d348839106538a8e4c4cd089a4722bc4c05929bd4f8601e93e128395e1e230957d2ba6125c21e9372af0b02bc785578380764f8c91f53b980b211849dc57818db2468c3558620aeff05a49b5577d907245c4422946d0a0e55f2bbdc46d2bf758acafd526181aa4982bbcc1c100695dde1938338aeeb1bdc3ae4db1889636c2bb9c45b02c65dc623794b328d9535621694d4a89f1a7ca2d944f11415dbe812965d1cd541de1259076aedb0f3420a576b86123e42bb4d03106123d7abb3c4930ff9155e2ab81b68d1f1a3c34484de9a1317ac428c45d10a1318ea7c829e98bf342462f85ab18c534262d885af1a113ec682083091f615d9616782c103e15b4e2608465009a3d4a517c03b145d50961e694712849528ea51885c96c35b4c851460f8e3e183c3988b60aec717cc23693d0aec3111c484575f8092511c1f3575d8866184abacc8532eaf10f4b15572b8b2a5c9ab69d6d30f7112062278480aa7f1ba43888d1faa7e376238cc2f52cad1c568a9972b220919be38a866f0e31346e15582f505b526de2818d4292ff26744bf8261136d337e66f8d1b1a3e3382ba9c1d91dbd5d3616182d502495c8e02f840900864dec04491d1284248da7b4c0431ed15b3e2239722ad17010c204805f011559760eb812699bf1d1466f4e13888a384a73cc44b1cf1529619494a49d7b0f3475e47cb81261f2aa6dc18b2d15532e2a3965ca8ef0f2ca3b523588ce48d2a55c2ff29b5514606a9450a84f1354a13542b8cbe52aa23cc17b2d9d042e02d810a820b041423c4e118166384207bc46101ed31e62358c7887eb11b41fa541b812650aa9a9c44b2835184e1e686128df710f437d4f5384324d4a101cf53299504ee04c809d0986000c427820302755d269398522ae7f134c93254fb899a53eab69c8452e995b0601e9418ad670354b1bc4d902c20502b0ac5072071574e02c875308da4ee63248643047a162c9dc55a588ca45c440f800d283953268ec9322a917017ca455321829e119c0b193210f7253240008003284520d6000800510694d56a0795b9084e4d52ab1c2171ee155662f594a0a7fb1124ab045738ae64ff2aabc59d2e4d54e632f95358e5659bc73c552f848e53baa92c24b29dd52b623794ad2635469e20391a6aa47538c9d9885aaa1321bc00b96faaa0f1a3c2c05473a30e49a2a31d1f504a550f632191f52541502e9a296b30f8d502602496faa7f70e4c82053a18bca54ba9c8c4350c414df68d18a1924f54dae2339462a43f00e410f921ea6c7087cb84533baba6576a98ed53927214bbe22d9549000253ba953c70f208148f6112905aa3b3)) (q (ReplayFast.packedGroup 6 0xbdca3f83b50e2a076409283a52e465b640e582f90bb2106217cc4510cba10620ecc31305f2037417b82730e2a300c07286b709f61ac42178429212251fc1da81d900ea020c08e94410e92176432e8450876b037438a8075076a101c09343b5862609cc2138c03085611141da8521077e0ee46a143bf84e610ac38a842f076a109c18982f71296300c290842d27a2111495b82f903b201d40728125081a361c11c8aef29b659e489643b585ee493433f91da84ef1764093427384ee0bdc072947f24f6037413982f903b201d418983b5077226943a443b584ee0bdc072947f24f609cc17c81d900ea0c4c3e883b5023a1d221dac27705ee0394a3f927b08321c5213bcd8701ca0bdc38a831303b209dc14a828b052219841da86570cba476c33d962d04e604941d2875f077e2f746078d11175d0efe1df87750ede304a1dfd041096e0d021dac2f723b619f433f80e52c5a03740708077023a577c1df9591059e0ed44a395e0876b25d44a9427785ee476c33f867901ca51fc93d8d872c5a0374070827305f2076438a807506260aac13b83b9076a252c092808300ee26943a495df0bb2564450781cb128e317c84884410c411d2655280af0e925e1250fc06308d65ae213bc7d105ee476c33f80e528fe49ec6c380e104e6076438a80751296287c13b8adb17ae0e94ac7808317d2577cac88b8697d344140578f4297af0764b168d87143e1c5413b8adb0fa20bdc8ed867f0cf20394a3f927b01ba03841398075077e5b6408e8b872c265e340f581e108321bb42ec4b87970e148c7a080af220109de17b91db0cf619e4072947f24f658b438a82ab06fa286c3af83bf04ee079497f4adb98161da46064aaf8eea302a50fc715129658b40ec8a74936f2f5c25b8bdc92eb12dc4a2474995b63b5220ac1a314e90cae2ec841485371dd48204273a3760a2407080ac83b30be40ec827300ea0a6c46681a3173e278a14dc2f728fe01d40ec8be901c20ee40d182730e2a0c4c0728be904ee561c93d84470e7e0a6c3a48aaf136d0a6e1958f0a83b309cc14d8295119a0c4c33087d1073226d40ec48cd81c202920ecc31305360a54330865d04e60434149811d0e7e07641959041119a3c1a0ecc73f03b20cac8208a1f119b151481a43fb8cf2476a14dc3fb05ee51fc14d45ef8bde23321fdc2730626039417b82ab051e1c648ed80e10cf213ec052897503c90a6e14d962d0bb10a6e1398715141e252c14d42738e2a039417b828905060a2c1fd83a528fe31ac13984fb262609dc08e96551bce319a635c3a50e2a0bdc95b91db2c5a047433c827718cf1044b8b96d884e70bdca3f831300ea1c5414583fb074a067c1dc8399050609cc08e93cf18ce31f463581511ab231b479a4c6b85ee3b046358d3698fb1c5403a8d491e1631b6b6c8c6b8bb22fec2cd8c69879a1042633c3fb0626067c1cc811d042604346338159029e430c7234c6787f60c4c0cf8399023a084c0868a1f029a430c7264a1fa18639fa1fdc313143e10ac1fd80dd02890fee50f842d0852109c1458283051209cc38a807505ee0aac63389e328fe476cb168de70cfa17645fd94412ea242441fd85a698cf287c226844b04713106b2b84fa943f0a2417c91bb052626d6628893181ca13ea17cc31301ba3102139c2f72cae10bc072893105f2589c220828b04e60bdca3f862118bd24c621f842f0126024438a807504be0c4c0728c5109fe24c41498a1f21ae3c1c057811d136a4332628c2f72cad0be621f842f034613e417c4beb8f22225256dcadb1d812abe0a681591f51277623385e526c51c5617b871523b526de78590d71f0a525c0a78a608e2b1c5455780e105160a5405280dd00ea0c4c4db89dd1e16435c60183991f0a053c53449dd936e1c543308d14936f1c5433c86b70d621aec55780e105160a5405280dd0cf619fc148831313ba25d4b6c8c4105262fac0cf83b90cae17742cd875f2b22148c4db8ebe98830e64601c19f13492fae03a8126955f039435b84fa954310b4b27471581ca4d3435b84fb0e290d065d38bd7065a2fba195c34115a20cac557434186820cbc5504b9fa37a0a246ca4715a69a1aec35880750e2a0a3c2f081268e2b4d3435d86b10cf201d41558715074a049c0f285e08e2b0374070934d0d761ac433c80750626039417b82ab0e2a0e9c601812495ef109c200471587d21f441df839906fa310414185e117d608b44f18b9f15ee1c545ec4c41814a25d45344beb934a0e645f54c03a2fa4ac25f5cbe914d12a967c890cf1fd25dac5524be997d2322c7604be997d23e140a98f5497d305340a38fde97c71b24365879297ab17c49904bab97c613ac5f549e393c63f7c7c2814b21ad278e4f18f5502a2402a57bcb9f1f612bbe7aa8ed51fbe288e1848a2295b70c24552c16316ed288e10d8ba093c7055c0a48fa893bb2fac5ea832d174926961bd89dc926324c44d289e30656255a50dc6cb06fa5b62507c3790d9a073cb6c49dd854205fa4bac37b074a0e64149494b80fe456a496cc6b1489233676181491dad223e10e8f028b472e3c2d88be884ef047420c407581ca0bdc155947f23b658b46c3867900ea0084015842f087e025c27f892d04ee168c62082f904fe0e940e9811684ef24b40728d8700ea10bc21f84ff05ee51fc04b8441086e476c33d962d0522) (q (ReplayFast.packedGroup 6 0x132c284829107160fa40ea9047204a3b9c0e0c03d278a085c6374167834625920aec07506a6057403e979100ea0d4c0ae807d0a0d057603a835106a6188c16781670346141c0ae416785220bdc1e1865b03e905761a9979080eb01d417b8167059e0eec0d1815d01ca07040e280e101ba58b40ec803511f612dc47541d9805a5e520aec2f72cae05720b5c41115b905760b582f700ea059c16783bb033e068c1de831301ca13ec0ae8791073207642838acd065e3e0c0958a8283b30bdc03a8167059e05741de879105ee01d40b382cf0776068c57d415d83b2057417b807502ce0b3c1dd81a306261c520aec1d905ee01d40b382cf077605ac1de8767033e068c19684f10d460cbc13988b90fca05721b1c36f1bb905760c5815d02560ed2196c1d900ea0bdc0b382cf0776068c3a441d985ee01d40b382cf0776068c0728ae901ca13ec0b582f700ea059c16783bb033e0c4c07284ef03b230c4660812b065e0e647c141d982d613bc17b807502ce0b3c1de87670776067c18980e50d32076419685af06c60cbc80e81d7023a39fa1b1c0e513b2275c5fd8cbe865b068c19643418a160dd4b20432d8ece13bc34c80c5114221b45648273865e0d920eccc15189a0dbc095832f0dd2347c1b2416b83b201d40b382f7059e0eec0d180e502d5076617b807502ce0b3c1de83bb03461e44539416782ce16a4b17816700ea07642d482f703e507864a08943006907660b381d903c201d49a785a3150201fc13942ef85de333c60042ef85de2e4c2d58b9485df16bc2d88bfc84ef10c4af242738346033a0b3c2f702ce1adc139878d134109ce03a81d903c209dc16982ab04e60cb491380cb01ca0bba196c07504e6078407283c103460bbe25b8a6a84e7078403a82730ece10541e0427383c2059c03a82ef04e640ba177c2ef065a08545d7432d81ca05ac0d182732b050bbe82082738f1e30220b3d62d03c2286c072816710c60d020b5d58914d5059eb1680e50626286c139827706c60dec0f085ef03b20bdc196816b00ea0bbc08e91db04760f0434b87930cb607cc27d89b706820dcc5be8bf117da059c5c8437389d6402c2a6912486832fbc25b8c0e85df03940f0827705ee04948ad83a9128d05ae5dd84b717862f043c893ce82cf0a9436081bb05de031444f88bb10365904a7a816702d609047a5432d8bde07640f08273143601d41898aed06e60cb40728341154a13ec57784eb1df6288c7bb4aef97be07fc5d8432d862609cc0f081d900ea286c5768373042a2bb4072831303c2076403a8a1b04e60dcc1a08aef096e0cb256dc07d02490dce2ae80e5203a2e1c56d8bb1174e2ecc5d08b9d175e1ba43b48373115e459256dd01d175a188c56d8ba8975b407410c903c95b7196c56d4ba9878241040d18a7714f21da453a4b87a03a157417b86b115de086481e86230f222682577cbad14c21e440d183c095db0784139831305ee51fc5ec8bbf03fe2ea256dc2171e152b1e2e5962e865b2f74607832d175d2a965db8bc5065a2e72544c2ef0376077a0ecc1e100ea03940ec83c10346251e53593cf2b11218e3ba876b182107660f08a8910c601d4070938103c22a244318075012201c40ec80e108524d9a431c0e52a1e58b403888632c26251a544c2f7055609dc169922702492a065378a750b62297a53fc5310a5a3f3a4f1ca5d0a1629e22d1c5a317c917be189827706f60e622acc44f0c410a4e21392b483c309dc1bd8273143601d418980e503c20f041cc8559052613eca6a92e10e561e3c32482370bde278c10e8a7f15024bdc75a81531e952a0676281531eb129fe10e8149029a3b2c97b8ed893c7407410c92f71f123f8c0a38f0c936b10bc21f84f88bdf17bc81e455983c215641e7940700be218e04881d88cfb14cc8ef45dd89da13bc672455983c20c4c13b837b18a201d41e082731436177417b812505ee51fc1cc80e509f619f404889b500fe01c403e85590caa218a2acd62f13c631542ac85a507a642424dad1bb084e10b41fd86490202195417c840f20722b841978ac68cfb51fc3fe45dd98a20c4c13b837b073201d40f083c114360bdc53f947f0bba039427d82f72a1e476cb16807f00fa19f43c985a70cb631544f145dd85ee51fc07282f723b658b433f867d0f2656442d38667136a01fc03e85dc936b148c27d8507136929fe0728c5109f609dc1bd81e1143601d417b897507f6033428391db0cfe12a44dac2f920d925d606691ba90c758b43c947d180164d1a283c4ef2f1d0efe197829a83c30c4c50d827706f6068c1d489b5279e0e640728d4303c2148cb0983fb077e141c3e891ef0d161bc4234924c8fa32ba43a4c4b715f9141e283832f15921c5625b8ace8a0f13bc8208f830eea04ac56743fb884e10ac29243bf94fe0ed625b8a8485f30be4544850515010cae82090390a7240d217cc5070a162bb213bc2f707f65b62139c0752e81076617b91db212219f40db40778436218a03ac273085210bc38a82f700ea01dc09283a503b20fecb9141d98e2a09cc4a583b500ea076417b8077024a0ee49e783a5055651fc8ed86792db201840e8832a83b301dc07282f70516233462082f880eb0bdc8ed8273085e10a484882f728fe1c544a580750d62076446682830516510413b41d981ca1adc27d86b10cf209cc21784292122) (ReplayFast.packedGroup 6 0x38443608507057e1a040fc86590db6177420a86910d1a0b2c0608ab90e7607dc2c081270d46147c6e18d890e122a72351c2ad05562b0c5658aa915ea2bcc14583290d462b5228fc2ad055616c45678ac515fa0ca46c441f98a0e07e4093450bad0e461c46241f98bba348c20a85dd0a0e142c38a82bf059607e40eb86910d02160428f8a968e2b349c6e691c3256e371a285cd810a165944025874d2be63672285c2bf059607e428586810d22160438a80910826340c1e78c3f0142488c02587490e9b59b46954749aade28bcae58dec8e2b45746818c528d471ddc82045dd8d46105428385dd0e2a36746b88e112dd6049c4568d0329451c56b1e8d968d4710542d186a28d8335c46ce46a39c2258f46cb84612d1236722f7cf092a4d105620a85ef1b3a08fc059845b0bd636ec002800104161a768b495728bdf354c47880b2882b17bc34e8dcd082a35122f7c5ef0d3b34f4302c2b11b3917be8cb8dcc8bbb17fc32980b31b99168e2ff85878166367228fd2b71a05142eb2e8d228a0f367432b8d810c9e23c4708441591b6349a1eec54b205d0ed64378017080e4d8421685fb07ca0f9c23a92dc875f53bc1da95c910b606ec176917103ba02d43f7839986e203d440d415d809a116c3d98847297503962bf942480eb1444950407180ea0d444668075075a0574038835106a603941cc43a39fa629fc7e8439f8432087c77a4399af2e0ea41cc437f807a25841ee432d955e3022189c701146d09fe2938481078907160ff8ace81c30de413e83c281bb0de413f83c2816316141bf83e480e301d406e80e501c201c456386bb29561b241a8835305ee13ec18993cf239e0ebc1d18787016207141cf832d19020ea6773821720490e7e24085270b0d0d961be834a80f70df43c383c280e3039403a807100f60d4c196c5dd1755052e3838bb080e3038403a807102ba0d4477380a520c2068c2a68fbe815708648eb407186ca0bdc03881a315b501c603d807501ba02ac1b281a300e202540ae8351068a0bdc15583a9073e0a541968cfb0542052c5d243a986ca068c04a80ca81570d94038807b015601d417b83a90a0e087c20a4507812a0a3c1404415812a168c14082ab073e0a54196907e8753142c0aa81a3015659321b2c07100ea0d441cc807506a65e5c038807b00ea0d4c57083650c0a1054579436582ba02ac838407180f601c4189d15b062501c6038973d00e901c6358807b00ea0bdcb1789a106260e8c3c8878700fa01c41b285da86271ac4364807505ee0aacb1789a107620e8c09296d903ce4ac203dc15d015601d41a8835305ee01ec35886e11342252c1d780e1014a0c4c05283a8877700ec1dac45b295901ee03d894b00ea0d441cc407b876a252c0ae807506a20eec283807b014a3b9c285c15d0156087c838450782ba02ac03a835105ee049407083ad014a42fc10f8efa882b12dc57243bb929601d41a99796876b252c0ae80ab00ea0d441a980e1014a0e64bcb90591dcd0ea6bcb8ee687332ab425b8aa686e7058ca8140b191a202c44bf436580ea0ae406e80e106a20d141a982ab0d9a283cb6c81cb06ca0dcc3808a3717f625fc4684373888257621b2c43f087200d2196c5e122c2175a189c28115550bbe01f8c728503085c8eb41c587a60aacb6c92cd036a00d20b3c42f087e13fa0aec07506a624c2055c07506a202ac07284ca815701d41a881c502ce05740554167807e14220aec07506a60d141a8959d285902ae15582f700ea0d4c1a283510156286c0e2815d2b3a556c18d82ef02ce0c4c52e89e314ee29945378a6114f21ba41b786a10ed60a04674874c862701d41a983510156286c1558345038a057417c862282cf0aac03a835306a202ac50d8345038a0574311816705f30a54065416780ea0d4c1a880ab14360aac17b955b2b3a0d140e2815d02ce0bbe1bd950b0a3e060a0b3c07506a60d440558a1b02ce0bbcb6c83a31a850bbe36782f91ab638840a78d6c829747ac0a58ec102aa3d520a5c14b23d50576ace81a3033e0e8409183b10286059c0ae41c58156286c03a835306a256741a294070346067c1d083b10286059cb6c815d8d921b3c17c8d6d1c4a0dcc1b240ab80ea0d441a98623038a197409381c500ea0d4407284cb068a0d4c3118295015619745f583ad02ba56741cc81d917f650b41779797065907160e282f700ea068c1a983510c460b3c1e1831302ba01fc32d8791073207645fd8c55024d052e0a5814f1da90c4e24080ce838b057403a835306a2188c1a2831b038a2fac18980e50996037460185ff2f2e5dbc52f8a9d152a2a6c5478a7b0d3a1dd41b7812b2a7d0c4e072807506a60d4431182f7059e0c4c328811d07850dce1b983a902561dd453b43a98eea2b421b9c775150d0d9653a8acf02562a12189c07506a60d44311815d038a2fac18984cb01560e640ec834501ba300c5fd836505de29ac1b98a7686cb141c1b24399885e1104314436587320cb67738f65028e5862189d5bb0c450766214843b0c51071603a835101ca0d4c311865b09965e5cbad96e68383111c1f54167aab60fecacb852482bb0384072807506a60d4431182910a12059c0e381d50716132c0ae81c503ce020c5f583e9208e076485e81c11e69076656f931915b1071603a835306a2188c148958100ea0d4c1a8862302ba)))) (q (q (ReplayFast.packedGroup 6 0x6f4362862d169a2cf448a889906e2238c43f8511104603e45a542bd965e12f4627426f852a0df43c48b9514a247f4ac181a3034249cc837875f0fd618b41a5839d0a060ef416e82c50316480c365874503ee0e2c1df826f1666186c30c86bf146e238c28882bc8d7f0d2c939875f0fd6186c30c818b0c5a0efc28186bf0c5a0af403a8b42857b06f43be836f054a1b1442b8b0f01ea0af43f68171025612cc5f94b43a7f2375a599c29504652c3e5b48b0f16ce2cb63ba833f2081215e5a1836f054a1b1407a82bd0fda05c4095880989662f2a3bec1bd0d8a226443f95b501ea03e43be8b408fd7028c30e82368efb226443d88110d520ad2137c36f054a1b1410987eb0efa09bc5cc8c47166606fc07a917f2eed09be2d5826f097a2c02137c3270256410480e8f8504de193c4028d47207a40d48bc886108de1dd4b8c47eb97162cb462587eb18891df61098b5d208240741378809164a215c5cc877d025613bc5c847eb837e1faa5aec32706522e6c8db8b92964b084c820901d0eea09bc40291790c1a40f430d861918c10efe1df8c17097a2c5a1dfcb65077e2c9461b8b830c3246dc1938c3d09de0bac40b87e302be025411b4b25964a2e048db8b8516ba0a6a592c32720821dd425e8b25236e2caa1dfcc1f18362dd48db83bf18412d9644c887b10222d9458d84bd183d2d9635482b3064e2e0c25e8afe96631d7c31c834b073a140c8378ba1166230e425e8b2696632d9463284bd16612d965a28b6b1a162d9464e8ba517f92dae1b782a5174e327c6028b6b03760c9c095977701ea35848bf4ba7897a2c441938d14968b323c6598bcf168a2e960dd87ea97432d3c25e8ccc972b0bcc1a883bc97231a9419f9732839f1b340e782da970f171c20749f793ee59fa5adc643039e192257ec4472ebd19c622383e48ae317cc32786428913122424892988417089411f8dbb0bd60014000820b22d223122b6c56d0ce215c2579c565024d0a0605582811dd92bbe2f5922a95db15948e0494b92962a82574c4d10de213fa572c48f02ce4b2a570ce9b2c052b36a69895a8d0b39e432d8acc887f11144848487091a503c02f8409008610cc21f84d107fa4d64342869495b318e43cb4ad5844a3dc2568d1a31432561a567c3b1264d2b3699c94749597193ca764ac9a2e2179440f800d23212b1eace84fc87fb1b3c36683fc958b4364ace4ac3a55240f255cc70327412abead1917323210f8e22284cf09a24b741f1848d086610f495585950ab600942004aad90ba2aa61098e9a954f194ca764aa5858a0b040c34a9ba8e25d8a54bc4cd1bb613da54ac229015904c6098881e95131c843134a8788262832399c6b509291c863908733146d2a162278045237614240664a818452149a53fc6f12489240e01e87371206188410993e48a27144cad04a7b880e121ca44482986de37640b887ed105129e61bd818694ef06ec13281dc86b70c641ad4a75899a58ca284c22d0a1129ae81a8a6b0a7e40da537c001296929aea668fb714cb1134a584a61812211247b44a5d88da20e4bab8964810f195c0f680c3259e021a34ec5e508b6087c12589bb000a000434e945c945f0894a0a8881111245c43e191910002568a2b7d2fd0f9a22442f8824b08ce15bc3194a2389a6490ca288186941f017c205808a93b7010c4ed4a07876a4c2a4f1c4770a22137a4ecc16113af57f4a3649b78dd20d8a09bc1370f8d2596429883892c3041c0c3494b887a504ca18494783ae57aa4a1c23f1b45018e031859f080124c6026953b0f8a4642475c21b1ee123462f5821d233d23361168d94917717cc329965280df014c503806e91534ccc9d988388837085c20d93c481cb111c02481c1284e0392450c46d0ca2499a1b4c2a306d245fc3f7486785fe1b6a431c37d254121561c293768fef0e14b4747ef8d4a53c23f2c6af24491d3602186ed24651c563c183530779077e354959503bd177623a80e283cf07b4aef4087810e017402d96c4810f021c04481e70245160630282af1b021c546f985810bba352a2c0c6050b0236023a4c3b9264d1c5615786050bfe1bae0598dec855f0abc2c346c18bca119c42c42af9b3a36046b892a91a7a36046b880c1055d1a8e2d480ae8d33397c36042af8c0a0aba346c70324a918166c086050d191a46a3b88468d1b36743468d70811f103404745a3819223da0fbc5a31c221a440fb82191b011a462d181f70d3236741098d7101821a4415746999c2207dc10f8d3c8d2303048d945dda552363a2b7c03b25fa1f1c3e4883b0f6a15bc1ed42b18b5a049a156cb5b247d07de6ce82ad1ae20ac40fb858181820aba0fbc581056207dc15680b31ae2177495495231a410ac66b882ad05621a364c58d3c8b030ab42c082b11a7917761588d4a8b0335c415680c31ae25bac15741f783ee36fa2b7c5ad2a75031634c8a890ed21fdc45480c48a3f091c23395ec8a1f0134af6436b88b2179444088550c6222244069171048e48d48c880b904da57fc1b593f50a1e1e8437588c08a0f11642f2863122e2091c91a9191017209b4aff86e506d64fd428787a1118110562a9887b10ce15ba156cd9d1ae207dc05985ff0cd21054ab582ad1b2a51f405942ad83ee02cc2ff8669055a0aac11d8d89067a1e3c63b44158a7e36920fcc2ad05560ec41ad41f78b46) (ReplayFast.packedGroup 6 0x18744718957126a24ac4a786e9077e22bc38b85410e210e66171863f0c7218b42d482f9097a30145e18b830d8a06fc411887f0972224c5f686b918010be632780a30d5e17142e784fb05f2238c22895b901910bc631b863f0c7218b45ba8b07176a24e45e781bf11c61b1430e8e6f0b520bc441184bd10fe2f4444985c517990bc617882ed17a2597c5c54097852a0df43c48b9500d20c6c1aa818304de028c1cc83650dc6025c14a8234812f18e43c485ff0c32187432788e310ce24e44ab894f12a6480404b85ab289d0e6614a837d0f122e540a1818304de028c31e86390d9607dc3ac8521073211d434a82350c321874b93802b11c5028e04880a311c50e6614a837d0f122e541cb80ea85f3241c25c894484df0a541be8789172a01a40c183970cee1d7c345867b0dee09bc48386690cd6187411794cf0886145c58680c927e612542558b0a84df0df43c4875f0dee19ec33b8295172a01a403a818307560e5c13782bd80520064073426f8cd218742218517097a12cc4d08bf684b70a941df8bf504921b1c1cc418f85c60baa0c1c29506fa1e241cb8688814345fc17540758f120a5403482f9045e0df45ca811502860284051866d0cd218fc31c862d01220f0c17f82fb05ba0b141cb831b0306171c03a826f10c6136406685a900ce129412d818f057a30da252c4bd09622454591818f8256063c7a442bd982e2d9461c426f86fa0a543c4839711c600c407340758c6e01d447192e70949060e14a87890cd202441be83c305f60e5c0c1807511c6009c04580cc83071e2414a837d07860bfc1cb8b568287050c0d0837d052a1e241e189ff058a0e5c0348b9503060d2c28a826f0d12238a12dcc051732300442b8bd10d522f4a0c1c63d0c6e1d6415e818282870df414a8789072e2e543af868904b504560a18114857b4554137c0a30c3a08d208ac37d052a1e2408a81a107860bfc1cb8069068e2d44137834b0a3612cc661426f80d20df414a8789022a06841e182ff068e2784162825b0eb2061a12dc6f70df206841be82950f120f0c4ff86770a3a0af208ac06906aa0d1c18d829506fa1e245ca814304b609bc6568c2717ba334c15182e3031a03d4175880f102e1eac08a80670ce632541df8ccd0c7219a411780c88ce70a548fc43bf8d8a19ca137c25b052a0df43c48069068e2e541df87ed0d2e19ec35786ad20de1d7c316889f04de12e4655426f80d20d1c18d826f114e248c4078879112606fc25c8c9092470b8c15948a78f1216a48dc426f85c60a8c3628c93056606fc137489f8d5e12e461147ed8f121fae17f89a0877f0bfc3c4837d134219ec357875f0c7212e465f425b8f1201a41a3829506fa0e5c0a18b510dc22d220a1c29506fa1e241cb806906aa0d1c18d8b9504b641bc3af862d0c7212f459f8b0916a62cf45a782e50eea06fc5a4829b165e050c2d783be8d7f51bc3694673837e0e621dfc67328b6229c2c743978346460a12dc069068e0a541be8789172a096c17282f1167d050e25e8143169d096e034834706aa0a541be8789172a096a14dc0812b01096e18d825b0dc612f459f8b530d3e0e5a137c399101d096e25e8b08828712f45978b3f16a616bc34f877509de58d43694069852a0df43c48b9504260e2cac183bd240629440c581a303420b0c16e927304de1b8c377825b028601a41df86c505362f1c5ef8b09171a0a8c34f8775037a16bc369889f07325e2c5db429b897a1afc59f40698d8a32b45a88c4f184e2f7466982a3037a03d435284ef067e0bac80e880f102e1eb41cc87ab0fc622e4136811502be1c5c40280692101050e12d826f0dde1be414a837d0f122e5452895830346068493983bd05ba480c14d81430fd61df627e8d4282871be437786e30eb21b140a186690cd617fc30c861d0b5213f43be8b99170630045e88b13037a154c354882310ee15aa3bec77d065e0c9c65a477da08240d44918545025630dc60f8c3d0d525ddcaa0871685370a541be8789172a47f41de826f0df21bdc377868b2b06068c0d082c50efa19dc14d9273028613f43f68517097a24545879041163a1dd45954b1d8256248a587c32f064e2d1a491d041206a15147c1491589622c3242bc1bd037e2e22411c0f52b691fb62908443079e49323bec6f70df218f43f584430d1300c400f80e684b70a541be878923fa0ef4161826f0d121be437b87ed2b06068c901825b0c7a1fac411844284b70a541be8789172a480c5289583034606841de91fd24e60b0c13786890df21bdc3f68ba10dde19dc281825b10ae1df468a4857983a2d146244823947a12f449147ed8c7233b42d383cf08d20af6221829b8c3a19a2137c29506fa1e245ca8a512b06068c0d09273077a0b740c5920307160d2c837875f0a0618e41378ba1166215748db82bd053632cc6028c391a3213bc3be86a502565cca14dc7ed05360cbc1948bce8fdb301c61d8ca1174a2db23bec3270652301a15ecc4918ca2d74592426f852a0df43c48b9514a247f4ac181a3034249cc837875f0fd60d2c1de82dd240609bc15e8619236e47ec65d8ca9097a2c2435fcb2d16a50efe61384bd16390af631682bd077e30646138c25113221ec4088de8877f06f4362862d077e33246568b51192a226415180f50d7d0efe1df84bd167d0efe15184bd077d1afe1b89392877f)) (q (ReplayFast.packedGroup 6 0x10ec214822b15110f9e009902f003e009c03881ed271509c632382711d790efe1e783cd077e16a439143bf87323cc400980af205d0e6621491ba802710a48dd80131de1020e21483cf1e4a4d7c7474013802601c61e683cf082223a2009c73511d2004c47e85cf11f1004e474873506e20e6404188d507a20f3cac888ef023616a41df822104ce004c472807111bd0efe25689488733007c01395f911f10dc61e6905086df0f3c1e6840e86db0f34b39436983ae24c21b1c3d3079a0f446fc8dfb00a10d2e50e833987a20f3c25e84b11236564450b4335804e007c07c8031023a4c8a197c93f13a60cbc4fe43019e6204a487942f980be016c9264207858a081a14bc05f052d0bc68b8824b2aa10bae1238f3885cb024c269950c85c705dc1ce42e181d65b4407342a3a4d252cca71429b894636bc926427996b6479c32142738f1a219a137c83b02b9096e11f90a084b33c6474588b121cd08be8208221205d081616785a523e9077e10b978283bb2a6c22383e6839f11942608f528377089428f8247000246820dcc40726c1064e71790c71ce1060e1e4885882e30bec14890b882bf160415786051aed056e37a874082872cd425c84bd1905042e7e8853f1f9d03e616082c3057e0b1c162951481eb26fc3bb89bc81471e0412c40a182161fac34b86b10d5a32c467a8143060a028c66b80f518ba03e48d485a919fa16ec67c86c5037a056c06e8c9b05c20a8c15a81df101e019c050812482b7068c57140f581ea03e6051810b19ad03d6b2f8cfc81471ab467a86b119621aac67f82df066a0ce40a1815b2352028c62e85d119f9028e4078879014630bc0a1815b23521aac67f86b119620b7c3568cf50cfe33f42dd8cf90d8a37ac0de83ed06d2564407c8cea8147050c0ad91a90b521ac465882df060a1ab467a86810d9203f40af812500ce03d40518c5c81eb03d40ef415f833a2b8a0adc7670d5633fc3588cb1066a0b7c34b82b3102220c40ad8c2f032631620adc6970d5633fc3588cb1066a0b7c15987ad1172205c43288150fea1d9c0a183050d5a33d43578ce70d0219fc36480fd02b619bca528713197a19d41c084850aca12ac67581eb2b221464030840122c2073c62e8a771935056e3578ce70d5613ac67f41438d621abc075412f85be1fba051c30101462b8a08ac3570e3103ce02092ac814303cc07e80a11035042e3c88cfc81eb06e40dd87f71935028e07e819d15b502861b88c2e812f1ab4a55407585ce154c0de86a90566203c40a887910ea1fd444c85910ad6077453b85e508be099c963967b0c1101a64ac809c809f0a541be8789072e050c04b88630a22013c05180690f12025c431851106fa1be43af8639009e0be414a8397172a41bc08a82a506aa0c6c1b78075162a2c1c5828b11161a09cc0df80f9014101d603a880905c6063c407825b069501d62598bf8809f0a541be8789072e2e5403480eb012e218c281835500ea0eac0c58143022a0c6c027812f06de04ac07a81710fd21f840ad8095021504be3c488630a2204bc2598c32825f0df43c48b95025e0e64a6e8c1e825f1ba40c787ad1172205c3f186a509de057c38b80950de5013e14a837d0f120e5c5ca806901d6025c37c875f0c7241bc43185030a2201d40c58143022a0a941aa831b042609bc0c1822f12162c645958b2709de0db43628279025e0a6c175880f102e013c3f1815f040a00e4a63923e85370b941708b290faa2c5a13cc8252c8d08be3c4809710c6140c28880750316045414a837d072e01a41aa831b06de04ac085809502b61f7c4d587e7136e05c407c8b62830707dc365837d00d201d41d5809708661e2443185110df21d7c31c82f109b212fc08a81830256042c11780bd1c9e392413c8e4a83070df40348075012e1e24431814306aa10ac93b8295072e2cac277810b017a39aa085c29506fa1e241cb8143012e218c28886f90ebe18e40fb86cb00d201d41d5906f172a553c06480e7259a042c01782db03a60a6c0f7818284df2d0458d80f904dd09ce14a837d0f120e5c5ca8b0705ca09cc17282e116261744580434b89662ef217cc6c50d8e2fd2178c061080909e622a83cb28d2580a139d1b91625060e8dc8b5681472dfc2598afe812f0a543c4806906fa2e540c180a3012e0322051c22f014619a204bc29506fa1e245ca806900ea060c1cb80972b7619b430e82bd11c5025e03a80bd06fa01a41d58097052a1e245ca8355022a050c0c1839705f20d2c1b189a10636062c139806705e204ac13c84ef104a26da13ccb711a260b8c354827886c7186411a427986c609e45b84363825613bcb9942f1863609cc61e8b290dd213bc35282e305661eb445c86f30e2d09ce2d482e50d3e12f41788b2b09de1dd413995d10da50bc61df83630dc60bc21dfc69f05ca209a1a5c37d0f120be41a54399897a2c6a1a5c3ab06aa0df43c48b95134208d4308861d0c9e4fcc27e86770ebe46b444b85170886272c25e891285f319ec178c75f0c9e08d2137cb1b168e1ba40958828812f0a541be8789172a01a418d8355022a050c0c182a5072e09bc31c863f0c6e18f405180970cfe1a5c33d834b0a420bc41cc8907162a2c1458888e306da1b140df80c90c3a39bc2d482f929fa2c4c92682e50eea03cc35f43998d2e0b8c1cc86370c7e18e41528e6f0bfe) (q (ReplayFast.packedGroup 6 0x49c2b583cd079e103c505456b8b1a15aa308ca090b5628422deca45147616bc4c04591887610a48f186db0d5a18822c6c2590ca60f341e7840f141915ae1e683cf0ad61634821456b879a413a28fc9a3133616bc4b5451992e21ddc4c2445193ce28443bb8a1284b3097c1e6865d04b2145c0c684508a2f0f346c942598cba004c12c86c90d960cd6525876f14890c9614488f884b30f3412c8325045a3b82192c3cd04be063432e843b08520f44312862724121bd419a899f13be0c7c19289f51b0e272219ac25f08520f341e78f030c560cd21dfc3cd20610cd66f28a0c84b30f3412f818d0cba10ec2148013208a0efc31386210af20f3412f85a91b2236341e79043042614447328095066a0962288c039247e4a9407b43bf887610a41e683d3005a10c495182b98a8a411a12cc013004e0ae412c8206865f2924522877713e90ae606388f884b3172c6b3420794921dd452241df94961dc4522418d8b0253020abca4b0eda2922067c5cb1419020e0a78f7e80270f3404180cf1e32055c0098fef079e077c82081530319077e1e680cf02ae020c1e78207031b096487940cf8a22033c0098518819f0cbc0ef8157031a020c00982b90cba40bc067821711b10ae6197803d031a10ec21486250aba4f8c19782b9087606342148627007a026c6e18dc50e4208ba15cc32f0d46077e0ab808303be390c7a183bf23163cc20efc03d0a2e40bc28f81df057215ac33642b980260efc11782b91276401a2b5c15703ee00f41df818d2432076473a87212d0a387a0efc51f03ee004c0ab8517205e14440c6843b0852405c7548e2903be454a28fc5170a220634009843b0852147c80b8e271c52454c54482b88a3f055c28b902f007a0efc0c6843b0852147c31286270aba0f6c42187c30f6e55d4949822f1a6a34cc390451f82ae145c8178511077e49047564519a276153480c45178a32145c50645198a2e02bc1e781570a220efc1e985190ca61684505858d227a462c7574519a276462c7564517879e055cbb64511865e0efc0ab8013079a14447f792491d15144619790c70a2114560b494168a23020c778902f044a06340ab8083002614420efc2b90e4218a42ae81de8a23033c46c4157879e055c82f437188c2082a180c7d70ff634e215cc22f205e063400985112081055e0c6808300260f341e7832f06e200f40ab90071c3e386c28a902f015e0c042d49419081e3e944ca88e929d20c3c2288721146e0a5415c83608a2b0dc4197818d003e00c410b899511b2252403f847d122203b425d93cf1345055e1978371031a055c8178217132a2364b9d807f1221055e1b88013065e00f429f8d71087200b421880af025215346be901100b2055ca6f83db2036157432993528a230f04b4644eb942212962588a0487cf246425e8a1086c70f441e788fd097a12c4465959111dd0cbe0418ef0861b10a41e983d100a20c32193c5af11f9081e1e680831e3237ec0098fef1bf210a40aa8147040e43f47ca8a3706c612441864207879a020c78c80131fde10ec2148431028e45547ca419b80b24f820cac0390ffd063683582130a9a020c00983cd079e3b6c7fd96ed1fdd020e041906a818b274c49f832f064e1c644e14083803e020c81785090189055e00983cf1ff610e4218977d12ca4052062c083205e10a400f8a952082031410e9086818b0f3c041902f073202fc06283cd08222652062c399010640bc1468951032a020c8178399051a0a240cc89f48107004c7e48371079e020c82f40a78d9a0b4c16b86cb245d020e04180c504be19b4334862d08aa11bc42d884510c2351c214801f014e055c05683990426013c136823d2e0209da053c429003e029c12f8013019a0634103897300fa066c48c420788aa11bc42d9171040d063612f80c500260334041866d08aa11bc42d91710ba601fc0c6820784ca45da0c6c19b1219055e4f391fb0ba616f42e789ef12e227c44fc96a11131031612f8013090241041e0838d018a24fc0ab9074818b0efc22a808308de21846a3885d1076004c12f8481078241041c689e7087210a41e6801f079e02b449f82130c3656b413689fd09fe0cbc19f847d24e6270cad493cf081e28044fc85a90189020e0c681950902020a0cac0131f910636009818d11e240620c6ca0d04be004c04188f9019a01fc4928429003e00c40568951031a06544b189f5068e081c4d2408384be004c82083c1071a27d2009c37100260f3c04183e7017a41ac82f918b1ce90f9e252902f07ce0f3c798966b1e49020e1f38ef106e241ac04180130876007c2188031017a0efc02c84eb1cea599484481270c9e58ac3d8926a89d7004c05e906b094a40bc27588f11d5913ae1df83712d6e41aa041c4a5205e020c9a2917110b6538c835408388ce129481783e70026020c934917110b611bc74c80bd1e6112961f3801301823bc21f3c3cf20be41ac1e683cf00260f9c0618371015e16a4209812900b2537c8c58eaf0ca628321f3c3bf06e241ac1f38461007a51321f3c3e7003e00c4995448596c21d2a1f3c0950dba004a1dfc3cf20bd0db610b96ec84e300e49e34013879a414421491bb1de20f9c1df8013205e0f341e7827117d2552c42d884520be576c844427187ce004c817812906da10c421d865307a60f3400f8027079e5964907827088a3) (ReplayFast.packedGroup 6 0x1d40ab825b04f6173c509876d142901d607a80c50716004c21d842900ea1884067832e80eb1d1407a80a300260e3c0628273022a16ec2e28779147e28d403a93cf139d0456131801281eb004c0518265018a0e2c12c811504aa03d42c8832e84c71de43bd8a4e84ab46a444a8a1903bf007c01880ec822b004c0518267018a007c018825b04f6225450c91a901d90316139825900260f340628df11bde4274390838f219d0316051825900260f34062811505561adc0ef8255146e1bbc37a826304ce422c18f89e10ee22792131c25b1346186c522425b8ee2096c4d442559b920e3c6f041df85560e2c0ea83cd08620d5c39086cd05a60b5c3658dc90ae2099c12a929a822b145c12c8013079a04548188259002610ec21483d3079a00b4218838f1b924a8c1e683d10e66007c01880ee822b371c1c78dde8147098c05180c58d561b2421d842907a60f3400f83d1005a10c40188927279e432415f92a32d3d028e0518263018a0cc413985ff002610ec21483d3079e077c1348cf722b218942ec864b022a1dec5188a3d13c227342a982df063a1aa4159426980260cc405181df04d20efc4c285d314210efe3b889890ba62852134c43b0852189412d8a4483bf028c13180130c2e077c13183310bfe0f341e886cb0dde1bac90440a381460cc44b889f50ba6279a131c0a30662004c134826284f7294c3b68a4e84c7028c19880130a3226042e78972818b096419880c512da0f344c0864f0261096e3bb877114aa186c52540c581460cc400980c504c626bc13d825b01e909ee009827b13821b2c39081f7137109ee3b889b90ba226f2131c0c501460cc412c801308760f34218827b077e098c36485d10e4219246e382411be9098e1e983cd079e098c4fa8a0103ee193c90a872113e218bc6fb43bf8bfe0f3436586eb0e41098e1e683bf0ee229140fb861b0e42098c4d143bf879a292c0fb861b0e4226a4131c2631b9109ee1988259079a168409840c581460cc400980c504d3096c19785d308a1096e21d84290ba2173431041c3879a26bc098c24b04b5031600982590662028c0e1842907a60f341e780c524e6222cbb2935f077e04c44fa89af1402193c90a825b0c5e27c2062c01304b20cc405181c30852007c056871904b2186c13496bd018909a61e6908b047e26e20e1c3cd0462187427889930ef6268a098c38f07223f2a051c33104b2004c21d843908520f4405182fb04f604c41de82d305920df41bb8701241218842e985d10b1904c619880a304f615a4109838b04b210e41e683c700620f3c1a38145203e410c7af81c30b42413c12085f108be09a44d689370262200a0e1c3790386094a2d0c43b085210c432786470b7218822b4c43b0852189c2e481d884f7028c17d833104b209ec1de85178e6e0f3400f85171b721c82278c43b085217442e6862484f70b24169872104b20bec167837d07820de4278827b085207c49af823084f709ec4cf44f187a60f341e7864f0c364854278899b13522634317825a89e30bec13dc429079a007c0f8938d0c39028e12c83cd09e2028c4c081f7203e364c390827b0779028e278833100260b0417f89851302193c051876f131113c6009898709e21dd44c244f1866209644c0864f130e09cc2ff843b08520f342dd85c505fe25f4314897b0aa61a842b48875116e13c41de9649240609ec4b689890c5e4282278c2ff06360d1c497896f0dd21c5c27894dd12ed164631f866a856715a443b87ad05650cc61398126854f053c9d3427b86f208fc4b6427384b20f4c1e785a9054e164413983310c361684308827b0b62282c90789728b430f4c1e683cf147a268c2d0920f0c7626144de8261203d09ee2c883310c3607dc15385a904b20f4c1e786110b6209ec36587210c6e18f631c85a08c6f10a41e6801f12fa266c0fa861d010202a213dc1f7002618f43b886370ce625f413d82770cd509ee17d827a8ce70f4c1e786cd0b4a1c8432ec2c3237d18f61e983cf1482483c4c4463787a60f3c4f8920f12e1184630b81f700260f4c1e78a290d9a16842d286390e420b0c1678a39077a1dc44f74331879e16a41e982a70b2209cc19886110b4218e400983cd081e1632308c3cd079e28f42d88a29170e282a198c2730b220a9c2d48013066228f43ba8a3e86630f4c1e785a107a60f3c9078639130a261c3b4898884e716a41e983cf04e61694161909284e716a444a86c90b2207dc15383cd138e184430d86ab0e42266c139833113e118462d482a7002628fc3088a410eda46e44f84611854e28fc2c8843b085216bc4f880970c52013c47a45af8ef2004a102c43b07a610c41e782048b2316a415383d3079e28ec2d282c30b2216ba153c2a70b5210ec2149781054e16be52286d1002516b636586ef146d16ae81d8a5104ed0a9e12c85a90b5a07d415385af0c22020447985ab11f916beb2f85ad854e16a41e683cf0b5e16b42078a088b5f16a41e683cf081e25ca198c33120610a9e2d482a70ad60c9c15385a90ad60f4c1e6801f00620f3c2c286bb0d7218dc2d7841300fe03b231bc0130da226122d7c5af142118765e48ee0854f16a412c81f5054e185c0098735010228443ba8a128b1b28445098769142903d607a89ae8a3314644c34327864e23522b5c3d3079a1ab42c24259879e09641e9858d0b42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e40ab8a53031610e4018819f12ce05044aa84ef04d20c2c4f0426986fa47fa133c0a913f2055c529837d087200c440789ab04ce24a40cf8967028225544db91ff13c1099e086868882af004c3a28157019d098e14a88fc84b310ec21c82d306ee0c4a0abc01302ae1dac5244157809e1b84509876b0025013e05489f5009e279a054c01304b21d143b680a902ae013c50942598026096413141bf837e224a12cc5af04b2284c2e5836e84b316bc52485af04b2173c50942598b5e295412c8a3f14263f6451a82b1130d09662dd825884b7173c50c42058b8a15aa03ad3cf01dd00b603a802d003e00c40d1c0ef0fca039a03ad3cf005b00b40098075034627e43ba89fc8347004c03a8262815309ec3bb877114a901d605481a3005a004c15586b70b5a01d43b78a00838717ac9a5927080eb0aac35b85ad00e9068e0168013003e00c41e780ef01ce1e7c3bd84b113d5061635a83cd07a2125208ad2db0ec102a60168013015227e206ec6b70dea0d3439d40a9803e00c403a86cb0dde02a40fb8a370d6a4842054c77b148901d63bd877314a5013e1e683cf0b9e103a016c04f11f202a403a804f005a004c21c83cd003e00c40d081a3262e039c9f482ab23d225444ef896302563e4c6b28f7f146e1c2452486ef279e0cd2054c04f015201d407083ad009e00b41e681c3133d02a61a883550147004c00f803101ce03bc3f2820680eb013c0168075064a267c21483cd003e02b47a7904c812f1f940774075809e007c01883c100ea0d4408a843b079a10c41bc837d0c9209a203ac04f005a10a400f80ad0502267a027c429003e025c05680a9012e0e6414a83c100ea004c1aa804f019d025e054802d00ea025c1e0801301460d441aa80cb04b5028e13980cb11b1025e1e6904d05160a540514075805a0f348268097073201d414580a280eb02a404b839905fe037403a85bb005a0f34826807b04ee0e7c09882351319025e05482ff01ba01d42dd85cf079a0a5403d8277012d02a6102839900ea02a40c2828b0b760bfc016843b087210a421881a1009e1494334864d2c920d543be4205830a00b41458234830b01d405485cf005a0f340708185040a26520c2c0e1075a09cc4ca40a9805a07dc05480e1030a0eb41338273879a070a133c3a107560eb4016801307a6007c1e8803113461dbc3ba89a9134e1b2c377871500a21ce435a80ee830b02a4070802d079a08144d188d9034612f448840e18852007c05640a9851600b4119802d00260d5414580cf009e0e6411a4075805a02a40c28075075a19b2051cf4f11b101d601683cd030a41348dc80a301520e64133828b0522038403a8f4f134625ac2d8899884cf00b41e68185209a46e405180a90732004c133839f11b1099e1a8835504b7007c01888fd12021da4482825581ce0bf485c4075879a01d488140a9879a061412a84290146007c14580a9005a081446c425987a60f3c31e4255805a0f3482680a307320954867909d044608dc46c4255805a028c0c282592c920bfc1cc825507a60f3c32e85a5079a08dc102851e84b30f4c1e7865d0b4a0614016866504aa028c21d84310c9a480c12c832711e90966016818504aa007c0518027087610c433283d3079e19742d2864d06fa0ef417e8085079a4274743965d11a909561e983cf241e16ac1488664830b23e4051c02d079a0f3c05181852b06095412c80bd150d09660518185051200b411b4255851219b20c2c02d030a0a543364185814600b40c283cd079e267c10280bf150d0816aea821f111d0616051802d08520f3400f899f015a434477a909f044e422a051c127005a007c01880a3052a0a3c0708205112a06144334205925a28b2070c3cd0789028e12a80a3024e0f3412c825b04ce0f0c070820504d304c44dc426787a60f3c16182fb0b4a16f212dc02d0cd9096644a82ff23c60d7c1bb83c284ab00b4144803106aa0d4400f91f11492039c00991a9072e29141be87691495028e1d681a3005a028a0e1c39f2099028e00f80130062039c1a988950cda081a03acf1500ea087c4994075879a3fa46f78df1028e05547c890f7061e0c342488a36805b09cc09382590146193c12b802d00ea028c327825900260f3409889bf0eea26f208ad2af0785033e067876f0eea2952067ca4f0ed6294a062c4ef0751025e09889b2805b028c0fb8013087210a41e6802d0862364c822860f057101d6051864f03ee01d40628259079a1b2417f80970c361c84b249031026208544c6409781461b240fb801f0062025c51b86af0d6203ba04bc0a300ea025c21d84290c52193c12c8439079a04541a38701009e095c09888dc814701d421d8429014618842bc87eb019d045617f843b0872480c94583bc819f028c10380128147096421483cd003e033c05182c7057e1c844cf80ad0c39028e03a80c5014609641e6899f04c226e46c78d930e425922067c0752caa096403a83550cba028c0ea861f04e617fc1e98431079e176406785a729060de4b248b9505ba272451686a90ada21dc3d682b4819f028c0ea861f1bce01d41aa8259087610a41e9801f005a10c4018837d0dde2e541de82bf05fa4a8c9c380ec80eb01d44fa807504e6096406740f5a06a0c247c640cf824e193c12b81c2818b0f3412c901e80eb0f3412c901f01ea028c13380c50026) (ReplayFast.packedGroup 6 0x538a16ec2b305ba3eea173c05322e22114ab996bb263d0b7e2998fc085bb014c22a88ad2922216c2c59171108a540424b95dd1f8e195ca77946d047a05842998fc108da52f215cc2b91f750ac601d945905621f1a16bc45505525134456918b292257242a986a710be06f43da87f105da4eea159c2b31f690b462669372856b03348de42b39f7609c476484e71f760acc15c82b508aa3f1445685e510ba216c8bc88452a02126c247908f099a3f0215acfbb115a216c42284e705660ae47e38013012211147e289211b2a4c4c7e082130aba53942f194a685673ed416882b51f76139c16882b32d0a4f1c9e98ed485670acc45693c72d6a3b3a168c4e71f7635c415c80911aea013e48e848f26265d7402742bb91e23f1215cc8ad2d6a3ee215ac0391d910ace01c803b1d9d0ac641d84e328ed0aae237885d22f2234214ac01301aa54ca0e3c1c70b72479a148c5ff0166197c39585770afe2f8c22592ab24f906b639581ad04265482144d35d25d909f60b78465029e505a13bc6b9252905066ca84d301fb0354022942d028251440c38aa501fa4fa415d80e684cf4de41a692ea84c7016423094230006506212ac49f291507fe26980d5281a113427e41e1889653dc51541d380260e0c996876083a30bd4a3f41cb8cba55a20cfc0130396074401a40ed88aa5612054c147274a5cda03ac05d03a501c656c879c80df0ec43ce4033807201ba013c45510a6559a00fc03902aa1452009c07501da009c1e883cf006601c4054801f033e493436a828b059a28dc25087510862004c13383cd0212491c24a9692833f03b449284b3144103b6019801f0b9e004a00fc01f033d00c62378a6f2899007e00981ff079a007c1e8803101da52320efc53b295e3d9a076c027087210a427e4071804e004c038801f0062098c21c842909fa0a42038c071033d01d60ff801280e301c400f80310f0e01d2038c01300e2078412a8027003e00c407686c9087610e415586b1146e1c041a2801f00620fda0cfc3d1079e0acc1a5825509565644512418589863d4a013c013003e00c40c281ff033e1b2407380270e364f3a0cfc01303fe067c13b4185802601c41e683cf03be067c0c242738a9609a62a0906084c707fc073419f80260f3c0cf8263059a0afc6eb81ff0efe09ca133c3cf18d107fe03881e1879a0f3c0ef419f802601c41e683cf033e077e03f8410833f1b2c377802703bd00ce1b78012805b091c01e93f0804f0f4c1e882b4802728340fb802d0026009c3c282950151004e4f38a150026009e50883e7079e12dc501879f0949004e3b980130066007c01380310f16284c15c877300261e2c509819f118647b445f886d0dca00cc00f80270062459450181ff19e206640f041ff85ce0ba44b989190ba258420cfd207033e140c282895d04ce2812016c071005a07fc134837d0f060e5c50681f7056216b2134c02d142a28343c780130ede595450841ff805a01c413e8289136626541a481ff13a900b6509802d04d21e245064269942600b413484eb0f22283215cc33b03c10ad615586b70d2909ee37786ab272d0616134818504f50ace25b834a85631ad43558254852b1aac2d642638d6a16b2044c21b203901c6131801f004e01c404296132f26098c00f802700e2021404488f906c6173cb0888ec85230f341e886bd09290a3e01e943485171b24365879484c7098c47c4255869612e412a892884f709ec48f84ab123509ee25984b9142d09de134827384e612cc25e8a2484e724a4258891e84d310e41e88431079e128492681090a49099e1e883cf021212a2131c7350ba623a2054c0a9005a27f212dc43d11fd096672f951084ab12dc19c4207842a53fa102c6590e9107661159622834700f41ed419f8ed60d020c6c447298905c6157818c82af11dc289406388d6018a016c703005903de01c80f6822b1184ae940e188d65ca2067c42d1b6903162158ca6814310b437d4097889654e203dc44b2a69013e2228db2805b013c009802d040e01ec14a80a080f701ec0278097002600b410380cf02e242e4161837d2f161dd44c289a3137a098481185511f6902863ba88fc80f7013c009802d019e0df41038097003e00c41458b9504a900b60508a0d005a025c02782ff02ae0284525807b04be0abc1be86c9087610e41e88431079e03148dc95911342170433d83650ebe148432380fd2d95031602782ff29ba007c01880e88143013c04b8157018a1b8405040c585fe42e414a86e111d1013e027801301521dd44fc40a382de3d2204bc0a9018a025c4fa80a3060a279c2e79092814727d448b80a3097227a2051c25b13cd025e062815708720f4421883cf012e0b44164837d06f60ddc12c83a113ca25a429286b10952274451383292c29025e04b80c505fe0ef400f8031014603845ca81a281c3055c0628097040a076407093cf06bd03860708031050226a408a82688147025c05180e1133e10ec21486270501028e04b8b950145025e1d68097018a58b40514097875a031417f801f006258b48e980c5075a58b414a819f018a007c0188097034d031600987750189063e1bb82f3068a0ef2062c157015227e4529837d031e098c5ca89a301c2255421c842909fa0312131c0a913f2004c1318206831f27340c7833f12a9063e4e6826704e6063c49442738152)) (q (ReplayFast.packedGroup 6 0x10ac213875b02f614a2278c3ed079e05ac27894b1084e10b432b95fa89e314fc25444eb8a66409a272c707167112a6478902485fb11b425442b189ae0ce20b5c3ed079e0ac40b582fd26be113c842416b856205ac1f683cf09ca4fdc06092b72e3639c2272c3ed079e0bf405e84eb04ae516412587c714c61394a3b42fd856205ac17e44eb85620fb41e784eb26be113c15190be89d70ac40b585131d390bf6289853f1d390ac615883ed079e030495b95dd02d65c6c73942b1abba23c4816416b87da0f3c02282b109d613c40609149014a084c0b5907308aa0f2c060914914d656c42968f6d12f241ea0b5c3ed079e030403385ed02d60bf42a292a685fb179417e8a6a82d719840b544f18b520ac427584f10a7e5adc87d44f18a7e538c42d9171268a0ba484c44eb87da0f3c95b80c109d50ac627885170a2a41c4158904c8a2b13c428a451789e20fb41e792b701821454b7f853f217d145629f914a8a27011428484f109f214161518e6089f314fc74f44f1808a1424275c4c92dfe138e29f9024899314fc83944bd8cb2458a259c389290512c601d95ca8953135c2fd8338894b17c4a4c4495889e112487c449185b20b4c0bf923a88e705849218eb2809f0244027445f90ba45e42f18d95091e4c4c550821326d111463eb87fb0271110e23684cd2472113404883630bf61224a6a443b8be64eb2174c2a30bca1154a718861112218c401d87a905d10f36093904f27e639ca1c8c3cd205e0e4480e44398a664122218c615129510a62a8853b20f9106e535901c87ef217442d87fb22e24b7ca3683072e290fd606a92d3218903f607e852687cf058ca49435f81aa51441af43c38bf21ff4bb3932e85fb0bf483a401b8036521a1cac845072a0f0a1e3c46d06ca0f1a1ebc54704110f4eb4982b705b50f4683982a320490f3e2a68208864f0c9c8a143cd871a4fea1e3c46d2a7a465419c43c3ac5611b4774432782c2058c8af8fac8567085cb0242099f76042c764820908aa22b442e83271f89082610482b30a663f04192834b8a963f22159c34b024d031e0638adc84130824159928709cd0efe0b0823d07e9004e0098ae8875f004c53f439f80264dd21cdc0130e990e660098854872f004c37640fb802603ea1c1c01321210df6009941086f7004c9964379802615ca1bbc01327a9037e00980de86df004cab2436580261bc21b1c01329c9072600981c886bf004ca0d4357802646321aac01311650ce60098442806b004c01a420988aa082419c9603064f3c249308f4884130ce4104832702523faa193cfb906720c9c27383538e6e0d221a8d4cb20210d2ebc48fc684133f14193833904121cdc7dc834995c2084cb76420988aa08247e58217115a3dc442e885b0ff645c441a4347a9c621741a2d2a50ff6106a104c03d08aa558c104434189060f5a193c3271f710cfe32985f32e850c9e19f83270672004c7e28fb7015e112cbc484851f8e05347a4941105bd0cfe7dc83391f6e3efc0ac84848673042c7644327821611547da8ec91f720c9cae24335907e0f5a198d28d0305092632093b6801f08fc007410b821646f408592b71f76042c198914902160acc1988249066a116c1558fb6866b00fc7ab8fc4849300fc7ab8d7b1af23f9c7ee824920190cc67dd853f2cd63f4215cc91d0572105a186c45b0555042e08580bf0565042e0858fb48577376c27c4249abba17ac10e805908aa0f2c45694ef10ba216c124917928d22114303860923361404abe85610ace224c38284728217042c066803f061a233c15d432fae0a243a186c10b2cd60cc47ed830d0026085411f8091265a3fd4197800f861213140b793eb0f8e1f5c3fd800f02790cc6b35833082db08542f88247040e1e9c3fc87fb0f9a2084401888d26d646449f584c904da57fc31a816d0f420e3c460432f82823d22085c10b041314fc7e8410b8216120429f832e8217042c10488f108b65a5c7fb430d91e23fda104c209061a004c22794112cd63fd42968ff2861b14fc18643319ff20c4c7ed432990ba216c3fd917123ed0c4ea71885d10b61fec8b8919100165aba186d66306263fca104cf4904120ca41988fcd07963f547e8830d20390cc629f832f06530ca47e68fd10a8a40bc19283a286533d24198966b06523f6a198d66b1fe50c962f98324865f23c4806432988b611bc42e885b0fae45c4ae04327842a3eda192c65102290826b318f49041259ac7fc8fdb1fe617c41208215063f4d4426180112d990826b318fcd1fae3f441e585f128b2130ca40400f801e082218bd37126610c4e80795f124d10c3622a95b086171bfc18b4305802256c2159c2b31ca10bfe32d93ae8573195c8de93131b2a24742db827525820ae217ec7092c4222b217dc053099a20dc9b98161092e02d41cd950085cf1b3496042dd845231ca15cc657089a46f4989848f04ea15f415c426f88fa09bcad442b989f25354970955d25550ace16e82b905663eec033812705f63b24a4d80c72c9a014ca6f8fc71aea35c4a4d8213088e4e3c553865311ee4acc54d81d505cd0bee16e812705720acc7dd84550796019c17d92bf115a275ca54885d00263f14224809128d212fc2868fc108da110c2fc947b26b6105c46442e7915a557c42d823d05ce0a641be878329d50bee02994df1f8d0ba60298455075e) (q (ReplayFast.packedGroup 6 0x15ec5669384877f14cc4e283be811f009c09383ed041213c4047819089e3049c299908d250e39b208ac11509d714fc823411587da082427584f1209a14cc08a904889e313ac00a8f4e89d736446c68d93004e097c2888e650953030c24ac25925ad1216115951886a7152c7574349891e55b20b5c4d32c65021e32b825f0b0207b402185df010d0456a678ecc804f005408a8edd022a009c0b584e302a712141f6834906a61cac80e902f02a605341048f5b12f20f4629c9026854751847ad416b804e04544f6902a822b05ac1e88127002a0a8c777864f0be614cc774854b022a3bc21e8c16b002a0f364788eec86db0b4441b80d702f249320b5c36d004f05ac01384e282d705ac0138533211a409a0b5c027203d03de2c788930bce181a013c16b004e03dc1a3904e81ef05ac013834701ed0efe9e98271a11a41e207bc12701ee421413883cc81ef03dc739840d123a1322193c70f2cce48a20b5c027002a0a8c77740f788aa00e456a4027824e03dc0b5928708721334236802682d703dc00a83ed01920c9c1df83d1092a104484f88e70a6605aa24ace612056360c6bf8511042606321e8ce611b0635fc10f8510877f0c9c00a80c901ee0f441df83ed0822413429988e706f641221dfc01504e20efc7384327802a0c9c76e43bf8be6193c0c696db0e6e08c2193c32701ee23c400a93d31dd903de093853f077e03dc823902527e60f4483843f58be622821e8c45504150f0e11a8c80877f0054b61439d80b245c442280b7077e51b21cac42b09aa4b74a9640f781ee064629f8e6a81ef0e5401c80f7002a032422a83ed0a7e09c485f9099217a06341098190872b03dc0938059002a22b442d8eed0be6193c1ca4341844a01a20c8d23f03224a948ba8208864f005477040f781ee23c473040f787da03dc0c583ce81ef1154193834100722b548128d831afe3d6c07b931486830054456949110b63acc77381270b1645c4abd946d1dd205849a1832f8a8a3bc2193c3ed041225e422a832700722b542754327802a0aae2998ee881ef4a9407b4267921e202c3e64105862a05dc1ce81052e91092638d84fc834f49d419c40ed80b2092200ac01501da27649214139a486035426991bd089a01140ce80e709fa099ca0640ed865e59ac0768139055614cc0d342ab8b02011400a92c91b2a084c2269277211a110c38185ed2141069eb358045002a4b248134139802a011409c92c92cd6069c27540ed827203b400a8d950426011422a83ed0556082419382dd207a3daca2187c70fae1fec085432781da59ac81542ab827259ac0768015008a4b24155909f04df423413742ab808a0054b3580ed2592069c137c5332189069e01d826f29f504e61f683cf002a011495e92c9034d042e0b18309029204e2076c015008a17fc28480b301da59ac6c2804f203d03b61f683cf01da005402285090bfe4af40d3810b00765974ae441a7acd639820b5c37b213503b600a80450a124f4c1f683cf257a03b422684111b2a05ac12b8131193210e430d927682d702441bd8438821700ec16b40edad6e011400a83ed079e4af42848505008a00541f683cf257a17fc0598509012259ac6948e7d0d0a0dec81785391cf50056076810b02d600541f681a7115a21748bc90470892149cab08213132e15748c041a7834e042c83840ed82d6042c1a081a70556112402c8015012211541e58527042659ac6c090bf1ba622b44eb94ef20ee17aca5480ed10ba08f4860884f0b1645e428686072176157473782fd07850aae87c88f12131069e022850902160d0422781a707da4d7c104805908aa537c29d846f2abe216c8b8946d2e6e0c9c11f90bb06fa3dda0d3c015034e113c1f6899702165dbc0fa85270c32105c62b41a7821605acb3590988217069c085427f87ea3dea085c10b02d60fb413f83d704be011422a917b2962106c22482ab209909fe085816b002a11541f6966b2056407c4568449132e21742ae9179055617ac80e8607042609fa085c16b002a0d0408580450a1259ac02c94df0bfe02cc227809107da407c6c2902d132e2a6c275416b87a212540b58015095202fc8a4834100b2537c1ea83c520e215945788a6b20e6196439f90750e122bd2254c49507a212a483843d187da05ac227935f041218ac24a853b08aa0f44836846f06fa216c6168f64892b05ac0d3c3ed07ae047405e8455034e0584bb84341802a049a085c3ed089e4d7c2a3810a865f0fb41e742ed8aca0d020d9c0cd2a1d05ae00a853f024e462c735401587da0f3c28a83ed079e13c419780c1256e4fdc82683ed0b520f3c278832f02d6195ca58842d084e030412f8045092a00ec0298455079658ac3d888392aee54ecad4926b07b60bb435380d1036600548ba449587da0f3c278832f02d6195ca58842d27ee3a742968ea3022a1514756432f8a7e39ac28b8495065e00ec240816b0c9e17cc2278059012211b419282fd14ba58acad483db0f6211f42ae95770ab204348f780ea8a2f14fc28b44958a7e145c2788495208e12040b5864f0be613c405980910af65b6cbb383c7065f0cbc29990ba865f0cbc836451789e241c21e3c46d05fa0f1c39e859328c914569af842d084e02f40b5804508aa559c08e9171108a58aca3691770a0257e40b0823d0b16008c02d805d034a193450d80e68a27) (ReplayFast.packedGroup 6 0xd8cb8588d7131e4a3c1c7899103420ef496289b5058a375a133c0151f7a00542d08267012a032c2c885790722054c225801507da17cc1b183570032085c46b82310e6e2a5c2d58ad111f616c4368906a8b635b847cf4267812a032c2c8839102a6005413345ab889617cc1ab96e11f1916461c88153089600f400a8fbd283231d42c88f6287ef08c4b8543d3920608c2174c043023a035c247931309420ba21c8c3d30af10bfe0a78fa684cf112c2f9864f04ce188417f873707220fda1e9c015279639a20a9c58d018e193c2f9801527e60f4c84b933527da20e40a781531ee9169e4bc8f748b330354991457382f6226a1e9c0c727e615ca13ec4c10d19099e2bd904482775c149db40c78b1a099c00a83ed00b2031c302859902760f4c2d386530b5639a47b19063007209f22d3ce770a525bdc7ba43d387da111c4cb860507a6194c2f9801502a61ee43d880d50092111c7348da1007248fc98d94490132084c086814502b22a9c073834d2069007e7348fbd003e418a1e9c3ed088e265c3028461002a374473b8529289200e4a1d8c7e8277049c00a8267018e16642bc83d30b4e04ec0e2c52b20c504ee061865308da111c23085f3002a0f2c7b1814f02760c94b1593b90f8e41ac9be87b90eb21d6c8bb86d1013a0c640e245a7802a3ef41318f6287a7031c223837d04ce16642bc860507da169ca30881907a616b22d7c1530f710f4e06180151b420f4c24d903502b229b22d3c0150b4316b463a8fbc8b33031c2d085a70b3116b600a90628b57111c4cb8577009217cc236953d04f21d64a6884170ce1169e00a85a727463b922d3ca851dc9168600a85a10c5614ac79483250a823cc22d0c0c7088e099c00a851f26be150c7e7441384b206921e9c0c30ca6111c11587d9090a4e3c0f181e904a2512490940c787da166406383d3082600548228653002a2f9c2d085a5829e3d8a2d0c65317ce17cc0a9883909da4c421e9c0c70b32099c0b880150b42411432980590be6005401e83d3206a05940ac809f12921ee423e962b28c211b47b1827d20c50f4e0618653002a08ac3ec848503c608f412891770f8e20ec9888da108fa0f4a2d0c56b0ca601642f980150b4240d40ac874b28021ee42ae962b08da4e541098fbd27c2418a2d0c6530be608ac2d091712c5651b4219846d272a05842ae931728021694b0345a1802a1ee4a8d8fbc818f166406393f70a3d031e1f685a1082616643298a85018d169602c8015283a5cdc7ce45a18b3200543158ee48b33099c2bcc0152045099e133858c89df00542a18fbc84cf16642bc844704be00541f6826726be105c0fa8529132e149c5c7861f09de316a133c0150902099c81a45998af2147c223805908c2005446293a70f92053c4248f63261e16461be90628af3163409380150af2147c9ed90448af300548228015090240d42278059002a15e48b78e688b1f4f6c2b5458d802a41822bcd35f04cf085400a8267071a3ef22b9c015042e4184adb856b802a41122b4c68f09be19fc2c245638126035401a455fa8c6191a2a9c09328920ce21c8d03507225afc7e745299cd259748114521acba3b7228fc0151dc9146601d883307b5145ea6893cc82771f5c952814f0275022610b80888a2b00e43dd451184263c0225ec43d073912660ac901c88ab085c6af443b842e01a21fbc3c115ad0db608e836c87e7085cae2432f91225a02158c47907721e6c16888372d3205e436b96cb2a16166425e42718896194421d415f8aca120caa3415d8eb24ee2082c5f70561009e2f8815e802b005401388ad10b62114aee8eef0a663ba402c89d729de52a42808161047a125c2c58105258a1d4c1978ee6820b11b4294843d0c99014e41b82d102c2125c8a3946c804f14fc0828039004e5a141f685a900ce105ca4d8053002a09c4299815d10760fcc2f983f70ca6115423683252c561ec4036854b097241d41ec9661123a3b3222ac6530be641b4b29821b20710fde81290270192239c1bd43f3820a009ca70949b04e214cc839907b299e40fa0a9d1712c5651b4219943a820b14fc2998271020a054c8368325054b152c83a415384e204142f981530ca65dec0a98271020a194c2f996530a66009c22a83ed2072086c1f98e6d1ece0f3c269844b0b52030c73c907d2f024b92082c1530a6609c4013978907da41cc7398dc1020a12a41fb4105804e5e2483d83ed1eda0f3ca67810484e314cc0138153054a41c4138813687ef5dcc10443f3829a01a2152c455079622b410f85eb10ba216c7b8884f22f21fec7848845000a00048ea860725be0fcc1f886e70ac6157c15286c50931054e29f853307ee59ac8128153204e423480f43f78a66005422a82812cd640ac81388ad1ee221740028f0907ee3d6a1dbc3b70dbd13c6a7c94b885f73d7c4bc904885d315fc2bb8ea685af0564034413782524132047c13728d9009e04780152d86144400a808f004e3bbc22a84f105f61412013c02709e2145401d825f05d20b5a28ac08f002a5b0c00a808f1dc24234288c015011e0aaa286c47d0f4514162a58ef089e3005404780271c5e049c1f683cf018607b46a0825f0b024a7496a92d6877f048c3e9415fa93225e4715408f804e02bc2a6808e822b4ca4966408f824e009c12f815f022a023ca4d8213077e271429f8da920e2)))) (q (q (ReplayFast.packedGroup 6 0x7ec214443f8a763d9a21dc439078e035c1d282e501a63d2422585f3087609e639b827888773f047db814d2b361d2a21cc0d30823153476443c78a9a0f1a1fbc009282d0fc6a1f80d6878f034c06b83a5287e3ee21dec53b20d90e9e0208562874b15341d242bf80820afa1d2c0d309cd0afea20856284a314b47e041dd888e154ca07418da2e208fcaa840d7803e035c82940f99dc6086c81940d7879e034e56080d7057e077407c82e501a6533c45d90451dca408c7b19063042e05bc23295752a0a1ee43d391712c2e498a069c2bf01f20b9422580d703ba40d406990451dca408c7b18221029a55d485187b908fa498c9eb906281a70afc12f817101a503e607c80d7031a078e830854120d506360c681c520c103e606b90351dca03e4941906081f3077482280d7857e094422581dd0be6035c39b80f903c609e601e845b2dfa58c415441e3a99e10e207cc2e51176533c22d846f10b645c476e8eb328d63ba206bc2bf04a203e41fb82e529fa07742f981e30a0a00f422d844b2dfa0aa4109944d0aba18a423e87310db2010408e969301ae4f5c5d141e38c3a078c1bd8479239a08c4bb4898e83c741241fb853920a1074611f949481f30afc2ff80b301a711ac2f986532a7a030c02f8041023a4a7407c81e3264600a401780d303a1094612896c30bfe02cc15f83a504f214fc22d83a92b890e6650f82da84f311ac2f98653018608ac242953d04f10946b6182bf03ba0e6427583a70a7e194c06185ff016653f402f8041023a4a7407c81e3206e3d940a690a30a9612e4255907504a229649a04399857e5b0c1d2805f07320e9e29f96fd204a088481b43a583ba13aa13cc279049e048c061841e8733010408e80f90b310df6810822120650afe00f9053057e007c1be81dd1dc6410c01e801f0be6408422d8f790552084c110855d117a40ca1bec01f20a6194c2f982bf2ca6077400f8ee3208640cc192c45b007a23aa15fc01f062e414a0eec44727e60774192840900be11ac4849231087e4c0403183fd05ca121ca8693ab0722533c23c823106fa094cb6782bf03ee36040f9897e86fb1c7c2f9823129da18e4380874f239a46bcb05432583ba007c8298d990bfe02cc07641dda7e60c941be840900c6077408e82bf03e65a2a1c8d1d1057b5a2c0f982c50945077622389090812017c980846b07fa11d4031804327e60474b4581f3058a0bd425182bd03b90df600f9053003e415400f832507223b8c223837d20423d8422d814f08750e4600f853320ad0cfe204937b264a018c8c24325803e0c949d59052864b007c9d583178a7e415214ec52d20ad09ee381820484a309443aa83a718c509e612883a5053907ee138970b0aba084c14741d3a12e3be40e98f74818b17cc23680c50671074e01e807683a30474020865304b206941cc84b32761070608e9313091e24f40e880ea831b19443968ace821708f4aa6852281db423417440c7a65207ca032c71901d500ce0209348803f00cc00f80650c562a12019c06527ee007e28f8065003e17cc3299653018e08ac0c685a9002a074a00fc0151dca042c06380ed002a40d4019967503f6111c9f9837d02ca4cdc02c8461002a45c400f81c083f7042c00a80c70b5201940e9c0af208907067fe941d224500ce0638015206a019412f81710ca617cc0e093f30af65b6c0b281d302b2382474880d512b6503421984dd27725344019827b0b26445a0e9c09d0be6019432985ae838325e403280c7002a1a8c875852b21d1042e085851e83435d1c3dc410b81da042c3dc801502ca5cfcaba856a821701642698e79012617cc225833908a601943299171108a51b48bb8161047a5a0c0e9939c81db00547b1810b002a03b4772801502ca11b406380650ca617cc0d093850af65b6c02481c109260c948f093b88343005419f40ed802a40d40768f291e4e11740b7830902a2016418b40ed802a40d40b2814d01d9042e00a81a1077a3b942f9844b06c6133423680650ca654f400a903504be05c41f6814d02ca07ec1c89313091e15dc2bf82790eb21a549e6846100b2125c1f888470fae1fec0858fbc872300541c8962b0f7107ee84681fa877b068400a8ee527a600540b2833f87220cfc3dc4391aaea411219fc33f00c907ee1f684a9082225020d0c015206a06847a68ee5002a0594076c01501da418a0b8c60502e1068600a80650ca606847b1801503f6005481a83ed029a29cc5f380c3082d0686032801527a6068475d86a31f19068603285a9002a40d41c8821b03410e4600a81fb82763ca20d0c015029a0684076c0ed24c6000c9cf41a1815e43aa0a9c1511d75019600a90230342054c1c880c707da0ef422785f3012211b419c84d50c9e54f417e8481008a01949048559078e1adcbb386b50d56104407580ef0bae1784bb281fa877b00541c8890f0f922124b968e68872306840a9844f26be13bc2c6415382a6147a0d0c44b02a606841be80151dca04e40a041a18be6112c0a9851f01220d8c00a906302760682133c215001e3d8a0d0c0151ec5028e0b480a282a70e440a9857903425cfc2c741a18af206841c8815304ce16b49ed801507da0ef409dc05902750ef672f8f8d1ad20ba21abcf63276e418a0d0c2670af20e440a98095002a0fb4a679035044208c423c85f308960d5ca6791cd206a) (ReplayFast.packedGroup 6 0x1f2c06985ff016605940fa837b018a597401281272cba055c22b846f0212085409f415789624122062d02708ae57c413c40258032024422793f90be60e943e580d30bfe02cc0b2830b08d6029c26784d106f6011ca23958704e2123427a92ab018a15642ce9727004a378c0f5815709460d540d482c52c9219320b2c091089e4fe4235837b0be6194c1168aa72a7a5c2c951859d287904260849030828b10a4735402b805601da09fd65d10c2045e6a395e6821300ecb8140f988d617cc3278597287901de048844f27f211ac2f993090c9e01da015c091089e4fe426d84dd08d617cc32785972a7a50f490485590e4a00ac9e140c5819a0f045478a9d15221de4191904080ef165c03b81cd0abd01de23585970ae2101437c89e2805711ac2ce855b036a157a014c09108d617cc329953d089e08b49fc966f06ca1894359873d018a4fdc284852713e6005c01484df0ad211dcb5640298d6611aca9e93c30aaa378c8fa888b0542042409f401981a6007c2ff80190b0e414c6d08ee51cd201dc172804d00521cdc01594cf06ae1f1c0788ae5208903c6554923e80571ee48b894cf06ad00a606980191cd2013401480c91dca408c00f905300ee0b947b18039206a55e411087b922e20d5c7be837a8053006400f905300ee0b947b18ee501a639a401c85ff0b0e194c45d903500560594026814d013e1ee48b896e300520d5a03bc0191dca418403b8155029e3ef47b18979038901de06980191cd201dc00f905301e24114a84852928523b92078c01900ee408c83080d31cd203c4772407780ee00642f980f9208a111c0ec81e281f300640698e6900ee08ac3298ee520c200e46d085ff0b0e03e40aa814f1f7a3d8c1d680d512f205d483184650346075414c823d049e4be43e3883b07b64c442ae847d29b2188c0a2834d022e03aa0d1c04d18fe14640b083f081f30064772928120c101de00c8ee520c2034c7348039003e414c81a815900ee02643de87b501f24114a8485292a7501de329801920c23b9481a815901a639a401c801f20a611ac2f98099009a1ee43de87bf22e21ed48cc80f9208a4c6c08682031f7a068c1ab8f6300ee3e9c11e870b07ea41aa0d1c049088e36842ff85870aa625e497a862104fa418a07cc01920c24db477240f5860e0b8a015c46b0b2e15c4172886b0c9e17cc8fa9509261216a400c825f02e20dbc015827511c202bc07a40b18f7a1ed4a9d401981a6007c2f983a500323b8c73380b10b52193c07c93d3208503e622d8039089602bc481837d1ee102c600f80d30032399c0938ee3074a02c4ae3902081633b8c45d80f911b5006606980191c5e02c49849509047a3b8401d845b009a55c405b87c7107612e4ad440b1874a00640698e2f03463b740fa8521019202c4469865106f63bc40efc5391dd1068e22d95f101a6006471785ff01660e94026865305ca3acc9db95731dd200a611e848480330e9422585ff0166034c2f980190b52193ca84802b0052399405783d2805317fc05983a5003211ac2cb85710c9e17cc8fa836f01a600e401485a28057165c23585710c9e17cc8fa836f00421014a9e844b2e164ba4565871f03be53aa014d309047a54242d482e5117602bc81880771ebd00661d280d3003200a4730845b056500a617280d31c8a34942ff80b31176398c0a680291cca10e41428e6d2b360272014c0d30bfe02cc1728e451176398c0a686530e9650043dc855d24c600ac7364019824e0e9417280d30be600a40fa81a3019207ec32888db04260d64133837b0032234cb2e901f205e4e2436886d911f50d66093845708de216c8b895c704f355ec7ad41fb88d6112c2ff80b30be654f4058901f11b6084c312857711ee12ca0d1c3a50052049c46d8279043607ea058d65d153100a6235844b0bfe02cc06985f30ca622eca9e81a311b6084cb858aa7271e1cc438f8ecd087215dca2384b32556121c0148019016211ec1fc91f52c51068e329846b089617cc1ea88db04262a9c9c787310aba16140d185551072191c8b8823d06b102ee09e8009017512ce235844b0be64fe49de857f255510e645d86530be60dec266802b090a00a4010857f0aee587421c871f2d4d0dbe2f9864f2a7a112c19c836f267209c2242c02b06f6008401484cd08d617cca9e844b2906191c3ac859d08721cc435c84f680570dec0158021005211ac2f9953d08961884398871f2aae10e62668695093a4c0423d8487083110a62968e6c874b034c1d2819087e31574a6c9316874b14fc1d2853320d90e9629f845b2be20d6411e83f50549099eae3902683f7571c80e41df893a48220c6d08320c1035e1c5970c81a7035c0c681df05ca034c048862b007e233c1bd903520c6099c81140d381a6035c0ef82e5031a0e940fd43c79e561b4479843a59ec6051c77241fb874a034c0ef818d1dca07ec2a7906a874b077c0c683f120890cfea7e833e83bf0634830854301a706340698fbc831b063406b83a505ca10e4048837b08b60f1c237885b22e2077c00082a90aba09c4214445d82c605a47b3418d81a6035c1d282e5087202441bd862b08b63ed42378fc110b6028c0c6443f8a9a3ee221dc533213510e61d280d3078e10e421d837b04f2153421f4279889617cc13c443f807a116c8f98f70887710e41e380d7074a0b9421d843f028e)) (q (ReplayFast.packedGroup 6 0x11941e485eb231e530c18396771ec5142e285888100165a6a242c50f072a4af4242850f257a3b9428792bd0a3214f4a7e803d0872026c2a4823b081632022a4c7c111221cbc1d887990e8a48d4834453d8a1e4af41ca8ee5257a00f421c809b0f72211498790528a430f1411d8c888a330924287837f95e60f1495e8439191208ecab6847d06fe3b92287c50f0a3241c228fc001232114661ca852d20ce143e478850e86ab0f241aa93448a1f418429583948a0f0f247de906906aa5dfa282d3071f8513d600a8f0e89df005482144eb86aa49a226fd4212461135e7098f608493092426ac53307290f064a683c0876f0edc3c9419f8812017c021819e899f3a8492140e1876a038206bc70301ad03f69e180fc8493092483343f583ea2a2a15ec4271211092612482bd0a520e541fa89fb1cd208fc232850e87eb092415e852903ea10e41fa42bd84920af4267447b817a11ea15ec40900be010c530843909ae067e7b4842707fe48c4212819f057a11d413395b8857b07ac15e44cf89aa5bac26744dda2160c147cb44cf872a10e425384ce80df1cbc03744cf846a133c642449ba21e126c5af8d070976340226dc1cf1e4d135e11a899c89a3082c793447b88922424a07833f04a511de08890c284cf19fca834249872a11dc23d844909a2101c8ae88c9073e135c24385270426099c26d95eb1c2e3854124913c89b7101c0ea85df20d6367412442679d3234b4695824984ce092496e44d79cd25b4c83044d188ee0e5473484d120a604ecb9f8f6289ab0e5429b8fbc89a3414c684906088ef11ecb758395250e14ac23b44cf8936414a259c21305dd11ee23d8ee48963017c20691cf0b862bdca9644a3a8420474b45447b88f60e5224cd24f04151216798847b88ca082a23bc5371ff910e61128ee48853116cb6e43f5846a310a1edc12707b63ba21f8c00b2e3d0f8e10b8f7887b73adc82443d388b6082a1e8c87308aa447a1e0d1d12b710e9611295c487470474507439f880e165c235931d03710e6e135967d0f5d0e56813907911e2418a1bdc5072d510dd6a9694fd04a624220dec01520ad015611285e5048e119c51781bb232248d4934936b2bfe18cc0de8deb00aa0dd49c94379a88a13ca1b7c23515550d663d38d47044a17ac1a6823f223a4a121abd36b06ab1f3c360435184462344444880d24bd0d3611285eb24e208fcb4e922a8647111ca0782532ec10c2e00a902085cb184c1ef816685c7119ca2142cb802a425212ec00f209d072e16590630596097418582e305ca1d1c1258767001e120481a838f064659140e58ce08647329433b8c9686170b2c17182e506460c2a14fc221053d0c8eb7a8ee486170b2c82242e584ba0b2c81142e385860b2e171800f04ba0b2c29c907b048e0b9405e825715750b96a71885b22e24d1473642e384ba0f42165c5391dd2097429c800f20f6409cb7a9048853f4a7caba425da7ee097477281df04bb0b8c351800f0ece290c22582e505c60b2c8349063024e1d1c14f80c30da234748dc9093236a097214fc00f053d0b8e82282cb801e290c16582e30a7240e401e907b08b223aa172d7750eba48143a142e38a724122165c7670e6e594c11583ad2ce25dd49e78cde8587003c83442c18a7e450a14fd0691cd215bc093425d85860b0412e829e858b0b143bd87731a390b16670876f19b90ace8798f312dea44f2150c94921e10a66889829921e1099654c8ad704ca2aea14cd3db1e5d0a562139390818b1bf4062428b89ae0e520abc76702ad021e206808684ef1b3c13b428581260a5213ec28b1f0d02ae2ff80aa84e3003c7374267880e0f8a130c05d0735094e1ef89da819f1024067424f88b601a20c4c39f031107ee7828f81029e434a0f1c2091fe1076677b8499214d07360e6901d042e3c120e6c21504363bda0e2cf1f015e43820b2d575013a05347ca40198032055c0b285491ffd068e235805f00ee018c091808a803300649df900682cb14f42978ffc82af1544a658539201104fe54c813f1555054eb178794827f098455d4109874614ecb4a401f80c6007a07cd0f32aea3cc2069cbe1172e09945e040c5a4e658ec8e640778d9e596a030cb5b04a61922015c02b206900a6820806100523cea030c159029a3eba015d73102a63c9a014c1511d8d009657f8b7d09762e0a00fd50b00c24c0200ccd1706a1003e007801f20a6006404885f308d60094014802b0c9e165c2b891f501f20dba015c00f01a639a401285f308d60064014802b014e013eb34804e8057003c0698019004a00a4048837b0a52408c8229063007608fc062402984be05c40b240258032120400c8025005201dc327846b0be6165c8fa8091089e4fe426c802b01f30b2c63c402984be05c4014402581a6003c73480190902003c0129061206a034c29481f50032024422793f901f23d8c0a88f63206a0c2c1848b8c81f3003c00c8091089e4fe426c906308ca01340129023206a034c29482152bdd031602684652a761f1405b4025ab320062007c00f003e006404883a506f6415c22b80d31cce14ec104813929923d82007c01901220e941bd85ff0166113c2f9846b27f2133c007864f01f254f41bc8270801f006424085f301a600641d280910f9617fc059816506f600947368e451cc2398c10a800e804b006404885f3074a) (q (ReplayFast.packedGroup 6 0x3b92147c97900550956918960f178103e6a7e875300be1024b45930100c653e424f9226818b0ec496b402d81da00b489d8e1d1c32089406289791f4a053c89584cd24ca43cc07c88ab0f821ee489b8d47112245c402a913d29fa0ba20ddc14d01af25e47d240c5805a44ec1128e191c3a02743e087b91a8e22448b88055227a0314a7e9137051e43cc2048be6818b0ba4016c0c5005a0d1489c402d81da031401683ef044a035c12a81bb03aa010408e8a0f2d1641841bf904484ab44a4ab68a7508fa111415040d7844a40d406b814d04aa179412384670af602dc00095a324561f0419d88c684ab25e47d140d7805a0fbc112809d0f82221c6a3889104aa091c9d0923501ae09b212ac46922521334b068e1500be11a403b943f21e2500c89a8255052d13460bb81aa87df0fbc0a78979090b0d147d143ef87de40d41d88225013a1f044438891090a41a2258c4b113050fbe234822502b21c3c04e87c10f7e221c8cc96ab12f23e8c26184f308fa120c878811d081248c4adc94212d1500b6268802d206a0ec411283ef0e5e1e643a2811d035205842bc8467246a2244a8243efa2521614885402d844a0fbc0a6802d211a20aa016c97900590fbe112809d0f7245c442283ef24d244a4266855924ca13722acd57d095625221f7c7b922e21f044488d4707dd134615383b109a2053c4bc8fa30b0a3e5a268c225013a0ec4268857889bb43c42ac90dc87df444c6fe8dff00a90a9e81a8159044a0fbc04e40c5a0ce03140768753044a1374a7e82a707625a6499394f90e061cbc39491250b12161cb4590e8854f40d407680c509ba08946de82a70b1a1f0404e9251005650fc7c6458d86b240d2153d4fd044a03b46de82a7029a22ac7cf42a7844a55d43dc916d0f821e9ca7e80ed1b7a500c89282a71f3d137626e83b1264e1cbc19744dd8b1a1372147c565051d137681a822509ba02722c6cdbd00560db6020836c89bb1ee48b687c10f4e08946de84bd22163e5c153c83702c234e2062c0ed1b7a1d4c15394fd018a0ec4b4c932729f21c0c39485892d160d347d0959f21dd03160768dbd08da40d411084dd1f4208dc0628c7a8b0f00f457644dda06a1c3c1a642a79b7a137488882a71f4113766de822509ba0ec4993870306e23e5c261814f013a1efc8cc82ff09e611f408e96b11605137611284e11b7a40d401585871f2e02743e087a709ba08fc925458789c236f40158225097b1d4c230921d013a05843dc84bd1139161612385e500b249a4ade87c70e8a45e455c87988af7091c11087c70f9a45e46a393a1067609b21f7c3ef0af344e41b8911289a31f044488887090b4e8438187990e8a48d2016cfa31f2e00b47c6446387de027221dd4732d550fbe3dc91710f82221cb55926922210cbe89390af063f442c23084d085d340bc89d911506e23cc2076c395158203b2160c5f104820c7a076c395001e0b040718395065e03b416083ef0bfe02cc2998d5b05d10fbe076832f07a300541c8c53f1e390cbe07682c1072a003c19780e3823a038a197cf29001e3cbc2318ef927e63cac78d83ef065e212a076c3950582003c08e80e301da0e44810801501d90e462998015001e047407183d0858f296c57584b5095e2be42ea8ae681db0e54160839126260474247943f2b6615fc07680eb058e1b2470f806f23b50e461c88403890a42c21c8c39505824fcc007811d01c60e44898910d232644b21c8c395068a10ea071c44727e61024484940f2d16017c245857722ae100c07182d5072115c68c98f9e8877003c295912885830b04155843a8ad31cac27d939928e9147e23e803088773b94160c3950a3e0b042b4902f035a10ea2b4c51f072a0b0400785690a6615c22b4c3950a6606b483e42c18582138c28f42c18a3e0e540078569058115c61a290fe85830d1c160456b868a413a2b4c5330a3f0e542b49022868b091c23385f1042e0d144dd87c70a3d15a600790692dea41122b1d10b232644922afc2472e49020e04190cd029a3e3a041c159010508067d19129040244c22acd269212d15560b78f748aa742d400a90aa8a7b00ec51942cb8596425a28cd52321810f068b5824b205903ce05e811d01e50efe00a8ef686eb4dec02f8409008653f41ba842707820ffa130c11d0126035425381752652098496692e3077d141600a853f214d067e0cf842f0a09143e21384332c650e5608183950a66408a283c6cd08051416a0784090086067c14484d5886e155491844858a5642ba1f8d0bd29fa430216cc0150a5a429a132c3f110b909266a3889122e20152081c4d50492040c82241f1ae0e55b2081c4d50205066e00a905c830f050405180b482d30054771413f80024eda081d067072a143c242819b019a46f406685190872033416c81690a0a2a940c382d5020607c411a813f148e4de20c3c18714f25d941324505846a29f216cc46504163b420cdc3950492143c242819b014614140c082d929fa141a16cc3c505b114162328fbd0a7a1314282453d98ea3e5a0cdc14103350b665798c3502d23ef2132c38504c900ce16c80328337032c28c853d0196134c0cd840b00824c5ca288960833710e40cd4549a62e5144b4981868a7b10e406583c515e650da28cc18101462a0a283cf63098a141a0cdcfbd1dca066c82944858a1e12141ca8e69009a) (ReplayFast.packedGroup 6 0x11a44bc8123048e538ca97972525e22174000816104264a9404c807b03520ec404194f30aba5364b0f8622824725e48278db1007a116caa58f7905522174109855d254a188c04c872d21b5022e01680150052003c0458f231e1e538c42e883b0a7e15a478e408b805a005407680290bfe02cc007811d12f2022c091824729c654bcb92885d25e200040b092a504425b1c04c868502ca06a2091c0150a7e36c488d408b81da25e408e8041005a003c207954b10ba216c952917102464644123804b1932022c9059279070e53e20b2c3b103f5048e00a90e51f3206b43f9911a81f3166c0f781232d1500c670181f8805303b40148031211a074c812403181da00a4817802d01f214fc0188eff213e42fc098c03d08b607c2018c11d076206a40b080311dea059477d4031823a0ec40d4817b02f205843cd803104fa4264397932702625c9213ecd8108d2522c3014031843e00c207cc0291b0240bc0768979023a00b480e81d301f23bfc84f90bf1baa3dec00a84cd029a42ac3a584690f7a583441e931108fa12e425b969301d62c4ca45962e81f3074c0768029005a40bc76e901d043e00c44bc845b01f23dcc4ac925081f3017c23480771b020474020803d085225243d295f708fa12dc2ae84b907e213ec9eb9427099a1c6c393842d2c1a5a4c07580e90d2a522cb17802f0ab6225c1fc8b588063005484a90a7007a0db4afb90ac805300b407680290062423407c853f229a0f4c79d424f87560e8416d40f9a11a397c08e83b10f3606a40bc817b002a14fc12780f92231093e00a811d076206a40bd81790f36423472f80f907a63c7207cc05f08d21024b45948b07fe146ca7c407d829e46c400183f6806300b4018806f91e2421a018c02d0052047407683b1035205840e9803100de3c5c0b28f3680df0ec43cd80f9023a06a40bd8e5f02f211a4a45807d2ada01bc23e962f2b7e084c4a4904c80fb1e6c08e81a902f6397c0b0807d2d32157c8a540f9802a04741d881a902c244640b290e2806303e41d8811d03520584127845b04fa55b423e80311dc109f63cd811d035205ec72f817908d2522c03e8f131e6a5a6417592ee849f005478e8f0f02cb55b422d851e81f303e41d8811d035208940b0845b2a0a22440b2872f2ada4c9c3cc847d0e8a48d44a4904e82cb1e6c08e81a902f6397c112807d2a965a6442e92f1254a091caba90fa81f3089408e83b10352058400a845b2a0a224407c836d0e5e1e643a29235033503e61d290de805303b44bc802d01f241040b2908d005214fc8a68f3b0446093a0b2c0f9005a05947a29107045e5bf20b2c02d01f20054820822302ca0b84792416581f24104111802d01da25e4159816481f300b4076827d211a25e408e801503a60d6c708903d22323eac79b8e232d16053411080f903aa1f6c8a5435b83a600b400a80ed04fa423408e835b1ab23c1c6ab8f1d044611a4918968b01f2162c0ea8f39048e0e6a1adc3d300590d06111815924521074034427d805a09f4478903c852b0f4c81e427d805a03b413e8eed12f2088414a8f93029a093a14ac221023a08dcb9d8b3684fb03b4016822304fa0a5417042fb8e06547a170c23b1902102c2908af31dc10a5614a925105674a9490d429592f23acc111811d0a0608ec59b84b912920bea13ec223005a074c00a80ed24ae09f46a68f1d08de0db442e886110b63c8c8bc8d4711220dea13ec0ed005a25e400a822304fa495c0a6834084fb3e2cb7e8eb883f3015488d41d38a7e00b2069c0bd023a06bc1d88074805b00b456080d320d506ee1e584612b61034e01680bd018a00b403ac0bd007e4e02016c0ed005a01d48178d811ba2034ca67844b283e1cac97581bb27e6123424394bf275e15dca23827d0ea20eda0ddd035001e42dc12581d281a7034c06bd0af088e4fcc007811d12f23dd426180d7214a11a4918940f2d1615dc8ab40d7a7e642cc00790b70d22576a069d097215e3be41bf928080eb01d4772408188d248c4251940e80eb00b4076808100ea533c26690351cf206ea03ac081005a03b403a912b029e035a03ac28f0e5a0ec43cc879d0ea21d5c03a93f306f2034a03ac28f0e5a0ec43cc87570f3a07e45f1807500fb11a4020811d035205e4a45962f01d61abc17040758e5a0ec43cc87570f3a07e45f1800f04aa4b6c26c817709a2036401780db2dbe095c926812300fa01d4a8b82950b6a573212ac5a520c10206016800f01da02042258db1227a091c15993f3226e464c88a84692462503c12a82cf27350ace00782b2810300b40078081068a44f2160c5632251020607682c1005a1cb41d887990eae1d443ce800f023a25e496b81a902c2146c28e808107de4fcc069d62f06b5020602f83ff080a0204b0780d287df12143dc917126d60fba242c74b20890fbe894911327da43c2160c0ed206a00b4007811d12f20fbc9f98447058211a4918968b2842503a160d035001e12142ac856308ce08841604559801e13769d39112890b3e5c2b88fa287df003c1f7834521e10fbe11083ef007a027c3e087a7001e081cadb912887df25e400784848533003c14c437f829e169a016c02d20450de60bb811d2dbd023e4bc8f750986023a150c70f0796130ca4c881f108e21a41bc40f9823a03e2047c46100b204740d48161011e000ca0b402d805a))))) (q (q (q (ReplayFast.packedGroup 6 0x48c025807b018a40ba03ac07500bb01740258131024600a432d83dc80bb012c76e818d02460174098804b00520c2ca7e86692ada1444069418d8096063c76e405d80963b740df8131005200f400a805d031906fe0258ef9037e407400795ab216d06fe02581bf1dba00f48328f78837f00a4025901d026216a46e78dcb1df242d410f81cb215e074c81786690e1218b4a7e90a5007a026c915949d12921ee42f385e90ace11fc8b8884510e245dc280887b037d074e01e804b216a00a432a90b70bca48ac17d8948839700f40ac870f013e47943df8423233249ba098c04b203e072c560813100963b720e5c1310096072c95e8edc82bf116c0af846e8397048c02581272cca40ac17690248263012c80f80290256012c091818f064a04c480e418f8096048c01e80951ef2552c22d83a910ba5134952847d0fe60a8a0c6c37d1ef1048e0259022817706a403f81aa811b13140b780ba80b70d643e0404b80964af402d8ee100b602342b5800f07a64132046d04500b7016c02592bd00520234772812304ae06340c781d30cb63bc40e581de83a74af47778d3b00520a0411a86691dda1d9c069948f06d65aa476f88032d460cec5ce41cba99e01720c6c12b0cce1cac77794e32a5e217419480011076084c1a14123801e0f32069c40b0a1e55b41d8872f052e573c23a835d06c216ec2ca86bd23ba1e5a046c12300b60234b7a9068811b00f41f6800f20ce459cb74405b80964af402d808d00b6411400a845b04160d14826800f21c9016e02d804b257a05a402d804b014f4af4772405b814e005402d834520b9016e02d80a7807a4f24829408d89ea3c4202ec40b02ca01742df818c80bb102c02f8041023a22940b293230b7e109491b405b802a003c02592bd02d200f491e8f788097029c56080a7009602f401f802900b6102caef85bf0396573a02dc0d3014d012e0538ac100b6023402d805d014e00a400a80bd007e0474afc804b2a5e41742a2865520bd031e00a90de811b0054478911880bb029c05e811d081e54a407991d9011a017406340a783a6029c78981f9068a43ea0fcc05b03a6029c22d8f13001e082c82641f1a232568c018c7b922e21f044488d471c0200c488c41d3814e3b9c091805a835b005482a418f848e3bba053c53f00b50186929903d044a3c1202dc061158241840c78029035a1d9c3348061017a074cac68427085a029c05e803f03ee0474afc805d00b6093c0d741d3835a40d4385838f0ece1cfc0c780290cd253f403080bd007e047407995f90ba6173c011805b241a4c8c0738dd705e633645aa84b519c506b6835818f00c206b401441cb884e4d7a0d6c0bd007e07dc08e95f90046017402d80e90d0e5b220c7c06101a700a4069812a831b11a4ae7416580820e8a095c66d001e19aa076c7c104921ee2030c0612089022e0078655227501860c68ee480ab10e4833402980c2022c02a800f0052072c07692bd299e152c80e9097216e56ac77c40ed80aa2b0404580290ece0f74076408b811601860308055088e503c007811d01c65a2c23484de811700a42a5808a824700f41f1408b80aa00a40e5800f0116048c95e94cf04ae092c81a8231042a31c2091c055158203b6014805503963b948308979208a0954940408b85860152030c0610616408c030c055001e0184076801503360d14771406180aa0184b758ee5068a0b0a030c055001e00a40e5808b0246005495e94cf08b601841a28f0f079225e46a78d4d1e0a05b475c4061802a4af4a678f2321aa01848724123805201540e5808b299e40d41c792bd0532091c095812321b904ae93487630f99048e14f8f1a81db02f412b96e48117022c01480150a8a4152045c26900510156014854b00aa419a006c4db001a070a02ac0552dd60154045943f0245022e076808b00521514812412381da022c18540eda046022e014854b0115037600a85451e39022e08e805501ba1034021802901161024830848f0ece2b44222958704ce4f5c25080ed0da22dbc68284af1a0d03b624d912c81bb10e41e1408b8a8200a2040c043096101ee3b383dc80df0054871405580aa152c0144055a046015401492bd04e5015602a906680c30e3c11f829e80ab3b94014834d0e0e1c0c112807b0ece010408e805500de02047c68345047e082c1b890f108a6119486e90eb29fa13ec93b847921da286421680610da20cb465187592c7e1de4668812b2a39020611295750f82351c3d3823f257209b4183838b046a0d7202ac2251c0e381487488ab2aea44943e087b91a8e22448b88055225253f418f407b9dca00a481a8709069901be3b389792cee04b43b093cf01ba063c66f402daaa63cb2014c07b005200b405e91bb089e01bc817407b80522b040698029805a03b4014800f00f640bc00a808127e6111c0458f251e8e11a42049231281e091c8d28c9881170d148444081a05e003c0408f1908b63d1ca9780010a7e513479d847d099a1e8a040d02f001e0204a6784cd045e0d1c884850d1291020681783450a7e453a03dc07b005a00a40768db109c501ee0768029001e01ec04584470101022e076802d00520054045853f1b623c72045c02d0052020e0078347033501ee076802d0052003c03d80831b6214fc78940839dde538c42e883b0ad25b0a03dc08b01da00b4014800f023a) (ReplayFast.packedGroup 6 0x3ca479783cb098213aa018d023001a01d4829804b001a4fcc0018029003e01d420681f72dd601546d0826100621ee412a809c806345c49348200803f00a40068655009601d42068043023a129c5ab965f279e006c073400d805204ac001804b0692000c08e802902560ec4025800d035201f402f840908d25a2c1ff80810a361e5c396801f0ccd0036025800d033e003c018400d801a012cb758169009600a404f86670062023c014809f0cce012c018800d0052027c0418666813f012c00180290256003c1a4801f00f9023e185800c803f017c2358077003d01f60068073802a0c5a038c0151ec2116c03e405d8a6606f2006c02900965bac00680731e360174039804b00065bac0068f1b005204ac6aa800f003f11ac918859d0c72102402f93010762010c0fb819f2e72127421583fb0e3a15cc00f80710606068a039d023005201cc333804b001a00c4829407380e6003c0068003005204ac1d8804b008607dc831875308da414c02f840926020cfc91880770b3a1274a2097390e3a10bc1fd8797006a0674040801a80e7003c006804b0a06067c24c9110801b012cb758ee5005204ac04f8073001a42c47ba804b000602ec85783b1011d02ee2228a74811f053c047409f80e6003409d8f74801b027c00180290256012c1a4800c80e7408c0258003005204ac039800d013f0d148344073888a05aa006c003005204ac0068073013e003c04a805504aa12f204fc00f06e244ba039c37920c50036006807280f702541b8802c80e704ec7b1400d8096000c014812b076207dc08e8043025a58bca3080d502ea4ca41f68503094e0c3c96b81a902e62d5c03982851b4253440da82da8007000c006807580964fcca7e80ec801b012c0018029001a01763338031888e503c2bb811d2d160174071400d801a40740258003001e00a423592310c7201ec0954003809600c4943804b0062000c014812b01ba199a018c00d203a000c0188505009642bc85b807500964fcca9890b48063012cb75800d000600c422d80151dee07640e68068806300a4018866680eb5bac77c4031a15e012c06b80748007012c00192870096000c01480bb0255000e0068029000619541ee90228007012cb75800d0a0a00a4095800f001a00c43a98dbd0aa6407402590af214a0a3c77c8f7500b21c3c230821f09860a842f180c511021ee4434860d013e13cc2ae800308fa5114abf884707f61f5ca2b4031801a100c0068015006101d629590b080630b64854400d80960034204805f006201d4076c04b0812010c01481f70cce19a402d968b0236022c36685b301f2503c1f4842708560a5cb0691d08117102402f9231246e177415e40318062012c0068029001e11ac918863908b6102402f811d24660754a7e846b2462167423d819f2a8a5ce41fd816103a101ee204805f023a48cc040806329fa51e423592310b3a11ec0cf823b2e724fbc0f983fb00e20bd49f3833c80630034018943f009500c6025800d0812017c018800f00eb4fcc223940f023a038c2bb923300bb11a48ab92308063012c00680290062199c0b2805b8b7e17249188427281d00c6025800d29fa1024031847b00be0474a3c9233005607540188f2d042e027408b87c08063017c025840908f6018ca7e9479005640d4018804b08f63b92018c22300b60272006c04b001a017403a928727e65bac00a806100f600c429f90d280f7005429f9118806300541c88015068207c488d8031000202742bd919080eb0174025800d27e65bac94380752222442c1538f1a80eb003402592872dd601749f9903500ea3cbc793843b1e5901d681a821700ea449c89c815908c501d610b9035054e381c702912924d203b42bd809c80bb01d4014800d0caa012c94393f3002a017489085452231017694396eb07a6017203ac00d00ea40d402596eb00521954798838f27e63cb494383511e4d01d6006804b250e5bac81a80290caa10349f98043042e022c015809d0f821efc4439199065e01d403d408b823a25e4a30812d10324f3c5ab407b8a82022a006c07b001a012cb75845b002a042c782845521a9042e00a810b06263c8a085c45b0442357c0cd407b809600a40068667025601ec06ec72b01a7123c27d407b8096003403d96eb1e563c6c8c98f2e80f70b0481a8159068a1372006c0290256012c05d804b00f60034b7583d0801b00a4095804b01760032062d171108a1404abe858b092e042c138400d80f6003c025800d2dd63cb2006d03500f600a492b812b00965bac78d8f270e1e00347948dbd0ea63aec14784c30e1e016415085e3073a2204434860b09e6157423e94452afe21341fd87cf2e890036b75800c80f700a400792570256012c03d80bb052a005410b83d305ae446203dc0290256012c03d80bb823a5cfc8469313091e2474aaa84fb01d61e3c05d922123b501ee0078095065e40d410b8095005204ac0ac809d0f721efc422919900f60c9c387847d0972003c014812b023a08dc0a1878b167501ee0079111097a4c3c897407582b2182c9ec832680bb005406e8f24801b3c9c26084650019012e02e804b005204c403a865b205e152c84b4075826200a403a840b00f600fc05e95df2b1a16fc21395ce80f70174025909f026201d4a7e90a1212e1a7477a407580ba012c165405d80ba2b0402e80bd00ea)) (q (ReplayFast.packedGroup 6 0x12742cb928881cb10c46ca40e38ea6195432140dd95e6183206bc3c92782538a063c44d29cd0286226927729f61334048846d24720ebc0508dda81471314a89405d88b600ec1dd84b92899004e009805d1cc10286226809106c617e423594fb24ee02841d7849d05a1023e24e80a080bb004c80f801300ba023c063800f20560054810845b018e028c22d80910f965c4c07240c7818e40ac6c2804e818f048c81640a388be11ba047c01309c50176009805d011e003c137845b2c86116c237885b22e24c140b096912af6423477e4021888a21bc0dc8407002e008436783e524fe0e7a047c01307810176009853f1df6116c02e800f2c8642fa02ec53f0a32004e02e8e6500ba038c02e853f002639ac8e380818a9a3942009c05d0a7e004c7358e2f2e7e116c00780d71ce1004e0b8805d0a7e004c735407d8be20372037c24b0bca116ca7194ef10ba216c00587fb22e24fd410881330171004e22d806f0026133c04780c70102028c722814d028e01f472940c788b63aac72d8e4f29c6051c1b940a38146538cb9a40a3aa06028c736408f80ea004e037973f211a031c04783ad04561cdc009835c818f3aac7278ea302de02b6125972480eb1534716406f88b65cfc84680d70a6638ea02ec53f00ba01d400780ad01fa01bc02280c705ba4b24104801503fe432c22d804d01f23e2a07ec171057206b2056c53f00ba01d405680fd208d02b60568131001e471c8e48fc50a6e41e2056c171015a4c4c6ca855d0426116caac40ad93162a040568fbf1eca29ac22d810b809a03e60a48163295e0c043e3407580ba14fc03a810b01f204b400a80470a12416a096c01520ba048e9898d950aba084c441407580ba14fc03a810b821603f622694b1087d020e02280c1014901d60b88075010603f40238509239214ec83c40fd808e4b242848fc4810703f41de8a8120e236a404140fd808e1124a588509201901d603a80fd02464c4c6ca855d0426220c29d907a8247011c96493131b2a157410988831f8d03f603a898b0cf901d68e4898b025a41cca71885b22e2116417193052d663d9202ec05d024603f40078075209903f602e853f0246050c07e908d001e14cc83c40fd828600e42f580fc828701d4098c00f20e1048e29f8ee11dce4234b9f845b08de216c8b88ee92af63aca02ec05d2a46413a08bcecd0be25c22085d52321f503f6968821f1ea103e600a95232235017629f805d211a548c83940ed82ee5a0a040d313091e0204266844508d2045c2bf857709220ddc34a80210e3e042a02ec05d0a7e05c40768075009a14cca928f3e81eb1b3c28340ed81da03e407a80fc81f303d40918f3d0072116c7b882132e7e03e2091d523229503d6091807d8e6e08ac07a4013888e247424793130526059c172801300f903d622380f5158d048ea048122825b548c80741238cfa08ac1d6811b013e350a08dc76506ce1cb41ae40ed81da3cf481e803908b623aa076c2ab01da00e422d811b11d60caa08dc72b0cbe0a449d78be3297e44fa08bc48f03c1023e247931324ca023c970857f0aee4aac011807681db0aac22d803901da3dc2085c4ff052601dc95540fd8a66153480940f981f24c341d6845b08de216c8b8848f262655b48d183670cc60b147d940f98a66450207ac44709fa13ec2198ac507be0ff2076c21b206d0396237885b22e209e48134011829e130c00840e3802a399a070c0151c69037612592d8802317c410d830900221802056c46b008e112495b929106be02b4249843d09b20a3413a953d0c8e167407e40d78bde3912062c5331cd902ee0078e72813f08ac396865f02a60d82047c04912b6512ca3f80ee810708b4224809108d20414072849309164f7ca2386290c4a197c9c340818916509a03dc08108d6101c1fe807a8103195c23684070372165c1fe849f093a0ed432191f50eb2079496e85da80fb0b4c18c407b8cae101c8d380e080eb116cb214071880e45742ba88c9089202440dc839f05fa09da02cc4c12b49015610e8304806303048a4402d8ece19541ca401f80be0afa00dc22104463cb2006c04b001a4a1c001c00d00ea012cb75801b00060efc77c40038036003403a804b2dd60f44025800d0036007c03a93f32dd63cb478d8f2704320f2c23085eb00063cc438393570386220426187f91d7603d494240038036012c00196eb001a01d478d801f08c2016479393f31e5a0de40c28eba80530054853401b803600a40068075061500a6811801b8036012c00693f30006007c03a8029005a19a41bc83b1002a4fcc91e811d035a06a40b08070805b003403a801b0052195400a9055002a151482f401b8036003403a90528037012c00693f3003e01d4b75801b005a0cba00dc003023a012c006840d27e6010c01481f70cd236841d881a902f205ec0f7953700364ca2016c01f12f2012c00693f32dd600c401693a6806300a4006801f08da0474025840d008607dc6d0828b006215f42e4923300360084074848b07c2069a018c04b001a103402183e90926122ca96842d0052195400f846d08c201644bc800327e65bac02a807503ee00c40ea85bf2bda08f432687590e7208d403d814b05d100c608e80432466006c17c93290a2654da00fc00d00ea007c0d680150539007e0068075003e012c9f996eb00623be47968f1b1e4e) (q (ReplayFast.packedGroup 6 0x2ec82d8019017623c481040198176416c05d800300161114ab080188177002ca1f8002815b1114a078f6909aa5ce2001c00300e5016e05f91448033005434e8ee28007000c02d8fbf00320ef402dc5470006094400cc0030032016c29f854d2019016e00580030112016c065832280b7000c29f8fbf0a7e0ef4264800300b63efc02d80ad0016102402f846907fe127424f9231000600646b880f5017641c4067844715fa0774976810527360b3c0bf961b1ec902ee00593f320e102b6005840900be11a41ff849d246202ec00180191ae203d40568f3680b7016c2a3800b0812017c23483ff093a000c00c8d7101ea3f14067844715fa07740828f49029e2502056d3f3088e2bf49768105234a092c4d8405b8006002c05d80968007002c204805f0006030c92c401980b60064084805b015a03148a1853b201d031634e80ad001602ec02d8f330a763b4a05dc409017e457412988c8815b016c2a382508147017c204935480b7016c839805b0a8e3f1a00fc01f2461016e34e800b0112025a00cc0a304be17fc005805b01960dd433380190ece0e5202dc0a304be17fc02d81570729016e00584091192457402f866700b616cc91991d1246d025e29f80968147002c04484692462097c2ff821901964c94b6b836e812f153476940898812017c23492310122457446494212466519c06f406f847e142cb4340178d6e056a009c1b90d260082005c00b002623c400b405d882a49b200bc01500ba005c733405d802a005c82d8015002e003c82e800b2dfe004a00bc05d002e39c200ec597076a195403a8394802f01740598089002e0314007806e802f01740078e7300ba0224005801304be0324270800f048e095c04b8abb153e1864118861b156e0c6c55f801703ea19ac54687670cde22d440988a303b62af4b178791156204bc55940178016004c12f80c9001e095c55b86a10166017404480a309c216a4b7d84071ede29ec00b801d01ea1234b9586950dc61c5c45a882d0ad9028e0058013001e38cc1a28e88812f085c7174081847e2ad2013c25f050208d4b2e83f48017002c478805d004e39c2005c08102460224aeb800a811301740c8407588da038a02bc24725de005422c83c929c654bcac5972f10c2000402b88910552513491a85670ac249b4238933e804f0054013805d1ccd009e013805d0175009e0138481004e022404b808108b201741e481ff0482391403a8e62812f009c044800f0bfe02cc037805d1cd90226044805d0289022601384810112009c04b825f0365025e044845900ba0f244bc80971a5e34c473f816d1c99025e22c846f10ba391422c83c90949022606c8027804e003c02e973500ba02247174027812e003c02e80271c82116c02e800f01fa0d4a04bc02700ba003c27c4075842a17c4051402780ba38bc01380750e6e00f4a718aad2bed01d6005805d00ea0c4c718407580ea002a013c05d011238e4098808900ba0f2471c94e310ba11640134089868e002a03ac25f007a0224afb406f8896024423484cd067217d40828e7904b648e4047405dabe60172005c06f0102048c02e801300ea025c0c980ad001638b2056c737045602b40078e9b10ba14eca718ea4815b14cc72c409780de19f403ac06f0102048c02e8013012e064c03a87370456003c74d8db110ba538c72e85511d5d025e02e806f0026048c04b853f018d025e007809709b24c5c0b0853f015a3a7a04bc00f0a7e395c71c8e4d01b63a7a037c081024600c4040812300ba004c0378097032636dc06b8e3912f204c206bc97904560eb408d80af0b52027c076885d10765c74988406f80260174091808101ae01bc04bc00f032501be04b81291c8a39040378e3e812f1cdca67822b012e3914076885d10b620ec74d9171068604fc71d40eda9c63a9429c8eae81af048c02e801301ae003c0a140d780ba004c72280ed1c72116c72084c301ad03b673992bb029e39aa046d49f2335020602e808d0101002e29d8e3a80130c240b184510f8e52bc0058009026a083a072c0e50671036eac9816305e21ee206cd5990245031e71c90c71d390236091805d0026054c04681ff0326116c717803d08965c1ca6b408d82a6048c53280c702460174009808d1c8e40e40a58457098a003c74185f103061f3c12593ea811b031c091805d002603647158e3b0612115c262816f011a39040078e3f043a17ac0c187dd100256bc09e408d898a115c2f8824b03061f3c3ee808c81b34aa406c8e711cda39140078457098a04cc73940d9829a3912063c153099a04b4063817701da0c5406c80db24e60fec2928523086a0a6a096c05d1cc5038636195f4818f054c091805d002605c40b285ff01c2031c22692c929f602841099277006e11f43818e7310820f62070c01302460594954815300ba05c407092a9043a38ac18481670bd604b44af8d632335059e23484cd02ce05ac72086570562152c721416b88d217ac10e8e2b0612092c2a5820d1c861fe41dc960d0cc222048e693dd196d059e2668e2b0612152c721960d0cc22f6a0b2c15302462994091805d002605940948e3e82cb003c71795ab1ce5054e02e819082972b0c71841438a7e38e49548e9c82670c2410d85f1066104c62968e3a825b02bc71e412380ba398207ec03d0e5611bc5568f7080bb017400940f988da) (ReplayFast.packedGroup 6 0x5160018fce8287000c7cf413f80063e3209ec0031f4104d60018f628267000c7ce413180063e6a097c0031f4904b60018e4a8247000c7cb411f80063dd208bc003216504560018e948213000c89641058006400207ec003226d03d60018e0e81db000c88640e580063a32071c00320a503860018f1a81bf000c88540dd8006429206dc003222903660018e9081a7000c74c40cf80063952063c0031ced03160019044816b000c83140b38006408a053c00320d502960019060812f000c834408d80063672041c0031b4101ce0018f1080cb000c77c405780063552025c003014d00de01d93450f8e20ec9b78354802b000c8308003002a3ef2011c0031f790056005812700064af422694b11b2a084c00389472045002e0018ee4800f39a4001c54d0046002c001845b000e0fcc7da40078006008c005803d1ef2139c003800f1f8e084c01e94f30aba40141a5400b81da000e01180570006002c02585a9015e001c001800b00960ecc061801508b6003c827904303ce00dc08b40578046001c00780570992001caa5885d254a116c039803d289a0aa4aba847d0aba084cad384cb00c901ce001825d000d015e011805700e60234041853f0549020e001800b0096030c003865f0772020c56b408d816a01ce06c845b007a000c005804b000e53cca71944d1ef2157442e847d04263a6c08f80658006002c02580c3023a0194082405780ae002c0678072810700f422d800729e63de4a2692bb0aba0cdc276942b206d015e001800b0096008c2668057018a001c22580030016012c0618015012a103cb0480e115be071436890e680af000c005970f0095008e01182df0016001c001804b0c560aaa011c02300ae139c01180570016017c2348077000e17fc059844b099a3b2404880e480af033c0054023800e000c0058209009618ac04b96c2800f1534003800b00ae097c01140578a9a015c04681290a7e020a046c007001600347ea4083800e41c4003800b1f8a4af47764057800e000c8264029abd2122427b4007800e0f4c00380290106002c22d96dd024e005434e80568107038c014c007025203642a680290016017c234807701da12a40054029802a408400381290119001e014853b000d015eb779020800f002c052800d01060824a7e8fc70016029400680c701be001a014c029014a020c00580d301b653f48138dad1b56015c83d40db805206f2052c0fd0106002c05f853f237a0372046c00309dd020e01480f501fa049c04680830a7602940af80da814b115c005800d2a9211bc000885b22e2061a046c12701064bbc11f902681070294041808d0a5a14ec7df40a5801602fc05291492071029600580bf237a02948364083824e1594005803f22f602fc00183c501060414535811d03d20a0c0d282870b32336c1888bff0642331a082c0031b4e002a07ec53300523ba207ac02901b314cc069c003209102d6001853f0a6643d2046d5c3001500a6478808d016a036429f85a9001600a41f8805f08d2102c069840081b3023406c80b501ea057c09340f58a9a036e005800d1f7d031e005800d01d9023600580c7017e00fc04681e7016a036c1eb80dd801602fc01f81e70359036e06380db04be002c01f917b061a106a06dc00b018e00fc05f808d03ce02d40d6408d81b2023406340a5801602fc01f80a50e1e084c09380dd110a20f4176408d801602fc01f80a50426116c09385eb0119035e234805f00ee02fc01f869901ad036605a853f0006411a06bc11d2c72104a069c58b04965cba063c0b52d85006634c8041003102d606980c7016a03d4226809106c6002c1778213002a178c22d808d11e2002c02dc05b2041031e00595c3016b002c06980c701ae05a4a7e80b481a7031c06c80db01a603f4226800b01221334816819b08d20ce42f1845b0432041420595cf0b2a17f41b284fc820b2bcca5040fd800615347f640d380160bbc10980d281eb23c407140ed80063ee2071c003203d037e6b98d6f00ad036e06c8eef01ae3b7469f8d3b00ad036600595c3018e104205acec908b63bac23782a910b600048b880b5295e11ca06bc0031dc1034e12585e529c60994a7740cf8006031402540c78016000c0258097018b017c23480770951025e005800300964af400a8d510951008e0068fc4800f002c0068fb4800715340058007001a0824001800b08d648c42ce94fd0812001c006800f00860cfc14484490195006606183ad233a04740bd80232c71001e29f80070006003c005801929fa02b48384019802a000c003800f20b5001e00c800b0006016c00340698cb20eb41029699083e1ca42c4405ba9fa049a00cc01908b6002c001800700be11ac91893ab2882016c2a385ef074e3d2202dc0070016000c23592312882017c00785a9015a006422d800b0bde0e9c7b2400780320054001800f1aba016c22d954b1ee201a442e800722f251a427491d480b7006400a845b0016552c0d6885d1e12135a00cc53f0031008e01181148033002c04b805b00323b9a04bc09727fa002a04bc019012e002c06193a900165bac00c8003001e005478e8f21061a3c1205dc65907721d4c27840198006003c005801929fa02b200cc00b002a570c77140038176066c00a80bb0006002c00683ce8007006405d800b000603140e083ce818b000c39b80d28033)))) (q (q (ReplayFast.packedGroup 6 0x1fec123945f039902660338009006e033495b80648117022c01c804d001200dc04f8145029a2abc1b4819127a60412045c009006e119c04580990289022e00484670222080c0ca82470305002605b80090116027e0888467013d022e057808b000e02dc09380b9033e4fcc0df40b9816e002410f80a52c021f043d3821f0bca27741259296815f022c0938007016e02bc94380c48117022c05c80b70012031477980a48173022c05e80c5016e0024233824b2b5645440e982130e6e3a6c3e380b902c2058c9218134811702f4078811b000e111c02f940f0aee04fc1429441036e0b54045413f816e00240528bd50269046e078943f000d03c699d80e2817b02dc09480c5016e002405e85a90c5a001ca1f840900be035c2c18285033e17940529321026902f62d480bd01c5035e21384371ed1002600480b7816e566400540bf806e008a05bc0b7017e00dc06b819102b6362c07840d7816e02fc08d80d71b16031208dc5e5016e02fc01b8467003605341e480f3a66620e48b8881f097e130c7a49455262d02de01b80b70322150c078c00102e502de00580bf009a119c54081d301ae092c4689187016d035e00080a4817f001c01b800b017e46f40528543004502f60f4819e807f4bf4ad587c7203a1cdc0784009812a002201bc0bd0316025400d804b01ae02f424080f3048e097c0e9803f12f200da079c0d7017a4fdc05940d7833e062c05e80950036035c23383c90bca00fc9998839103e130c4bc8134807f00fc00340d781ae062c05e8095003600fc28180f302be056c9a287c70f9a45e46a388912d56086408d40f3831602f401f850301e6149c1098007268a1f1c3e691791a8e22440cf811b848e179491a86092bfe09b4678882f240d03ce05e818b012a006c07993450f8e45e43fd96ab12f207ba079c18b017a025400d803f03465aac4408979025a130c08d40d781ae02cc01880bc81af02f406b93830319035e0e9818b017a025400d84671316056c4bc8055027d02f60c58008807f1a640c4818b00120f5401f92bd017a00348bd80d7023a03cc20781ed241a4a7434392d5035d0626062818b2dd60022016c00f005905be1738a0680670b34019410384be040a0acc48103fd03c695280f08237119c56440cf868a031a04fc24b03290266123807d842e0ab2027caf92c962bea004c009004500461c1818903490026004800b00220d140594011814a18b400880070072013c0e983ad0132067c11585f125fa1f1c3e692a510762244b799333026a03144bc8049016a046c42880e32df6027c03e80a6813300e44ee404f807205649da809880230474061841f014a119c0e98011026a25e4025c52b0169005638782ff00d90026011800909c20054025804f08ce02cc0628247268a06543e3883b09724c42027c00d03c5012e025800909c2070c00a404b8012012c093856f0189012e0118201000e013c0418494801307f40b78445091e138400a84670012019c01c81e5009631fc9eb973f03ce052a004c16f0402033c004810484030034003416f82de07f69868445091e4f5c0fdd73f016a04d409d80e282df138400a81fb00725cfc247844527ae012405a813502de07f408680e901d61094b17889683f7001c04184a90045078e0af96f5018d070e2d481bf815e0312027c0c30045012eb2e8930801318b40a280cb2326012c0f140018036002c000818b001246f46ca80cd045207fa004c18b056a011416e81d31b2a084c004400180024a1c01f95c3009e06fc0e1831b03fd06fe05981bf0387074c467819e837f0854004410b8636062c0b1814916e627dc5dc400988ce002409a404fab86092c226818b0bfe031405982191b2a08cc18d804f09a60504a16834f24ed013e1e48467037e070c09a948f00de058c44088030ac2159c1ab96a92c4a131a000c10b0316013c00081f503ca10640668a928003042c00084670166091c01f88cf03a60e346ca81ff04260f9c09a40018216013c09380c50166067c2598000809f013c0c582b4809f07ec041804e83f7049c05681f98166464c071410b919a570c233804505ba074c0ff8135000e042c0cf40098be20022092c04d024907de233804d03ed0496814934481f703ec09240018bca257c8cd8001049a22020fbd2fb0d3500260a4800883e3134c2a441e9a0ee049a025c3230159006e052801580460054025800b089a52c400d848103a607fc1258007006f119c02680b70f8e1fec05982070269006e226800703d2006c01b41ef840e04f201bc19f006e031200dd08d261a038c00d80b483d31134a5880b280375c1493440038006006a0f3c0030aa900ae001802a83cb000c29441e180060f1a0efc0032dd107760018d2a83b7000c69641d9800635a20eac0031c11074e001903483a3000c6a941cd80063cb20e5c0031c1907160018e0a8387000c6cd41bf8006367a0dec0031c6d06ce0018eba835b000c79841a78006387a0d1c0031d2d067e0019066833b000c888419b800644ba0c9c003227506460019002831f000c85a418d8006425a0c3c003216d060e00190ae82ef000c6e8417580063c9a0b9c003224d05c6001912482db000c895416b8006448a0b4c0031e51059e001913282cb000c749415f80063a120adc00321dd055e00190ea82a7000c879414d80063f920a5c0032161) (q (ReplayFast.packedGroup 6 0x2d4b9f80030186010c48e848f038204747f0804101d203ac1d6925d00f20b4c01780108083000c061825f0b024c4c24781c1023a3f8415b82590aba5a4c8be81c72d9606941c483810c8a087c143835d0e0618344408845261e038a01bd73f0365008e11f8022806b14543e34033818a00cc00596f9033d00ce0018201001604a4062402980724c0c0eb80b0803f2114b15957d087a007a011c26b100a200c40387fb22e21ed441a953a800b11ac02f840926f60ffc051826703d5000e0118005001e000c0024025a42e1912004c465098a1f44a614003806e002412f8033019a46f4014891d2626000c20b82350502171c55540038066002412f80cd237a00a4b9f80250092123c986800315a201bc1c98035039a04f40b1823f042e547201ac25f0256016457c8ae7044a1b4425d90c30229000e8de825f00050096004853702ca066c01281688053002412f8033019a46f40208035005201cc0294029806a0104004825f006603348de802900a7153c0374029899a11b4248825f019a0b4441b8753093e12740bf82c9070a00a403e864c806b0104004825f006603348de924302c200d403b8ddb00a655b407080e500c211da01ad24302c25214020800904be00cc06691bd006a01de0378077039a068c10b847680ef0e4c9bf406f8326034c01281ac806b490c266846d247200d4916841914d2065c0cc8a57238a2b4a020c00904be00cc06691bd0a6e153c0cd83db005a059a019c033211a0102028c19301b60dc40d64041a50e50fc989848f123a07c402091bd2d2601fc13380eb2c5e2e8a020c0090a6e05a40cd813301da0894054403380661134020805100de153c053406f899a0aea028c009028211740c080510a9e059c63a80da80a3097c3b3802d0206103c5bd819900a2065c58f4051820230ac07f84ab2c221e446144041806611346ca80910012097cb1e846b00be01dc02084cd05fa0d8c24485f9284e5a940288232808300240cf94fd0a6e055c4a18108806700cc020806f001201cc2a7812f01b6054cb6081ac80e7097c0658ddb000720dcab681d313ee000c551404180de00cc004804101aa02042a7807301d211f46ed807a80e7035403980a6810307340ad93db033901ee0a99543035901ce09080411bb655b427d80ef0e4e476a037c0330012067c12f80cb00de11b402f807729fa153c03982d1093e0202037c46d00be01dc020806f00f60212039c0730359020612f82d1106e12740bf82c9070a00a4138807d87f20202014c4cd08da110421685fb005101ee266809301aa490ca2880e7072e05f468d407382a63adc07e406f82420464236805f00ee53f4266804101260354a2883a728a60b6c0e4859f143e06d40478270806701cc019819b18ea0672019c00904be032c019845d0a6e05a409980ed044a051c90e40338082097c921967714462a94a1c83810232041c019806f0ba60b1a039c00929fa14dc1ed819a80df490cb3b8a23154a0e0416a81f30065016e1b880de80b3097c09581e115f100961128476801302cc0028037004a0abc0048443006e002401295c3000e14f405a4035812611b401a4025806e00242268b9f008a0b74ab080c503fe074c0228091091e4c4c8e4818108ba46ac012958f2e9a47342ab80fb05ee04d40a48b7916ee0c745ba402583a603acb16802500b20524088812c80b32ca459084ad1645013e38386d1009d00fe21685fb0bf253441f540098012002a01ec5fb02b900d617e84d301261224a6b401f8bf249d424b85168037181403d400980120f5400d8137031d006e00f8009007a000400d8129030e047c0a394192806016a00fc009007a000400d8129030e007c06e821f2b6e026c0d08182803f53f49ff811680370024094801a8013067c01f8009018a007c0528e13015a087c01a809d028e04d201ac7b922e204d4b9b80e2803f0554961800500821ee48b6801f006a04d413180e2806b035c02f92310b3a5104b9c842f006a03447408134803f45c406a801f0bd6016405a963701c5007e06b801e807f00240629287006d006e0638111243d00260038039280a1ecc9529711033d001604b8001817e00fc004862d000a120400d854304ae00040c1824703a604c41c6810a803700fc0028159006d0016002801b2dea002a01fc03f006e1384000c095000100de2a180a4800b01bc00280c5012a022c0528531006e4fcc004862d024e02d404481f8806f00dc5424005803601bc002834500e50016004803701960014316807d27e60c8c078812680fb033c0de406f818a00fc00d8449001200dc4ba806f14c207e4093406f889254b42ae819f08ce01ba01fc01b001200dc06582470c5a095c14096f0803700240594005813e001401f80951152006a01fc09f001200dc03e8099000a3b2c055803f1fa102ae4548004813f07dc00240998132027c03ec00508ce091ca05807d0035027e04c80050792002401b84671faa179404f809501e6006a04fc005006e02640048fd5007627747654099800a013434d87b3254a00ec2338111149a058c0b0853d024a002404c80370012019c00281251b16033492d4099801648fc055827e811713840004005806e008c04580c5000a019c01b8a85001500160338009006e033404c93450f8e1f243fd87b5280a001404f91b30426462204fd3450f8e) (ReplayFast.packedGroup 5 0x7c11293030f82221c3d3801d029e29c42f592712d0e06c4386805c803b089400e401f8a8240ba00ec4e5025d006e32a8753004a4d0a00ac003001a00d406c802103ba076c2cb83b500ea00aa008c003001600340028033037a0194026908d02ea0044070846112f206140d9401180660014009908d02ea074402b83b50b2e01d42a081ac8017004c00280330022002c013801d00521ee400e804d04be006c00185810cae11b400f803d002a006426181d8805300e4b798134803f00e409196f30f7a1efc3da919900da150417f827b01b50076846803904be006c00185810cae11b40ea80df007a54ac00cc049003e58ac2be803e802b11841e5881f0bc658aa009c0050026019c00c80c9001600e400e80150052045c0b880fd044a1c1c5774029825600a40c1804f205d005601c804d000636f4017811702e2050c981814f0f721ef43df91710f6a466400a81d3076206bc0d58a67021a0584035402f8072013400180290306047cb7987bd0f7e1ed48cc806d002a043421081d2803300740058019014a1504053402792f2000a00cc013000a000c6de801d040a1c0c09a80a5043e5c4486187bf23320bfa009c003002600640068035037a00861b880e48033004c0028003003a009c00c80e501b225e409684c3004200ae2a080d2804311841e58659296e5e1a00cc00500060084017801903a600ac01b854101b606ec0974037826205b438482270bd60c246b54019800600dc07a8018806f000c01b80190cf21a0c36481d9034e1ce40a787070da2303a01bc1d5003100be00189790009009e00e8013000a000c0de80e102ea11844bc81b300ae015400c81d28043030c05d806904710076002908d0065004e00280330006004c00e800d0192423406c89792eaa07d40f28a5e803b000c01993ab000d004e0de93ab001900160cf80050042004c01785a9004e007400080ed0296072c0e28461044a4c0c86182ad0f821ee4089810f048a090c4438845103a140443e80f6806b0034063401d800600340b2401380420014019800308d600340178013080e06e41cf83fd0d264cf42ae8035029605940b5822526061f044439365003a059a01ac1b90d26004c001800d08ca02cc1128007055a08f40b786551a8500be0018005001a0084013814b021200a40b2402788ca0014010820b01650086002800302d2019400681bd009a00840e78174804307440b48033004e0084070813b006d009e0028003001a03240de802700c900460018087000d001605a852b014a002c001825f0b0200cc002802103f5001600280112e7e00ca008c135016a00d4abd40058066001c00180c3000a))) (q (ReplayFast.packedGroup 4 0x5e40bd80e301f20e62009c08d088500460188014801b130c0a896d4800f000c003825f0401001e0028003006a030495b8003000a00d42c08009006202840e98979001a16a40528007026a06ec0ef400d83a6029438780c5026a2bcc24184c302a20cd2004c0b500220024006804d0035004600880b2801302d40048011000a123c989891d008e31cc119956d23f614d41ca4011800a00242248018801300340028013002200b400b80c5000a00740088d95042602d41e480b3001204d200ec013000a00440168d43000a04e40014017816a013400b801b839e029200bc1830a5e40ba008c00314ca0042009c01b001a019c00280030026019c00ac4190029004e20c83c50062074c05280130e1e2f94679873f0772335419083331972005c657401b801a019c20c8005002a113400cd4b1000500561e281f503ca314c009caf301890036006801180960292006c005001a000a004c5eb047e0022006d2bd000d002e10c8022800b067c00280330006004c005800d0192004484680150072006c013801d0032007c2a08050803f4c0c3dc88450caa5e1c091814f14e50066001846d0b0205dc08f80dd003e5bcc32a87b9007a006200ec05b0305006e0088033000a004c0058003001a032484680150b520f541f684070b2e018c4bc801b014a) (q (ReplayFast.packedGroup 2 0x2c09a84c30025002eb2e800a802701347a9808d08c201c407140118006262c059400d8022074c00180050012001c0098979014a0314387800d02690046062800700ce000c0028009002602940228db908da00ec9998011010620e442187b70a824c6c053810d0ea60ec432a93272d3206a4bac87290dae) (ReplayFast.packedGroup 0 0x2025c007819f000a00240068007000642340088979014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34813 : (runProg 6 (evenMask 217) (s34813,get4 s34813 0) p34813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h48 h56 h71 h74 h78 h82 h85 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s34813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R Z7464 u104 104),(R u1 Z3 1)⟩,⟨(R u21 Z1046 21),Z4552,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1814,(R Z5180 u78 78),Z1814,Z1814⟩,⟨Z2758,Z6577,Z2758,Z2758⟩⟩,⟨⟨Z186,Z3810,(R (R Z7562 u18 18) u82 82),Z186⟩,⟨Z1237,(R Z4776 u8 8),Z1237,Z1237⟩,⟨Z2122,(R (R Z5469 u36 36) u56 56),Z2122,Z2122⟩,⟨(R u121 Z2934 121),Z6836,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4044 u8 8),Z7762,(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),(R Z4905 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5792 u56 56),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3155,Z6981,Z3155,Z3155⟩⟩,⟨⟨(R Z772 u71 71),(R Z4300 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1591 91),(R Z5067 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2589 u82 82),(R (R Z6354 u18 18) u82 82),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3292,Z7344,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3578,(R (R Z7503 u18 18) u82 82),(R u65 Z24 65)⟩,⟨Z1109,(R Z4636 u56 56),Z1109,Z1109⟩,⟨(R u37 Z1883 37),Z5245,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2800,Z6656,Z2800,Z2800⟩⟩,⟨⟨Z285,Z3859,Z7650,Z285⟩,⟨Z1253,(R Z4801 u8 8),Z1253,Z1253⟩,⟨(R Z2217 u108 108),Z5579,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2951 57),Z6873,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4098,Z7795,(R u74 Z605 74)⟩,⟨Z1503,Z4928,Z1503,Z1503⟩,⟨(R Z2430 u112 112),Z5954,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3193,Z7006,Z3193,Z3193⟩⟩,⟨⟨Z811,Z4358,Z811,Z811⟩,⟨Z1635,(R Z5090 u78 78),Z1635,Z1635⟩,⟨Z2641,(R (R (R Z6372 u18 18) u82 82) u104 104),Z2641,Z2641⟩,⟨Z3319,(R Z7374 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3639,(R (R Z7521 u18 18) u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1152 21),Z4708,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1903 101),Z5322,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,Z6729,Z2850,Z2850⟩⟩,⟨⟨Z393,Z3883,Z7676,Z393⟩,⟨(R u91 Z1379 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z5677,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6928,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z666 u78 78),(R (R Z4150 u36 36) u78 78),Z7834,(R Z666 u78 78)⟩,⟨Z1520,Z4983,Z1520,Z1520⟩,⟨(R u48 (R u44 Z2447 44) 48),(R (R Z6048 u18 18) u82 82),(R u48 (R u44 Z2447 44) 48),(R u48 (R u44 Z2447 44) 48)⟩,⟨Z3209,Z7030,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z964 91),Z4420,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1656,(R (R Z5111 u56 56) u78 78),Z1656,Z1656⟩,⟨Z2681,(R (R Z6396 u18 18) u82 82),Z2681,Z2681⟩,⟨Z3378,(R (R Z7406 u18 18) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,(R (R (R Z7540 u18 18) u82 82) u104 104),(R u65 Z129 65)⟩,⟨Z1202,(R (R Z4753 u8 8) u78 78),Z1202,Z1202⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5406,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2903,(R (R Z6794 u18 18) u82 82),Z2903,Z2903⟩⟩,⟨⟨(R u74 Z499 74),(R Z4002 u8 8),Z7737,(R u74 Z499 74)⟩,⟨(R u27 Z1396 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,(R Z5749 u56 56),Z2329,Z2329⟩,⟨(R Z3103 u108 108),(R (R Z6949 u18 18) u82 82),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z724,Z4222,Z724,Z724⟩,⟨(R Z1552 u78 78),Z5033,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2547,Z6251,Z2547,Z2547⟩,⟨Z3260,(R (R Z7311 u18 18) u82 82),Z3260,Z3260⟩⟩,⟨⟨Z1014,Z4504,Z1014,Z1014⟩,⟨Z1755,(R (R Z5144 u56 56) u78 78),Z1755,Z1755⟩,⟨Z2699,Z6496,Z2699,Z2699⟩,⟨Z3452,Z7441,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3548,Z7474,(R u1 Z9 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4568 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1848,(R (R Z5187 u56 56) u78 78),Z1848,Z1848⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6608 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z190,Z3817,(R (R Z7566 u18 18) u82 82),Z190⟩,⟨Z1241,(R Z4783 u8 8),Z1241,Z1241⟩,⟨(R u74 Z2150 74),(R Z5495 u56 56),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2939 121),Z6846,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4054,Z7768,(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),(R Z4909 u78 78),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u48 Z2390 48),(R Z5853 u56 56),(R u48 Z2390 48),(R u48 Z2390 48)⟩,⟨Z3173,Z6987,Z3173,Z3173⟩⟩,⟨⟨(R Z776 u71 71),Z4312,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1598 91),(R Z5074 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2593 u82 82),(R (R Z6358 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3299,Z7351,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z7508 u18 18) u82 82),(R u65 Z28 65)⟩,⟨Z1135,Z4676,Z1135,Z1135⟩,⟨(R u101 Z1890 101),Z5259,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,Z6700,Z2804,Z2804⟩⟩,⟨⟨Z296,Z3864,Z7655,Z296⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4807 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,(R Z5588 u36 36),Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z6880,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z619,Z4112,(R Z7806 u104 104),Z619⟩,⟨Z1507,Z4934,Z1507,Z1507⟩,⟨Z2434,Z5984,Z2434,Z2434⟩,⟨Z3197,(R Z7011 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),Z4368,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1642,(R Z5096 u78 78),Z1642,Z1642⟩,⟨Z2647,(R (R Z6380 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3327,Z7384,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3645,(R (R Z7526 u18 18) u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4716 u56 56),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u101 Z1938 101),Z5347,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2856,Z6770,Z2856,Z2856⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3927,Z7686,(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1383 91),(R Z4840 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2296 37),Z5695,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6932 u18 18) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z674,(R Z4158 u78 78),Z7839,Z674⟩,⟨Z1530,(R Z4992 u36 36),Z1530,Z1530⟩,⟨(R u48 Z2451 48),Z6060,(R u48 Z2451 48),(R u48 Z2451 48)⟩,⟨Z3232,(R (R Z7293 u18 18) u82 82),Z3232,Z3232⟩⟩,⟨⟨(R u91 Z973 91),(R Z4456 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5116 u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2686,Z6456,Z2686,Z2686⟩,⟨Z3385,(R (R Z7410 u18 18) u82 82),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z155,Z3742,(R (R (R Z7544 u18 18) u82 82) u104 104),Z155⟩,⟨(R Z1223 u56 56),(R (R (R Z4758 u8 8) u36 36) u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1995 101),Z5411,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2909 u104 104),(R (R (R Z6798 u18 18) u82 82) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R (R Z4012 u8 8) u36 36),(R Z7742 u104 104),(R (R u74 Z507 74) u78 78)⟩,⟨(R u27 Z1400 27),(R Z4874 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2339,(R Z5765 u36 36),Z2339,Z2339⟩,⟨(R u57 Z3112 57),(R (R Z6954 u18 18) u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u7 Z733 7),Z4252,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u27 Z1559 27),Z5045,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2562,(R Z6264 u104 104),Z2562,Z2562⟩,⟨Z3265,(R (R Z7316 u18 18) u82 82),Z3265,Z3265⟩⟩,⟨⟨Z1032,Z4520,Z1032,Z1032⟩,⟨Z1762,(R (R Z5154 u36 36) u78 78),Z1762,Z1762⟩,⟨(R u37 Z2708 37),Z6513,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3462,Z7449,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,Z7478,(R u1 Z16 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4580 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5191 u78 78),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2783,(R Z6618 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3824,Z7640,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1245,(R Z4788 u8 8),Z1245,Z1245⟩,⟨(R u74 Z2162 74),Z5523,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2943 121),(R Z6857 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4064,(R Z7773 u104 104),(R u44 Z583 44)⟩,⟨(R Z1494 u85 85),(R Z4916 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2420,(R Z5857 u56 56),Z2420,Z2420⟩,⟨Z3180,(R Z6993 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u48 Z784 48),Z4326,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨Z1622,(R Z5079 u78 78),Z1622,Z1622⟩,⟨Z2618,(R (R Z6363 u18 18) u82 82),Z2618,Z2618⟩,⟨Z3308,Z7358,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R (R Z7512 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4684,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1894 101),Z5282,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2827 u56 56),Z6720,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u7 Z320 7),Z3874,(R Z7662 u104 104),(R u7 Z320 7)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4813 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u48 (R u44 Z2229 44) 48),(R Z5616 u36 36),(R u48 (R u44 Z2229 44) 48),(R u48 (R u44 Z2229 44) 48)⟩,⟨(R u121 Z2976 121),Z6917,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z628,(R Z4130 u78 78),(R Z7810 u104 104),Z628⟩,⟨Z1511,Z4947,Z1511,Z1511⟩,⟨(R u48 Z2439 48),Z6007,(R u48 Z2439 48),(R u48 Z2439 48)⟩,⟨Z3201,(R Z7015 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4382 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1648,(R Z5100 u78 78),Z1648,Z1648⟩,⟨Z2662,(R (R Z6386 u18 18) u82 82),Z2662,Z2662⟩,⟨Z3351,Z7394,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R (R Z7530 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z1183,Z4726,Z1183,Z1183⟩,⟨(R Z1957 u104 104),Z5361,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2887,(R (R Z6779 u18 18) u82 82),Z2887,Z2887⟩⟩,⟨⟨Z406,(R Z3982 u8 8),Z7694,Z406⟩,⟨(R u91 Z1388 91),(R Z4847 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R Z5702 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u44 Z3069 44),(R Z6938 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z681,(R (R Z4176 u56 56) u78 78),Z7847,Z681⟩,⟨Z1537,Z4999,Z1537,Z1537⟩,⟨(R u48 Z2455 48),Z6068,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3240,(R Z7299 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z982 91),Z4468,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5124 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2691,(R Z6464 u104 104),Z2691,Z2691⟩,⟨Z3433,Z7428,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z172,Z3776,(R (R Z7554 u18 18) u82 82),Z172⟩,⟨Z1228,(R (R Z4763 u8 8) u78 78),Z1228,Z1228⟩,⟨(R u57 Z2070 57),(R Z5427 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2916 57),(R (R Z6803 u18 18) u82 82),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R Z4026 u8 8),(R Z7746 u104 104),(R (R u74 Z511 74) u78 78)⟩,⟨(R u27 Z1404 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,(R Z5776 u36 36),Z2348,Z2348⟩,⟨(R u121 Z3136 121),(R (R Z6958 u18 18) u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z747,Z4272,Z747,Z747⟩,⟨(R u27 Z1570 27),Z5054,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2567 u18 18),(R (R Z6294 u18 18) u82 82),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3271,Z7332,Z3271,Z3271⟩⟩,⟨⟨(R Z1036 u82 82),Z4536,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1787 u36 36),(R Z5164 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6556,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3509,(R Z7453 u104 104),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7487,(R u65 Z20 65)⟩,⟨(R u21 Z1099 21),Z4598,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5235,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2792,(R Z6625 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3839,Z7646,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1249,(R (R Z4795 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u44 Z2172 44),(R (R Z5547 u36 36) u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2947 57),(R Z6862 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4084 u36 36),Z7784,(R u74 Z593 74)⟩,⟨(R Z1499 u85 85),Z4923,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2426,Z5866,Z2426,Z2426⟩,⟨Z3184,Z7000,Z3184,Z3184⟩⟩,⟨⟨(R u48 Z793 48),Z4348,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨Z1629,(R Z5085 u78 78),Z1629,Z1629⟩,⟨Z2627,(R (R Z6368 u18 18) u82 82),Z2627,Z2627⟩,⟨(R Z3314 u112 112),Z7368,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R (R Z7517 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4692,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1898 101),Z5304,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2837,Z6725,Z2837,Z2837⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3879,(R Z7666 u104 104),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u74 Z1352 74),(R Z4821 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 (R u44 Z2236 44) 48),(R Z5666 u36 36),(R u48 (R u44 Z2236 44) 48),(R u48 (R u44 Z2236 44) 48)⟩,⟨(R u121 Z2980 121),Z6923,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4138 u78 78),(R Z7815 u104 104),(R Z642 u5 5)⟩,⟨Z1515,Z4963,Z1515,Z1515⟩,⟨(R u48 Z2443 48),Z6040,(R u48 Z2443 48),(R u48 Z2443 48)⟩,⟨Z3205,Z7025,Z3205,Z3205⟩⟩,⟨⟨Z936,(R Z4408 u56 56),Z936,Z936⟩,⟨Z1652,(R Z5104 u78 78),Z1652,Z1652⟩,⟨Z2677,(R (R Z6390 u18 18) u82 82),Z2677,Z2677⟩,⟨Z3372,(R (R Z7401 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R (R Z7535 u18 18) u82 82),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4743 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1961 37),(R Z5379 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2894,Z6788,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z443 65),(R Z3992 u8 8),Z7720,(R u65 Z443 65)⟩,⟨(R u91 Z1392 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),Z5730,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3099 u108 108),Z6944,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z691,(R Z4186 u78 78),Z691,Z691⟩,⟨(R Z1547 u78 78),(R Z5018 u36 36),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2529 121),Z6080,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3251,Z7305,Z3251,Z3251⟩⟩,⟨⟨Z1009,Z4480,Z1009,Z1009⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5132 u78 78),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2695,Z6490,Z2695,Z2695⟩,⟨Z3446,Z7433,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z177,Z3784,(R (R Z7558 u18 18) u82 82),Z177⟩,⟨Z1233,(R (R Z4767 u8 8) u78 78),Z1233,Z1233⟩,⟨(R u121 Z2106 121),Z5443,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),Z6823,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4036 u8 8) u56 56),Z7756,(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2377 u78 78) u112 112),(R Z5782 u36 36),(R (R Z2377 u78 78) u112 112),(R (R Z2377 u78 78) u112 112)⟩,⟨(R u121 Z3143 121),(R Z6974 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z757,Z4290,Z757,Z757⟩,⟨(R u91 Z1584 91),(R Z5062 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2578,Z6325,Z2578,Z2578⟩,⟨(R u48 Z3280 48),Z7338,(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩,⟨⟨Z1040,Z4544,Z1040,Z1040⟩,⟨Z1799,(R Z5170 u78 78),Z1799,Z1799⟩,⟨(R u101 Z2738 101),Z6566,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3517,Z7459,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R Z7465 u104 104),(R u1 Z5 1)⟩,⟨(R u21 Z1051 21),(R Z4556 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1815,(R Z5181 u78 78),Z1815,Z1815⟩,⟨Z2760,Z6579,Z2760,Z2760⟩⟩,⟨⟨Z187,Z3811,(R (R Z7563 u18 18) u82 82),Z187⟩,⟨Z1238,(R (R Z4780 u8 8) u56 56),Z1238,Z1238⟩,⟨(R u44 Z2128 44),Z5478,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2935 121),Z6837,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4046 u8 8),Z7763,(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),(R Z4906 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z5793,Z2382,Z2382⟩,⟨Z3158,Z6982,Z3158,Z3158⟩⟩,⟨⟨Z773,Z4302,Z773,Z773⟩,⟨(R u91 Z1592 91),(R Z5070 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2590 u82 82),(R (R Z6355 u18 18) u82 82),(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3294,Z7347,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,(R (R (R Z7504 u18 18) u82 82) u104 104),(R u65 Z25 65)⟩,⟨Z1110,Z4638,Z1110,Z1110⟩,⟨(R u37 Z1885 37),Z5249,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,Z6664,Z2801,Z2801⟩⟩,⟨⟨Z289,Z3860,Z7651,Z289⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4802 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2219 u108 108),(R Z5581 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),Z6875,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z608,Z4104,(R Z7803 u104 104),Z608⟩,⟨Z1504,Z4929,Z1504,Z1504⟩,⟨(R Z2431 u112 112),(R (R Z5974 u18 18) u82 82),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3194,Z7007,Z3194,Z3194⟩⟩,⟨⟨Z820,Z4360,Z820,Z820⟩,⟨Z1636,(R Z5091 u78 78),Z1636,Z1636⟩,⟨Z2642,(R (R Z6377 u18 18) u82 82),Z2642,Z2642⟩,⟨Z3321,(R Z7375 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R (R Z7522 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u7 Z1154 7),(R Z4710 u56 56),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z1904 101),(R Z5323 u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2853,Z6730,Z2853,Z2853⟩⟩,⟨⟨Z396,Z3886,Z7677,Z396⟩,⟨(R u91 Z1380 91),(R Z4832 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z5684,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6929,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z668 u78 78),(R (R Z4152 u36 36) u78 78),Z7835,(R Z668 u78 78)⟩,⟨Z1524,Z4985,Z1524,Z1524⟩,⟨(R u48 (R u44 Z2448 44) 48),Z6053,(R u48 (R u44 Z2448 44) 48),(R u48 (R u44 Z2448 44) 48)⟩,⟨Z3210,Z7033,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z967 91),Z4428,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1657,(R Z5112 u78 78),Z1657,Z1657⟩,⟨Z2682,(R (R Z6398 u18 18) u82 82),Z2682,Z2682⟩,⟨Z3380,(R (R Z7407 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R (R (R Z7541 u18 18) u82 82) u104 104),(R u65 Z130 65)⟩,⟨Z1203,(R (R Z4754 u8 8) u78 78),Z1203,Z1203⟩,⟨(R u37 Z1972 37),(R Z5408 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2906 u104 104),(R (R Z6795 u18 18) u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4006 u8 8),Z7738,(R u74 Z500 74)⟩,⟨(R u27 Z1397 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u48 Z2330 48),Z5750,(R u48 Z2330 48),(R u48 Z2330 48)⟩,⟨Z3105,(R (R Z6950 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z726 7),(R Z4240 u56 56),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1553,Z5034,Z1553,Z1553⟩,⟨Z2552,Z6254,Z2552,Z2552⟩,⟨Z3262,(R (R (R Z7312 u18 18) u82 82) u104 104),Z3262,Z3262⟩⟩,⟨⟨Z1021,Z4506,Z1021,Z1021⟩,⟨Z1759,(R (R Z5148 u36 36) u78 78),Z1759,Z1759⟩,⟨Z2700,Z6509,Z2700,Z2700⟩,⟨Z3456,Z7442,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,Z7475,(R u1 Z10 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4572 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1854,(R (R Z5188 u56 56) u78 78),Z1854,Z1854⟩,⟨(R Z2778 u38 38),(R Z6609 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z191,Z3818,Z7633,Z191⟩,⟨Z1242,(R Z4784 u8 8),Z1242,Z1242⟩,⟨(R u74 Z2152 74),Z5496,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2940 121),Z6847,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,Z4055,(R Z7770 u104 104),Z560⟩,⟨Z1470,(R Z4912 u78 78),Z1470,Z1470⟩,⟨(R u48 Z2392 48),Z5854,(R u48 Z2392 48),(R u48 Z2392 48)⟩,⟨Z3174,Z6988,Z3174,Z3174⟩⟩,⟨⟨Z777,Z4314,Z777,Z777⟩,⟨Z1606,(R Z5075 u78 78),Z1606,Z1606⟩,⟨Z2594,(R (R Z6359 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3301,Z7353,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3603,(R (R Z7509 u18 18) u82 82),(R u65 Z29 65)⟩,⟨Z1136,(R Z4678 u56 56),Z1136,Z1136⟩,⟨(R u101 Z1891 101),(R Z5269 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,Z6715,Z2805,Z2805⟩⟩,⟨⟨(R Z297 u78 78),Z3866,Z7657,(R Z297 u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4809 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u48 (R u44 Z2224 44) 48),Z5589,(R u48 (R u44 Z2224 44) 48),(R u48 (R u44 Z2224 44) 48)⟩,⟨(R u121 Z2973 121),Z6881,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,(R Z4122 u78 78),(R Z7807 u104 104),Z621⟩,⟨Z1508,Z4935,Z1508,Z1508⟩,⟨(R u48 (R u44 Z2436 44) 48),(R Z5998 u104 104),(R u48 (R u44 Z2436 44) 48),(R u48 (R u44 Z2436 44) 48)⟩,⟨Z3198,(R Z7012 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z827 u78 78) u112 112),Z4374,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1644,(R Z5097 u78 78),Z1644,Z1644⟩,⟨Z2649,(R (R Z6381 u18 18) u82 82),Z2649,Z2649⟩,⟨Z3337,Z7385,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R (R Z7527 u18 18) u82 82),Z88⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4720 u56 56),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u101 Z1939 101),Z5349,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2857,(R Z6771 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z3976 u8 8),Z7688,(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1384 91),(R Z4843 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2299,Z5696,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6934,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z675,(R Z4160 u78 78),Z7840,Z675⟩,⟨Z1531,Z4994,Z1531,Z1531⟩,⟨(R u48 (R u44 Z2452 44) 48),Z6062,(R u48 (R u44 Z2452 44) 48),(R u48 (R u44 Z2452 44) 48)⟩,⟨Z3233,Z7295,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z977 91),Z4458,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5119 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2687,(R Z6461 u104 104),Z2687,Z2687⟩,⟨Z3386,Z7424,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3746,(R (R (R Z7545 u18 18) u82 82) u104 104),(R Z162 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4759 u8 8) u78 78),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1996 101),(R Z5412 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2910 u104 104),(R (R Z6800 u18 18) u82 82),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z4014 u8 8),(R Z7743 u104 104),(R (R u74 Z508 74) u78 78)⟩,⟨(R u27 Z1401 27),(R (R Z4879 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u48 Z2341 48),(R Z5767 u36 36),(R u48 Z2341 48),(R u48 Z2341 48)⟩,⟨(R u57 Z3117 57),(R (R Z6955 u18 18) u82 82),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z737,Z4256,Z737,Z737⟩,⟨(R u27 Z1560 27),Z5048,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2563 u18 18),Z6270,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R u48 Z3267 48),(R (R Z7317 u18 18) u82 82),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩,⟨⟨Z1033,Z4524,Z1033,Z1033⟩,⟨Z1763,(R (R Z5155 u36 36) u78 78),Z1763,Z1763⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6529,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3463,Z7450,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,Z7480,(R u1 Z17 1)⟩,⟨Z1095,(R Z4584 u36 36),Z1095,Z1095⟩,⟨(R Z1867 u104 104),(R Z5192 u78 78),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2784,(R Z6620 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3830,Z7642,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1246,(R (R Z4789 u8 8) u36 36),Z1246,Z1246⟩,⟨(R u74 Z2163 74),Z5526,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2944 121),(R Z6858 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4070,(R Z7774 u104 104),(R u44 Z585 44)⟩,⟨(R Z1495 u85 85),(R Z4918 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2421,Z5860,Z2421,Z2421⟩,⟨Z3181,Z6995,Z3181,Z3181⟩⟩,⟨⟨(R u48 Z787 48),Z4328,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨Z1626,(R Z5082 u78 78),Z1626,Z1626⟩,⟨Z2621,(R (R Z6364 u18 18) u82 82),Z2621,Z2621⟩,⟨(R Z3311 u112 112),Z7359,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,(R (R Z7513 u18 18) u82 82),(R u65 Z33 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4686,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1895 101),Z5290,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2829 u56 56),Z6721,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3875,(R Z7663 u104 104),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R Z1330 u10 10),(R Z4815 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 (R u44 Z2230 44) 48),Z5644,(R u48 (R u44 Z2230 44) 48),(R u48 (R u44 Z2230 44) 48)⟩,⟨(R u121 Z2977 121),(R (R Z6918 u18 18) u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z634,(R Z4132 u78 78),(R Z7811 u104 104),Z634⟩,⟨Z1512,Z4949,Z1512,Z1512⟩,⟨(R u48 (R u44 Z2440 44) 48),Z6026,(R u48 (R u44 Z2440 44) 48),(R u48 (R u44 Z2440 44) 48)⟩,⟨Z3202,Z7022,Z3202,Z3202⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4384 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1649,(R Z5101 u78 78),Z1649,Z1649⟩,⟨Z2674,(R (R Z6387 u18 18) u82 82),Z2674,Z2674⟩,⟨Z3352,Z7396,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R (R (R Z7531 u18 18) u82 82) u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4728,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z1958,(R Z5376 u36 36),Z1958,Z1958⟩,⟨Z2889,Z6782,Z2889,Z2889⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3986 u8 8),Z7699,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1389 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),Z5705,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3074,Z6940,Z3074,Z3074⟩⟩,⟨⟨Z685,(R Z4178 u78 78),Z7850,Z685⟩,⟨Z1539,Z5000,Z1539,Z1539⟩,⟨(R u57 Z2490 57),(R Z6070 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3245,Z7301,Z3245,Z3245⟩⟩,⟨⟨Z985,Z4472,Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5127 u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2692,Z6472,Z2692,Z2692⟩,⟨Z3437,Z7429,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z174,Z3778,(R (R Z7555 u18 18) u82 82),Z174⟩,⟨Z1229,(R (R (R Z4764 u8 8) u56 56) u78 78),Z1229,Z1229⟩,⟨(R u57 Z2076 57),Z5431,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2923 57),(R (R Z6804 u18 18) u82 82),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z512,(R Z4028 u8 8),(R Z7747 u104 104),Z512⟩,⟨(R u91 Z1421 91),(R Z4891 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2354 u38 38),(R Z5777 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3137 121),Z6971,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z751,(R Z4276 u36 36),Z751,Z751⟩,⟨(R u27 Z1571 27),(R Z5059 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2568,(R (R Z6295 u18 18) u82 82),Z2568,Z2568⟩,⟨(R u48 Z3274 48),Z7333,(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩,⟨⟨(R Z1037 u82 82),(R Z4538 u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1788 u36 36),(R Z5166 u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2729 101),Z6558,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3510,Z7455,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7488,(R u65 Z21 65)⟩,⟨(R u21 Z1103 21),Z4610,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1879 37),Z5241,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,(R Z6626 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3840,Z7647,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1250,(R Z4796 u8 8),Z1250,Z1250⟩,⟨(R u44 Z2175 44),(R Z5550 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2948 57),Z6870,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z596,Z4088,Z7785,Z596⟩,⟨Z1500,Z4924,Z1500,Z1500⟩,⟨Z2427,(R Z5869 u56 56),Z2427,Z2427⟩,⟨Z3187,(R Z7001 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u48 Z796 48),Z4352,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1630,(R Z5086 u78 78),Z1630,Z1630⟩,⟨Z2630,(R (R (R Z6369 u18 18) u82 82) u104 104),Z2630,Z2630⟩,⟨(R Z3315 u112 112),(R Z7371 u104 104),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7518 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R Z1147 u82 82),(R Z4696 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1899 101),Z5305,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2839,Z6726,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3880,Z7673,(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1355 u82 82),(R (R Z4822 u8 8) u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2239 44),(R Z5669 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2981 121),(R Z6924 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4142 u78 78),(R Z7816 u104 104),(R Z643 u5 5)⟩,⟨Z1516,Z4964,Z1516,Z1516⟩,⟨(R u48 Z2444 48),(R (R Z6045 u18 18) u82 82),(R u48 Z2444 48),(R u48 Z2444 48)⟩,⟨Z3206,Z7026,Z3206,Z3206⟩⟩,⟨⟨(R u27 Z941 27),Z4410,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,(R Z5106 u78 78),Z1653,Z1653⟩,⟨Z2678,(R (R Z6391 u18 18) u82 82),Z2678,Z2678⟩,⟨Z3373,(R (R Z7402 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R (R Z7536 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R Z1199 u71 71),(R (R Z4747 u8 8) u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z5380 u36 36),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2896,Z6790,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z450 65),(R Z3994 u8 8),Z7721,(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),(R Z5739 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3100,Z6945,Z3100,Z3100⟩⟩,⟨⟨(R Z692 u10 10),(R Z4214 u36 36),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1549 u78 78),Z5021,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2537,Z6084,Z2537,Z2537⟩,⟨Z3257,(R (R Z7308 u18 18) u82 82),Z3257,Z3257⟩⟩,⟨⟨(R Z1010 u18 18),Z4490,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5134 u56 56) u78 78),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2696,Z6491,Z2696,Z2696⟩,⟨Z3447,Z7435,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z182,Z3786,(R (R Z7559 u18 18) u82 82),Z182⟩,⟨Z1234,(R Z4768 u8 8),Z1234,Z1234⟩,⟨Z2112,(R Z5450 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2931 121),Z6824,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4038 u8 8),Z7757,(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2378 u78 78) u112 112),(R (R Z5783 u36 36) u56 56),(R (R Z2378 u78 78) u112 112),(R (R Z2378 u78 78) u112 112)⟩,⟨(R u121 Z3144 121),Z6976,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z760,Z4292,Z760,Z760⟩,⟨(R u91 Z1585 91),(R (R Z5063 u36 36) u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2579,Z6327,Z2579,Z2579⟩,⟨(R u48 Z3283 48),Z7340,(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩,⟨⟨(R Z1041 u82 82),Z4546,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1801,(R Z5171 u78 78),Z1801,Z1801⟩,⟨(R u101 Z2740 101),Z6568,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3519,Z7460,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R Z7466 u104 104),(R u1 Z6 1)⟩,⟨(R u21 Z1053 21),(R Z4560 u36 36),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1817,(R Z5184 u78 78),Z1817,Z1817⟩,⟨Z2771,(R Z6605 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z188,Z3813,(R (R Z7564 u18 18) u82 82),Z188⟩,⟨Z1239,(R Z4781 u8 8),Z1239,Z1239⟩,⟨(R Z2142 u10 10),(R Z5484 u56 56),(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u121 Z2936 121),(R Z6840 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4048 u8 8),Z7765,(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),(R Z4907 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u48 Z2388 48),(R Z5811 u56 56),(R u48 Z2388 48),(R u48 Z2388 48)⟩,⟨Z3167,Z6983,Z3167,Z3167⟩⟩,⟨⟨(R Z774 u71 71),Z4304,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1596 91),(R Z5071 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2591 u82 82),(R (R Z6356 u18 18) u82 82),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3295,Z7349,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R (R Z7506 u18 18) u82 82),(R u65 Z26 65)⟩,⟨Z1111,Z4640,Z1111,Z1111⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5252,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2802,Z6688,Z2802,Z2802⟩⟩,⟨⟨(R Z294 u78 78),Z3861,(R Z7652 u104 104),(R Z294 u78 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4803 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2220 u108 108),(R Z5583 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),Z6876,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4108 u56 56),(R Z7804 u104 104),(R Z616 u108 108)⟩,⟨Z1505,Z4931,Z1505,Z1505⟩,⟨(R Z2432 u112 112),(R (R Z5976 u18 18) u82 82),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3195,Z7008,Z3195,Z3195⟩⟩,⟨⟨(R Z824 u78 78),Z4362,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1640,(R (R Z5092 u36 36) u78 78),Z1640,Z1640⟩,⟨Z2644,(R (R Z6378 u18 18) u82 82),Z2644,Z2644⟩,⟨Z3322,(R Z7376 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3642,(R (R (R Z7523 u18 18) u82 82) u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1156 7),(R Z4712 u56 56),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u101 Z1936 101),Z5327,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2854,(R (R Z6765 u18 18) u82 82),Z2854,Z2854⟩⟩,⟨⟨(R Z400 u71 71),Z3890,Z7679,(R Z400 u71 71)⟩,⟨(R u91 Z1381 91),(R Z4835 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z5693,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6930,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4154 u78 78),Z7836,(R Z669 u78 78)⟩,⟨Z1527,Z4986,Z1527,Z1527⟩,⟨(R u48 Z2449 48),Z6054,(R u48 Z2449 48),(R u48 Z2449 48)⟩,⟨Z3211,Z7035,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z970 91),Z4446,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1658,(R Z5113 u78 78),Z1658,Z1658⟩,⟨Z2684,(R (R Z6400 u18 18) u82 82),Z2684,Z2684⟩,⟨Z3382,(R (R Z7408 u18 18) u82 82),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3713,(R (R (R Z7542 u18 18) u82 82) u104 104),(R Z139 u71 71)⟩,⟨Z1206,(R (R Z4756 u8 8) u78 78),Z1206,Z1206⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5409,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2907,(R (R Z6796 u18 18) u82 82),Z2907,Z2907⟩⟩,⟨⟨(R u74 Z501 74),(R Z4008 u8 8),Z7739,(R u74 Z501 74)⟩,⟨(R u27 Z1398 27),(R Z4870 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u48 Z2333 48),(R Z5759 u36 36),(R u48 Z2333 48),(R u48 Z2333 48)⟩,⟨(R u57 Z3106 57),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z728,Z4242,Z728,Z728⟩,⟨(R u27 Z1554 27),Z5042,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2553,Z6256,Z2553,Z2553⟩,⟨Z3263,(R (R Z7314 u18 18) u82 82),Z3263,Z3263⟩⟩,⟨⟨Z1022,Z4512,Z1022,Z1022⟩,⟨Z1760,(R (R Z5151 u36 36) u78 78),Z1760,Z1760⟩,⟨(R u37 Z2703 37),Z6510,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3458,(R Z7445 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,Z7476,(R u1 Z11 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4576 u36 36) u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1860,(R (R Z5189 u56 56) u78 78),Z1860,Z1860⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6611 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z192,Z3820,Z7637,Z192⟩,⟨Z1243,(R Z4785 u8 8),Z1243,Z1243⟩,⟨Z2160,Z5506,Z2160,Z2160⟩,⟨(R u121 Z2941 121),(R Z6848 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,Z4060,(R Z7771 u104 104),Z565⟩,⟨Z1476,(R Z4913 u78 78),Z1476,Z1476⟩,⟨Z2395,Z5855,Z2395,Z2395⟩,⟨Z3175,Z6990,Z3175,Z3175⟩⟩,⟨⟨Z778,Z4316,Z778,Z778⟩,⟨Z1620,(R Z5076 u78 78),Z1620,Z1620⟩,⟨Z2600,(R (R Z6361 u18 18) u82 82),Z2600,Z2600⟩,⟨Z3303,(R Z7354 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R (R Z7510 u18 18) u82 82),(R u65 Z30 65)⟩,⟨Z1137,(R Z4680 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1892 101),(R Z5274 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,Z6716,Z2806,Z2806⟩⟩,⟨⟨(R Z298 u78 78),Z3868,Z7658,(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4810 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2226 44),Z5595,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),Z6882,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z622,(R Z4126 u78 78),(R Z7808 u104 104),Z622⟩,⟨Z1509,Z4939,Z1509,Z1509⟩,⟨(R u48 Z2437 48),(R Z6000 u104 104),(R u48 Z2437 48),(R u48 Z2437 48)⟩,⟨Z3199,(R Z7013 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z828 u112 112),Z4376,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1646,(R (R Z5098 u56 56) u78 78),Z1646,Z1646⟩,⟨Z2651,(R (R Z6383 u18 18) u82 82),Z2651,Z2651⟩,⟨Z3339,Z7386,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R (R Z7528 u18 18) u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1167 7),Z4722,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z1940 101),Z5354,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2858,Z6773,Z2858,Z2858⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z3978 u8 8) u78 78),Z7691,(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1385 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z5699,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6935,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z679,(R Z4166 u78 78),Z7841,Z679⟩,⟨Z1533,Z4996,Z1533,Z1533⟩,⟨(R u48 (R u44 Z2453 44) 48),Z6065,(R u48 (R u44 Z2453 44) 48),(R u48 (R u44 Z2453 44) 48)⟩,⟨Z3234,Z7296,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z979 91),Z4460,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5121 u78 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2688,(R Z6462 u104 104),Z2688,Z2688⟩,⟨Z3388,Z7425,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3756,(R (R Z7552 u18 18) u82 82),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4760 u8 8) u78 78),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),Z5415,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2911 u104 104),(R (R Z6801 u18 18) u82 82),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4016 u8 8),(R Z7744 u104 104),(R u74 Z509 74)⟩,⟨(R u27 Z1402 27),(R Z4882 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u48 Z2342 48),(R Z5774 u36 36),(R u48 Z2342 48),(R u48 Z2342 48)⟩,⟨(R u57 Z3118 57),(R (R Z6956 u18 18) u82 82),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u7 Z738 7),Z4260,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u27 Z1564 27),Z5049,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2564 u18 18),Z6276,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3268,(R (R Z7318 u18 18) u82 82),Z3268,Z3268⟩⟩,⟨⟨Z1034,Z4530,Z1034,Z1034⟩,⟨Z1765,(R Z5162 u78 78),Z1765,Z1765⟩,⟨(R u37 Z2712 37),(R Z6538 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3465,Z7451,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,Z7482,(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1097 21),(R Z4588 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1868 u108 108),Z5199,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2788,(R Z6622 u104 104),Z2788,Z2788⟩⟩,⟨⟨Z247,Z3833,Z7643,Z247⟩,⟨Z1247,(R Z4790 u8 8),Z1247,Z1247⟩,⟨(R Z2164 u108 108),Z5529,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2945 121),(R Z6859 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z586 u10 10),Z4076,(R Z7775 u104 104),(R Z586 u10 10)⟩,⟨Z1496,(R Z4919 u78 78),Z1496,Z1496⟩,⟨Z2424,Z5861,Z2424,Z2424⟩,⟨Z3182,Z6997,Z3182,Z3182⟩⟩,⟨⟨Z789,(R Z4332 u36 36),Z789,Z789⟩,⟨Z1627,(R Z5083 u78 78),Z1627,Z1627⟩,⟨Z2623,(R (R Z6365 u18 18) u82 82),Z2623,Z2623⟩,⟨Z3312,Z7361,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R (R (R Z7514 u18 18) u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4688,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1896 101),(R Z5299 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2830 u56 56),Z6722,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3876,(R Z7664 u104 104),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z4816 u8 8) u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2233 44),Z5650,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2978 121),Z6920,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4134 u78 78),(R Z7813 u104 104),(R Z639 u5 5)⟩,⟨Z1513,Z4957,Z1513,Z1513⟩,⟨(R u48 (R u44 Z2441 44) 48),Z6028,(R u48 (R u44 Z2441 44) 48),(R u48 (R u44 Z2441 44) 48)⟩,⟨Z3203,Z7023,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z872 65),Z4398,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1650,(R Z5102 u78 78),Z1650,Z1650⟩,⟨Z2675,(R (R Z6388 u18 18) u82 82),Z2675,Z2675⟩,⟨Z3353,(R (R Z7399 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R (R Z7533 u18 18) u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1196 u85 85),Z4732,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1959 37),(R Z5377 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2890,(R Z6785 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3988 u8 8),Z7703,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1390 91),(R Z4853 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R Z5711 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3089,Z6942,Z3089,Z3089⟩⟩,⟨⟨Z686,(R Z4180 u78 78),Z686,Z686⟩,⟨Z1541,Z5010,Z1541,Z1541⟩,⟨(R u121 Z2516 121),(R Z6072 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3246,Z7303,Z3246,Z3246⟩⟩,⟨⟨Z989,(R Z4476 u36 36),Z989,Z989⟩,⟨Z1712,(R (R Z5128 u36 36) u78 78),Z1712,Z1712⟩,⟨Z2693,Z6484,Z2693,Z2693⟩,⟨Z3441,Z7431,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z175,Z3780,(R (R Z7556 u18 18) u82 82),Z175⟩,⟨Z1230,(R (R Z4765 u8 8) u78 78),Z1230,Z1230⟩,⟨(R u121 Z2093 121),Z5432,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2924 57),(R (R Z6805 u18 18) u82 82),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4032 u8 8),Z7754,(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),(R Z4892 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,(R Z5778 u36 36),Z2361,Z2361⟩,⟨(R u121 Z3138 121),Z6972,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z753,Z4278,Z753,Z753⟩,⟨(R u27 Z1572 27),(R Z5060 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2570,(R (R Z6296 u18 18) u82 82),Z2570,Z2570⟩,⟨(R u48 Z3276 48),(R Z7335 u104 104),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩,⟨⟨(R Z1038 u82 82),(R Z4540 u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1791,(R Z5167 u78 78),Z1791,Z1791⟩,⟨(R u101 Z2732 101),Z6562,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3512,Z7456,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7501 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u21 Z1104 21),Z4612,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1880 37),Z5242,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2795,(R Z6627 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3854,Z7648,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1251,(R Z4797 u8 8),Z1251,Z1251⟩,⟨Z2207,Z5572,Z2207,Z2207⟩,⟨(R u57 Z2949 57),Z6871,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4090,Z7786,(R u74 Z602 74)⟩,⟨Z1501,Z4925,Z1501,Z1501⟩,⟨Z2428,(R Z5870 u56 56),Z2428,Z2428⟩,⟨Z3188,Z7003,Z3188,Z3188⟩⟩,⟨⟨Z808,(R Z4354 u56 56),Z808,Z808⟩,⟨Z1631,(R Z5088 u78 78),Z1631,Z1631⟩,⟨Z2632,(R (R (R Z6370 u18 18) u82 82) u104 104),Z2632,Z2632⟩,⟨(R Z3316 u112 112),(R Z7372 u104 104),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R (R Z7519 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z1148,Z4700,Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z5310,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2840,Z6727,Z2840,Z2840⟩⟩,⟨⟨Z390,Z3881,Z7674,Z390⟩,⟨(R u27 Z1377 27),(R Z4823 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u48 (R u44 Z2242 44) 48),(R Z5671 u36 36),(R u48 (R u44 Z2242 44) 48),(R u48 (R u44 Z2242 44) 48)⟩,⟨(R u121 Z2982 121),Z6926,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4146 u78 78),(R Z7817 u104 104),(R Z644 u5 5)⟩,⟨Z1517,Z4967,Z1517,Z1517⟩,⟨(R u48 Z2445 48),(R (R Z6046 u18 18) u82 82),(R u48 Z2445 48),(R u48 Z2445 48)⟩,⟨Z3207,Z7028,Z3207,Z3207⟩⟩,⟨⟨(R u27 Z945 27),Z4412,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,(R Z5107 u78 78),Z1654,Z1654⟩,⟨Z2679,(R (R Z6393 u18 18) u82 82),Z2679,Z2679⟩,⟨Z3375,(R (R (R Z7403 u18 18) u82 82) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R (R Z7537 u18 18) u82 82),(R u65 Z117 65)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z4751 u8 8) u78 78),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z1969 37),(R Z5381 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2898,Z6791,Z2898,Z2898⟩⟩,⟨⟨(R u74 Z488 74),(R Z3996 u8 8),(R Z7733 u104 104),(R u74 Z488 74)⟩,⟨Z1394,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1394,Z1394⟩,⟨(R u101 Z2322 101),(R Z5747 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3101 u108 108),(R (R Z6947 u18 18) u82 82),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4216 u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1550 u78 78),Z5026,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2541,(R (R Z6237 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3258,(R (R Z7309 u18 18) u82 82),Z3258,Z3258⟩⟩,⟨⟨(R Z1011 u18 18),Z4492,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1737 u38 38),(R Z5135 u78 78),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2697,Z6492,Z2697,Z2697⟩,⟨Z3449,Z7438,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z184,Z3789,(R (R Z7560 u18 18) u82 82),Z184⟩,⟨Z1235,(R Z4769 u8 8),Z1235,Z1235⟩,⟨Z2117,Z5451,Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z6827,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4040 u8 8),Z7758,(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),(R Z4901 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2379 u78 78) u112 112),(R (R Z5785 u36 36) u56 56),(R (R Z2379 u78 78) u112 112),(R (R Z2379 u78 78) u112 112)⟩,⟨(R u121 Z3149 121),Z6977,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z763,Z4296,Z763,Z763⟩,⟨(R u91 Z1586 91),(R Z5064 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2581,Z6348,Z2581,Z2581⟩,⟨(R Z3286 u56 56),Z7342,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u21 Z1043 21),Z4548,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1812,(R Z5178 u78 78),Z1812,Z1812⟩,⟨(R Z2748 u85 85),(R Z6569 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3521,(R Z7462 u104 104),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R Z7467 u104 104),(R u1 Z7 1)⟩,⟨(R u21 Z1057 21),(R Z4566 u36 36),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1847,(R Z5185 u78 78),Z1847,Z1847⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6607 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z189,Z3816,(R (R Z7565 u18 18) u82 82),Z189⟩,⟨Z1240,(R Z4782 u8 8),Z1240,Z1240⟩,⟨Z2148,Z5494,Z2148,Z2148⟩,⟨(R u121 Z2937 121),Z6844,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4050 u78 78),Z7767,(R u91 Z555 91)⟩,⟨Z1447,(R Z4908 u78 78),Z1447,Z1447⟩,⟨(R u48 Z2389 48),(R Z5832 u56 56),(R u48 Z2389 48),(R u48 Z2389 48)⟩,⟨Z3172,Z6986,Z3172,Z3172⟩⟩,⟨⟨(R Z775 u71 71),Z4308,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1597 91),(R Z5072 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2592 u82 82),(R (R Z6357 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3297,Z7350,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R (R Z7507 u18 18) u82 82),(R u65 Z27 65)⟩,⟨Z1115,Z4648,Z1115,Z1115⟩,⟨(R u101 Z1889 101),Z5255,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,Z6698,Z2803,Z2803⟩⟩,⟨⟨(R Z295 u78 78),Z3862,Z7654,(R Z295 u78 78)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4804 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2221 u108 108),Z5587,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2954 57),Z6877,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,Z4110,(R Z7805 u104 104),Z618⟩,⟨Z1506,Z4932,Z1506,Z1506⟩,⟨(R Z2433 u112 112),Z5982,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3196,(R Z7010 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),Z4364,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1641,(R Z5093 u78 78),Z1641,Z1641⟩,⟨Z2646,(R (R Z6379 u18 18) u82 82),Z2646,Z2646⟩,⟨Z3326,Z7383,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R (R Z7525 u18 18) u82 82),(R u65 Z68 65)⟩,⟨(R u7 Z1158 7),(R Z4714 u56 56),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z1937 101),Z5337,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2855,Z6768,Z2855,Z2855⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z3903 u78 78),Z7681,(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1382 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2294 37),(R Z5694 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6931,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z673,(R Z4156 u78 78),Z7838,Z673⟩,⟨Z1528,Z4989,Z1528,Z1528⟩,⟨(R u48 Z2450 48),Z6055,(R u48 Z2450 48),(R u48 Z2450 48)⟩,⟨Z3219,Z7036,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z971 91),Z4452,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1659,(R Z5115 u78 78),Z1659,Z1659⟩,⟨Z2685,Z6454,Z2685,Z2685⟩,⟨Z3384,(R (R Z7409 u18 18) u82 82),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R (R Z7543 u18 18) u82 82) u104 104),Z141⟩,⟨Z1212,(R (R Z4757 u8 8) u78 78),Z1212,Z1212⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5410,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R Z2908 u104 104),(R (R Z6797 u18 18) u82 82),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R (R Z4010 u8 8) u36 36),Z7740,(R (R u74 Z506 74) u78 78)⟩,⟨(R u27 Z1399 27),(R (R Z4872 u8 8) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2336,(R Z5760 u36 36),Z2336,Z2336⟩,⟨(R u57 Z3111 57),(R (R Z6953 u18 18) u82 82),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z731,Z4244,Z731,Z731⟩,⟨(R u27 Z1558 27),Z5044,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2558,(R Z6261 u104 104),Z2558,Z2558⟩,⟨Z3264,(R (R Z7315 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z1025,(R Z4516 u36 36),Z1025,Z1025⟩,⟨Z1761,(R (R (R Z5153 u36 36) u56 56) u78 78),Z1761,Z1761⟩,⟨(R u37 Z2706 37),Z6512,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3460,Z7447,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,Z7477,(R u1 Z15 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4578 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5190 u78 78),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2781,(R Z6616 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z193,Z3823,Z7638,Z193⟩,⟨Z1244,(R Z4787 u8 8),Z1244,Z1244⟩,⟨(R u74 Z2161 74),Z5516,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2942 121),Z6855,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4062,(R Z7772 u104 104),(R u44 Z574 44)⟩,⟨Z1483,(R Z4915 u78 78),Z1483,Z1483⟩,⟨Z2398,Z5856,Z2398,Z2398⟩,⟨Z3178,Z6992,Z3178,Z3178⟩⟩,⟨⟨(R u48 Z781 48),Z4322,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1621,(R (R Z5078 u36 36) u78 78),Z1621,Z1621⟩,⟨Z2616,(R (R Z6362 u18 18) u82 82),Z2616,Z2616⟩,⟨Z3305,Z7356,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R (R Z7511 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z1141,Z4682,Z1141,Z1141⟩,⟨(R u101 Z1893 101),(R Z5276 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2824,(R (R Z6717 u18 18) u82 82),Z2824,Z2824⟩⟩,⟨⟨(R u7 Z317 7),Z3873,(R Z7661 u104 104),(R u7 Z317 7)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4811 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2227 44),(R Z5611 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),Z6883,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z624,(R Z4128 u78 78),(R Z7809 u104 104),Z624⟩,⟨Z1510,Z4940,Z1510,Z1510⟩,⟨(R u48 Z2438 48),Z6005,(R u48 Z2438 48),(R u48 Z2438 48)⟩,⟨Z3200,(R Z7014 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R (R Z829 u78 78) u112 112),Z4380,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1647,(R Z5099 u78 78),Z1647,Z1647⟩,⟨Z2656,(R (R Z6385 u18 18) u82 82),Z2656,Z2656⟩,⟨Z3341,Z7387,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R (R Z7529 u18 18) u82 82),(R u1 Z90 1)⟩,⟨Z1181,Z4724,Z1181,Z1181⟩,⟨(R u101 Z1941 101),Z5360,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2886,Z6776,Z2886,Z2886⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z3979 u8 8) u78 78),Z7693,(R Z405 u104 104)⟩,⟨(R u91 Z1387 91),(R Z4846 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z5700,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6936,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z680,(R Z4170 u78 78),Z7842,Z680⟩,⟨Z1535,Z4997,Z1535,Z1535⟩,⟨(R u48 (R u44 Z2454 44) 48),Z6067,(R u48 (R u44 Z2454 44) 48),(R u48 (R u44 Z2454 44) 48)⟩,⟨Z3239,Z7298,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z980 91),Z4464,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5122 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2690,(R Z6463 u104 104),Z2690,Z2690⟩,⟨Z3390,(R Z7426 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3763,(R (R Z7553 u18 18) u82 82),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4762 u8 8) u78 78),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5417,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2915 57),(R (R Z6802 u18 18) u82 82),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R Z4020 u8 8),(R Z7745 u104 104),(R (R u74 Z510 74) u78 78)⟩,⟨(R u27 Z1403 27),(R Z4889 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u48 Z2345 48),(R (R Z5775 u36 36) u56 56),(R u48 Z2345 48),(R u48 Z2345 48)⟩,⟨(R u121 Z3132 121),(R (R Z6957 u18 18) u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u7 Z739 7),Z4268,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u27 Z1565 27),(R Z5051 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u18 18),(R (R Z6293 u18 18) u82 82),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨(R u48 Z3270 48),(R (R Z7319 u18 18) u82 82),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩,⟨⟨Z1035,Z4532,Z1035,Z1035⟩,⟨(R Z1786 u36 36),(R Z5163 u78 78),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2714 37),Z6554,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3508,Z7452,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,Z7485,(R u65 Z19 65)⟩,⟨(R u21 Z1098 21),Z4592,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5205,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2790,(R Z6624 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3835,(R Z7644 u104 104),(R (R Z268 u5 5) u8 8)⟩,⟨Z1248,(R Z4793 u8 8),Z1248,Z1248⟩,⟨Z2170,(R Z5538 u56 56),Z2170,Z2170⟩,⟨Z2946,(R Z6860 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z592 74),Z4080,Z7783,(R u74 Z592 74)⟩,⟨(R Z1498 u85 85),Z4921,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2425,(R Z5863 u56 56),Z2425,Z2425⟩,⟨Z3183,Z6998,Z3183,Z3183⟩⟩,⟨⟨(R u48 Z790 48),Z4346,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1628,(R (R Z5084 u56 56) u78 78),Z1628,Z1628⟩,⟨Z2626,(R (R Z6366 u18 18) u82 82),Z2626,Z2626⟩,⟨(R Z3313 u112 112),(R Z7362 u104 104),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R (R Z7516 u18 18) u82 82),Z35⟩,⟨(R Z1145 u85 85),Z4690,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1897 101),Z5300,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2834,(R Z6723 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3877,(R Z7665 u104 104),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u74 Z1345 74),(R Z4820 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u48 (R u44 Z2235 44) 48),(R Z5659 u56 56),(R u48 (R u44 Z2235 44) 48),(R u48 (R u44 Z2235 44) 48)⟩,⟨(R u121 Z2979 121),Z6921,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4136 u78 78),(R Z7814 u104 104),(R Z640 u5 5)⟩,⟨Z1514,(R Z4962 u56 56),Z1514,Z1514⟩,⟨(R u48 (R u44 Z2442 44) 48),Z6038,(R u48 (R u44 Z2442 44) 48),(R u48 (R u44 Z2442 44) 48)⟩,⟨Z3204,Z7024,Z3204,Z3204⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4406 u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1651,(R Z5103 u78 78),Z1651,Z1651⟩,⟨Z2676,(R (R Z6389 u18 18) u82 82),Z2676,Z2676⟩,⟨Z3359,(R (R Z7400 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,(R (R Z7534 u18 18) u82 82),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z4741 u8 8) u36 36),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z5378 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2892,Z6787,Z2892,Z2892⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3990 u8 8),Z7719,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1391 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),(R Z5716 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3096,Z6943,Z3096,Z3096⟩⟩,⟨⟨Z687,(R Z4182 u78 78),Z687,Z687⟩,⟨Z1544,(R Z5013 u36 36),Z1544,Z1544⟩,⟨(R u121 Z2523 121),Z6078,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3247,Z7304,Z3247,Z3247⟩⟩,⟨⟨Z1008,Z4478,Z1008,Z1008⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5129 u78 78),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2694,Z6489,Z2694,Z2694⟩,⟨Z3443,Z7432,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z176,Z3783,(R (R Z7557 u18 18) u82 82),Z176⟩,⟨Z1232,(R (R Z4766 u8 8) u78 78),Z1232,Z1232⟩,⟨(R u121 Z2102 121),Z5441,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),(R Z6821 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4034 u8 8) u56 56),Z7755,(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),(R Z4895 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2376 u112 112),(R Z5780 u36 36),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R u121 Z3142 121),Z6973,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z754,Z4280,Z754,Z754⟩,⟨(R u91 Z1580 91),(R Z5061 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2573,Z6310,Z2573,Z2573⟩,⟨Z3277,Z7337,Z3277,Z3277⟩⟩,⟨⟨(R Z1039 u82 82),Z4542,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1797,(R Z5169 u78 78),Z1797,Z1797⟩,⟨(R u101 Z2734 101),Z6564,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3515,Z7458,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R (R Z7502 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u21 Z1105 21),Z4614,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1882 37),Z5244,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2797,(R Z6628 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3858,Z7649,(R (R Z272 u5 5) u38 38)⟩,⟨Z1252,(R Z4799 u8 8),Z1252,Z1252⟩,⟨Z2214,Z5578,Z2214,Z2214⟩,⟨(R u57 Z2950 57),Z6872,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4092,Z7789,(R u74 Z603 74)⟩,⟨Z1502,(R Z4927 u36 36),Z1502,Z1502⟩,⟨(R Z2429 u112 112),(R Z5871 u56 56),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3192,Z7005,Z3192,Z3192⟩⟩,⟨⟨Z809,(R Z4356 u56 56),Z809,Z809⟩,⟨Z1634,(R Z5089 u78 78),Z1634,Z1634⟩,⟨Z2639,(R (R (R Z6371 u18 18) u82 82) u104 104),Z2639,Z2639⟩,⟨Z3317,(R Z7373 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R (R Z7520 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4704,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u101 Z1902 101),Z5321,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2841,Z6728,Z2841,Z2841⟩⟩,⟨⟨Z391,Z3882,Z7675,Z391⟩,⟨(R u91 Z1378 91),(R Z4824 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,Z5675,Z2276,Z2276⟩,⟨Z2998,Z6927,Z2998,Z2998⟩⟩,⟨⟨(R Z665 u78 78),(R Z4148 u78 78),Z7833,(R Z665 u78 78)⟩,⟨Z1519,Z4979,Z1519,Z1519⟩,⟨(R u48 (R u44 Z2446 44) 48),(R (R Z6047 u18 18) u82 82),(R u48 (R u44 Z2446 44) 48),(R u48 (R u44 Z2446 44) 48)⟩,⟨Z3208,Z7029,Z3208,Z3208⟩⟩,⟨⟨(R u27 Z954 27),Z4416,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1655,(R Z5109 u78 78),Z1655,Z1655⟩,⟨Z2680,(R (R Z6394 u18 18) u82 82),Z2680,Z2680⟩,⟨Z3376,(R (R Z7405 u18 18) u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R (R Z7538 u18 18) u82 82),(R u65 Z118 65)⟩,⟨Z1201,(R (R Z4752 u8 8) u78 78),Z1201,Z1201⟩,⟨(R u37 Z1970 37),(R Z5404 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2900,Z6792,Z2900,Z2900⟩⟩,⟨⟨(R u74 Z489 74),(R Z4000 u8 8),Z7735,(R u74 Z489 74)⟩,⟨(R u27 Z1395 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,(R Z5748 u56 56),Z2325,Z2325⟩,⟨(R Z3102 u108 108),(R (R Z6948 u18 18) u82 82),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z697 u10 10),Z4218,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1551 u78 78),(R Z5032 u56 56),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2542,(R (R Z6238 u18 18) u82 82),Z2542,Z2542⟩,⟨Z3259,(R (R Z7310 u18 18) u82 82),Z3259,Z3259⟩⟩,⟨⟨(R Z1013 u18 18),(R Z4500 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1752,(R Z5136 u78 78),Z1752,Z1752⟩,⟨Z2698,Z6494,Z2698,Z2698⟩,⟨Z3451,Z7440,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z185,Z3792,(R (R Z7561 u18 18) u82 82),Z185⟩,⟨Z1236,(R Z4775 u8 8),Z1236,Z1236⟩,⟨(R u44 Z2119 44),Z5452,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2933 121),Z6833,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4042 u8 8),Z7761,(R u91 Z546 91)⟩,⟨(R u91 Z1427 91),(R Z4904 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2380 u78 78),(R Z5788 u36 36),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3150 121),Z6979,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z771 u71 71),(R Z4298 u56 56),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1590 91),(R Z5065 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,(R (R Z6353 u18 18) u82 82),Z2584,Z2584⟩,⟨Z3291,Z7343,Z3291,Z3291⟩⟩,⟨⟨(R u21 Z1044 21),Z4550,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1813,(R (R Z5179 u56 56) u78 78),Z1813,Z1813⟩,⟨Z2753,(R Z6571 u104 104),Z2753,Z2753⟩,⟨Z3524,(R Z7463 u104 104),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34813 ok34813)
