import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s41655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 990868890010124300) (lf 57349)) (node (lf 123708011454621) (lf 1135017070347386952) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910645915652) (lf 9297969747952281223198) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175112361) (lf 1466448) (lf 16175112361) (lf 16175112361))) (node (node (lf 92919001391241) (lf 3162463) (lf 120956614574106) (lf 92919001391241)) (node (lf 828755251310133384) (lf 783720902826508332) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327672045637) (lf 8265042159511796252716) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203773452463) (lf 130853897093180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 107215269789760) (lf 882790194729222170) (lf 10671546515)) (node (lf 1098979476296319140) (lf 8264898033328603856920) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 9150593972437638709312) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583224) (lf 8707502788712033533960) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 18144022454287) (lf 1116999921246863400) (lf 990882084149657636) (lf 18144022454287)) (node (lf 68723570860061) (lf 8264925057125391384604) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555735073) (lf 9395658764) (lf 53332555735073) (lf 53332555735073)) (node (lf 8389402689) (lf 5903597691702104670220) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1335431) (lf 3473719) (lf 120955809267726) (lf 1335431)) (node (lf 1351843) (lf 1026943873429831776) (lf 1351843) (lf 1351843)) (node (lf 1477224663142154308) (lf 7084324435803647606824) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7315742819) (lf 98416626024474) (lf 7315742819) (lf 7315742819))) (node (node (lf 95117487743109) (lf 3359083) (lf 11006509092) (lf 95117487743109)) (node (lf 33538124849165) (lf 1135006071808557108) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248573974) (lf 8486313017503677579310) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 679987) (lf 7986610246) (lf 679987) (lf 679987))) (node (node (lf 10268893321) (lf 878304192119652376) (lf 7231862355198526914592) (lf 10268893321)) (node (lf 1466535) (lf 8486340027006813945880) (lf 1466535) (lf 1466535)) (node (lf 121510733455517) (lf 9150621006130030886998) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846119099) (lf 693629114103578632) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014166282395) (lf 878307492130979886) (lf 999920069864292412) (lf 105014166282395)) (node (lf 1564735) (lf 1080966175619760156) (lf 1564735) (lf 1564735)) (node (lf 59930162520101) (lf 98415686500364) (lf 59930162520101) (lf 59930162520101)) (node (lf 3383707) (lf 9395896332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 8781370833098833657870) (lf 11074117765)) (node (lf 125906229469349) (lf 136355548954635) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925315) (lf 9298023796645367906344) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517284) (lf 1112510064977739808) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 96217938927759) (lf 3424627) (lf 129755526299716) (lf 96217938927759)) (node (lf 11745419407) (lf 1008923973939626070) (lf 11745419407) (lf 11745419407)) (node (lf 16711852233) (lf 9297996781644673400884) (lf 16711852233) (lf 16711852233)) (node (lf 9224480056518695862450) (lf 135805524607056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102814874558611) (lf 954870333855924252) (lf 8781532972581023940640) (lf 102814874558611)) (node (lf 8120705081) (lf 1135039057694261272) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 630578718045208584) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527069) (lf 738665111048454152) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843104918) (lf 1035935128759353396) (lf 129749620490310) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 9298167905236374257692) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 806229005224329230) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260687) (lf 720652910220017676) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134610055) (lf 3277139) (lf 8707745986390446866446) (lf 10134610055)) (node (lf 15503581351) (lf 131951865495580) (lf 15503581351) (lf 15503581351)) (node (lf 22549241928) (lf 7084333445201925619756) (lf 22549241928) (lf 22549241928)) (node (lf 9298240007368015970476) (lf 135800692539428) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87970662170760) (lf 3383707) (lf 130857722298476) (lf 87970662170760)) (node (lf 434227) (lf 1135043455203901560) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 1080987068354265146) (lf 8255152219) (lf 8255152219)) (node (lf 16980549861) (lf 630578719320277000) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521677) (lf 1035935127282958366) (lf 90164651589668) (lf 51129505521677)) (node (lf 11585104751533025091634) (lf 8412471988117571960860) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202699579599) (lf 74774777135112) (lf 140202699579599) (lf 140202699579599)) (node (lf 140204578824383) (lf 74772159971336) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10625756967207516209176) (lf 963877535526600768) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115624272032) (lf 9150341752166807830558) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400242012121219110) (lf 10737836064) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490079) (lf 882782497342455820) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 8191345237617185357836) (lf 155655)) (node (lf 123708011454609) (lf 1026937276360065108) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 9297996769550045495326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081609) (lf 14765416540) (lf 16712081609) (lf 16712081609))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 90170691190816) (lf 7379454313395251101828)) (node (lf 102266259734690) (lf 954857688666898476) (lf 102266259734690) (lf 102266259734690)) (node (lf 14832804051) (lf 8265096202707324796972) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762365821102) (lf 135802839941188) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7895918115861830975622) (lf 123154966773827) (lf 84667764621338) (lf 7895918115861830975622)) (node (lf 466967) (lf 7379472332187444281368) (lf 466967) (lf 466967)) (node (lf 51133398294557) (lf 1135039060378615872) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 90169080578056) (lf 8389615723) (lf 8389615723))) (node (node (lf 34636831121423) (lf 878304193461829676) (lf 8191345250811324891172) (lf 34636831121423)) (node (lf 35738221912093) (lf 9297942725255005323292) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101321437) (lf 720652909616037900) (lf 15101321437) (lf 15101321437)) (node (lf 1729451534465105984) (lf 639588117598289932) (lf 1729451534465105984) (lf 1729451534465105984)))) (node (node (node (lf 1597603) (lf 3391803) (lf 6051225688587089690638) (lf 1597603)) (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 1646729) (lf 8264925063722461151272) (lf 1646729) (lf 1646729)) (node (lf 13355992209000642732130) (lf 1071955127940530202) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 112711552966797) (lf 3244397) (lf 130852890460196) (lf 112711552966797)) (node (lf 11611185293) (lf 900825488254632000) (lf 11611185293) (lf 11611185293)) (node (lf 15101255893) (lf 1080987067548958766) (lf 15101255893) (lf 15101255893)) (node (lf 2007267) (lf 135804450734150) (lf 2007267) (lf 2007267))) (node (node (lf 12416393353) (lf 1008913529116033048) (lf 8191093047033168429088) (lf 12416393353)) (node (lf 2023615) (lf 9298023787849274884120) (lf 2023615) (lf 2023615)) (node (lf 139103322218701) (lf 1135039062526099552) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615709) (lf 6051252706886319079432) (lf 8389615709) (lf 8389615709))) (node (node (lf 105014166282383) (lf 1008913530592428078) (lf 999906875724578884) (lf 105014166282383)) (node (lf 8523358271) (lf 8412580074508629049372) (lf 8523358271) (lf 8523358271)) (node (lf 59930162274341) (lf 98415686582284) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227913) (lf 130851279847436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 738668409583337486) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 138554572824700) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15906480325) (lf 9150593959243499175976) (lf 15906480325) (lf 15906480325)) (node (lf 1639378441399468076) (lf 1112519960582537248) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 783713206245908614) (lf 3252619) (lf 14898937926) (lf 783713206245908614)) (node (lf 16040452239) (lf 1035951069262037088) (lf 16040452239) (lf 16040452239)) (node (lf 15101141145) (lf 1080969475765305396) (lf 15101141145) (lf 15101141145)) (node (lf 8121131093) (lf 1112518865097424988) (lf 8121131093) (lf 8121131093))) (node (node (lf 981871590655615122) (lf 1035935127148740636) (lf 1062937480237989920) (lf 981871590655615122)) (node (lf 12953526453) (lf 6420178592157042720796) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 806222407751811080) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105000063196) (lf 8781388844198808289288) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 18144022470681) (lf 1144021519816441908) (lf 1071977664975962182) (lf 18144022470681)) (node (lf 17114325151) (lf 9150620974244193681436) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 98415820636174) (lf 16443547845) (lf 16443547845)) (node (lf 3391763) (lf 8117288045344570212364) (lf 3391763) (lf 3391763)))) (node (node (node (lf 22541666164741) (lf 3490133) (lf 1062927584633339918) (lf 22541666164741)) (node (lf 2751782921) (lf 864777999537930270) (lf 2751782921) (lf 2751782921)) (node (lf 6107603027) (lf 8264952087519248678956) (lf 6107603027) (lf 6107603027)) (node (lf 69826438291503) (lf 1112511164757819428) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 3211649) (lf 8117288053041151606810) (lf 10403111059)) (node (lf 1482931) (lf 7895909108658213191704) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 9150611983537613340730) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 8707493781512778776584) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164998020239958028) (lf 1144021518340046878) (lf 1071946878650122276) (lf 10478164998020239958028)) (node (lf 16845889723) (lf 9297915703657241051164) (lf 16845889723) (lf 16845889723)) (node (lf 9371954918371161194654) (lf 98415418064904) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148555360443678910) (lf 1071931485487415304) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 123705863954589) (lf 131954483134528) (lf 123705863954589) (lf 123705863954589)) (node (lf 565315) (lf 7379472335485979164702) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 11006828580) (lf 16040911015) (lf 16040911015)) (node (lf 3277089) (lf 1071933684510588940) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 8781713105571002810380) (lf 286739)) (node (lf 8265006124671624773776) (lf 1135023667417153620) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027664485213765386246) (lf 1080987066475216926) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1117024664420122824) (lf 15838666860) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 106507) (lf 3457381) (lf 10738073632) (lf 106507)) (node (lf 128655344124066) (lf 131952939237420) (lf 128655344124066) (lf 128655344124066)) (node (lf 16443416773) (lf 8412724198492798189612) (lf 16443416773) (lf 16443416773)) (node (lf 16175186156) (lf 1112510067393658948) (lf 16175186156) (lf 16175186156))) (node (node (lf 10330428900450345598984) (lf 16107307019) (lf 999883785980477466) (lf 10330428900450345598984)) (node (lf 319511) (lf 8264952076524132401176) (lf 319511) (lf 319511)) (node (lf 68725987057693) (lf 9372081002112122585152) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833435) (lf 9127460872) (lf 8523833435) (lf 8523833435))) (node (node (lf 52228882882575) (lf 963877534184423468) (lf 8781650068370359042084) (lf 52228882882575)) (node (lf 68723570810925) (lf 7896017197248293535772) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709958095008) (lf 806234502648332300) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195139) (lf 8707502790911056789516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 8707556835206096961550) (lf 2483101701)) (node (lf 55528894341157) (lf 131956697751652) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695949) (lf 8486313014205142695976) (lf 1695949) (lf 1695949)) (node (lf 1941739) (lf 87964957171744) (lf 1941739) (lf 1941739))) (node (node (lf 918828892453732493) (lf 3162479) (lf 14764703804) (lf 918828892453732493)) (node (lf 129753983254668) (lf 1135012668878323776) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101255881) (lf 1144046258425413678) (lf 15101255881) (lf 15101255881)) (node (lf 2023635) (lf 135805524607046) (lf 2023635) (lf 2023635))) (node (node (lf 32437539397651) (lf 1135014318682636312) (lf 87965628334112) (lf 32437539397651)) (node (lf 9076653869361316282518) (lf 8412679151501408124952) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 9372081019704308629600) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566525) (lf 720650712538939400) (lf 8389566525) (lf 8389566525))) (node (node (lf 122606218076311) (lf 1116999921649516590) (lf 1062957271447371844) (lf 122606218076311)) (node (lf 4228243487) (lf 9371810766343270563868) (lf 4228243487) (lf 4228243487)) (node (lf 13134568224772871192612) (lf 1112510063635562508) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3195149) (lf 7231817308207136849932) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3293515) (lf 8781388847497343172622) (lf 1543626759)) (node (lf 8412526040113757855876) (lf 1144052856904466556) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906480269) (lf 9298185926231953539112) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091565) (lf 135800692375588) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837191354310790) (lf 3473785) (lf 14898937936) (lf 927837191354310790)) (node (lf 3154485289) (lf 1117018061578109028) (lf 3154485289) (lf 3154485289)) (node (lf 1008923978503880856) (lf 9150620987438333214772) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389566517) (lf 1112519965682810988) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 1144021518205829148) (lf 1062937480238071840) (lf 1286173)) (node (lf 12953526441) (lf 8412426952121298173980) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195735) (lf 720650710592782344) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523833455) (lf 999873890375663624) (lf 8523833455) (lf 8523833455))) (node (node (lf 35736342732825) (lf 1008913531397734458) (lf 999920069864292432) (lf 35736342732825)) (node (lf 4362575929) (lf 1144046257217454108) (lf 4362575929) (lf 4362575929)) (node (lf 134706081079461) (lf 135799216062478) (lf 134706081079461) (lf 134706081079461)) (node (lf 3490073) (lf 738667308729532428) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 8781650056275731136526) (lf 9740205152082650513412)) (node (lf 3825541129) (lf 774711504548495400) (lf 3825541129) (lf 3825541129)) (node (lf 14430150867) (lf 1080966176693501996) (lf 14430150867) (lf 14430150867)) (node (lf 1648386740300070958) (lf 107760126033980) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 2080579607) (lf 107212853870620) (lf 738675005982015514) (lf 2080579607)) (node (lf 1482805) (lf 1080949682676662296) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 7822320312737077985344) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 5903597689503081414664) (lf 1040503) (lf 1040503))) (node (node (lf 121506840682637) (lf 878307491728326696) (lf 8191237164420267802660) (lf 121506840682637)) (node (lf 35738222026797) (lf 7084324429206577840156) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 990890333439754248) (lf 1843297) (lf 1843297)) (node (lf 8523849849) (lf 1071931485487497224) (lf 8523849849) (lf 8523849849))) (node (node (lf 106113677910161) (lf 954873085252239432) (lf 106113677910161) (lf 106113677910161)) (node (lf 1728707) (lf 9371720695450234617886) (lf 1728707) (lf 1728707)) (node (lf 15504023721) (lf 2023484) (lf 15504023721) (lf 15504023721)) (node (lf 3195173) (lf 8191237151226128269324) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 9529950222) (lf 1204357)) (node (lf 2617548835) (lf 131955758227542) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 9150611968144450551838) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664419893416) (lf 806234503587856410) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1206980094170578948) (lf 3424615) (lf 130852622024736) (lf 1206980094170578948)) (node (lf 7315234853) (lf 837768496401563700) (lf 7315234853) (lf 7315234853)) (node (lf 52232641470535) (lf 9371954890327439704108) (lf 52232641470535) (lf 52232641470535)) (node (lf 958515) (lf 1112518863486812228) (lf 958515) (lf 958515))) (node (node (lf 10330428900450345598984) (lf 139651064135806) (lf 8707854079378573721626) (lf 10330428900450345598984)) (node (lf 1515687) (lf 9297969744653746339864) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 1144046260170244168) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980598971) (lf 130851011411976) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614550765582) (lf 1116999921515298860) (lf 1062957271447273532) (lf 86441664369572614550765582)) (node (lf 95509714830349899919687724) (lf 1080962877084827676) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504023779) (lf 882782497342382092) (lf 15504023779) (lf 15504023779)) (node (lf 3416479) (lf 90169349013516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 720654010402734094) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 131956831969382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695939) (lf 9150422822457658785832) (lf 1695939) (lf 1695939)) (node (lf 1925347) (lf 1112496870838009888) (lf 1925347) (lf 1925347))) (node (node (lf 1215997189164187654) (lf 3342703) (lf 13153910852) (lf 1215997189164187654)) (node (lf 4228243471) (lf 131954818285640) (lf 4228243471) (lf 4228243471)) (node (lf 16711868569) (lf 8412553066105004310580) (lf 16711868569) (lf 16711868569)) (node (lf 2056371) (lf 135804450734160) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957988797898440714) (lf 878300893853155356) (lf 882793493264105504) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 9371954879332323426328) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811278492) (lf 1135043461646352504) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329366109) (lf 8781370829800298774536) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218043535) (lf 900827139937992756) (lf 8781641078763290329156) (lf 122606218043535)) (node (lf 12953575599) (lf 9298113862040845713436) (lf 12953575599) (lf 12953575599)) (node (lf 15369789637) (lf 1071955127001006092) (lf 15369789637) (lf 15369789637)) (node (lf 3326221) (lf 8191048000041778364428) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79187223900077411688054791) (lf 3244369) (lf 882783596988366862) (lf 79187223900077411688054791)) (node (lf 6912598055) (lf 774704907478728732) (lf 6912598055) (lf 6912598055)) (node (lf 16040714383) (lf 1144046258022760488) (lf 16040714383) (lf 16040714383)) (node (lf 139104127393965) (lf 135800692457508) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520417976457) (lf 3219847) (lf 129757136912476) (lf 88520417976457)) (node (lf 1369129474180087848) (lf 1135033559599251558) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1117015867118911640) (lf 1080969476167958586) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980582645) (lf 5903588682303826657288) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025421) (lf 954870333990141982) (lf 8781641058972081029152) (lf 33537051025421)) (node (lf 16711622825) (lf 6420223628153316507676) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 738665113665699848) (lf 123710025162911) (lf 123710025162911)) (node (lf 69827243663455) (lf 8117450172732132589576) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10625612834976808796184) (lf 1135014320964337722) (lf 1071978764487606352) (lf 10625612834976808796184)) (node (lf 532537) (lf 6346436652957855711262) (lf 532537) (lf 532537)) (node (lf 1892455) (lf 1062947927880466446) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 8117306059743079727116) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110511187370119) (lf 3195229) (lf 10335256602) (lf 110511187370119)) (node (lf 11342766217) (lf 900812294115098664) (lf 11342766217) (lf 11342766217)) (node (lf 14698569875) (lf 8265006130714777223212) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058031) (lf 7986528316) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838725143) (lf 107213927612460) (lf 882790193923850266) (lf 5838725143)) (node (lf 11363716799950966136882) (lf 8264852997332330070040) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846151899) (lf 9150485886046581620800) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 639585918575034376) (lf 2089207) (lf 2089207))) (node (node (lf 990879889489084556) (lf 1008913530189774888) (lf 990882084149575716) (lf 990879889489084556)) (node (lf 33539064504349) (lf 8412490002516081475612) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 1062947927477813256) (lf 6510338129) (lf 6510338129)) (node (lf 8523817025) (lf 8707863076682223829000) (lf 8523817025) (lf 8523817025))) (node (node (lf 106113677893785) (lf 1035937878545055816) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940565910847266882) (lf 8264952079822667284510) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16711999657) (lf 1466438) (lf 16711999657) (lf 16711999657)) (node (lf 3375401) (lf 990868890010042380) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 999876089399083020) (lf 90117)) (node (lf 106113677861009) (lf 1144024269602144328) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 8412553054010376405022) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711983305) (lf 974928) (lf 16711983305) (lf 16711983305))) (node (node (lf 110512261177481) (lf 3277151) (lf 122056126218266) (lf 110512261177481)) (node (lf 12550791341) (lf 810742500590780460) (lf 12550791341) (lf 12550791341)) (node (lf 12544308438262509879364) (lf 8412616112101741101100) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372026984762366017742) (lf 107756837699635) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642899) (lf 109960827043851) (lf 8117450182627737239578) (lf 14429642899)) (node (lf 134152566751396) (lf 8486258962213521129496) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332555817045) (lf 9298167925027583557696) (lf 53332555817045) (lf 53332555817045)) (node (lf 2040053) (lf 8781289765007005958152) (lf 2040053) (lf 2040053))) (node (node (lf 52229017165851) (lf 1135014319756378152) (lf 999889283538616356) (lf 52229017165851)) (node (lf 35738221977645) (lf 8486285986010308657180) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321697) (lf 12013633548) (lf 6510321697) (lf 6510321697)) (node (lf 8120967233) (lf 6051171644292049518604) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1597575) (lf 3506487) (lf 122055320911886) (lf 1597575)) (node (lf 15235063971) (lf 1035951072684589152) (lf 15235063971) (lf 15235063971)) (node (lf 1646789) (lf 8264916056523206393896) (lf 1646789) (lf 1646789)) (node (lf 8255283307) (lf 98416626106394) (lf 8255283307) (lf 8255283307))) (node (node (lf 95118293082253) (lf 3441003) (lf 120957285662756) (lf 95118293082253)) (node (lf 59927477723173) (lf 864793392700719162) (lf 59927477723173) (lf 59927477723173)) (node (lf 14967038163) (lf 8412553062806469427246) (lf 14967038163) (lf 14967038163)) (node (lf 111830139851395718072385586) (lf 120952453644339) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715631349897) (lf 878307490654584856) (lf 738678304516898848) (lf 101715631349897)) (node (lf 1466519) (lf 9150422813661565763608) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 1144046261109768278) (lf 139103053766813) (lf 139103053766813)) (node (lf 9372081034554964132026) (lf 693629114774667272) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606352326811) (lf 900827139535339566) (lf 1071978764487606332) (lf 122606352326811)) (node (lf 4362592315) (lf 9150422815860589019164) (lf 4362592315) (lf 4362592315)) (node (lf 55531981545509) (lf 76973800472588) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424519) (lf 120955675049996) (lf 3424519) (lf 3424519)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 738668408241160206) (lf 13221601413)) (node (lf 125905424130181) (lf 136355549569144) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925339) (lf 9371810772940340330536) (lf 1925339) (lf 1925339)) (node (lf 1639370194860933164) (lf 1112511164489383968) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 113810124972175) (lf 3473779) (lf 130855037943876) (lf 113810124972175)) (node (lf 16040452263) (lf 131955757809750) (lf 16040452263) (lf 16040452263)) (node (lf 14295834777) (lf 7379562419573154644020) (lf 14295834777) (lf 14295834777)) (node (lf 2007157) (lf 130853897093200) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776339) (lf 963877533110681628) (lf 87966299504672) (lf 102815008776339)) (node (lf 3825541145) (lf 1144046256949018648) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 806221308240166920) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139548161054703836) (lf 8117306057544056471560) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140627843104910) (lf 131954483036212) (lf 130849266335814) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 9371954881531346681884) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 806232303759261710) (lf 16443613413) (lf 16443613413)) (node (lf 3293455) (lf 7231844329804901122060) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 8781532962685419290638) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 1134992877669023772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 22549364817) (lf 6862999537914772619308) (lf 22549364817) (lf 22549364817)) (node (lf 9298226494919463764140) (lf 990882084149420068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87970662154376) (lf 3408255) (lf 720660606801412122) (lf 87970662154376)) (node (lf 483379) (lf 6198808653873847435288) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 9150593969139103825978) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 630578719991365640) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384602653) (lf 131954482855966) (lf 990882084149493796) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 8486258964412544385052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 882780298319126536) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578693311) (lf 990866690986786824) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 88521357631641) (lf 1008913531800387648) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953567392) (lf 6420241643651337650206) (lf 12953567392) (lf 12953567392)) (node (lf 13208400238163494748198) (lf 12013797408) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522847) (lf 76970512056332) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286727) (lf 3260721) (lf 8707854071681992327180) (lf 286727)) (node (lf 7084274890716363292816) (lf 1035944475614822484) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8412670170696942895236) (lf 8265105202209998159902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081577) (lf 16577691740) (lf 16712081577) (lf 16712081577))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 10737909792) (lf 7379454317793297612932)) (node (lf 128654538801314) (lf 963864887921655852) (lf 128654538801314) (lf 128654538801314)) (node (lf 14295916741) (lf 9298113870836938735660) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762097385646) (lf 107764152664132) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 123158389719136) (lf 990876586591436826) (lf 1253401)) (node (lf 516147) (lf 6862972505321892069400) (lf 516147) (lf 516147)) (node (lf 68725718605853) (lf 1144046259633373248) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 9127297032) (lf 8389615707) (lf 8389615707))) (node (node (lf 52229017165839) (lf 878307491996762156) (lf 8707854084876131860516) (lf 52229017165839)) (node (lf 68723839311917) (lf 9371729701549977747484) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212065) (lf 806232303625043980) (lf 123710025212065) (lf 123710025212065)) (node (lf 1729451534196670528) (lf 639588118269378572) (lf 1729451534196670528) (lf 1729451534196670528)))) (node (node (node (lf 873787397950718084) (lf 3440955) (lf 693632411967373326) (lf 873787397950718084)) (node (lf 29140078370853) (lf 1135030264486920288) (lf 29140078370853) (lf 29140078370853)) (node (lf 876611) (lf 9150368779262130241576) (lf 876611) (lf 876611)) (node (lf 16040960235) (lf 738678303241830432) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907479523460) (lf 3260781) (lf 13153894460) (lf 774704907479523460)) (node (lf 15906218149) (lf 1008911879311720512) (lf 15906218149) (lf 15906218149)) (node (lf 14430150857) (lf 8486529190285791756334) (lf 14430150857) (lf 14430150857)) (node (lf 2007251) (lf 122057803939910) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635278472) (lf 1026927927625547800) (lf 8707601881097975398432) (lf 828750302635278472)) (node (lf 1368215) (lf 9371810764144247308312) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 1144046261780856928) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019261) (lf 720650711196762120) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122606352326799) (lf 1026927929101942830) (lf 1071964470836248644) (lf 122606352326799)) (node (lf 4228341807) (lf 1080969474154692636) (lf 4228341807) (lf 4228341807)) (node (lf 64328208785445) (lf 76973800554508) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293449) (lf 5903651734897633214476) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 8117306060842591354894) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 139654084452478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758931085) (lf 9298167911833444024360) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091627) (lf 90163980427300) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927828394321764486) (lf 3375481) (lf 15838576710) (lf 927828394321764486)) (node (lf 131403384938639) (lf 131956428898400) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950489) (lf 9298023803242437673012) (lf 16711950489) (lf 16711950489)) (node (lf 8121131061) (lf 1071977669606621276) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952629915) (lf 131954482839580) (lf 1071944679626948640) (lf 981886983952629915)) (node (lf 12416622761) (lf 6862900449926877265948) (lf 12416622761) (lf 12416622761)) (node (lf 12913288357932669026390) (lf 9127223304) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1139548161054703836) (lf 882780298319200264) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 35736342749209) (lf 878307492936286266) (lf 1062971565098647622) (lf 35736342749209)) (node (lf 1581121) (lf 9298194926834138529820) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 882803942785318926) (lf 16443547813) (lf 16443547813)) (node (lf 3490067) (lf 8191075021639542636556) (lf 3490067) (lf 3490067)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 990869989521752078) (lf 40134926082057)) (node (lf 3825541157) (lf 963857191340261406) (lf 3825541157) (lf 3825541157)) (node (lf 6107619411) (lf 1080962878158569516) (lf 6107619411) (lf 6107619411)) (node (lf 1648386740300103782) (lf 1062947929356861476) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 14161240211) (lf 3277185) (lf 8707583863400931000346) (lf 14161240211)) (node (lf 1532083) (lf 8264843990133075312664) (lf 1532083) (lf 1532083)) (node (lf 6107586587) (lf 9150620990736868098106) (lf 6107586587) (lf 6107586587)) (node (lf 16443416757) (lf 8781280757807751200776) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223397517) (lf 878296496611885096) (lf 882795691616272420) (lf 88521223397517)) (node (lf 16845856923) (lf 9371702679952213475356) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161129118) (lf 98415418146824) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148555360443547838) (lf 990866690986868744) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88521357598865) (lf 1116999922857476160) (lf 88521357598865) (lf 88521357598865)) (node (lf 581699) (lf 7895981169550786134046) (lf 581699) (lf 581699)) (node (lf 1108016365720846502) (lf 16577232932) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326241) (lf 882782497476739084) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 84671925010446) (lf 548899)) (node (lf 8265006124671624741008) (lf 1144030866671910996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736542807803314182) (lf 9150593953745941037086) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117024664420122792) (lf 16577822828) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 122891) (lf 3539301) (lf 120957017227296) (lf 122891)) (node (lf 1417261) (lf 1135001673762045996) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 1080987067414741036) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007733) (lf 999906881429028932) (lf 1007733) (lf 1007733))) (node (node (lf 1261025489527685128) (lf 16107724944) (lf 1062934181703188506) (lf 1261025489527685128)) (node (lf 93696104730989123072213014) (lf 8412526029114077249560) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 9298167929425630068808) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 120955406614536) (lf 17114833147) (lf 17114833147))) (node (node (lf 52231030431759) (lf 1008913530458210348) (lf 8781713118765142343716) (lf 52231030431759)) (node (lf 68723570810909) (lf 8264952078723155656732) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 1112479277309526028) (lf 6913040483) (lf 6913040483)) (node (lf 3227907) (lf 8781289767206029213708) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3309885) (lf 6051252710184853962766) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 1117018065000661092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679555) (lf 9150395800859894513704) (lf 1679555) (lf 1679555)) (node (lf 16040943843) (lf 98417028595744) (lf 16040943843) (lf 16040943843))) (node (node (lf 918828892453707908) (lf 3211631) (lf 14898937916) (lf 918828892453707908)) (node (lf 1433647) (lf 1144019868133081152) (lf 1433647) (lf 1433647)) (node (lf 16711950551) (lf 7084387492795500675124) (lf 16711950551) (lf 16711950551)) (node (lf 2023603) (lf 130853897093190) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 1144021517937393688) (lf 990879885126238240) (lf 50031738740763)) (node (lf 1515577) (lf 1080987066072563736) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344076) (lf 9150621013826612281444) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389501021) (lf 8117288043145546956808) (lf 8389501021) (lf 8389501021))) (node (node (lf 105014032031887) (lf 1135014320159031342) (lf 1071964470836330564) (lf 105014032031887)) (node (lf 8523341871) (lf 8265042150715703230492) (lf 8523341871) (lf 8523341871)) (node (lf 13134604253569890156580) (lf 999897532962947084) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244301) (lf 693631313126834188) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 882783596854083598) (lf 2617368583)) (node (lf 1368103) (lf 783709907710230552) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 9150620980841263448104) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 882803944261713956) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 3506553) (lf 15838576720) (lf 79724190736521)) (node (lf 4362461229) (lf 1135032460087623780) (lf 4362461229) (lf 4362461229)) (node (lf 1117015867253227672) (lf 9298276004821570879540) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 7852564565) (lf 5239505895649074839560) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 878294296917508126) (lf 1071944679627030560) (lf 18143888236557)) (node (lf 12953526425) (lf 8486213928416270598172) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 806232303356608520) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523735135) (lf 1071931485487333384) (lf 8523735135) (lf 8523735135))) (node (node (lf 53328528777241) (lf 1026927929907249210) (lf 1062970465587003472) (lf 53328528777241)) (node (lf 4362575905) (lf 9298275991627431346204) (lf 4362575905) (lf 4362575905)) (node (lf 130307497435301) (lf 98415820800014) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522841) (lf 7231862344203410636812) (lf 3522841) (lf 3522841)))) (node (node (node (lf 84122371432583) (lf 3473751) (lf 8781713106670514438158) (lf 84122371432583)) (node (lf 10920724715757726105608) (lf 810740301567524904) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14698586323) (lf 9297996777246626889772) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 135802839924796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838675991) (lf 107212988088350) (lf 738675006653104154) (lf 5838675991)) (node (lf 33538930286629) (lf 9150287705672744402968) (lf 33538930286629) (lf 33538930286629)) (node (lf 16846135515) (lf 7896107289032050409536) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 6051171642093026263048) (lf 974951) (lf 974951))) (node (node (lf 87971467575436) (lf 900827139132686376) (lf 8707745998485074772004) (lf 87971467575436)) (node (lf 35738222026781) (lf 7379472334386467536924) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051153) (lf 1112510063367127048) (lf 53332690051153) (lf 53332690051153)) (node (lf 8523849825) (lf 8191345235418162102280) (lf 8523849825) (lf 8523849825))) (node (node (lf 123705863954577) (lf 963880284506996808) (lf 123705863954577) (lf 123705863954577)) (node (lf 1859779) (lf 8264925058224903012382) (lf 1859779) (lf 1859779)) (node (lf 16712081639) (lf 13154803780) (lf 16712081639) (lf 16712081639)) (node (lf 3227941) (lf 8707745985290935238668) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 107761669537806) (lf 1335429)) (node (lf 6644080675) (lf 1117010368419266646) (lf 6644080675) (lf 6644080675)) (node (lf 40136939708425) (lf 9150620975343705309214) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664285675688) (lf 84670381785114) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1206988890263601156) (lf 3457383) (lf 11006345252) (lf 1206988890263601156)) (node (lf 4094009357) (lf 864790094165835828) (lf 4094009357) (lf 4094009357)) (node (lf 52232641372183) (lf 1117024660526923820) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007715) (lf 1071964475467087940) (lf 1007715) (lf 1007715))) (node (node (lf 1261038684137005064) (lf 878287699444989976) (lf 8707863086577828479002) (lf 1261038684137005064)) (node (lf 1515671) (lf 7896044216647034552344) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 9372081006510169096264) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816747) (lf 6051225685288554807304) (lf 17114816747) (lf 17114816747))) (node (node (lf 86441664369572064459407374) (lf 1135014320024813612) (lf 1071964470836232252) (lf 86441664369572064459407374)) (node (lf 95509714830349899919622172) (lf 9150395794262824747036) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8634112179769926238370) (lf 882803942651101196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3514795) (lf 9395732492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 8117288046444081840142) (lf 9463472261)) (node (lf 88255274414894044227608580) (lf 1117019164512288870) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1794255) (lf 7379562412976084877352) (lf 1794255) (lf 1794255)) (node (lf 2056427) (lf 98417028677664) (lf 2056427) (lf 2056427))) (node (node (lf 1215997190170861578) (lf 3482023) (lf 13153992772) (lf 1215997190170861578)) (node (lf 7449600047) (lf 1117002668415320136) (lf 7449600047) (lf 7449600047)) (node (lf 15101239497) (lf 8486340042399976734772) (lf 15101239497) (lf 15101239497)) (node (lf 1859795) (lf 122057803939920) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 878304192388087836) (lf 8117450185926272122912) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 8486529178191163850776) (lf 8120639541) (lf 8120639541)) (node (lf 9298154428528259072156) (lf 1144050660901109880) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68726792364093) (lf 738665109706276872) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122608365592719) (lf 954870335466537012) (lf 8781650085962545086532) (lf 122608365592719)) (node (lf 12953575583) (lf 8486511165991677591580) (lf 12953575583) (lf 12953575583)) (node (lf 15369789605) (lf 1112519959240359948) (lf 15369789605) (lf 15369789605)) (node (lf 3162383) (lf 8707556834106585333772) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3260753) (lf 882783597659455502) (lf 9597689991)) (node (lf 11745435815) (lf 783712106733486108) (lf 11745435815) (lf 11745435815)) (node (lf 130856783569038) (lf 9298275998224501112872) (lf 130856783569038) (lf 130856783569038)) (node (lf 9298240007368016167116) (lf 90165322604580) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 720655664502898824) (lf 3416479) (lf 130856648556636) (lf 720655664502898824)) (node (lf 167128854790184) (lf 136355549151352) (lf 167128854790184) (lf 167128854790184)) (node (lf 1794139) (lf 9298023806540972556346) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 6051162634893771505672) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069837) (lf 963877533244899358) (lf 8707863089876363362336) (lf 51129237069837)) (node (lf 16711622809) (lf 6641584557038233780252) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862863) (lf 1112479277041090568) (lf 140202833862863) (lf 140202833862863)) (node (lf 69826438225983) (lf 8191237149027105013768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10625756950164884652056) (lf 1144021520219095098) (lf 1071986461069115472) (lf 10625756950164884652056)) (node (lf 532513) (lf 6641584558137745408030) (lf 532513) (lf 532513)) (node (lf 61029808365639) (lf 10335182874) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490077) (lf 8191093036038052151308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454789) (lf 3277149) (lf 107762474844186) (lf 92918464454789)) (node (lf 12416524453) (lf 1008898685172187176) (lf 12416524453) (lf 12416524453)) (node (lf 8043744303020015894674) (lf 1080969475228434476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735759) (lf 120958292295740) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671562903) (lf 107214061830190) (lf 990876586591354906) (lf 10671562903)) (node (lf 11363716797751741530148) (lf 9297870665461944008728) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070875) (lf 9298059838636526469184) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 639585919246123016) (lf 2023655) (lf 2023655))) (node (node (lf 120956816408716) (lf 1026927928699289640) (lf 999889283538534436) (lf 120956816408716)) (node (lf 68723570860085) (lf 1080958479038251036) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 1071955126732570632) (lf 53332689952801) (lf 53332689952801)) (node (lf 8523620417) (lf 8781650052977196253192) (lf 8523620417) (lf 8523620417))) (node (node (lf 123705863938201) (lf 131954817695755) (lf 123705863938201) (lf 123705863938201)) (node (lf 11953868501719538221060) (lf 8412526032412612132894) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15503794345) (lf 974918) (lf 15503794345) (lf 15503794345)) (node (lf 3424553) (lf 999876089399001100) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 1062926485121794060) (lf 155653)) (node (lf 123705863905425) (lf 963886881576763476) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 8486340030305348829214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711983273) (lf 2023504) (lf 16711983273) (lf 16711983273))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 129752707727386) (lf 6198790635083801870468)) (node (lf 15772016813) (lf 864785696119324716) (lf 15772016813) (lf 15772016813)) (node (lf 1531287651155091538) (lf 1080973873275011116) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9372026984762366017710) (lf 107764152582212) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429708439) (lf 109964250185800) (lf 8707745992987516633114) (lf 14429708439)) (node (lf 466995) (lf 9150341748868272947224) (lf 466995) (lf 466995)) (node (lf 68725987057755) (lf 9371954901322555981888) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039993) (lf 84671522357256) (lf 2039993) (lf 2039993))) (node (node (lf 18144022421519) (lf 1144021519011135528) (lf 1062939679261327396) (lf 18144022421519)) (node (lf 35738221977629) (lf 1080959578549895196) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510223393) (lf 16577036300) (lf 6510223393) (lf 6510223393)) (node (lf 1729451534465302624) (lf 639588116927201292) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1335443) (lf 3522871) (lf 129751902421006) (lf 1335443)) (node (lf 1368227) (lf 131956428505099) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 6641611585233067819048) (lf 13490495625) (lf 13490495625)) (node (lf 7449960547) (lf 990890334647713818) (lf 7449960547) (lf 7449960547))) (node (node (lf 112710479126669) (lf 3178861) (lf 122056797306916) (lf 112710479126669)) (node (lf 59926403915789) (lf 131953878761530) (lf 59926403915789) (lf 59926403915789)) (node (lf 14967038103) (lf 9150422825756193669166) (lf 14967038103) (lf 14967038103)) (node (lf 2023669) (lf 120958292295750) (lf 2023669) (lf 2023669))) (node (node (lf 10805780617) (lf 900827138058944536) (lf 738678305187987488) (lf 10805780617)) (node (lf 1564839) (lf 9297996766251510611992) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 9150621011627589025888) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 8191047997842755108872) (lf 2072701) (lf 2072701))) (node (node (lf 88521357582479) (lf 954870335063883822) (lf 107757508804676) (lf 88521357582479)) (node (lf 4362592303) (lf 7379562406379015110684) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918533) (lf 135799081844748) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178761) (lf 122055186694156) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 7231862345302922264590) (lf 13221798021)) (node (lf 125906229502117) (lf 138554572242955) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398220994) (lf 8486511172588747358248) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639378441399517228) (lf 1062947929088426016) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 113811198713999) (lf 3506547) (lf 655430) (lf 113811198713999)) (node (lf 12819226767) (lf 1144031962760986710) (lf 12819226767) (lf 12819226767)) (node (lf 16711852185) (lf 8265006135112823734324) (lf 16711852185) (lf 16711852185)) (node (lf 8389599349) (lf 135805658841168) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073901723) (lf 1008913529384468508) (lf 990879885126320160) (lf 120409073901723)) (node (lf 8120639529) (lf 9372080980121890029592) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 630578722608611336) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105000128748) (lf 8191093033839028895752) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8191210140627843072142) (lf 1116999922052169780) (lf 999920069864292422) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 8486529180390187106332) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 1112477078420455438) (lf 15906676933) (lf 15906676933)) (node (lf 3326223) (lf 720652910891106316) (lf 3326223) (lf 3326223)))) (node (node (node (lf 747680011046158471) (lf 3391829) (lf 990869989521670158) (lf 747680011046158471)) (node (lf 1384489) (lf 1144000076923781148) (lf 1384489) (lf 1384489)) (node (lf 184724396580936) (lf 7084360466799689891884) (lf 184724396580936) (lf 184724396580936)) (node (lf 9298240007367613317292) (lf 990882085961695268) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812127763) (lf 3441023) (lf 7231844337501482516506) (lf 1812127763)) (node (lf 417827) (lf 6641530511643681980440) (lf 417827) (lf 417827)) (node (lf 6376087635) (lf 9298167921729048674362) (lf 6376087635) (lf 6376087635)) (node (lf 16980549813) (lf 8117197971152999383048) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569869) (lf 1116999920575774750) (lf 999889283538452516) (lf 51131384569869)) (node (lf 11585104751532957909018) (lf 1080956280014962716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194702) (lf 882803942382665736) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140203773386943) (lf 999873890375745544) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357631633) (lf 1026927930309902400) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115624272032) (lf 6641602572536254922782) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400242012120989734) (lf 11006271524) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3178785) (lf 990868890009960460) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3309873) (lf 8781641047976964751372) (lf 548871)) (node (lf 8264866511433774596240) (lf 131955624009812) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8412670172895966150788) (lf 8412724190796216795166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16174882985) (lf 15838576691) (lf 16174882985) (lf 16174882985))) (node (node (lf 7379454317793767399558) (lf 3375461) (lf 107762877497376) (lf 7379454317793767399558)) (node (lf 128655344124076) (lf 1008900884195442732) (lf 128655344124076) (lf 128655344124076)) (node (lf 14832804037) (lf 8265105209906579554348) (lf 14832804037) (lf 14832804037)) (node (lf 9372022478413690945710) (lf 135802840023108) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143619768329) (lf 125357412974692) (lf 999883785980395546) (lf 18143619768329)) (node (lf 417831) (lf 6862999526919656341528) (lf 417831) (lf 417831)) (node (lf 68725987057749) (lf 9298276011418640646208) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 107761266884616) (lf 8389615675) (lf 8389615675))) (node (node (lf 17044242358287) (lf 900827139401121836) (lf 8781641061171104284708) (lf 17044242358287)) (node (lf 68723839311901) (lf 6862999529118679597084) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321377) (lf 720652914179440652) (lf 15101321377) (lf 15101321377)) (node (lf 1729450434685042752) (lf 8117206980551277395980) (lf 1729450434685042752) (lf 1729450434685042752)))) (node (node (node (lf 1089541) (lf 3506491) (lf 7231817309306648477710) (lf 1089541)) (node (lf 55528357437477) (lf 1144037463741677664) (lf 55528357437477) (lf 55528357437477)) (node (lf 876635) (lf 6862999535715749363752) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 806234503990509600) (lf 15906726115) (lf 15906726115))) (node (node (lf 918820095555379332) (lf 3309933) (lf 573500) (lf 918820095555379332)) (node (lf 15906218125) (lf 1026926277821235264) (lf 15906218125) (lf 15906218125)) (node (lf 16711868629) (lf 9150620984139798331438) (lf 16711868629) (lf 16711868629)) (node (lf 2007219) (lf 135804584968262) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 131954482806808) (lf 8781388857392947822624) (lf 1269787)) (node (lf 2023591) (lf 7896161310237346398232) (lf 2023591) (lf 2023591)) (node (lf 139103053717709) (lf 9298276029010826690656) (lf 139103053717709) (lf 139103053717709)) (node (lf 8389566573) (lf 7231844327605877866504) (lf 8389566573) (lf 8389566573))) (node (node (lf 122608365609119) (lf 1035935128356700206) (lf 990899676335702084) (lf 122608365609119)) (node (lf 4228341791) (lf 9150449837458353291292) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418382426180) (lf 135799081926668) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326217) (lf 6051225687487578062860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 8191093037137563779086) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 1135043458626453624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906611405) (lf 9371954888128416448552) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 98417297031204) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927837190414786694) (lf 3408249) (lf 15972810822) (lf 927837190414786694)) (node (lf 131404458745999) (lf 1117015862554853472) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711753881) (lf 1080987067951611956) (lf 16711753881) (lf 16711753881)) (node (lf 8389566565) (lf 1112519964609069148) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983818403986) (lf 1116999920441557020) (lf 990879885126402080) (lf 981886983818403986)) (node (lf 12416622745) (lf 7084261378811794538524) (lf 12416622745) (lf 12416622745)) (node (lf 12913153249393756520478) (lf 12013600776) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 139104597410012) (lf 74771488800776) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 53328528793625) (lf 900827140340645946) (lf 1071978764487606342) (lf 53328528793625)) (node (lf 532543) (lf 1117024659453181980) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 1112496869630050318) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 8707583855704349605900) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061028098481635332) (lf 3359063) (lf 8191345238716696985614) (lf 9740061028098481635332)) (node (lf 2751766537) (lf 1008893187614048286) (lf 2751766537) (lf 2751766537)) (node (lf 5839151123) (lf 9297969755648862617644) (lf 5839151123) (lf 5839151123)) (node (lf 1648378493627318318) (lf 1071955128611618852) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 945853788618670227) (lf 3309953) (lf 738675005310926874) (lf 945853788618670227)) (node (lf 1466531) (lf 8412417942723020161048) (lf 1466531) (lf 1466531)) (node (lf 8255135771) (lf 9298194943326812946490) (lf 8255135771) (lf 8255135771)) (node (lf 9298276040562678857908) (lf 78074452492296) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506840682651) (lf 878300894658461736) (lf 882795692287361060) (lf 121506840682651)) (node (lf 1126004372998078618) (lf 6641602571436743295004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918370892693662) (lf 135798813491208) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148553160883421374) (lf 999873890375827464) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 106113677910169) (lf 1135014321366990912) (lf 106113677910169) (lf 106113677910169)) (node (lf 680003) (lf 8264916051025648255006) (lf 680003) (lf 680003)) (node (lf 16175128805) (lf 491571) (lf 16175128805) (lf 16175128805)) (node (lf 3359011) (lf 882782498147827724) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 87970459942926) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 1008923977362178134) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027736550504384708614) (lf 9298167906335885885470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080990369708572840) (lf 16577839214) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 221195) (lf 3359079) (lf 122056528871456) (lf 221195)) (node (lf 4094009381) (lf 1144008873016803372) (lf 4094009381) (lf 4094009381)) (node (lf 1098999269653364932) (lf 9150593961442522431532) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958563) (lf 1112511166905303108) (lf 958563) (lf 958563))) (node (node (lf 1261038684137005078) (lf 136352529252472) (lf 1071941381092147226) (lf 1261038684137005078)) (node (lf 1515699) (lf 8486313005409049673752) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 9371954905720602493000) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 122054918258696) (lf 16980599019) (lf 16980599019))) (node (node (lf 86440483642843358226989070) (lf 1026927928967725100) (lf 107756837699644) (lf 86440483642843358226989070)) (node (lf 68723570745373) (lf 8412526031313100505116) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181475939) (lf 98415686418444) (lf 7181475939) (lf 7181475939)) (node (lf 3252619) (lf 84671790792716) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 720654009731645454) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 1135032463510175844) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1794253) (lf 7084387486198430908456) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 135800423940128) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 3285391) (lf 15838576700) (lf 1171471)) (node (lf 3154436111) (lf 954873081829687368) (lf 3154436111) (lf 3154436111)) (node (lf 15101255833) (lf 7379535397975390371892) (lf 15101255833) (lf 15101255833)) (node (lf 2056419) (lf 135805658841158) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 878288799225069596) (lf 1071944679626866720) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 9150593950447406153752) (lf 4362543157) (lf 4362543157)) (node (lf 8265136760400524181660) (lf 1144046262183510118) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389500989) (lf 8191075019440519381000) (lf 8389500989) (lf 8389500989))) (node (node (lf 122606218076303) (lf 878304193998700596) (lf 8191345268403510935620) (lf 122606218076303)) (node (lf 8523341855) (lf 1080973872201269276) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418382180388) (lf 1112511163147206668) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260685) (lf 693631313797922828) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 78070023684110) (lf 4764852231)) (node (lf 3154452519) (lf 1134990678645768216) (lf 3154452519) (lf 3154452519)) (node (lf 16040845519) (lf 1117024660258488360) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590605) (lf 1112496871106445348) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520417992845) (lf 3539321) (lf 15972810832) (lf 88520417992845)) (node (lf 4362461225) (lf 1144039659342381156) (lf 4362461225) (lf 4362461225)) (node (lf 1117010369560772760) (lf 8265006138411358617658) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 7852564533) (lf 76974940848136) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 878300893987373086) (lf 8191345248612301635616) (lf 33537319477275)) (node (lf 16711688377) (lf 9150296715071022415900) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 1112477078017802248) (lf 123710025195679) (lf 123710025195679)) (node (lf 8523735103) (lf 882780298453483528) (lf 8523735103) (lf 8523735103))) (node (node (lf 53330676293661) (lf 131954483085370) (lf 1071977664975962192) (lf 53330676293661)) (node (lf 532541) (lf 9372062967922403770396) (lf 532541) (lf 532541)) (node (lf 134705543946405) (lf 990890333842407438) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162395) (lf 738667309400621068) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 87971265249306) (lf 92918464454791)) (node (lf 92919941079177) (lf 837761899331797032) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916691) (lf 7379562415175108132908) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 4698112051) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080563219) (lf 107213659177000) (lf 8117306067439661121562) (lf 2080563219)) (node (lf 64325255864357) (lf 9297861658262689251352) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832853147) (lf 8265042170506912530496) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 639585917903945736) (lf 974935) (lf 974935))) (node (node (lf 990879889489084556) (lf 954870334661230632) (lf 8781532974780047196196) (lf 990879889489084556)) (node (lf 68723839311931) (lf 7822194192156302082076) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338141) (lf 999897532694511624) (lf 6510338141) (lf 6510338141)) (node (lf 8523849793) (lf 8707854069482969071624) (lf 8523849793) (lf 8523849793))) (node (node (lf 123708011454623) (lf 1008916280780783688) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 9150368773764572102686) (lf 1613893) (lf 1613893)) (node (lf 16175128777) (lf 16577495108) (lf 16175128777) (lf 16175128777)) (node (lf 3309861) (lf 8781532961585907662860) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 9530032142) (lf 1597573)) (node (lf 10699552943005363372067) (lf 1135024766928781398) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 44535120453641) (lf 9298194927933650157598) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 135800021286938) (lf 1925227) (lf 1925227))) (node (node (lf 1206988891270258698) (lf 3506535) (lf 107763145932836) (lf 1206988891270258698)) (node (lf 7315365933) (lf 900818891184865332) (lf 7315365933) (lf 7315365933)) (node (lf 12618104422856248672278) (lf 1135039059036438572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007699) (lf 1112519962998456388) (lf 1007699) (lf 1007699))) (node (node (lf 88520954929289) (lf 878296495538143256) (lf 8781713113267584204826) (lf 88520954929289)) (node (lf 2023609) (lf 8264979098121896673304) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 1080987070099095636) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816731) (lf 693629113432489992) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521357615255) (lf 1144021519279570988) (lf 120952453644348) (lf 88521357615255)) (node (lf 95509714816837451367415836) (lf 7084387479601361141788) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876069) (lf 1112496869495832588) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 107761535320076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 8191075022739054264334) (lf 11074084997)) (node (lf 125905424130211) (lf 1135033563021803622) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925327) (lf 8265006128515753967656) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 98417028759584) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 3359091) (lf 120959433146436) (lf 87420906365063)) (node (lf 7449468943) (lf 1135017066924834888) (lf 7449468943) (lf 7449468943)) (node (lf 16711950549) (lf 1080966177230372916) (lf 16711950549) (lf 16711950549)) (node (lf 1859763) (lf 135804584968272) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 878307490923020316) (lf 8191237162221244547104) (lf 87421711769747)) (node (lf 4362543145) (lf 9150620972045170425880) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976408625308) (lf 1144052859924365436) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852565098911132447113276) (lf 7231862342004387381256) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7010483411371519295630) (lf 1008913530995081268) (lf 120952453726278) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 1080987066340999196) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681093) (lf 9529876494) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211535) (lf 8781343810401557757964) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134560903) (lf 3293521) (lf 8117450176030667472910) (lf 10134560903)) (node (lf 11745419427) (lf 864776900026302492) (lf 11745419427) (lf 11745419427)) (node (lf 184724396580936) (lf 9372062974519473537064) (lf 184724396580936) (lf 184724396580936)) (node (lf 9298240007368016167084) (lf 98417297195044) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79724123619464) (lf 3539325) (lf 129757271130206) (lf 79724123619464)) (node (lf 167130062766124) (lf 138554572406908) (lf 167130062766124) (lf 167130062766124)) (node (lf 6376104027) (lf 9150485882748046737466) (lf 6376104027) (lf 6376104027)) (node (lf 16712114389) (lf 630578718649188360) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569883) (lf 1008913529518686238) (lf 8781713116566119088160) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 7084306414808068325404) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 74770817638408) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457101795695841518534718) (lf 8707745983091911983112) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10625756967207516225564) (lf 900827140743299136) (lf 8707863122861712195676) (lf 10625756967207516225564)) (node (lf 106115624272032) (lf 6862945487022662680606) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029808136231) (lf 12013748250) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408159) (lf 8707601870102859120652) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110510650499205) (lf 3293533) (lf 10335338522) (lf 110510650499205)) (node (lf 11342749833) (lf 131952670801960) (lf 11342749833) (lf 11342749833)) (node (lf 1744981) (lf 9298023798844391161900) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 122052099407923) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893319) (lf 107214464483380) (lf 1071941381091983386) (lf 10268893319)) (node (lf 101167217918116) (lf 6641584554839210524696) (lf 101167217918116) (lf 101167217918116)) (node (lf 14698569883) (lf 9371846814931498893376) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 8117206978352254140424) (lf 2023639) (lf 2023639))) (node (node (lf 120957017759884) (lf 1035935127954047016) (lf 1062939679261245476) (lf 120957017759884)) (node (lf 33539064438813) (lf 9297933718055750565916) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338081) (lf 1112519958971924488) (lf 6510338081) (lf 6510338081)) (node (lf 8389599329) (lf 8781713103371979554824) (lf 8389599329) (lf 8389599329))) (node (node (lf 106113677893777) (lf 131954818703432) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940559313576148996) (lf 8486313008707584557086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712081637) (lf 2023494) (lf 16712081637) (lf 16712081637)) (node (lf 3457321) (lf 1062926485121712140) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 1071933684510752780) (lf 286725)) (node (lf 123708011454617) (lf 1008922877850550356) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 9150422816960100646942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369576617) (lf 14764703795) (lf 15369576617) (lf 15369576617))) (node (node (lf 7379382255801213173892) (lf 3342687) (lf 130852219371546) (lf 7379382255801213173892)) (node (lf 12550774947) (lf 900814493138354220) (lf 12550774947) (lf 12550774947)) (node (lf 1531287650685304900) (lf 9150485875051465343020) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8855513644349823500462) (lf 107760126050372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642887) (lf 116561319952468) (lf 8781532969282489057306) (lf 14429642887)) (node (lf 466983) (lf 7084324427007554584600) (lf 466983) (lf 466983)) (node (lf 68725718605909) (lf 1117024661869101120) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 87970057289736) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165847) (lf 878300894926897196) (lf 1071946878650286116) (lf 52229017165847)) (node (lf 68723839311925) (lf 9150368772665060474908) (lf 68723839311925) (lf 68723839311925)) (node (lf 12986944728738600452128) (lf 806229005090111500) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1729451534465302592) (lf 7231763265011608305676) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 1597587) (lf 3359035) (lf 130851414065166) (lf 1597587)) (node (lf 1859747) (lf 131956429316192) (lf 1859747) (lf 1859747)) (node (lf 13490495625) (lf 6862972514117985091624) (lf 13490495625) (lf 13490495625)) (node (lf 8255299691) (lf 1112510064575086618) (lf 8255299691) (lf 8255299691))) (node (node (lf 112711552868493) (lf 3195245) (lf 129753378816036) (lf 112711552868493)) (node (lf 59927477723149) (lf 1135009370343440442) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553951382) (lf 1080969475362652206) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056437) (lf 120954265763910) (lf 2056437) (lf 2056437))) (node (node (lf 12416458905) (lf 954870333587488792) (lf 8117306070738196004896) (lf 12416458905)) (node (lf 1564823) (lf 8265006119719660945432) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 1117024664016584800) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615725) (lf 8707556831907562078216) (lf 8389615725) (lf 8389615725))) (node (node (lf 122606352326807) (lf 963877534318641198) (lf 990899676335620164) (lf 122606352326807)) (node (lf 4362592287) (lf 7896071240443822080028) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918501) (lf 76971183071244) (lf 64328745918501) (lf 64328745918501)) (node (lf 3211529) (lf 129751768203276) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3211591) (lf 738668408912248846) (lf 1105927)) (node (lf 6641602578041397330052) (lf 138554572243011) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14832738501) (lf 1080987067146305576) (lf 14832738501) (lf 14832738501)) (node (lf 13429788191944845590572) (lf 1071955128343183392) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113811198828687) (lf 3539315) (lf 14764703814) (lf 113811198828687)) (node (lf 16040583343) (lf 1026943870007279712) (lf 16040583343) (lf 16040583343)) (node (lf 16711950537) (lf 8412580087702768582708) (lf 16711950537) (lf 16711950537)) (node (lf 8121131109) (lf 999920075568562268) (lf 8121131109) (lf 8121131109))) (node (node (lf 837756402579759250) (lf 1026927927893983260) (lf 999887084515278880) (lf 837756402579759250)) (node (lf 8120639513) (lf 6198817663272125448220) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 1112466082901360648) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105000128732) (lf 8707601867903835865096) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1318945) (lf 1135014320561684532) (lf 1062970465587003462) (lf 1318945)) (node (lf 17114325167) (lf 9150611967044938924060) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 806234502782550030) (lf 15906676901) (lf 15906676901)) (node (lf 3358995) (lf 720652911562194956) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1122313) (lf 3473749) (lf 999877188910628878) (lf 1122313)) (node (lf 2751782949) (lf 783713206245113886) (lf 2751782949) (lf 2751782949)) (node (lf 5839167571) (lf 7379508371979579588652) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1112510065246175268) (lf 1957999) (lf 1957999))) (node (node (lf 10109185075051814371347) (lf 3473791) (lf 720660608143589402) (lf 10109185075051814371347)) (node (lf 417811) (lf 7084252369413516525592) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 8486529196882861523002) (lf 8255168603) (lf 8255168603)) (node (lf 16443547861) (lf 8190984947447971807240) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164998020239958042) (lf 1135014319085289502) (lf 1062939679261163556) (lf 10478164998020239958042)) (node (lf 12819325083) (lf 9150341751067296202780) (lf 12819325083) (lf 12819325083)) (node (lf 8265145767599913156766) (lf 74771488727048) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1148555360443678942) (lf 1062924286098456584) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 106113677910173) (lf 1035935129564659776) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953518240) (lf 7084324430306089467934) (lf 12953518240) (lf 12953518240)) (node (lf 16040911075) (lf 12013830180) (lf 16040911075) (lf 16040911075)) (node (lf 3211553) (lf 1062926485121630220) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3326257) (lf 8707863078881247084556) (lf 286731)) (node (lf 8265006124671624773784) (lf 1117009268907638868) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 56630687899719) (lf 8486511167091189219358) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711753897) (lf 15839158380) (lf 16711753897) (lf 16711753897))) (node (node (lf 7379454317793767399556) (lf 3391845) (lf 10737991712) (lf 7379454317793767399556)) (node (lf 128655344107682) (lf 1026915282704957484) (lf 128655344107682) (lf 128655344107682)) (node (lf 16443482325) (lf 9371909854331165917228) (lf 16443482325) (lf 16443482325)) (node (lf 16175194349) (lf 990899682174271556) (lf 16175194349) (lf 16175194349))) (node (node (lf 31338296188937) (lf 126456924602470) (lf 990876586591518746) (lf 31338296188937)) (node (lf 417815) (lf 7896017195049270280216) (lf 417815) (lf 417815)) (node (lf 53332555767837) (lf 9372062987713613070400) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523833451) (lf 9127378952) (lf 8523833451) (lf 8523833451))) (node (node (lf 52228882915343) (lf 954870334929666092) (lf 8707863092075386617892) (lf 52228882915343)) (node (lf 33538661785629) (lf 7084360458003596869660) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101304993) (lf 1112477078286237708) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 8190993956846249820172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3195197) (lf 693632412638461966) (lf 872488965)) (node (lf 55528894308389) (lf 1035953271707844708) (lf 55528894308389) (lf 55528894308389)) (node (lf 1486246157188874250) (lf 7084360464600666636328) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 16846266603) (lf 1112479278651703328) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891648401540) (lf 3342701) (lf 655420) (lf 918828891648401540)) (node (lf 130303739076749) (lf 131954281414720) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150809) (lf 9298194936729743179822) (lf 14430150809) (lf 14430150809)) (node (lf 2056439) (lf 129754385449030) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 1116999920173121560) (lf 882793492458733600) (lf 32437673631771)) (node (lf 2023575) (lf 8265105198911463276568) (lf 2023575) (lf 2023575)) (node (lf 121510330736797) (lf 9372063005305799114848) (lf 121510330736797) (lf 121510330736797)) (node (lf 8389566557) (lf 720650711867850760) (lf 8389566557) (lf 8389566557))) (node (node (lf 87421577519247) (lf 131954482987054) (lf 999906875724660804) (lf 87421577519247)) (node (lf 8523341883) (lf 9298023790048298139676) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418382426148) (lf 990890333708189708) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178765) (lf 693631312455745548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 8707601871202370748430) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 1144050657881211000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832738445) (lf 8486529186987256873000) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823917) (lf 90167939924004) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837191354318991) (lf 3449251) (lf 14764703824) (lf 927837191354318991)) (node (lf 1071961176664227982) (lf 1144037460319125600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1117015867253227720) (lf 9298167918430513791028) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389566549) (lf 1071986465699643500) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983952621714) (lf 1135014318951071772) (lf 999887084515360800) (lf 981886983952621714)) (node (lf 16711622837) (lf 8264852999531353325596) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357932669026334) (lf 9127780360) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 2089087) (lf 990866690986704904) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293663) (lf 954870335869190202) (lf 1071986461069115462) (lf 53330676293663)) (node (lf 4362592289) (lf 1135039057962696732) (lf 4362592289) (lf 4362592289)) (node (lf 134706081079493) (lf 98415820718094) (lf 134706081079493) (lf 134706081079493)) (node (lf 3408153) (lf 8781370831999322030092) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205143286557491204) (lf 3408215) (lf 8707854072781503954958) (lf 9740205143286557491204)) (node (lf 31338833158153) (lf 1144001176435408926) (lf 31338833158153) (lf 31338833158153)) (node (lf 102157552558725185994768402) (lf 7084387488397454164012) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1648386740300103726) (lf 107764152565820) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1237015) (lf 107212585435160) (lf 7231862351899992031258) (lf 1237015)) (node (lf 1466515) (lf 8486204919017992585240) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 9298276008120105762874) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 5682236760618164142088) (lf 991351) (lf 991351))) (node (node (lf 121506572230797) (lf 878304193193394216) (lf 8117450188125295378468) (lf 121506572230797)) (node (lf 35738222026805) (lf 6862963500321660567580) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 990866690986631176) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9408965512754617893054) (lf 1062924286098538504) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954585) (lf 1144021520621748288) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 1080958479172468766) (lf 1614019) (lf 1614019)) (node (lf 16711999717) (lf 1466428) (lf 16711999717) (lf 16711999717)) (node (lf 3457315) (lf 8117450174931155845132) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 90169483231246) (lf 1106053)) (node (lf 1335331) (lf 1026938375871692886) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8486529181489698734110) (lf 1646665) (lf 1646665)) (node (lf 1117019166727536808) (lf 738675004706947098) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1155085) (lf 3408231) (lf 129753110380576) (lf 1155085)) (node (lf 3020201997) (lf 864786795630952494) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 9298167914032467279916) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 1062957276212330564) (lf 958547) (lf 958547))) (node (node (lf 1261038683667218440) (lf 138551552508028) (lf 8191345245313766752282) (lf 1261038683667218440)) (node (lf 1564857) (lf 9150395792063801491480) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 1135039060915486792) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599003) (lf 129751499767816) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614550798358) (lf 131954482970668) (lf 990899676335603772) (lf 86441664369572614550798358)) (node (lf 95507501207548606221221916) (lf 8486313007608072929308) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7181492323) (lf 135799081762828) (lf 7181492323) (lf 7181492323)) (node (lf 3326211) (lf 87970325725196) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 7231844330904412749838) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 1144039662764933220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925325) (lf 8486340035802906968104) (lf 1925325) (lf 1925325)) (node (lf 1958123) (lf 882803943993278496) (lf 1958123) (lf 1958123))) (node (node (lf 1215988393071165446) (lf 3309935) (lf 15972810812) (lf 1215988393071165446)) (node (lf 7449468967) (lf 1008916277358231624) (lf 7449468967) (lf 7449468967)) (node (lf 16711868617) (lf 8264979113515059462196) (lf 16711868617) (lf 16711868617)) (node (lf 2056403) (lf 120958292295760) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897477251082) (lf 878294296783290396) (lf 882793492593016864) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 9298167903037351002136) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811344028) (lf 9298276032309361573990) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389369917) (lf 8707583853505326350344) (lf 8389369917) (lf 8389369917))) (node (node (lf 122608365592731) (lf 878307492533633076) (lf 8707854102468317904964) (lf 122608365592731)) (node (lf 12953575611) (lf 9298059818845317169180) (lf 12953575611) (lf 12953575611)) (node (lf 15906676963) (lf 1112518859728715788) (lf 15906676963) (lf 15906676963)) (node (lf 3293453) (lf 8117261023746805940236) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 990869989521588238) (lf 4765048839)) (node (lf 6912548903) (lf 756690508969213980) (lf 6912548903) (lf 6912548903)) (node (lf 14966972559) (lf 1135039058768003112) (lf 14966972559) (lf 14966972559)) (node (lf 139104127590573) (lf 98417297113124) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520417992841) (lf 3187075) (lf 122060555403356) (lf 88520417992841)) (node (lf 4362444841) (lf 131956831551590) (lf 4362444841) (lf 4362444841)) (node (lf 1117015867253129368) (lf 8412580091001303466042) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 7852433461) (lf 5682227753418909384712) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521691) (lf 878307491057238046) (lf 8707854082677108604960) (lf 51129505521691)) (node (lf 12416524441) (lf 9297870667660967264284) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 806234502379896840) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523604031) (lf 882780299124572168) (lf 8523604031) (lf 8523604031))) (node (node (lf 53330676293657) (lf 1116999922454822970) (lf 1062971565098647632) (lf 53330676293657)) (node (lf 4362575905) (lf 9372080982320913285148) (lf 4362575905) (lf 4362575905)) (node (lf 9003074083391570215076) (lf 999897533097164814) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195163) (lf 738667310071709708) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110510650499207) (lf 3539287) (lf 90170288537626) (lf 110510650499207)) (node (lf 11342766245) (lf 864783497096069160) (lf 11342766245) (lf 11342766245)) (node (lf 14430134419) (lf 7822284272944942678060) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 12013060156) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080563207) (lf 94567664214060) (lf 8191093043734633545754) (lf 2080563207)) (node (lf 93091568025198314593337380) (lf 6346391613663047041048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 1080973874617188416) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 7231763262812585050120) (lf 2040055) (lf 2040055))) (node (node (lf 120957017759898) (lf 963877533915988008) (lf 90165322760228) (lf 120957017759898)) (node (lf 33539064504365) (lf 8264916049926136627228) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051105) (lf 1112511162878771208) (lf 53332690051105) (lf 53332690051105)) (node (lf 8523817057) (lf 8781641045777941495816) (lf 8523817057) (lf 8523817057))) (node (node (lf 88521223381137) (lf 1026930679290298440) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042054213) (lf 6862999530218191224862) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128745) (lf 573491) (lf 16175128745) (lf 16175128745)) (node (lf 3326245) (lf 76971183226892) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 9530114062) (lf 1204359)) (node (lf 11208532131) (lf 1144031966183538774) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 9298275992726942973982) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 882803943590625306) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 3539303) (lf 11006427172) (lf 9887652997285959254020)) (node (lf 7315234829) (lf 131953476108340) (lf 7315234829) (lf 7315234829)) (node (lf 12618104419007622332438) (lf 1144046258291195948) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811091) (lf 12013142086) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 878297595049787416) (lf 738678303845810208) (lf 10805780631)) (node (lf 1564851) (lf 8412553050711841521688) (lf 1564851) (lf 1564851)) (node (lf 139103322218715) (lf 1080987070233313366) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816699) (lf 7231817306008113594376) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357615247) (lf 878304193596047406) (lf 130849266253884) (lf 88521357615247)) (node (lf 95509714830349899516968988) (lf 8264979100320919928860) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162520133) (lf 76970511982604) (lf 59930162520133) (lf 59930162520133)) (node (lf 3358983) (lf 9395814412) (lf 3358983) (lf 3358983)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 8707583856803861233678) (lf 13221568645)) (node (lf 99517413531813) (lf 1144040762276560998) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794243) (lf 1080969474959999016) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 135800424103968) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96216999387271) (lf 3391859) (lf 122058944790596) (lf 96216999387271)) (node (lf 11142328850567594819598) (lf 1144024266179592264) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101239449) (lf 9150422829054728552500) (lf 15101239449) (lf 15101239449)) (node (lf 1728691) (lf 129754385449040) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 900827138327379996) (lf 8707745996286051516448) (lf 102815008792731)) (node (lf 4362543129) (lf 9298194924635115274264) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 9372081032898448162936) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 738665110377365512) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191075032088930599054) (lf 1026927929504596020) (lf 122052099571782) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 9150593952646429409308) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 12013649934) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244303) (lf 6051252709085342334988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3342673) (lf 8191237152325639897102) (lf 11208302727)) (node (lf 11745419399) (lf 1008892088102420508) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580936) (lf 9372080988917983051816) (lf 184724396580936) (lf 184724396580936)) (node (lf 8855504637150434525356) (lf 90167940087844) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87970662170764) (lf 3359103) (lf 130856782774366) (lf 87970662170764)) (node (lf 167130062749736) (lf 139654084034686) (lf 167130062749736) (lf 167130062749736)) (node (lf 6241869907) (lf 8486511182484352008250) (lf 6241869907) (lf 6241869907)) (node (lf 16712114357) (lf 7231754255613330292744) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477261) (lf 1026927928028200990) (lf 882795691481989156) (lf 33537319477261)) (node (lf 1531963) (lf 8264898035527627112476) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 98415417982984) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204578824415) (lf 8781532959386884407304) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10625756967207516225560) (lf 954870336271843392) (lf 8781713149551467921500) (lf 10625756967207516225560)) (node (lf 12953567416) (lf 8486258965512056012830) (lf 12953567416) (lf 12953567416)) (node (lf 13208400242012121219142) (lf 16577151002) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440927) (lf 8781388846397831544844) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187370117) (lf 3342685) (lf 10335420442) (lf 110511187370117)) (node (lf 12416524425) (lf 1144006673993547816) (lf 12416524425) (lf 12416524425)) (node (lf 51132995625029) (lf 9371810775139363586092) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507191861423) (lf 129754385449020) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429659287) (lf 107214867136570) (lf 882790194058133530) (lf 14429659287)) (node (lf 134152768102578) (lf 6862945483724127797272) (lf 134152768102578) (lf 134152768102578)) (node (lf 16846119067) (lf 1080987068756918336) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 8190993954647226564616) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 131954482937896) (lf 1071946878650204196) (lf 1302559)) (node (lf 68723570860077) (lf 7084333436405832597532) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 806222408020246540) (lf 6510321745) (lf 6510321745)) (node (lf 8389599297) (lf 78074720927756) (lf 8389599297) (lf 8389599297))) (node (node (lf 123705863938193) (lf 1117002671837872200) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681115941660810297348) (lf 9150395795362336374814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175112393) (lf 655411) (lf 16175112393) (lf 16175112393)) (node (lf 3506473) (lf 1071933684510670860) (lf 3506473) (lf 3506473)))))))
set_option maxRecDepth 524288 in
private def p41655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec31c86c0a72b016c06980cca6b30b249ac52e189de4b829c9c05b0076034c044539190be1fae41a87eaa71f18d431986c0a71b0f4c0ee538b85220084068538984d201c29c3c3ef007e1094204538587c62972936c2dd03ba0acc0bf80d090cb49b4432538389f6052a9c0c22705214dfe3b2856aa6fb1c64148537b926a07c449e535f80824d7a9bcc3f30d814dde31b9372a6eb18dc8be9373855230d29b8c22105114dbe1108246a6d305ac9b480ac905f2364417536d8aea14629b5c35107bd4da621a8148a6cf01049a7c221269d4d9627d814e906322d44185363853a0a6c7fe47b9906a1ee29b0c48d0a694d7e15480b28fd322d43f4535d900e0b7298bc63705224c5c146535b91b221e29acc6370d114d5e31b8291005211129aac2c9019d4d4e06a932f002e032a9a8c63708894d3e1548246a69b13bc2b5534b819e4d26068934780b6038a9a2c2c90c6e30d29a1c58b089e05c4277856b0a6a14e43af93418dc61d1299fc05b01a6032a99ec1630a314cee1f7844b00861734204533980b6035c065533786be4cd631b8290a66713ec0a4533198fa028c558532f889e0354996c17101594cae017809aa653119416f9327901a2172992c6fd0df215ba991c43508624c8637e86f90ac94c7e21b82c1044a0a2a98ec1bb078e034297fc1ab25fd4c6e211870509b2100c3085319805e01c23ecc8b50fb14c5e11082b0a62b08841485313807e022a988c2830d194c3e110824aa60b4c1404d530d8e760a9c0b2864523ea0272985c8ad10f94c26219930785de0bb40155305a3ea1912981c26d04654c069788242a5ff0b2406852fd8e4a191297dc2c901992036442880ca5f3067c0a452f78356159a95ec03725794bd600c92f388a202ca911c44d24454bc60d281a90661478612b91e0a5df160423248ad910a22b2976c44b016515b6022840a8ad315b421d8568a5d710f42218566a5d319ec3398444a4cb1be41e192648ed71be43b552e78e321d12972c03f084a102a971c2e9069a0bfa3ddc7bb11ae1e92970c58b0a71214e429842ea5bf20ec42b52dd8136117c96dc7b9106a217a96cc8c90f514b5e3de92d591b2229a969c60b09ad0d8e171812f06c54b461718362a59f0c6c18b81bc91bf238446f52cd89d2063c09a52cb864e0f92964c20107c54b1e0fe83e2a58b4aec04d52c38f7a20ee46c883aa583123420352bf8faa1eba95ec09907f64aee3dc883510854ae619581bca56f220446b8854a56b1bcc8f0482791c2209a959c15b20f54ac693482f8902742347ce815320f51e663cc881305f14abe2db86c0a55b03e4233849ea557070c17c52a98df2155c3b58327094d4a9e93782f8a54b0494043481985c60eb409786ef068e03c440c52a3824a083a950c4890d814a7e1dd83e4a4f31bbc19d9278a53b0f1c343527d8dc249f294dc35125230ef41ef486d8dde1b248f88701252221b291ac6e5060120660cb8313246a1f7a3cec79d10310be617082f8a5331be43898766a52f236c4325295a506045a949c2e906921b9417f481b86261c0440d929191c2232a947c79910520d823fec8bb0ff94a363288748a517143c0979080a5130e0c93d52878dc21d1a942c11925071e6c469430385d20c0a940c7130e8949fe174834905fd49f63268744a4f70d1437782e10d9608ac93cc70105ee070e93388cc837f06fc19381c2a4ef23643f35275a0f2056c85852738dca1d1a938c873113722ec44d526fa4d20452936c8db0f9d22f63e681148f431e8445e86a2a4d7492c3e652698f9e499e46d8812a4cb1c7c3b552638f42206c18947fb919e1fea44ac8e111294986851857f2141497e08a92038626480c3e6520ba41647c292ec16120e9496e35c8330a4b31ba41805257885204940455255883235a23e8c15b02a6424a3cdc79b0fa1494e17586f90e3e1b02180c2e9060149461d5924f8e1a0d861718360a49b10a4045524b91c221b2924c7130ed1491e7718edf08323b82922c631186b08841454c2f843e098a3a6c4f502910bf617482fc8e931d34353874887cf2d74617837918690f8e1f3831707c5490e6838d390eea34ea920c171247f010c056523d877a1daa91dc2af08a201040575239915220f6464883ca46f0c941ef44a18dea12828f5c04323d548d6467881ea467010c22580ae9007239c45d8802a46300d414b809b245f0b6c916c7b111b2201a3cac09b0f661e5441e83fca4571ed4914c8b510f5489e1f485a900720ff2912c4730d81488e3188444a44318ac222521f855a197a90ec8410feb22143fa521b89ee1b0290cc2bd0171485e31882ad0cc1485627d8444a3e700d48f9809b8122026a909c03904da106c908c04f00e102e604980b8a41f0d4c1f2520d893a482e351886f2413236c45f484591ae2112903c7f111b21e9a902c3131022480e470881aa403015405c51ff84fa02228fec3c90e2647ba8fdc7af23f3235c3dd411d823a0cc23eac8d70fa947de3eb88d90f7947d645688850f6d47ce11b87b30fe723243f94889911622228f8c467093947be37c855d0ed547b61e1871f06d9090e22c80d0847b08f4121802aa3d7112c20451e98df21a04130c2610bd503fe25380ff09b1479e05182b0a3cb0cd4170823107060bda8f1c6f30dea34821d2c3a3074a32928f0c5930bc12c5e19a833f162d) (ReplayFast.packedGroup 6 0x4852a25c425080d51262ce847d0819511e2138086a88b1ccc3225443a77e30d4159835f017247dc09c480987962022a18d43107f94d0e22a9342a883106c1fd543f824a0232a1ec041055202aa91fc44b247d16ee02492188447088c2dd543b911e225aa1cc58d0acd50de34685692843176424b8414a75b0acc068413789c604da9bfc2b115254d6632285d5885a14622e0c5c10baa1b02966c1911049142e96a842f0a16191295ec42701194ab60178098a4f3012405b51f1853e4caa2ddc5bb23c3179c2cd50e3809202e2476c3cb254523ae19888e18bd2098a46dc09b000202e246cc27d0115235e15e9200919f063c4518009801202da464c61f057a19ba463c58b09de11542b548c580921ebc8fc80b8918711649d6421d843a2082460c09125791e5601b879481ff1bf407f48198392206245fc6cb24f122ee1f49420916b11549bf48b18dea4ab2451c0952599228637991e08bc71bcc2f145e58de617922efc6f30bbd178637985e087f70fa41fd43ff87d20ffa200c3e908010fe61f483f887fb0fa41fe436585c60d9224ec6f50939222e37a91f08e031bbc380449f8dea127a3aec6f10eb910561f584148277025409d4139812a04e209bc095026d104e1f58412826b025409a40bb812602ea17bc2e105ed0bee17082fa816f024c05b441187d6104204cc09101310276048809c813f024404f483788b24d6241ac45721c5200641b88008fc720dc3f147d3906e1f4a411c8cf10451f2e46787ca8f23233c3c84797906a1e5a3fbc8350fed1f1641a87c4885f2364217401591b200523f8c8d90fe11e8e44587a290eb222c43a4869911621a23edc88b0fb5087645d821c912322ec448484b9176212a447c8db117d1e7e46d879e910b236c447482991b620a2314c8e10c511f1e47087c681cf2384073405991c20162440c88511d920ce442883288df22d42374861916a23aa3c9c8c90f25212646488488fdf235c3f7478f91ae1e3a428c8d71161213e46b88808d47231c351484d918a1a8a411c8c10d45208646186a28c532284314481f914618a2237c86108dd10be427842e903b214421747ef909a10ba189c82306251fb641083128f97207c18947c9903a0c4a10ec7ef04391f1e3f6821c81cf1f1c07347a38f96039a3cfc7c901cd01663cf80588f231e8c02c40158f2200523cbc79700291e4e3c980148f1f1e3c00a520181264802a1ac03f08114b961f792e4a4931be4924456d87de15b291ec6f924791d9e37c8766962f0d0458b476f8df21dba3b4c6f90ed111ee1f8847a880f0fbc203476d8df21db2076c2ef01d90bfe17482fe84c31bec13045eb8df617aa8f2c6d523c9166e1f9859a880b0fbc202440d87de1032205c3ef081510261f78408894f1bf4253449387de124a9fdc45927f549161559244a3c71bbc8f151eb87de47aaa19c47d0a69220e45a8882850f0094143814ca86320ec3d34493808a111c24985d5081950be2c79360a7ef13cc9fb542d84ca16741255361888e4d82a15c431087614d245bc885116d50a62dc85c90d81509e223942587de123420654238ea619ba97bc45709de162c97b5421806e0a942d48794a83f1c64147541980ba5062a0ec2652837176430a540b8122502aa07c0d9281d506602f8330a65b113c99654178c3e19baa0ac59d0c91504e22a84ef0b16159aa08d2390c85503e2278171281b00ec0565407883200dca038460a81700bca0547ad906a1eb2a05d407280949062239240a81305b43a6540790ae1ec404c5405883a1182047c57908c502360468017011d500e3708744a8030fbc223848d008a101a9ffc73b0a314ff60279318a4130c4c35192091039094613d83308493094400d8248a7f7018c16580cc8e971b843a553f9835e0cc29fbc4f10d814fd62148086a7e705e452c53a784fe0cc2873d0e702be4e9a873cfc702b2439a412c313106e20923ebc8d90fad4fc61549344a7df4fbc0ae816321cd4fbe8a68155221d4fb61a883dca70318e49c052778662018c16080d090f349dc43c45998c3618642cc85eaa7d71b643a252c187de111c213803f25814f7613e939aa1c713ec0da93dc9f5f438c7e08faf02ae3f92871d0e302a6058487d50e3a266056c87153e98f4e1ec646c87b0a7cf0fc422253e587de011420453e38e66465a9f0c29123db0bac8f653df93c627bc3bb89ea90f721ec45a883ea7bb05249edc01f0195445e88b900902ba3ee288bc15902ca445a9ecc71d0ed54f5e39d864498b7316c625877718bd4f5691682dca7a70b14198436d85d60f041b653d1863607027e4cfc902be05540b18fb6a1d30b241214fc99f9205940ae8faa9f933f240ac90e8a79f1cec55853cd8b0614629e5c2eb06d94f26164863705154f1e1e982dca78b18ec36053c3855248ca9e0c3d507354efe15493bd84420a3a44cc8cf11314eee31b828ca7733e840b290ce901f20d440753b7842208349dac35307bd4ece15882c9276318dc98a48bf917e1a8a998d331175d4ebe010824aa75b0b2431b938a8fc3222c3f053a782aa3ed29aecaaf274e31ea453c8a711b24d729d5d3990d814ea60aa907ea74f028c5d553a58a2e4e8e9ad8856a74305dc056539f914e236442b539d87de111c9a848098216084a3d4c7a911922022438c8cf10e14e6e110824ca7330fcc31c8444a72f)) (q (ReplayFast.packedGroup 6 0x14f602a84128a6f14dc21a853cac1b054c14f809cac1710dc14856098e325752b03c0372b615816043808904b654c2b01c0550821580627d81a30acd57fe15695fd8c620a3aafdc459267157e696d8462a633012487182d1263157de20c92eeabeb013c20855f3a5be0feaaf8c15b2bdf00dc04c55ed88b24e52332c2fb24d2045a32ec65d086e199234bc0f3067204543e687cf2496499c24e869705f10976015930704ba0cc238bc0f1039a046238ac7150e2e1112af5c2cd0352033aaf4c41908bd579e1f784470889579622781710a69578e3658700abc30edc9e555df8d9e0cfc1c382f8abbb0f1c33e9248abb71b9438c93cb062e0efc9228300abb319dc3b655d781e20452aeac13f06d94ade22e92b70a95574e42c8460aba31184acf80b8ab9f18ac33055cd8e261daa9b6c4dd26d955ee049818f09d255ec05b55cb89de115422242a5806a0a9404d55c98ae61172ae3d597280957162bf845cab8750ec2f055c18a6a14f426d87252b7f1fbc4528644ab7b226443885e10d3e1272975d2eb0aca0f243b444df809e137426f55bb8ffa2052adcc4ef2b2556de0b695b589ea14d2ad9c02f2b63058404c55afab32117aad6c4f5029956ae093811f066156a6a2d87a4ab4f48a428a55a58b8a51daad1c4570356032aad0d45b10a9567e3e2885eab3b1fbc42a559b90aa47e493c47f78fee22baaccc7ad10bd565e4248858ab2b4b6c04c559388ae159aac8c85d08c1563e8fa809aab1b4b6c04d558b89c610baac4c85908b951d60d59474ab0f47e44025585901a0b7aac1d1f92abd560600f808aaaff13ec0e2557d8c561a22abdc7c510a5556e374955aa98f18dca63400b801601c2a18c41b006650c2abcc719279555c614c9570a40f481c11b55778b8a108c8f55575884655ce2ce91eaa92b1144a4a55718c3e2074a9d556fa74e021290ed21d046d55b63d68070aad706e40655431a42616a4a18554589f25512ab4c4f909ee16f240ec8ad1039559e41288d4aacb13e42225563807216a4200555f80aa02da26fc4e109be00cc20d841100de03ccaaf5561904e0d82aafc3fb07fa104420984810b264832aaec4290119556e1228300a91f109ca475559a67e0f149ca5557857a02eaaaac27d0499554e22093beaa9f553c1fd5551889e05bc056554f90f6048aaa6c7330b0614729fac0d300b600ec9fa554b88fa0feaaa4c71f07861da2564cab71582103c56445cf88ae06d499f45bd8b7a173c36055478f8a21faaa2c63b0889550e33688b70f855506225935eaa7f1734126553d8086112c2468423080d54ee2d49532aa73179ca5355378b1214caa9ac44d0cbd54ce30f8642a74f09e49d3553182520484198552f8852016c04380890252048413c93d3066206cc064552d89de488aa95c3f713c954a616582cd066152d611094b4aa4f162429a53d385824f4aa92c1b903760cc2091c5770245548e2e6856caa430b349a5551f80c2018c19853f983664fe2a8ec4eb09da1214a8dc8691099219e2338593090a16bc4488866aa33119c24e8485252e21baa8bc82510ee127444584df0a2d545627181810fb204d2a89c021049954461b3836b0ed1543e34485ed0d195436087882510ed542e3f487c0aa1317142025507831602daa82c4a308f5540e02a818102a6540605b91fb013153fe3159214a9fb012403754fba5760262a7cc637242953de2ba8514a9db1144a7654f580860ab497654f38b8a47aaa78c03b01b202b2a77c451055e010405954ed855a02caa75c2ad016153a616280c8a9cf0a5c04d54e5844e166aa71d4d32401517e01e945ea9c3063c05d48ed82fe23b2a6fd2630f9a0462a6ec3b907bd536e0d584572671536606b845927f64bc499c54d781ae535602d92fb88b24bea95dd2bb07f9534e3de87b101355346317862d0d81533e3748302a99b104c15985d90d0d532e3928514a9934fdc360862f088952de22c868f0c56171ca5b54c785920a42a62c3ef08921112a61c6d90e8d530627f836b029952fe1328070a7cb11242e993e4a9430a5c13694a127f952f61a782fea97747e4a5cd467240152de11194a6a96b0aac12554b389e613d49e554b18526026aa57c4fd0d8152b61649244a957164c12b85e10da652a644b88850b5d529e226865b27cf1d0439f93f727ce1b02a52c44d0b8616dc9fb85390a6a1cfc95054a3852e484ca50d3e92655527e41d92d928db51b4995549d8b5e04543e98892a937063c05b54998556197aa13c0450ba6509aa4bc45100760364a4ac2ad015d524e22c933ea8d70aac110827d28d5524624b84d0a91f11242e29434a91b47ec900548b8f7a1ec404e5489881a0d2c37582fea90f005c20454858796084aa41c0450ba61032a40c7170d811dbe1e1871f0edd4abe2e192ae904316bc4488820a8ff10c421e865ea8fb226c3f6547b85660b6aa3cc0cb00c20cc2a3bc62b0d1e197aa3ac4570ad551ce1a582fea8e3122c24886c08273138c09c412389ba145a08ec123023951be3dc8098a8db00dc20d93fd045a0ff2a35c03d28d3171c125546785664912a32c3bf2795518e3718746a8c321143d2545f84fa0212a2ec72106d9516e8fc80b68fb31f643e080b6a8b3163c29c5457891a101aa2ac7330c91514e00f8086a8a34994346544f8812101ca26c48b0dce16e4360521588aa) (q (ReplayFast.packedGroup 6 0x24c17382e529ce5e863d7878f00aa37dabcfc3d507315e761ea82dc8473539c14b87b70fea08e2bcdc2a71bd95e6613e808caf2f187c336578d85365e3295fc15b2be24afc17382e302714a7694e8682af2b15fc23157938e4a192211cc2e505c200d411c5433ad9250ccaf748c187d223023cbc3e901260b9c1728049083e00cc230879710bd4bb602192ecaf23112c9c3530385ca0b84981578f85ca0b8401a8232af1b0b8c170815f07a60e5abc5c04f2cd55e2620e96beaa770a64a9d553789de54dabc3d2df08b95e1615e9230af0754c40455781853e5dfeb8692db2e494a9602d80d725495df637292e6aef705dc91f577980520a2abbbc419244d5dd60a4843b01955dce06a82ad2ce9147e28f8444aa6b18c4a9a57718092541abb7c6df29795db626e8518aed711149bcc3f126f15da61578662aecf108c99d576580625d8e13696f6aec35c4c900575f87d65d42baec4f502da50babadc5c52d8d5a3e28b92292d1d56d6318828aa9071124a41559bab364bbaa2ec44f2b6905160a2945ca43b48741fe575985260a2ababc57b08bd5d5620d9602aea7010c24696aaaadb55b4421575189ba1fba345c297013d07b60f6920e8d0b1a2c21e8684ae9f12942b34fc98daa0be27d7cfc91f5d5d362a1811aae971bac971574981e60452413c827249d5d1e4138810ae8b1b4417c57438d960bdaba0c34924695cfe1e3876ca55b587c956573dab3e5382b9dc53b0b3a11f4200424186961ba41208300869f0d3c36f8300873b027c1ce883190621ed2b9cc6eb24fd5cde485802aae6b0d549485733833e05ac9b480ad003e10c40655605878a5812b98c2df245a0272b97c35706615cb605d972bab0e0b72b94d32705b95c9e1ea87370f115c960b0809cabdb0b24af6572385b60cf416e5199a3320a6c7f95721852a4f1ab8fc16f01655c7614d816501395c6e043860d01095c6601a94e6809b09b414b82de8097012c0265717919a1c02b8ac2952da15c4e1599376ae2316ec15e970fab0e0b6ab86c58108c55c2e220868cade30f54b78570986ae0a02b7bc04f083a5bdca02570788ae06ac9a95705869a0bf2b81c6370d195bf6b7e80b8ae0315fc39b95c527474e8c28c559dab3a1172b7fc051030a02da9d7c017275d5bf63e188b70cdd5bee0bf810b0ae2084ab7cc04908c25bdeacc8070adeb1074a02959927f95bce97880c8ade31cdc1cd56ef889e05bca0656ed830207743f291f901750676074819d02915bae1a582fca8870aa4a21427582c64e3210fc275043e091a2e8d22b013916fe2e885bf0d815ba622b80caadcf176433856e581a207cc06656e38ae6118ab70c03f08155b7e19d82faadbb0b8c1d68824adb7095cb6cc5930bc55b5e0c58c62adab062493c53bd85564ef2410c61f0c4e2082b69c5c708a20abca3b54cd80aa47e442294cd01715b461e982de826b138c0ab8134a89700ec225944aad9f058c2bb84dd27fd5b36019841f07f55b2e02d80d32ab34e54aac9604ad9300dc1fd56c788461234b3b56c58b26188ca1d92b4ad8721148fc80552c0602dc24b9618ad831134221864b0a755afe0278412ad7b1c9432056bb853e026ab5cd3f70a6550ce0a8943290f70fec43d8514ad6f1aa424a56b58b8e1972a37c51928de21fab59d61301395ac619c8114823703e4445411382360c2408956af804a03a4b56d64703895aae2258406ab6b05bcada56a981020d5c09556a7836a053ab52c7530cd55a8e46a8700ad430564467569f80861032b4ed5af00dd5a6eacf846281ff03fc2675699809e106c037404d809a498ab4bd39b05615a561f18ba4ad27119c2425691ab760beab47c85b08bd52c63d894b0ad1b09a440d568b84ae5a262c99208ad0f03e4a8c5685883e117ab41c0172a255a062c795e4acff063c93c567d808259ee15480aeacf30a8404f5677888e1012b3ac44f02e202c2ad4c55d1fcf0f243b64c6f8dde0d1c07887ca96e317045b7c04508190e261c4838f06fa32ca5b6cb6f18ca2db41b78b7098cb2dbc1b9837918c9318e02495a900e12dbe5b78c63070a31ba639d1671fcd31b6b3a8c7d18da0dbc6395675acea31bc1bd8c64aceb0dd41c38c62ace70a748ca567185c20de445f566fa3da1a22b36d1ed0d1959ae20f803300dd59a601b809aaccf01240278dceaccb57446a4566385860b1c19856618b72179ca725167853e459ab2fc85508c1597642a8462919f1f548fc88ceacb71ec4b2cc85708c1558638683ad2ac2232ab2bc5b727ed595637e86f709a553ee01b94faaca7040c015565185da089c9fb564f844200f4126564d8df61be4346564b8dd60c028b3c29b052e459a7f3d63f1fce592614a8fdcac8f0f141e09334ac8b123c9fb40a181420ac401e80dcac87150434b5641a5be11825cfcb93173e0dec5e0563f853e0a6414e8fd0ac7b1e7446e563b806e4b141fd56398df61be43415637806258d60248070ac67056404e479587d21e52961d2c3240158c616e962f901a5642b16c2dd2b0e4802b15d1f9240158a65e78b9906f62e82451d4e123ee228ab13d4190115589600c80170211588e3d7809aac43187c3f7561f80925876a2d87aeac370a7c322561982fe159ab0bc3430229585601d80d9010d584e9158516ac231374217560f8f661ec441e885707f6117c23e85710a6d) (ReplayFast.packedGroup 6 0x5f1e456953b2bda3b126fec4191bf9376e6b5841b1d3d0c2e6ed830b2fc94cde99b841b238654ec8bb53d7853a4f5a9edc457036a4f6c0a753379e8254ec7b84ddb8616105c02d933701a600ec9c9808704ca0d5c13c827d1bb63afcbe34ddb882e4cdc9c9830b04fa00ec02d8ddb108222b4bee93071cba10e4a9d939505923b0abeec417266e4e4c185827d04f2016c01d80d3010e0d5c13297c7afba556299bc30b1f4104ee99b813aaa430ac4a90430b86165f1abe7c4e32fbd0c2ebe784172f1e556422b830a9bb7376c70097cf882e107c20c8d690d7a1ab41fa805b1b423abc069803b27264c1c13e8e570bae16a44864ddb9bb65f3cbf257e988364312bf3c8ad28a956fe30f95beafcb431420d8f10afc7113cbf0c16f26bd5f7e0ab8516ae3f113cb8f57cf9bb6105c02d97cf01a600ec9c99559010e099413c827d04fe5f76218843d08b25ee6057829301a6016c090953121a64284bdc821727a60a441e080c8af735ee486a57db812a5f662749570afaf0b340dd8242afab089447057d389b2134438285632f5a17a4346557187d255c2be8c3db0afa0772be7cddb1f41548602d8459059218dc121828b035e06cc00d8225274e548404557cd84f217a430c4ddb883e10646ed8f0eab7313bc227858908ae010411082a926be02bcaea95b90ad65d3c25191ed01da4efc2208289017e00aaaeac2a9044203049b982890c765752be5d62110a9094613b8250af8f1064be2c41f1e1d5e6e27d81b508ae0b2406880cf003e008c0a480a526a1376e20c84171bb6115caac8f9e9bb7106420f841707ea0fa4bcd92471bb63d9c7b2857b1c0e215442f884f0fd65f147908095030613a457b854d0a9e588430e84970e9e3da441b845905924dcc3468f3f0be60f6cab181df08fa042c26a57c59c0e2174406885725aa5f1479f804127e23da415482211e9a0a74b68942d2a655f16703885725aa4d6cab185a9053211f432487251e9a5b3c7b1844f2f7b05bc27a853aaf375e3c185c0d30076105caac8431015e0a4c22c843d272609fc13e827904ca016c04381212a625e6c20c90cb00b61064866861f27a603241e08291042e5ee41859122af7300e42d4953b0fee08da185c41907d245ec185979f9c0e2bdc42a579b8076034ca97578f88323e7a617c5e9185d5486094953127f25482bc6c61f07d23d04791953b0fe72bdc452400f8fe6003c11b56c1a5aa201ab59c16f2c8b13d40a54af7812a2bdab07c5a90532190a0a1c3c102860702aacc05b01a600ecaac558d8a72591429b556b82be0772a64c15f2121497602d803d260d1f463e8925d210152fe17482ed049d52be02394bf275d48ae915809ea87f0184ab553038df21bf40d5856ea57f10d422186609cfb067c0a54e4b889a1974b6086629c2f424c0b2908a9bef05647824ded806e3786ac684609bb7107c20c8f2e9b7b1134a644d5d82c2048a5f2d7a12ead2bde27487ee9063138c26e91108d330bbc175814c8617106487840599bee36f46ff8059052600dc04d87b710660c2cbcf8059052600dc04d87b110ae1edc3fa82ab1c964c0c6ae869929b6023c73e430b80b20a4c01b809b0f6e20cc17182e1061637b43c8c3d5072d0e7620c846086171a641ce844d02a21e440ac830b1bb51e4634c839d00b20a4c01b809b0f6e1fd41558e4b2c1e4c0cbc784171aba099406b943e8d330164149803701361edc4198de11bd90c3e0bf874f0a9d0c3623e96b2861713d4a2c405980b25ee211cc09f10620e5a0cac2212f850166bde859d2f8a5e340e397bd0b3a37dc350830f060a0b9c186830b0d320b94170803707d2024411c97c7083e1064bcd829b01361ebc3d9878f107a1e4402c84010fbe1f344318119032a385c2808484832b071c096819f032a2f9457b86e925c5398e27f94ae9c2f385c95f8e62af93163ca52578daf7a167401b82392f360a6c04d87b710665e32be3c0372f495f1611c85c71cb5385e2e38e16af1b5e342e38e2aaf7b0e7422680371bda0a6c04d87b710665ef414d979f85c60b84392979eaf870a3ca32828aabb7093caed8662af830accbce4de1af1a3782703c57b08c50e767038ded0e6e0e72bc3d78707f55efe0128146af7b18c433157bb886a110c331439d85c60b8401b829b02ca0e72bdccdf71b795edeafc8098af6b115c0d580ceaf6700740148246af63115c06857af886210f43315479a5e251e2bd6c6fd020a0cc2bd5c03708325e92731c5c71cc55ea6baf8854af4f0ff4ba1d2df2b915abe96d970ca43b00e490e466586721992a27c423289d54560ab951498cb5abc0df438987123192aebc3392bad4c36048930ca60700c498156338d8e1c023e3c2a72c65039e17380e68f470b9c3d1479f85ca1f1a237c2e70f3d0fb61f6846e917f0b8445f41ed877607b2b99c33b2e85087e01e821eadbf0354b9956ab8d965b7ab30c6392cc1578e19d95e2abd71164af5550589ee5412a08d41107f94c7622b931ca77b18c49de569f80865aaab25c44b2d3d539631c94e48c670d34b2542238c66088a8fbd1f7027508e601b8238af4b5e8423057a385fe0922bd0d2df07f95e6e2e38e4aa9cf0f6c16e54b987720b3a6fbcdf7006e0fa404982e705ca01543c987bf2f36539ca5c8de4af373834bcd803707d2024c17382e52f42026aa73c03707d2)))) (q (q (ReplayFast.packedGroup 6 0xcc1fe859d215e0f4c14e8041219e1cec0b1907f036a13ec42187a7105e0e7c1cd82f106be4f6c9c1814f01461d6a26fc3e9108a137c3f7521d88ae013c208849720fe06d42b347ad9e22434c00590a11e22434c3d683e9219e609c41c84e3012a588490e582789c602541f488430f4e36ec90ed3f121a936ee30f842e9087431402780331b751eb600598272141002e01992270b520a641368843243a1eb40055827825a56e2906c48108fe4832c12c8750939608ebf195b8b0430a74c0fc73b2b7d60761de876cacdb1cd432454abacda4cd2520c58314810aee7d080e7827a0c2c07382baa41320f442c839c9f8b128c3604e0d809e00cc42b885510b220ec42292d92d9a0ff4b5f94ab00e1039e0738fc52fbe422490480e708c2423c019885710760ff42ce8e0c9f8b039c84b4dbb87fa01c46c7c59d1f89039e9048dbb01ce6074bef8d8f280a4bbc8bc4d8fa41236ec073981d10ae4b549ad97df214616046c4909a94830f6c399878c8f27222c93888a0861f11641648837061e0342073c4612412607cbef8dbb213e00cc42b883b07fa167c2ce96cd0da611f442c92d910aa2114bef850107d2013c6c796f72bea5afcbc586670c3e099413882692d26119c2ec810d10c64a5ca8c879f119a2bdc38080e70f2641dcbf6945d098e1a44520581f9b764824c0ec46110ba2034853826d2e2a42d27e5c43726e5384614e96d09b7711846dd92090066215c41d83fd0b3a217440680331f9642b4706cfc52ded36ee90493f121c208a47068e111b76432ac0dc2690eb148269048f06b02b0254c0a5209a4123c5cbef8f08b0330f6c3a98788b02f15ec2a7551b88ce546cb4952099e2e482423057c7a5aa3c2c78c8f132f070a74a54c73b26b3187c322520990ba203442b92d51e160a74b6893c704ca0acc6c686431f9f16747d54fcb853a5b447e2c2651f570104154930e9b1b18749b94d89853a1cec6c0c16326b11d6e012824e8eb3164ca5485e08577361415d830b0bba3e9a395c89b11a11776bef8f9885773e9c09e80e306165e0c15d8d891db236347e780330c3e118442b885d10aa20ec45b88452d9a0ff4369859f0e560acc336866f0eb61d6422b8fc50bba3f2a3adcfa72f060aec7e7861f061604f476c846110ba22dc071872b056619b46c580610eb64f4a3acd78305763f3c185813d1db2118442e88b71f4e187c071872b056619b41f4885505820b1406587590eb73f142ec803308c2215c41d83fd0b3a5bdc13287050d22184a3accd8b06624fe4a1f8fab15ee3f2a395c46110ae4b5441d803307fa167442c92d90e5630d4a57843d01991cae30f82930c8a1cd47e045ddadee57d42ee87590eb6126c138846724110aee1858fa705760acc230885d101a4f1c7cd42bbaf8e5e0c7d3813d01c60c2c230885710ba215442c92d51076203496c8fa90c3e00cc1fe859d108a1caca5782930c8a3e7c01983fd0b3e5b34369884505751cae30f803307fa167cb6686d3019a10f461a82930c8a3e7c15dc0332dee5afcafa978b04e209a43798467021a3e6c6c093c70e560aec90457c7827a3b52bdcc88f112e2282bc1c2c9027a038c22c866706160fd4066934b0042008c99a814526a2114c2808ed51b1e3e7a728c8951c5f232c3804dbb8066118442b883b07fa0fec369885925b22154422885d116e5e2cb5f95f50bb617742d7810f021a119c4468893104a208492587a1057619bc3ac849c9b1f00cca0296f710ae2154134883b108a0fec1fe96bf2bea1b4c95a969306af21a444e413d86160d5c09e8dad1d82363c73092272f8e21026c7c03b01a61ac41978dba827b0d5c1858d8f0076034c358832f00b6384cb818e511c92187cc04813d1c5d394670986b1065e5e0c230885710ba217c41d880d0fd6489cbdc82b3278e3942bdcc0d306520cbc02d93950192115c0bf81c11cd25bbc2bd8e5104ea399abc1c03b01a636ee02d813d85520884a1e80af086210cc99f802b027a03b26cbc691155d363e1ab8db71b4a5c0c6dd861f1b1e0e7442e880d10ae4b5437b86fb1b2e0a74b68864304ca16742148616ae07116437c86fb1d7f0b24b814357af060c2c1ab8ebf2bda4fd485098090c3e435275fd7831f41236601e842911b10d5ebc190050076034c75f805b301e57b42149393010e5564132835704f210c421e97b8b02b138cb1058138c3e6022c08c841301722b432458038b5248729fad3f53016016c069803b025204841629802b01f10a4c06c27d2725602e9ca843d26e55f762d497dcb0070b0419882a9300503a6074802aa9d306cca745809807216a414c9410b00f0f6c2c281deb00b0ba4176824cb0074c240575801847e5baabfec42927255e0e185978301a610a4bfe84590d222ae2bffc461264e0b6abfec03b01a6016caac8905260d5fee02d90e8aff30f6c67a57f78bb25fb2bc1d7831f4d5fd62cf943aaf070c2c7cf839d10ae20ec91397831f315fce1ea873507310f061e093b0af075e0c13e803d00b610a404581290242360c9e957f18c3e2bdabc1d7831f3e0e7442b92d51f523e6cbf7c61f053a1cd432257ed8d221852bc1c27d00b6090c617827d007a016c214808b1b060884b239530a78f0a749e3414388525e0a080c10102855fae0c18dfcafbf590491357dd8c3e50426fec15527190c2e1858dfd1c09) (q (ReplayFast.packedGroup 6 0x1164066802127e204ec8504ebd85923da275dc1ab1d7a3aec9784f6988b24e547884f25a65e433a766c18721a5385622b81ab01a11f5629c848f25cd04ee913829904da600c41c80110faa04ea642c4590c6e4cd48f688370bea1a32340c1871f4109ee33e86810c25061e025818704f6385420c841f01aa321400b803b00823ddcad18ecd1eca3da479097db1e7d3b3620f8f16990b106420f84171909385620f8419082e0354aa78c85a54a3c3a633d30b0c91202601d92a484f7012c0c3827b1e491e4e914885b2b9109ee633879301aa0fa4bef827b002e01047bb95a31012118442b885525aa20ecb66847d190a41dcc0a90a8990b0354854861f15ee43d4b3a858f02e20a4c97e853690135f7c1f4919121ee187c230809510ae2154217883b302a136cb66918908fa5a0213dcc672fbe1e4c01980d507d22024230885710aa216441d92d907fa16742cf827b09ba3214b1089118d222442642c46110ae20ec01983fd0b3a216496c81c7190a45fc06a82a904423eac057931f297e52bc127834b1c2a459213dd32f2dbe0354766861f15ee43d47128e2704f53b3699780d5231a3b34765827b85523eac057931f295e09ec8b2c43125e2032a404c46122ca215c40492d521665e0c86f516581aa4cbcbef803308c2215c41d83fd0b3a20248c491a105523eac14e8a870c1a2a42404c85925b2217440680d503561634ad197b5304e011c15982932cd6202416e4f77802e006406a819f02d65dd2633c1c708c2319c865479381aa553c7bb97df0cce00cc0e3916523461e4cae4885710760ff42cf8c8527e2427a642d5c910aa211464295f48f275f7c333879327e245ea642d5c910b24b6442a884500665bdcbc4978b093609c41348c850bc11e4e0278792a347035429f81ab0b1a568cbda804705661e4c230803310b24b64037810b04260f2c856829d2c61459699797df01aa4bec010916527e245e28b2c46110b22124b6f84592f121764164863729551e4e019940510ae215442c883b108a4b64b66879307f93dde33390cb00665bdca02826d1c193d4608e956e9e4b012c0c38f511eee535479280d507d2536c01d940f2dbe468c8b2928f2b92215c42a883b244e45fcc0a90f0a51f4724c099178a2cb47148b2910c9eef3d4406a8f77251e4fc416492fb2f6a005c7b28f3f265e489cba18f629eef4a3c7b34f51a9aa5274ac48f259e4a010478c861f30123c22792c3e92dbe4cbc7bb98271e4a3c4cae497c710ad3c967a88f7b1e4a3dcc14e9828b04f035405784312dbe06ac2c695a30042609a7bbc3e905260aa47bb982b244e16a4c0488410c3e22b4bc78f52b0573d2478d8f3b30530254c0fc4e3303d3dde7bb98131e85609e0578435086e15ac147871f2f85562606a84592bd64fecb8182c90c6e4becbda80cf0042011c030819f266a0bac8f693cb28f256ac41b868d0d6e1c142ec85f5094e104c26b88490ae25622c08c6fd0df215a2bf0c29d2f1f1cec32451a380764fd415482210d5e02bc21b97c2a2cb138c04a83e92346187cc0a9571114a4f5c8b251a3a322468c91385a905321cecc0855d581aa4beaaa7c01725f55356a4e8f16a71303549c4549d8076517e21492a4a7130b24bda528f81aa53520c3d78f030d48769d3811d01191fce30f87f290430b2411094aa830f061c0258fa7104248749478f9e93f71a444fd52ff8e76057428c528f8066118442b883b07fa167442c92d910aa211442e8881116e071c02796f72bea104cbc5827109361764947861f04ca1a442bc94230ea6184c16a86ff0f154a3e0198c8707f948764108f9f0cce00cc230885710760ff442c92d910aa21140e3804f2dee57d4209978b04e2126c643c8a1190b22743cd811490433e7c230885710765b3442c92d910aa211401981c72dee57d4bc5882104e203cc43b87d30229320e027879298cf21646338c81a5b2484a633c03317d3215c41d83fd2d9a1b4c42c92d910aa211402795f508265e2c03880f30b2609c4a4e4b09912216ba3c9c0330f250d5eb498357114121fe3828330904357d4bc580f311151e4eb7b95f508265e2c07987928c4b1894410487d88ae4bfa421c2b105151eb60cf9408830f061c76a47178dd20bfa15dd74b05fe1b9429b41878576012ca6d8fa7030e1c5c6c287ac8e2f36446d987171b5d1eb60c3804b024a3e9c06b82b12c7e10a40468c8504fe53643484717ae86489a15dc04b024a3e9c06b858f030e0ac4b1f8429057602346428c8116120ce413f82790c16180426b8c8719061bf436387010b52234c6c8879b25e21c5c5f4475b84f210a49d397ad06171bdc26b42bb88520234633827f05f9061e073804a827b57ac9fd811d28bd039e06b805b024a517a025c30b027a039c15d804b2121043e392853680973c443ad90d30016428485790d30f5a434402587a726b65b3c867404ba1a20f4c869829d001600cc6ff8e03219e15dcb6781630e7621f443f954f10661fac240839f073609d40f083ad030e043c17d881100964e2493147ada1a6434422788430f592fbe39a878890870104857829d03060aa49af80af2baa2fa45f7860d0bfe3eaa41fd28f0f911d6e3ad90908f5b5f8483f475b9e22434c00590a11e22434c3d698230eb6433c83f84fb107e48a441c8845108222b486290af243a15c46c4475bb046) (ReplayFast.packedGroup 6 0x5afcafa850708d21c2c37980f3043a1e3c6ff951d0f46213210ec2e5043922ee88a90d4830f061c45d4e5b82da13d473e435d8e0a0d72272d1a309b1061e025930b053e061c88a80372d761edc3d9883325b2139400b80211e22431420d93fd0f2a09942ce824d05e20b249d8835f2fe642ba272c04b006e4c2cb5d87b325b2061c88a84e504ca3c448628c8588364ff2272d1150d625fa4164804b26160a7cb1d847d006e5aec35887af108a139422c91152dca033406881eb185e38148628e0126021c14afa849709a522ee025930b222a1ac4bf488bb21411ac688a81871e2113962729115030e5f92272c04b26160a7c88a8187006e5aec3db880d012e038c84894e707b61394285c3e31551139622c82b3019a008404b934b21220f6c99a8c85027e42bc1f1815f14b9061e0c3812501ae016c88a804b01220fd4985842906da4a94046801904ca09e413f94d709ca06a40d2819f1d761ac49aa8ec32fb2388a272c29f024a035ca6d805b006e02441f480c90566435430f850b013e1edc3d788ad0fde54ec9fa84dd09ca1eb48c0450b8c3e0fa40a8820d0416163c1e582d9100e4b54285953b23011ac613f82790852049435844e5a30e5fc48794187830e4454848418780964c2c14f9115006e5aec3db88ad09ca5fec762804b006e4454985829f2d761edc0c384e52ff610a4456827d27a6167472d549f87b607829e9d6bb0f6e22dcbf685d921aa187cb524ec59cb6397e2d490a089cb061c98584e5009600dcb5d87b50fd205fc085857d07b6077a272c187009600dc98596bb0f6a1fa43d787b7110222b414f805b222a024446c8ec509ca396ea9990d489cb05fc1f485a90b4a167c8c38e5b1cbe588427384e5111e23342be83db0ea61e2c0ef9337868e1c02762c187009600dc9859115012e4cdc762815320fd4cde02d88d92e0610a470095209d8b5aec3da87e902fe5f420c3c04b006e4c2cb5d87b7115a445404b8187293e04a409097fb27a64fd422b934b05664cdca9d8ec4a7a7012c88a930b030e527cbfd80372d761edc45690d1024204a414f809708ae4d2c9e9859d2a663b129e9c27d024204a421497ed0df6098435e93d2a93f00dcb5d87b7101a22b414f805b012e2364bfd93f508ae4d2ca08c2b329cd4cde99b9186830f012c01b930b2d761ed43f4911502fe061c085941102a643440da907ea8230f6c0ec4187809600dc98596bb0f6e22b402d911511b2061c850953b21a94fd68ec953b2305061e025803726165aec88a90d1037206ec0c397031c024e9a0c3c1bb0372116402d88d908521ecc41e808d011642847028e010182006cab188e108fa0cc431b8186a6ab397473093a6a66f00dcb5d87b7116e2034456829f0c3e19bcb0d877505b9139e31384e70fdd4c7e27a814ea617445486952fd894a5892947c7b110ae381a913c6e10bad468e23884a6a22b012c88a91a3082e1064be28f2501ae0494913808ca45f48bcb5d522784ca049406b805b006e489c14f96bb0f6e1ec4456880d10ae0b6c15980cd019211640d481a508c615c413f875b1d6654ec72b522784ca035c02d917d1d5e3ac4918827904fe0accb7951a3809600dc8d196bb0f62215c88a841908c647fe2c2908ea347445420c90ca9c1b215c42c949f1c1944560258037101244528d0c29722f9459623092db2e3144560258ded21ef0a6c85a4f698c760a2a432c0f3022a2194b494ecd86920cc2358c75b274e5eb42c786a50d621bdc7b44809acb65aea3f9c0372f5611842ce88572962092a340c58508c9156617582ed26690db601e91fe830f5f4c382855909a904ee38284d68097012c09d84170d02202475e818706da3c8c20d910886db0db4025813b0d02061c766841710121fcc87b841b07d242bc14e8095237a607c8e150f7812a0fa47b88f6b09c6608485747f3882e202475e932f2e0e010487b841b07d2470c8df87f3266d43de7b8978d1ed90db6025868101aa553c1b64f7788fa558a1b6c13b0096105c34080d527f657ac22c8ebd07ea4cbcb8182c925f6033cbda802100c24cd4175836d066256ac35b86a70e0a129c7b4c49509a93c9601e92a49d7b3ddcb6f48418b1613bc45a413b830e012c34080d51d9a04ec75e8f25002e01047bb80cb21e6116491385a90532445442088ad2a653c9675e804b0d02061cb6f907e9d7b012c34080d502763b340c380951d7a005c01680412b460324065843108b23c948d084e321ed3c9606a96750b1e05c4149820d22ca049c08f8ec59d863b149e94ebd812a012c3408ecd030e0fa49978f691d7a46842718f24a3434604c0991d49d7b3da404a804b0d0204ec766818707d242bc8d084e31d79468606a90af265e475475c8eb70c3e0a749fa82a91ed602bc01984312822033c065859d058a01841288faa9ed3012c34080d5027611649aa413b8096061c09d819f20fd04ee0258ecd0d0203540c380950276005c0208f6909c64bec87b4f698d0204ec020802d012a012c0d58ecd01aa061c7b491a123a24604bec91d4a343163cb3a829302e2113c86a9165812a0fa430f980923062bdcae088392a953da600b804b2baa1a0209dc04b1d9a1a040c3932f02763da486750f7a14255c486a4f6989c602541f48f25a15e3af639d90d5053a56fa09dcecd00961a040c382c91d7a3c94271817f01aa))) (q (ReplayFast.packedGroup 6 0xc7c17682eb05120a3c31b82ce900b0bac174828595362a8c1bd8ab0817b2ea46f1831f062a0f7498f804708960c8417682eb100a187431b8e81017a016c167828905260aa409982851b2e215c96a985d0c85365eb86953d1d950a1614295f3057a371a142c6bd0d721ab435f8db3057a6174b6f9533115a2174bed413386420c7c18a83231cd63b446ec82bd1b6502f61e9863708861874190831530ca0a4c154828505020f9c05e8d7b04da39b205ec3d305260c54190828107ce02f40708a97057a35241368dc6817b0f4c6cb83d305260c54190828107ce4c7caff83eb05d60bbc05e80a3029e619c6ab8e19280a02540aa8857173a04cc5a6586784da3532affcd6904da395a740c8050c6e18745d48e7f1d02619415495feb0cb4c7c17682eb246655ce14480bf01c13a06740931f008e0c8418f82ed05d6016c73b8dc9059e235c15e82890f7a574414992d5082e55cc32148059752378c18f831507ba4c7c02382ed05d64efc14882b3100a57fc02d8dc9017247e442a970d258239eaaffce4d1abe09b401896f71ced201617682eb05220acc1478293277e4c7c190831507a657fc14083e7100a39ac6ab93c7101a2174a028e56900b0f4c17682eb05220acc023826d1af24f1c403880525aa47e4c3280b91a91619617582ed051e0a4c14882e9059202fc6bd98632a6557fe159931f00b657fcaf9ce6b2be6561eac393c6abff4c7c02d80471b670f4c35e86b90d5a1afcb909631100a20348fc885d01725c346d996de97530bb417595fe94ef0de40518ba887cf0bac1748c2107ce028c53b586394ee08bc54d586181c24f0ac2fc42d0a3561762ce9386afb71184b868db39b66375298fc3ef00864c1a8fdd1fb2bdd38960a38151013a1ebc3d891f910ae02dca83817f263e5c34712531f85d60bbc98f56af82c25abc04c565d86420c7c18a83232fb5560e8fc88552e1955fe8fc85852cb936ce20c92c11b95361e0bf82eb05de35fc6c3818b029e13ec6d94147863e0c8c17582ef028e55fc34c5365ab061eba763c2eb05de05fc0c0818b1c3e4d947494e2585d60bbc71293651d8d616e1599334aa7f0bb4174953eb0b349546b2841d1d09495620f9254826704cc217585382de614a9edc4fb27b5615e02d97f080ef01dc03e9306b0ab0aa4542585389ea1a626dec5c31b7961468fa9532b09f164426c451d82c61472b5ec2a72a4159de223848d2a6e5af4b3b584d845e08aca99584b805e3782c0ad81510a961269cf9520b08f570476b56578b86595ac22c43b0a75610e430885a8a0f141c9ac5841845e2a7ac1fd61110ae5722c1ec47d2d3d0aee1a682bab077105ca0052eb887a162425192eaae0b5c143d9559389f606d4ac9583981d65412c1bc5cd2d8d60d62e684230c3560ce027841910ae215442c883b108a4b641fe978900e216742ec82650c2560c620c8de0b05f10646f656bd8b3a5af2c16c631298960ae35483190bd560a622b952cb04f54cc2ce96c6aa1311242119508b03f138c0ab88bab027099430c41358e6a04d2a2dc73328b5147639d851cb0171b941815803807e109495247f78fee190abf8c3ef007e4c1ab3cc0352cf15fb62c284629923261c117899498d31adc3a24c2398d2308c1178c90afd33e74bf2c03521395f769cf9532afb7384c7078330a87f115ca1f57d980725f72be9c42d0a9d5c1641e8400a6975c140464ed19d9e3b44198407f80fe4d2a93ad27502b205948404e4b806e1ec441d809907fa0fec0a88e4aaf9710ec063814eab1f563cafb525ba4b64f2abe3c58323a15f16847815320f95eb60b090cea4b71abc92d57a3abf2026abc6c43b086250ac9a08538ab1356247834df79bee3c2a09ac3d7073500260c08009026951b61fe83fb1c97167423e8e4a84bf097412f83309c1b058485844dfad0a00dc048885710aa21643d8883b25b251b470683fd07f6137cbbac6d308fe1892bb6d0b502ca4362ba6d1f92cbd507ea0f97c2a4bf49c408d50e38686012487180b704aa497aba1c57f0af23dca915c03702ca48acb79c73726d95b7e6e78dd10d81506e2ce941aa4bf03c41d8925ead4b08941484ab38ea62acab36c7370a3959160c5955eac4b14f4b01955f2402096495a92712e995326a6490aeabe7371c9008e56abab1bec37b8618ab83115c0da80caab7f05fc15980baab1f4b6cb03558982be3c2aa8cc0f32a3155be0b090a29d9b0ba47664c2f80c630ba1f0c3bd06aa0f82095c0fb0255553e17582ed0521552e0b28159221d548639a9358aa3b3db420d91bea9ab5e5c45b959088bb15e422e530ba6161922a5fc73326b152c638287032f4552bec0587b6a957008400d8086a8b7187c320543b89ba1452a19d7cb08c14ff62168514a7eb1cd456e53d38b5259b29e6c735215d4f1699593e929f94d2e983811ca61700dcac74e639cc6053a980c71128754a8623e91a3abe6118288ac17f28b53b163d8883b28653b0e2998ebb891e4a8273ec16111771ccc9e6484d8de21bcc33547a385224e049e247958bb2185a23dc47b271d1c2e2bb976c8d630acc918413d80b6035c09e421d88520db20c3c16d2c89012e88a90c52616012c14f86b108361e542cf85a5006e5aec3d992d9190a09a4b1d9431222a061c1f488bb2d761ecc96c804f00de1ebc42287b7115a024430f96212c36) (q (ReplayFast.packedGroup 6 0xa7c860570587720f1410956ef877e0a3ab06d2432c1a57fe3bc95feac1b1dc468455ff8efe34f2afec7710eee340aaf9c35129b9571e7f580551f0d56ee01b9705013d55ce86082991fa55556b8780b8aaa71144a2f5527876e4daa920c0d52481544e06996eea99715cc26e8517293f48a442d96e2a8bf05aca7853478b3a592a92ec47d29954596277848d2a4d3b4602580dc9d9f389430e96769d9705f49c140098fae47e40044ec780b65702759c4172ea53abe0d194089d3706d42b54e97815e006cbe14d898b025c3442b935b25aa362273ec29f2e4a1edc3da88ad245251142168e7c9cff00bc04f4e6d80b65ec2323c1812abd175604e87b70f6a22b491485d50c8d39ae06c923e9caf03c4723d6dd2d45391617c81670fb6205a71dc2f72b7609ca71bc33905f52e3637985932f712db614d829722bd0e265b683891c6e2e341b88b8e9c6f0e0c1bb8b9c81fb03ec07e80ca9c5b18b42cd4e2987c61614bfc4e2587de111cae54e21a432567c2324e1f819a0f14065455b807a544c04545538ab6154c2224d7982b60262081c583293d03b623b810301d9354e03b8e8a9a9b571cbc44147876e1c8a05ec147017a37ca1f3c4fb05d60bbc6a941479af2383c17593bd028e355c20f803317520f9c6c8414780722ea46a6841f028e350a6a6c1331a9a0a4c1598de11a8609b4bff4d4983aa352270cc41f1bf31184acf85ba9b8309b49184d799c1e35e40168dc087cf0f9c6f04de38c561134ae54dc19752360c1f398311bf135e67078ba900ee37046bc945f1b8e35fc01c83e73062373a6e0ce0f05d64ef46e04dd985da0ba42e395549b83383c5d481331a9a0a4c1598dc11b8710646fc4dc19bce00e46e08de11b41370601c807724021ef43df91f91076212442a83fb2c0657a423e84970ae236fe092842909a1362e225816b281902f605e8d712cb935e617593bc9aeb108c9f24d71889217146afc4230811354e0d1814e9a9b18c4aa746b185661562186c2cf2a9d02f6022803f008602f46a18d791aae051e14b97190f6e2034318954f2f82357a05ec0450086360c7078de70c62553c13686b080ef01dc7078d8b00ee051c02582ed05d20a7c6ba80bd30ae394c01e830d0f6e22b413e824d0b3a54cc0ea8e9a861b051c05e8d7500ee012cc2b8e5324ba10fc71b8d8b053e0274b0681510d32387a05ecd8b053e02f442b87b12656353205ec461082e02f40718d751b160a7c0a382eb1b82354c71d8e571c0e3aac9ed94010b9a3884752856d02a61604271830c9aa735d4a0284631aae354c2c094011ae135d66c581472e321edc3d888ad10ae36fc6e08dc3082e3764a0284631aa616047038d711aea13bcb3b84570c3a579a6eccdbf0452362cb8c87b7101a0a7c71d95ff07b60b7a6e1d1651b153706c2c84609b7f362c03b81470096615c71b8db9ae321ec442b97ec9b6720349e34d8b817a360a0eac2ed05d6531a0a3c0bd05da0bac0ea82b3028e35fc15e93351b71051e03b8d8b1b86376414f8db310ae1ec404e960d02a2051c6e04db39b16370c6e794052fb635226c5c1d5056601dc17682eb057a362c14f93352a9e391c30e8437088636cc04d960d000238947144db381221edc3d888ad10ae1914b8684630e4a3b2c2b885390a6605442468e9b280e3aca6c5c2ed05d64cd476741d583aa378a6c3c85710aa1ec48fc88da99af57440008de083ab2a6c1498cd71b7e075446d80bb0f6e1ec4406885705ba073c23141d58f7a1f0c8fc87b1101a215404e82dd03aa118a66bc0bd1b1635fc66b957f0175335e6bf81811b0d331e22c8243268e033a5a4c03330652a8e22485c50cb501de1f38de3017a0bb417593bd0c620a4415980771b2a3934b8c87b714ef2034a7340779bc602f403b815f1b0501de53b8de307a60bb431882eb05220acc18f831507ba0f9c05e8077100a038c06f80bf2fe22a8c6cd972907392a8e1f38a7280ef29dc6f183d305da18c41758291056604cc18f831507ba0f9c32b86510cb229cc05e8aaf13d2038c03b943519ee10646cd4a779bc60f4c176863105d60a4415983e7017a36840af8a73a7aa02721f3c29302670bb417595fc817b2ea41f380bd026638dc74b8e8514e6372c7638055016e39bc3e1880d278e0bb417582b3057a4cd474d4a739c6e00ec18f831500b6034c539930682671af435c86ad0d7e012c0998dd92dbe365c20c97df1b8d29d620c97de82671af435680bd07ce29d455182290bae012c18f831505da0bac54d829307ba29dc20c80552fbe39fc0999335056636ca53bc2eb05d23abc73b85a907a6331c66b8a7715592a8e0258aa31b2e395a551c04b083201546cb82ed05d6574415982bd266a39b253ac04b1c76391454d841905525f7c7164a7387ba39bc1e9890087cf0f9c5a48a9a87cf02f45518e191cd60c7c18a83dd06420a0435c86ad05260ab476883e704da38b41e9874510090f9e17582e914e629d41b783e69da339bc73f8e4d1d03107cbef4e6b863e0c541ee832105021af435682e91aa6355c6af829507a62a14c318805155a195c2eb4e1981c22d265d480bd009637ca551c04116924c1c70c82a91545386618f831507ba02f491d8e191c6e3a5c73783d3053a615270cd23b0096365e1548a9a96930bacaa94aa385da0bacab94a679692028c5334a9b8642) (ReplayFast.packedGroup 6 0x48041ea972a900b01dca0780d9100a3722553caa106de2a9a402c8051cee39ec9008e858afe5a6a6e4cdc9100b0f544024de7a73e118a6e1c68f1b86597417682eb0c6e4cd40ea82b30cfe19f47428de71b4235fc02a92012ba247e420c88551b36118c960857f1b5d379e6f387b110ae1ebc8fc82ed05de52346e780b90176118c023817f0ae215e4c86856b1d555236c178dd69bcf0a946f34dd78f5e1ec48fc88572402118c6e5857f0af237547128dd69d0b36a474f8e5d2f62374a6e1d65d05da0bac016803f266a07541598dc31b523a7c6e9948d2d75370e6e18d9b1ca63a14bd88dca9b87370cc96410f8f6e4b14456847d021e1922c96d92d2fbe3642c96ccd7305e373ac95c563079204143b586b7094d64a620f80330092574416896f8b24f0ec40789262b0cf107cc3359258afe160c89c59238abe4f62c90c6870ed1647e671812f182518ee21b863b289d4b1601b92c5080164761f883ef086614e424a58ed977a63b45e6591b8e464de2c7ec5c70d212e2e3b88b8a977363f43628bb8b2332da43b88b6ab22f0ee41f25915868a1c02c89c8d72131644638e921a8fbb03e42a181970fbe1f744388829093a1a741b1590f8096037a645c3bb07726402644c8d1119a224494b85b30d3e120a286c50d1912322c64b4c898a2614446445729ae52402c14c8fd89917143c645590d887e00aa979c03b25e501ce06f807301a1642e9d7836cb10b62142c857adaf5a4242c84c4330882198a6f6c41f1bd9641e10383e486c70eb41b15905928e00aac81c93f00555c2e21c970ab203016c06458ff8b8e184a1a6c34d0dbe0bfac7ec6c90d9e2f4a5eac77d0ee62f52c7dd0af1e9610748ca58f98ffa09cac7bc025052163d610383e2b08b114432d511988626112875d119216a058c0ae90eaa23342d48ab8155223143960408616958b4394562913b02aa440a872d19721f2055c8974ac582c605748724a6fa15e057483f4a6d886210d42b54a6b94da2b14537854114d5445e88b90b2b1e742cc2bc90ae958b150c2a28ac4b1e30eec0e04bd78e6a2df25e1c77717ad2efe5df8bc10ee22f0ac77cbcf0ee22f42c76c77d179d639e21b828ca4eb10cc21f8534a1cf49d4c738f9a959f439c8574ac18a92046a536cacf1582152453658eb8b8e186ac74d8e927c642d2c74c7370e6a46dac73d2751f2a05747d158e58ee231329e2c02f27891756153873b0ba9638e38c95e0a3330d144364b77a3320a7414f8fe08a1b2ddc5be850d16e960f620b983ca57b049495e555d824a5572c70c4310d0d637e21498dda74e5592c6dcbed06d6009473158d98e664db2c6bd8a7216550be2778171285d5096021844f284963562ce9476b1a705bca765619812647e43f780b709b65862c68c2af0495534e01b94d32a0d633e2fe84d8a53b4a74ae652bb80664aec99555838302560c05b572f8076034c0574e1f8316555a07ec45900b64fec04380891c3e03f4b9758cd907220f48fc884510b2557cb01854308bd632e1bc8fc8b1931c6c3b358c782a253b2c62c25b059d630e375824ea4431164910423bb0a2027211ac631051901b6018806c800f08ec0038234b1831c84be14ccf999e0dbc68158bf8d4e1ad42eb58bd81f615740e058bb864a0c5c14058b9831e318ac5bc00925dd62d696a8648a80f0244a0358b3aabe567caf4576b8e7e192c3a0976ab16318ac22a94c4b15f18dc71258ad833e4ce2c55c055313162a61dd83deb14f010cc52c6350896115465957ddafba118ab4ec04f2d39628e9c78e24b1435b0c22194ccb13f0d2c11f9234b13b123ca9b41958c620652c4dc43519655836012814eaacb0234044805f2a6132ce1f79565289d18d621b8634859b0b3412144fd89fe13f4a144c99869648d2647c2e906960cc2646c23f069d2fc61c8837f19652fb61b587a297d72fac6468bed0a9232625f5cc8f17d615045f84c8f8a86151464755ff86e20e2c1c18cc0a487583492195ff1a156266bab959f2a0d625e02182ad29da48ccc4ac17101c1624ea83959f1c0d6246225988f81a65032c46c47d0a294846018826d242158363a7960cabfb1de4afe4c2f84ee30ba57bc3eb15ed5f5616197d4abcb162caf24d8b81b2362aa9fc0452a7d38de36b8e369bb300f46ec57e5806e5f92420c1ad10814c0e22b93029c7b01dc71e568d8dde5a32a1bc455286d5b162d296c4b1171c6c2225889807e173413e840b04925d2c9895887ab06235ac42c4b50add620e2e692e4abcb13bcaf25881a3f22114b12587f8302568602495a12d0961f62a190b2b0f710d42b355eb812647e43f7800d2a0d51e69fd95eb28f161e61f59620b0ef0b240da8e6cb0eb10949f2587381b20494c38c4292f3161be213933ab0db012c069923a8013215c0048854b0d700eca764dbd806209b403845b78b6e36f2c34c17126bd58de1369636b0cf1184acc94fc8c6b18d4a27537385664dca903c031240e58d2c19c45930656196a0f8662ad3b1074b4e481d8c3e2074a995863aa664b5c46b561b8c3e586ac2ac43d0cb560ce97d8637059200840118445019e051499a58318442507aa23c03f288d468614f91a0a8a70064a2957ff85d20d2c978567982ca59e2bfcc7b12d755fc633e83c70ed15f6e00c801f01115ee6010801b01115ec6a469718ae530a5c14f918aae1f))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c612480b85262d4416f880b160221845b38c490f0e04bc288996096032d1c5af8b0118522d4e12c881896a30de41bd8b6924fa2d825a3c2930efa0b7c40392d50c9242d4328864f18a12c0e5818b4717c22e0c5ed4b0396062d4c5a88bf518322d541d5927d06f2307c5e2974496a31b2c5a88b4f181a2fcc1bc927d0756305417c8bc5904e20425a8cb8316a249f45abc77d16ad2e0e1bc8b638d964aacaf14b5397fe2fe45fd927d16771df46004b039142225c44a926711962c0cb198bfe96071b5411782f706f2578c5aa4aef8ed219dc3b593830a7e5fc44b08aef18362f7c5fe8b53182e08bcb384aef95de2d8c6188b03189e632c078926e95df2c545778d33167632ac5908bc495df0eb41718aef195a2f2459e825506f204bcc6580f11c364812577c22f170659c45774b838dde0eb417180f12ce22e0c12a8c05aace578a58acca119a22e5c58a8b2184aa20624b0c96119762c846758c3719be03c436581150efa1f3c67692670e2649f417d822f19cd090e38f926523da5fc43b4933309f6006400f802704864ba24b0c961180a1c7c93291ed2fe21da499994f90032007c121c0a70ca6090cb4b80dd0bfe022acb1c34907bd658636883931c894b3e967929eb2bf058c7cd42a1806a0a8404d53abaa8a4eaacaec449080d656e0048462b2b315fcae757318c561a3c3414fc589b213443818fc4acdb160cb3655438b760af4aa14695afaa050a2dac3d302be5cc22d8c5b10d2a16d2cabc60b09b10c2e37e830ab2ab15fc6f39454ae7b5cf4b7159538b6e4882ca8c0372d75653e27987150a7565366938d290efe33faafcd5f92e31652e2bc95cfabf25aea755c68f2b9d34c623e8eaa801b47e430f87ef001a4862697c4f109e650a4b634d059a5e34c43bf8d04b1630c6c18b81c48b6f13c421d85b6aad355a4c58547385520884a398faab2930edc1dc9334b28f0d241a8824cb18712542e598c2b28b171c32d5943885a1902a7bc4dd0e6653da160c225058256d2ca0d8bb27d90516156863108b20b24ada828d004200a4068814530b5601615684510c62198c0208221300a3eaac9fc26d00621eeac9ec41d25dd4d0638a9340b277096433492b4b2730eb49688197326f1f84416593587aa0a5416e5933816e567c977593189b61452c97c73318ce6362b47c57309ba5a3a3dcc29f2a66229445791f90f72486400096bab25b0a64c86c26d2e214c3e6f096f50526099498754a1883a5282b7dd6fb00d9590620f9640b16b507c330585b8c62114422258598e1a0d8a8fbc18f2cfe13a48fb58518b9a108c2b653a5a74a118ac04c29b21156016127834b2bb71b9417f52738e3249caa39d473049d4db69ad936caaf318c49de924508a2171c1df95790cc5174e3188449277a08842e980452bb5588e01b9622af630af43a98670aab3115caac572b855a56d2b53c2a92e5d1416282961aad233f3ca995623a99a588ab33c3fd0b3a0ab4a3b55a788a20ab4b9747bb809258d43dd921891571374a2a87330aea569c4554851857a229445788ad10a2203c42e88c92ccb0b743bd8462aca7109ca005605ac0a032a294c0410159147e294851ea5630d0436481cb2562575a039c07301c5524e3648467111d5236368838705ed49a671b92692d614fa627c8564823303cc08c534f83fe49ae051817c820f041cb29411781e6119c24f926b022d4d1e36a822f2d2209ca98fd8c925321982984c47d268d4b1600c8148a43b4b1402f805d24394b16043808904f20472755c59d2589393620d96be90a7187c4294e0f88fa4b92177c2eb05de13ecb534a9b83fa3422176c4231571091e0fa80ca83c7078c1498133048e078cb2e8299053a3932123c1e3052604cc0f18247053e383a123c1e305260bb417482470c02093c0208d82848f078c14982ed05d2091ca9f80411b36012c54d4e7b805e4c12737c4570b1606ac9a648c5918a4caa719c77113dd32160178c850135375ec28932a9ba7095c71d4c85a7d232126e7c6510ee227b26e5c41f2df1371e06b955c9b87164c6cbc897110a16ca6cad3bd0095078e70081e3017a18f43484d7f8146038a6b4c0551aaf0af4aaa48a787aa0f6c7194805923209763bc891483c71a3c0f1825d2cba20140ea88a707ea6164bef8d7f1ad2365c6ab4d7fafbe365c6e348a78d1e078c12e880503aa0c841918d7f114e61626bfc1d505da0bac6bf8d65263e011cc2d96649aff075419083231ad2229c6e54d6985da0bac024985b2ba1229e032931e900b07540f18d6b1ba61ac402480b90f86203416e86b387aa42ba12ed65d03aa09746d48d6b1ba64cac02487af23f21aca12ec25d1afe350c02486b323f22154a028da08d670bb417586b284bb0bb4175825d2656599c3d787b123f2215ca028dcf0d67616c05c425d86420c8c032831f062a0bb435982eb05de35a4c178d650c6e4cd41f782b304ba375c01696ba83c71a3cb2e81e3007a09f4a9f98050bfe2014453804b1e4a354a453c03d04fa60142ce82ed2a7e0bacc2d88a71b86374a453c8a71b2a39dcbd58e6e914f1cd41ea88a70c91370e74f90af24021cd4c5a87bc900b00f4174827d269d078e3478dc300762014025805b2926615c0698d5326125c6c0f1940c9b931064c0448058d721ab418a82ed05d64cd415994dd0e8a201474f8dd3215e) (q (ReplayFast.packedGroup 6 0x1ddc6494b23aad211242044b21b1ee053258fd69f23d611f42ce8c670a352c7614f8d57057a00049174b1b858e18dc4214b19a5aa4d6c2bf873327fa511258ac71327d52c4e298946296230724aeb4b0f86925372586ce171f2d26c64d9877f13612c2e5858e0d32be3f92585ce171f8103a602e80e8960b0d1c94a8afe960713ec22b8e9a96030eec1dc80ce95ff1b243804afd81e20e9c9314afb868658ca57cc3390da20e4c9534af381e65ac23a5c6570e952bbe05180de95db07e49074ae58a564a32571d2672e2d2586212931292ab596c04e494984120f8a49bc40f1ec5248637a831310ea1282430c3472c65204609799388fbb4e9c21496268d97547c068467b80d6090a329c22f00d6374a2b0d74705f10c4609786ca85ef24dc49c822f128d090e36a822f1c750446012933481ef080c9074069877a658c14983cb07c60f7cb9a929b258e071c104820303e20ccc12182f70e0e1c4c4a480f700d21f740888cb715fa2c72088cb0101e22ba466086c512421c02034c6f3197e2c8c61c8ce3180e2e8c67782e104ae03c4368851107265d1440888170f3a649c3cd87db11ba0b7408881690e7a201c03497f881ef252417b871d077a658c94d92c707c6080c0f8824307be0ccc104973501ee0c4433d981c86231c743898707038e14fc3af86f302961a4431e864f0ca614e41888b6716aa2f1c5cd8af304ae08bc2c986d515fe224c2d743118ac20c44609991f166a1b2e07899388ac30e041bc8cd2862342bc571857f025e30645ff8c1f0daa632cb1e873c81ef25241de929b32c60f7c18c82f70d6a1c7438d8aef0e261c1c35392c707c6080c0f8824306660824b9a83cb10c26074365853f0486052c0e3853912aa158422b8691059e193c30b84170622258457280f715f21df457d40f7a15e04bcc9c90fd20562b8c07b8e2095cb0e041bc8b1895c742bc2bf90fa92c32b8c5768af515ca08bc1bd88be86230b8c379831112c22d5c1d680f11606498c46587012bc61b1c5ca4b0384ae09645ac4aff81e25b724b0c6f317022d3c5c98259324e232caf14311862220644b08bf9181627061bc869692c32e0c59d43118622095c12c8ae91849255629f86f3088a64744b089c112aa095c4c18937160625b24e0c77d126125564e0896726f62c0c4aa49c181e22064b6e8bb92d4525864ae8979128a24a412b881890c31c7433dc67d0cf621849ab4949877a4a6ccb183df06320bdc35a871d0e362bbc38992c707c6080c0f88243066608240e3973512c2270433e867b10c2252422249c1877a658cb9a929b258e0f8c0e38209040607c41ef833304860c6417b86b50e3a1c6c57789610e26607429f86910ca62524222856108ae0b3c5828aff13822cf434b8d20960b2ff458a8c3093832bfc5b14949929228ec51e89c116070e045b14aef8cee17aa365c6530d210bde1de996325364b1c1f1820303e2090c1ef83330412071cb9a83cb0ed65fc43b4853f270619dc43082f712c22bbc2ce864f24fa4b843658b031a4a33445e48c1b1a6e144457f86d1025e3912581cb03160a0e041bd8b96960b42d4399877d21f6303c0978bba96072f2c60e8caf16422cfa57fc37906f62f2a365cc451862314c5a88b4685ef0ef4cb1929b258e0f8c10181f104865fc43b488610ed60f7c1998209038e5cd417b86cb24fa17fc5818bdd15fe30e457e8c2c96071bcc12b87dd1606337465f8b23194a01ac17080f10762537a581cb03196a2c34660806b01e21b14942870096072bf458e8b018efa2c9257ec0f115d3578c490d28302291f765fb8c07169630241c98b628d97199c36587dd17ee301c601880b914208bc44b92672d551f7612b86f30cce1f746748cbf1646329445082e101e224823eec6670fba32e445086c71ca11f7633382e10fba202a490c3b128f9202e12b86f30cce2c7c585892111420ec4974889f0abe209407c8b1a8fbb0b8412b86f32bc6232c44a99271142328a365c6f317ba2bfc61c8c2d184e1b2c17082590d37649c71746738072468a17bc3bd32c64a6c96383e3040607c412197f10ed2218433b86670ed614fc1ef83330412071cb9a86f90e9e078c1e58b0310161f7432782f726f24ba4a72991085ef1dac12197f10ed2218432892e1038e199c581867327060a44327865104ae199c29f802925d2157c17b869b15d11f761e5874f077a658cb9a929b258e0f8c0e3820904060f7c19997f10ed21dac29f81f1048619dc3338b03101621843ee4ae995d22c4a3eec257075a199c9c184550a7e0ef41ef8333038e5cd4cb186f903c64e0498b93572686157cc88874905ee1a6c5748b0f16222b9458c812f07021f72574c3ad05c61bcc07888250626227c43b87e10bc2065c34f812f093a2e4234dc3ad05c61bcc57480f1104a0c4c3e5889f11aa1f8441585e1032e1a6c097836106f6578c5e94ae9875a0b8c3798ae901f2209418987cb113e1f8441585e1032e1a6c097836106f62bd2574cb2f16622ba4373928b16590bde12b86f31142227cb6e80f101f20bdc5874861814e194c98b42f791422254465889724ce08bc36a82f706f2578c579480b875a0b8c379829310c2202c57e8b6718562c1412c80f1240a632a57ec59d075a0b8c3798afd15c62d64078825918092bf61bc82df0c2e203420b9591215d21865ad8afd1866) (ReplayFast.packedGroup 6 0x20645e48c3318a218242f985fd0f92209e4138a510ef628aa413c7810eea28b23e4c82703e61f22413c9170eea24623e4c3cd07b60cf413283ef003a008c3e4891714a2280451e8967040a1bc412b8931011601ac0788d6329bd1f261e6833d04ca0fbc00e80230eea24645018a3f146e25a410286f304ae1b342c98933011616b403580f1110a358c3e44819860e307c1e58265088210fc21983f307de00741f88023004e206432d8bdd1492244c2e186030f02494c4fe8a2713aa07fc0f98205129605244b1892d011604bc0358f1e90330c1c1ea8c1f04ca0fbc34788190c12209c3c08a0118a663ea413cc1f060e1a3c16a8827136628ac2c6973e904f0c1c60f868f103217f42f983cd07aa0b5431e891f1352288c51097f10d9a164c38f85ad13a2209c446491f983e0c1c34788190bfa17cc30481e30df20f341ea82d5067a0fcc1f88c150dbe132c9bc92530966163425e87072e7e267c48f89a5135a26ac4d382e301e61b3c23386f32d15305613283ef003a008c6128c150112313a60ac26507de007401182050116313a40cc3db07aa0b541e583f317f647a4bf8973f14761c1c38f853f04ae31a440c8c150efe30b42ab891513ae259450d81ff01f220444a64819949a245c4ec8a2b03fe07cc102894f12ce20644984c698f021e0c5264c67982a29343c18a2a983f0c1c1f78c1f18ce0ba43728c6926f21c4c16b8c33133219445214c338ef230cc4ce4c6987aa39ca633c30704ca30941f783d5189e0f6c8978c53803a008c92b4c1f983e0ba461c93bd069d307e183826507de309460f842918a5307e1838265184a0fbc00e8023183e132c0458c5387aa313e7a5826d22bd3096014801d0b8e093260fc6d90dee0c1c132863d07de0074011898126f230e43898bcb189e274460f836f011604946124c4f8ef6292c32882d71339307e1f789f513a20dbcc7d4307983e0c1a60dcc8d1835307e1ea8c1e98531dec4bf95dd1309307e1f790aa92fb0dbc855496fa4a60a3a183c97d183e25bc220843307e225c46148c1b060e1be4aee87130cbe04cc957430793d618f44f789e90eee193430685f713c627944ee89e70d8e164c2d6888d110a225446686c70e020c1c1a396d91246103c25a89e0985325bc4be8c1d8ca227a24becc1f12de18f44be8c1d18522f7434786010c1a17dc5fb8a3b189e27ac61b89e513da30acb9f86cd0b261df44ab853f0b5a278c44685572496278420780f90941314652787751499313e60f897d183a0a0c15983ef277a0ab41ea915f24623f82603c3d5232925f660f896f0c7a0fcc4b8898317f2301c3c091e912fe25e44be868f0c1217f4ad4973f12e625ec4a9853f0aae1b342c989770b5a103c07c888d2496128260fc96f183e25c4220802905160a44627865112fd313e60391ed12fe3116347951098731bdc220843307e610e438c93e72985307e22083f3005210e4aa78291183e1bdc30586051852529c38c94c2983f11040148291051625bc60f8c3723da544434789e8986f27ac4f78dcf13d1307e22080290516307c6198a4f14861dd43288a4c98671dfc3bc8a510ca2292a60fc44100520a4492283f307e247b493292532a2214fc3478c1f19321b8c4e18a43141a1e0c51395e323fa155c46589631432492c08d4c3187924922616cc150efe1dd4ad48a4e985727b44f587710efa27bcad489e298531104219860b0c0a196a613c3d5184b0f6c897496f888200a44b783511815307e220843308721a3c34385f10cb5307622084330cc21804c844c1b888210cc30586050cbd25be4b78c0e930302f4745496f92de0c5c1aa834913020f8c4bf843307de00743478651249225acbd9898516da1ddc057820912f125be4c1897f0d1e30644c087710efa26144bc83bd0ed256a438f895312de4a441a4896d06f65584af14c1986aa303a60bc1ff122930563bf87811451304e497877f1245303e22080291817537460583de981b008c21c80cd03e20342605c3b70521302618c9236980f260c3ba8984980b08244894c0384b66482600c6f90e264de25ffc33529192db65b68fe1052a3f4a5fec9ff14021dc45014bfb936226825fccbf9130528ee51d8a3c97f325c43bf8980947728ec3bf89e697ef27744ff877f14012fd65258a430ef227a25f9c97f045e270a5f0d925235a161489d4bdf887e10cc26284cb0a652f765248a430efe27a25edca2714921df45214bcb937a1dec4e44bc994961dd45244bc780d624c25e2c18b2a012eee1a89916974751f42f04b9b80aa534a5cbc16316752e563758302972754ac4ef437186e2262c1bb89b686e30dc41b7898687232e4c4c4839113b12e4e1bb837b13352e4615995d097070024b864b81a99a21525b1c0332df22d861348271006659041fd83fd00aa50143cb8d4d2ba2215442c86f311420ae48fc884525b2320c44f92cd24f12d6e1368dca96b300a400e85c731a10d76ad5835c967b10fc59e4b57824a10a4b0a4b5584ca042c0424b53806e0a6cb0e809a96a324f44e5838113d92d3e18d92ca969705fc45a4b478d5631a259fc1a327052cf6226873f28b12cee02a818b016e2cd6a85938c966300cc20f97a6965f5d3446b421f86320bfc10f487b89ba15d443d4b0da56642f2585cb0d1616057c0b18fa2965b13e42df44cf8dee133a592cc9b193e))) (q (ReplayFast.packedGroup 6 0x79c4f44c8387de051cc748c829943103c2598a16990725f46418c69048d326e01184390196033433e95a89933051c8f3891698d331a451583db193207fc48b4c9987de0f548974c8392fa30dc1a78c37183a320a648c40f2171320e4e38147180a28d4627c983187308bc61c4c458dba125261cc3ef213930161f983ef180930de60c8029003a5dbc1268c1d8c16292260cc5fd1491301636d85d697fb164c2d9497d828e1d221c9c3f307de175c30297b2848f091c0a38393048e24d60a383ef31d1246e39990bc87271d244a7424783ce24f421f83ef004610e40138247072625343c18779128a25444a585250df257748fe871303c625040688149126a4de48f686e5127624e41b790f920a64ac40c0891b11e20814897439383ce24f41238147072625143bd8b1512a10e4e0f3893d048e1b6437b83ef0b1e354c9bc976f0e3224e44be893a848f10fc2198539129e14ec3bf84bd1299079e12383e3180a0f8c1c981e7087e10e45fe97350ad6091c1f78a2712c6292c2a290be97fb091c1f1839303f2079c0e38bdb25262ba64b1892d1486270c078833b15d126763bb8a42932f289c4a589c3149627544b1892d06f204bc078854532710e4e21f8393028e10cc3a485350dc61d1438c824707de4a4c4a589c313aa0de48554393848e2f6cbb783ef129629244e18393215523e621f86dd3239091e1f18c19132e2ff40a383ef11f2303412383b92be653741a497b30b5a26644c98777183a19f44ce4c1d8eee1df44ce9249133523e64cb8bfd028e0fbc00e8c09183a57cca6e94b9069219f49b785ad11f226644ce82090eee264a60ec99718171104bbc4bfd8866007461b4997828e265c3a4801d0d222ff4606932f05064eca5fec1470d22265c3a4858f05260fbc1e58441087e10cc1f9802917fa07f410185350dc64b9c60582a90bae6524148936b0566098430b84172c620fbc85d4c0b8d2200a400e802305620374ca4827d0116658c2ff969697fb051c34889970e92163c014801d0046009c99682b132922454b9b83df0eee651c59ec9190e2649f2586c0f124d1265e1498147088210cc014801d0d22265c18383bd253601a433e9963161a02b40b593e0961b11041f98029003a0fc415896970522172c929499787de4304219801d00460824c7a8201015a5c6c48b87351fc242bc7a598fb3095260633e82908f931574932464f87de16c6188858f102516b6b879572863b645c1454311961a3e72183c307062228b43b88a2a86231ddc3be8a50860f293452787731451091e01184390412091a116c95d128a27441888928828f08b42208029028e0d246054147845a30244c085ad0d1e078c22080290b62193c0a38307088210fc1f88329077a0edc39192ae860f0b3c14541478b62170c2d685ff0c9e0c1c1328c25045a30241f18981028e078c22083f307de00a41f88c0d0772537418d831d051e2cf49298c4f17fa1f2414a899b13321dc44ce47c987de45ac8b6841d1e7916c62d6822d1812051c1838265130211042198663184a0f8c0f1863d0052007401182ad0f92303414883b707be0c740a180dd122a23f448695e3045e234444885b08f9316b434783f3045a30242f58147060e099430b841713021104219866305260f8c0f187c907de0acc1dc94dd059e0c6c18e899704da2cf476f80351bc23d5a59ec01d0046035c7a8499787de58c48b64981828e16b434781e3045a1f241838265088210fc21983f307de00a401184390e4a19443268c1d2e82305472a916d22ea5dac1f18c0922de17ac2bf8617082e571442e88810f121d3c3a991710516507c1dc82cf16060824ae041478b5a078c2208029028e194461c828e828f16b437b81e3028e1c0c9bc4147828e08b22d6c63d07de260422084330b5a196c2e18997045a1bdc9bc814786aa110421f9735028e0f7a4cbc441086616b432d85c3045a0fc459e8c45132e4abc19483de988b18f41f78980967b08b418e831526f2265e5ed843f0866007401383e3259208240fa8149015a2cf4873894a8b5b08b4183826508660fbc00e85ad183a265c1f18b6d186f02cc0fe80ae8b5b08b422080290b5a0d5460545ad845a302418382650cae18f41f984390c2616b42f5957d07725374cb18333138632445184c338dc612522d6c30704ca195c11683ef077a658c6128a31138608bc84e422d8b5a0fbc3e4898b060e099460e89e9088200a41478c3313ca08b484e4c3387e60fc42fe864d0b8627ac4f692531c653076014801d28d116b66418c1d05560d3c62287c913da27ac3be89e30d8a0c1c1a286ef1866279461b8bdd0c7a0a0c13083c70cfa272c4f3876d18560b8c12b85930aae255c2d689e1075a224407c87ec988b1f2460e8c8305560d3c61b8bdd088200a41488c4523d909861f9867904c130763e48c1c99071f24183863d136e0cdc641865713ca324611786d50b62224c3ce82fa99071f244db830704ca30943e489ed060e0cdc156863d088210cc1f78c3313ca196c117916b22be3f4c2d8868f06f60e4c449917522da272ca058801050609cc15b89a098671f2432789e8983f04bc87c4c15992208ac11689be978f103c25989e0935b27744cf860317b9269e4cf8bdd0c0627f24cfc5ff0bfa2fda48fc5852f4520665e38a008f930fbc1ea83db225e0c1c16b8c1f0c7a) (q (ReplayFast.packedGroup 6 0x27942c7908d02be3e749af8691213a5c2c11785f712e11bb61f78df28dab1c4c37c8151087e10cc1f7802726f21b8c29a91fd215605241bc91ed139518fe1f983ef07e21e0c3bc863f0dc612542928987144e1be438981e31d7518fe4be823f02a210fc21983ef0a6a42ac1eb838506e642344e489b50b1649922d9c373183d120e4b1812f13a9091e11f81e707de27ac12389c508430e148554247847e079c4f5814707de5df44eb8373215508fe0f38147088210cc1f78029048e24d411f8421090618fc2d9852b0a62261c3768a29183a577436a46ed828e079c1238935047e1084241863f0b6614ac4c387130a6208a428083410f06289c50386c924fa212c64487008b6708a41f78029003a2f7463390c10a4e16cc5fc824d2f660cf44cf85ed1476095c376877f138e0f5445f46ed938a283c52686cf0e6a38ec033806b182624540fd8d7e8b672f7430085f7147616cc44988850f3a233437689c517fe2932376c77f2bc6271a2d9c6ed0efe284451a85930d9216ca376ca33149a1b345fe46d5984e56dc9f0463f828e120c1238935047e1bb463383ef0b1e309a241c42100520074241863f0bfa320a31fc23f126a091c0a3863f0a562c544d0463f89061084114823f126a079c014801d2ede093461b85ef17be28e44e1892d12fe269c12b8335070e1b440358e3a890708fc22083f300520fc430589b11792120c64686df12dd120e305823f136218142108229126a14041238c370f02270c5138a310daa2ffc29384b3102e283450c886908ce120a210c421069e108411f8935048e051c31f877f0dda31a231fc421047e24d412381470c7e1bb629586e52502261a31fc3ef047e319c123891503fe309a210c23f126a091c0f3814707e60fbc1f884210b3a218c5e58bdd18ce430429386ed187229344e28c510c7e1cd4929899923ce326c8af822f17f211040148bc69873218c210859d1796091c49a823f18ce149c376814707e60fc43bf8779138e294492989d906de30e25e3cbc7052130e61f7915f046230e44cd4bcb90c608fc49a82470a562f2c627ca27183b1e0c5214bcb847e218c12389350a5614c4210814707de2f2c3c189c5183a08c44cc8c39856205c46134c1d930e10cc1f7915f07ae0dbc89089d72b6e47b25e5c9872bba26f451489a91796301616a8978979757744d481e30df21c4c9bc86c3028e17dc51182590bee288c19a8cad0e01261e4c38a2d0ef228a24c3c7830ef6293a431c23f126a091c0a388630a56261c58a89b10c1625e43bd89849363051c58a8247126a14ac11f89a194961dec513498790c61b6412389350a56108411f814711221ae43a248918db21bdc1f79379162a1c645e5822f22be0dbc4e8877b13b5218e2108863138e3074627486390c6051c1f790c1084218fc1238c39130e479c47e486388421b3411f8781126a140412388631386289c259852714322834233848310d61e74aef84cb1259218e21086cd047e1e0449a8501048e051c1f790c10e4e182c4b6897905c2149c259897512ee1bd4233848310c621ac3d0879d0b422ffa210c23f126a091c0f3814707de224421089a1180a28d44bd8781146228842fb84c7096628bc4fb8c91142d26865ee8bf90c0228d43bf8a3291230fcc1f7852b0e5a489c425ca210f0628ca396cc0514421dec58a8a36884308fc49a8501048e051c2108a35137e1dfc3c086d11466288429384b31412285c233890d0906479c4358c150f3a2ffa210c23f048e079c0a383ef317e30145ee842118a25fc44d882d11332479c48a4421847e091c3bf89c719324a244cd423f926a079c0a3843f08660fcc1f7823f0e5a16742eb8c050dc21ba437389ad13d627b45ee89b70a661dc43be90c10c0217b4af189ef0e6a25c44f388cb11a249ec12b8cab112a212c2f297dd08411cb611f8935048e079c0a389e5194622444f6852b13c61cb44b885f70c16279c4f5877713de57744d08ca504b226dcaf18cad9196225495a86670d211cb60f389e503ce091c49a889113da14c44ef86d30a56278c11f8501194a26dc117872d195a27aa396c3ef047e079c44889ed048e24d429589e3194a26dc117915f028e1b643a2871913961cb41b84ca583ce051c372834f0e8a27ac389877713dd22460a383ef2182079c31f889113152f1e1e3867d3189224611f824703ce051c396d1e7120108fe0f3872d13ca08a449a8501048e051c1f78ca513da1b3465190c10e6a18fc4c58bc713d61df44f1852713be224411f897119126452448c9e5045200a400e89b7049a5ccc2fb881513ce22445fe4bc7994a328c3968935087e10cc014801d178e14cc36e94bd0c1609325e3c3ef03ce32944f681471946430439a91950be618244f38bc713b9329639689350a02091c0f3852b0a62278c4ef8ca513d132b664495e2994b079c4f286d30452051c65289eb0eee27bc64487132bc61d1437289b6994b00a400e860b19075dbc126472d926a091c0f381470e5a14ac370874513c61c4c4f7877713d217f44f5472d83ce27a40f389ed028e0fcc1f783f121821cd439691951ce2172c4d686010bfa17b44b889eb13ce1dc43be834504ae103c4f789e313c2494cc9584b5194a272a49acc8303ce24d44be89ec9957105c0f3814707de0fc42ec840f0c2e2784c5f92a8994b255c72b89229947) (ReplayFast.packedGroup 6 0x12f419a81fb098e09841c684b3078e19f4bf895a90eda1c1c38f853f0996182c1d281e9074e212c4ba8a0b124e281440a89ce90970fdc4bd8a2f1256285c4e98815867a095c24dc0f3081e0b8c49043a592e627c44fb892513e627344fc833d04ae1b3c07986f508ce0b8c1d1968883f70cd40a3872d03f50cd61e583f307e2181436d85ef099617f45e48a0d12fe24b451c84b324a60cf437982571432275423380f305c60e8c1898875093e103c4d341c582d203ec0a381c5066a12f41d2849b1792131c2fe838c8937051c220843909661f24ad481d30e0e131c24d85ef0bfa1a1a24dc667093627f44b989f113ee27cc4e686770d9e119c171872f971a27e224dc49b07ee26ac16a897a8937269416a8974874b131c305884b13f90e365018a3707ee284a19ac781066907160b480fb0f02071419ac7271352182c60241c582d203ec25e8335038a17f42638147071a0b4c4d5438d874a0fdc1c643a585a6268a1c6c2d313490cd607d89af097a283419a8a310c0a0b544bf4335828e0fdc0fdc4c713f907160b480fb028e00a400e8023004e131c0e2893f0bfa64141fb84bd128107160b480fb098e008c21c80d1038a0cd430581fa866b2634577890483f712f40a381fb120e0fdc2fe890c83f7131c0fd423f8bfa12f44ca83f7131d07ee00e8023126a03820f4c95f07ee25620e2c1ff11f605a407d81ff0c160b5447a419993f217dc4b940fb8efe0f2c0118439129a2f74633824701f606644eb871f2fe203440e28999182e2bbc48a41c5888200a4bac419981f60f2c3bf844100520d7c3868375038a304c0cc833d066a2fe44e29801051d06661c68c6705c60f2c12381e912ca0e9c0fd973f0aae286c07c836110561f2c1ed819883f7319c0fd83cb087208fa1c6cc6703f6091c1e58bdd087219f411fcbfb122a08fc1698998847f028c03941c586ea1c3417183cb0efe319c12381e901f625941d38bdd067e072c07881c50f9607be0cc86770cfa28ec12c8bfa8333094c1f985eb147609645fd83c72e7e14fc16780b5033264dc1b041e997ba0fcc37986f51476286c33b85eb0aae0c943b641c58efe03ec4b28375074e20ac92740fb848e319c1e58bdd0efe0f240f48c2d0f921574c9595d90cfa275c50d8a3b23c62fec1d282e306ea09640f783cb17ba319c123855d079203ec0e28c9b2d520b545fc41ef925e0cfc07987cb105649420f3c3c903de62f20e9c3c923dd05a60e9872f18ce1dfc40a8169047e27120b4cc670796079c1c683352e8a205c3ed877f18ce20542808151048e16c40e881690b1e16242548af92f8a425424d8a1a902b193c25489c5097e286c49781d101e62be2397c151071a1dfc21f84330a76283c28990b08ddb0a5cc1741d382a200a400e88bf03a65dbc37686030c12183c518824d141a270c4bf822f0a26428a376d76f02a222fc0e9838d028e246c37685f30c1617f485887330e5e144c4dd8a0b12ea282419a97450b2608bc58488148ddb28344fe85130dda431a48dc15103a61e0400e8023123627f44fa860b126b132c045491b8f020074011884b0116132c448c1470e4e281c2fe886387ee2882425c1470c0a182c396ca3107ee2832376c41b1e25193e1f783f1048b1bac24a423f82a2319c12385b107962f740a3843f08660fcc1f8853b0dd6494c4eb858f0b1212fc49781d120ea04bc4b295a9037e1a3c02541e7897e304a0e9c4bd11f1051e1f78147047e0544122886303a622fc86081e7123629420f3c1d303ce0fbc11f864f0eea212a0f3c23f02a209140e988bf03ce051c1f798e913d9108641389ef13da1dcc4f141d38c9e218c12286f7047e05440f38147088210fc2198029003a1b644be89350a6a108426284ad0dda4de438c89810c1617f4126829103a61cb44488c2883a727bc4e589b7124627841bc81d32c8526064d089e8926b24d412286d9047e05440a3843f07de009c3a28719029a42ac83d8155211924d62c7897c912742ac83d81591f391086327823f03ce0fbc4f184211379218e0f3889310c627b4122823f02a2051c1f788bf31d1224e12283ef0db237cc600486390c608fc0a88245117e051c1f78893218122fe21f84330a7212f429d4893847e0e341f793e290c708fc32783ef109710844e3472794921e04513464faede09122d9c98727bd091611f815103ce09142d989eb13da1dc43be89ef13c616c48f6823f02a2079c2d9824513da27ac3be89e30ee227bc2d8814707de2f7486087330e4e1cd422080290c9e255c4c08c2a8c9f272c0a8843f08660fbc0978363220620b429d87db02ce072431fc4bf124516ce0a381e7048a2f7411f8151088200a463382470b621a4433e93e08b6310fc013814d0f920522123cc510efe1de45284245847e05440a3843f07de009c123863f05d21b94bbe814d180209143bc898713b616c417486e51802054421983ef003a02b42d98c2703e625a2122c2e90dca300411f815103ce051c219801d13de1ddc4f1864f0166627c4b8874906060d142808525045209144ef89e515fe1b24644464f83ce0ba43728c0113de1ddc4f18027047e054421f81472efa0534327479d840a240236ac6f90e26078c9bc463f83ce051c31f89b70e92051c0f3823f0dda054421983ef0daa27bc3bb89e913c642ac1c783791316272c141871924fa)))) (q (q (ReplayFast.packedGroup 6 0x278c0b4893d087e10cc0bf81670392248c25f853b0b2107be1f883f3022e03ec4f781d324a6044c4f586c50efa278c0b4893d325612d44ab81670392248a0e9c0fb015a044c4f586c50efa278c0b4893d022e27bc0a3843f08661a9c37586e903a6277c29d89e512ae144c1fb8bf7096216444f0853f2d0d05a607d811713de07bc4ef816917ee12c44f081f50d4e1ba40e989e512ae03e407d89eb17ba045c4f7860d17f20d14380886d119614fc44a81fb0ecd07d64f58bf7096227843778bdd05d21be41f983f126f2494c38389cb05c626b430685f513ca2fe451d8593068a524cb8b416981f607bc0b489de83df0fbc1f88527048905a607d89eb17ba0ba408b89ef0df2051c1f983f107ee2794374860126f2494c5fc89cb322a23443fe816925c6248a0b4cbdd0c022fe412180fb13d60d1437783ef00d6395c1398957045230ac34798be822703ec4f481470bfa18240b4824713c902b608b80fb087e10cc11680ad13de044c4f189e90be6279c1ca892303de24f410785390a2264ac4f0860b0c12314c4b889dd00d624da0f7c0fb015a08b44f485fd13ca051c0f7816903e9091e12389de83df03ec11680ad136e07bc1c043958bfa27940a384c513be0fdc26689dc870327a42fe89e5028e0e040fac9df07ee18244ee41ef81f602b4116811313d217f44f286cd022e27bc2f989e7087e10cc299816d098a13048f689230c1627744e5833912e20dec329411381f602b40f780ad01f608b425e89df0d9e12cc4f081c7028e10fc219893d0a76144c3ce89df08ce248c863848510d6131c3e989dd0836044a056c22d087e10cc1ca84bd040214ec1008027003a10cc10480ad087e07d40a4857121ce20621cac22d022e10fc1f88439072a0c9c18f83bd07760edc2548a2d13b625a42b586df094e272450f837b30f90e56116835507bd0e061f783f1188908b6210877d022e03ec11689ef13c60e042c69264870310843be80fb045a278c1c081f312010e0607d822d08421df44f181c702ce07be0ff890082cf03ec4ab89cb0e1a1df44f1893d16a20d8c097882b105a1f6c0b3851313be18fc1d682e3022e03ec4f78bdd01e207bc637422d88421df40e38117087e00a400e8023004e20640a88381060e2f6cb9b83bd00d207c407b899312ba0524494839523da2744171870d075a6164116882b0a7e31bcc0e95d90cfa288c12c89a887031df440c8151038e10fc01381f50412081c0a488f3123223bc1c091ed11fd0e0607883bd12260b8c3868381075a0d8c408882b0a7e31bcc0e95d90cfa243c12c88fa90332064100820911e12066014801d0046009c4a281fd2e6d20561db99628843045c07d89eb149e0ef4cb180fb13d6045c52783bd08424ed44974727afe20a2a210c117149e108407880f312ca64ac50d442181f627ac4e281c7122a07f457c894c822f03ec3a78117060e10843b889eb07c6082448a45618ac20d8a254c441087e0ca41db991a8843045c07d89ed0e9e0c1c4a48916874b08241f24117aede0e9421084bd141a051c4e184b3098e132c50c89fd125a1cb419c86050bde25fc51c806b081e045a210ca490ee6289a1d2c6090bfa0e9451a874f028e10fc00e8023087228041fb8a11084217cc30584c5095a28ac51e89830116206450e85650a82103c7b243a58bfa1dcc1d28a21099617f426389f7003a008c49585f30c1628bc045897b00d6328478743a58c121dcc3a786f1087e00740118439074a0e9c2108a07098a12b4494860b142a15942f98979011603cc511806b0686103c12b96db1ace3d9444f875710491086bb784cb097a26ec210822f0951108625e84b3140a17f421084a98c1625d2210c92700520074011826500d609340458f3f081e17cc50543a793ea12f44f843a58ee60e941aa814707ee27d42f989f92ede26e41d384b313e50e9e3b9814707ee27d421083a731ea2492210c89f327653744d143a78fa62bcc0e383e2874b1d3c07d8147084212f44f489df067b17f426389e5048f0fdc4ee40fb828e0f2c07d874f0eea10841238bc9098e12f42fe81d79402071650883f7146903ee07d8a51038a0f2c526834103ae28d4363833d1ca207ea19ec0fb14a2071463383cb149a0d040eb8a35067a2fdc2588a1d0d8e1bbcad4954912ce27641d382e301f2206c5ee82430c1a2fe219eca4d028e0fdc50896331196235444a924b03f656a44b3954913b20cf42548a1c867b1bbc07c96dd066b0fcc12985eb147609642078bfb094214fcb9f41fb97ba199c33e867717f628ec12c92b483af0cd41e581c501f629445ee85ed1476319c526834103ae07ec5fc824317ee0f1c33e97f10eda56a438f853f0aae259c4ec8a1d074e0b8c20780f912410cd61e581c503f62fe416a8bfa84872f7412b8255147609845fd41fb8c022f720ebc1c5079617fc5ee41c581f6306407d8147146a07140eb8726838b03ec51a8147038a28ac0ebc4c714020fdc25e8a10838b03ec52885f3147a28d40a383f307e2182c304898314020fdc50884c50dba24c492981d713b2095c37983a305c61314498833f00d612b450e80f3240604620b4c6dd297903ee1f9878102d203ec0e281fb104e1c9c8f497f10bfa288c353871f1442182c4e8897906ea0cf412b860913ea2244262892900d6090ca5e89bc83f707140b480fb028e) (q (ReplayFast.packedGroup 6 0x1e0c4ff426193ba27d43bd8a0284bb06640b3825d04c20ef407b89fd03c6300437186d909b1098612e819913ea0fcc1f88a0313fa078c3bb89ff0dee182c1aa85fd0db217cc3608719252627344fb8973005200744dc824d045e27e45018167005200740118027258e5374c8189a32e160de43349168833306644fe425d815a28020ccc199074e27fc0b380ad1402149c13086510d22185c33b825c84c325cc4c682d11346098430b43a792e615c42fe84b3074e27dc4f986d308ce074c4ee80ad14021b9c32882d713191b9e0568a010dee078c1f983f10db21b0438c89cd05c61c1c2fe89f70d22199c2f9872e83a725240b341998332182c4ff419982ce02b4500852713ee074c36380ad140209940cc81e306821de43808a0311962334aee8c01112a499c4d186e504b226e495a91e50cce263432886908a4f059c0f186e118020976501877903a725244ee41c384ba283a0b3c9130386149c0b389071226078c0e986e31802201439e4527897a1b9a12ec9ff07ee28ca0b3c47d028e149c0e187db099609740b347db8a4e070c3ed84b30fe6097423e873d028e24341c683f70ef227fa3f9c1c303a60fc438992a884bb1cf412e8913167a074a3edc52708fa244c0e186e709a9149e39e81c3098e12c42648527067e0d04497452783a6149c3ed86e112191f6e39e89130fb61de42ff8a328fb7244c0f181d3180217fc51b475b8dc21b944df45279226078c0e98527122a1f6c3ad8c008fb71cf43bc89188a4f2454369873d1226070c0e98701119a234c93392970f3647947e483d7070a149c4a18ae51321149e48981d30a4e2bcc280928d12391f4e2078f6085d30ba437286c08e1b0e0c4c443a98e26530a1d1c3a90746276a36ad609051d175e1f983ef0c9a175a0e1c1c30daa2404386890a8f3b313c4f446d583a61b6436a890a8f330a7484b475b8dca23f239ec1c312011b560e1890103a61dec48986d512311c363c189148dd327842a089ee8d9f1b3c4c241c383a6070c48386e3003a00a401180270dd21494b9b870d062e303a386c1d30386241c37183df062a0d5460089150eee2462374c3ef07e2125236fc99d144d1b7636c8c008d8b0fbc1f885e58a4a30ca1a9c6e306a50e063718c0086a70fbc1f885310929081e925888a83871b740e981c3066a244c33381d30e261be41f983f103c619dc360890f0dc21b64372890d122a202c47e41c39232244c23e86df1216051c36e81d307e60fbc3738915068a070c370864d0bae17fc2f68229120a243c1c082571196234444a87fd04e6106c03585e511de19a41a98207322e23ea0e1c47d0dbe242c0a3890d02ce070c47d86c5327617d448746c588fa1b9c48a889511960eacc7a88ee838711f437389150dba1b2413283b9161e121447e86c511de38dc0e193368dcf051c2fe84c702cd1b7e0a38777122a244c2fe860902cd1b7623e88f5122618040a3860d02cd1b460788b048d9f1b3c2a289528d9f14fc2a0865312ed1b1647a88fd045e243233dd0b522ce5922329c3f1020a129a31fd605019903ee07d80ad13d9045e056811714a1174e2a18a1e845b13c411643938db60e4a2ccc0332d31149e36496928a230584caf42f98dae0be226fc2a92af112d619c82f889531bfc5dc448586a6641a210c6f932210eee2289768868f0d1cba443ad87162fc21d5c34715fd0e5615585d287031b24c8a433d88925692165c2cb185d0cd61de9248815b1c94056431380365252170c41909bd091e20c87f2848b09fc3ad407f84e25a3203cc07900fd090e30f96c4845b1adc97541fb84fa4d520fad5d50b3107be213988883cf0fac6dd41d3815a245a097c1c9025e41d2077c04b01c102b607780ad07c505a660a897b12da08c44b54167921a24141fb89068227218c50340ef822e03ec0a383f307e227bc07789b7022627a42fe85f3072a27944f389230672059c1fb89df0dba494c30589cb12e20dec12b867a82cf03ec0898167087e10cc4ee84c10a660e020b3c11301f627a425e89df067a051a089c0fb015a045c4f780ef136e1b444f5833b0efa278c089926513960dec0b38bf702d2051a0e0c18f20e905a68568419215d059e258859113c2140425d89df05f25a4c4348816822703ec4f5877d13c603bc4db833b0da20b8408b89ef0a7e155c2ae89e112ae03e40b389cb06f6044c491816917ee074c44581c083a703ec4f5833b0f3221ba0e0c4bb13bd05a607d89eb05c20cec0b389cb02d221d446995e282d303ec4f580f90dde2f7408b89ef0942103c4f38e570cee0cd20b3c0f901f627ac3778bdd022e27bc1f983f10e3e494caa497f10cce19dc5fd8a3b076209643f68313113621d495a888b13ca1b9c4ef411381f6045c4f789eb0efa278c2ab89e10aba255c07c853f01de26dc19d84bf10da277a077c11701f627bc37c83f307e20ba408989eb0d8a1df44f18169127a074c9bc92530e0e272c5a881ef13c203bc29f855d12ae059c1b180f9039220ac4918871097e222c4ef40ef81f60fc41f9811713de074c92989cb05c602b408989eb0d8a1df44f1816916a21be417493790e0e16c43778bdd028e07d44ab8c2b0792079c0df867d0cee07044918bfb147603bc1a383ab04b220942c888dd0a021cf431e804a83eb0fc41f9811701f627bc0e99253015a044c4f586c50efa) (ReplayFast.packedGroup 6 0x1ba43bd8933143e28fc03587d28457070c0cc8167087e10e49f4856b095a07c44c085fd0455008e0e1801d00460974045860b0c0a0c341f281c2861b070c00e802304ba022c3058441087217e434181670266035c36c86f704a64de438c802907e209e44c094b90f450976092813284a704cc0e1819902ce1b9c06b812503c60c8418f8441003a008c21c808b0bf21a0c186423f838a070c0db86d902661bdc0cc83f307e21c4c600925305d20c7c37395cd024a14fc2c6973503c6071c107992b047e24f449189b7139627044f0423f87aa28644968697138507160e181b70db204cc0cc8167003a008c0fe81f703fe071430285fd011626043738c00838b04cc0b381ff03ca07dc0fe81c3036e1b640cc843f003a008c21c81c501161b9c600856b074a174c256822b8226175c5c941c583861b640cc843f0872182c4c08c01063e57342b384ad0e5906de07d843f004e04cc0b381fd03e2052410480ad022e259c515894f087e10cc29c81c307e60fc447c81c51422494c94589d88267070c39e838903861104014839302660d5418e413387120e4c0e186d9088210cc09981b70e26097432f880b0a621d0a0dbc1c3026608ac30585f3036d08ae3ad81c2836f04cc1c483930332070c36c834d0dee0fcc1f8861503c61b0438c81b717261f6c1d1823f096614ac2c8853f10960b5c4ba41b786a60e22099c38907260d340e18199003a008c30285fd0bde022c0998981097a06da099c6d9180204cc58a41b78e0a2604259843f0872260429585910ade582429f86d90dee1d1c3a486b90e4e05dc0d881b70662094c24d892313c2277c4db8971131603cc36b822b00d6199224dc3a312fe275450c8a39125a0d0c24d439383860f8c39783930cae17f43a48b150a562602397c4bd162614c4389928d13010e4e1f181c30db206645c988a718021f6c5728556869b070c0cc84c5069a0e4c39e86570ca21cb20e2c1c303321b6436d81c487270f8c1c943a5aa3a106420f8f6487270d340e184c501f61b64265813318021f6c2fe8980869b070c26283890e5e20141a6880b0ff90d360e184c5015a1bdc0cc83f307e20e941a686c107261b640e2480b83861bdc0cc80fb04ba0ba41c9872c900b059c051990e8e5f070c35c86a70ffa300439747fd8386132c26287db0bfa1fce1f189808fb706641c681130ef60f8c5c943898712078c1d28e3d07b627a23adc98107cb12f42ab438987c61d6c0e186d918020e2400e802307ca260426584bd0aae1f6c302808a8fb703bc0b343e58eb60e240e186f70db20fcc1f886c10e32059c2208029003a008c30580ef0d22022cbea8291058e54c21c4c1c30eb61b641f286f703320fcc014801d07e21fcc36083e30fb61c64305864d0ca209341c48169215e10648b047f38c7a10fc1d280bd1c7a1a6471183db127a055485747db83861d6c36c86f70332110421f843307e60fc421c80270d824f9c38c814d12960be420c907d218e0574856475b83861cf608b872f87c203ea393c167069e306c5ac80e28baf1dec1c643e5aede070a17cd3ef215d070e17c81c30d8a059c4a48bf4874b0c5418f83e48387070c17c81170c9a1d241d2858f03860be408b86e10c9a11042eb927d0e32059c9df990e8e3f25444a6877912791b7e15e86dd806e538a1d2c2f90b66059c1d283e30406135a0e1c2f90dba070c2d946dd83a6059c36e820307c51b7626b82f907491b1636f8a4a874b059c21f83f108720f8c0f8856b094e0c6c19383de8387070c36283a48bcb1bec872830a8ba7179451685d312d117962f2895d0a82256a2f2c5450a922852292ca37142e15244af43a787ee28121d2c2f9022d070e0cc82f9071a070c0b3877917261ddc4a4811285f31b741d382f90a4a059c07d85e5077a0e92373d2551bb51b7617c852517b5179607d83510c3514961f783f10a4a17941d382f90aaf1cb40cc45258a4a0f2c17c879c8a4b1be438982e905f21b9c29289c285d30fcc1f882e88a4b0e9c17c81990a4a0e04396452586761ab418f831505f20f7c29243a785f20e9c36e8315063e155c1ef89e88aaf0e9c17c83cb0dba0c7c389876b0f3a0f6c2c68e3c8a4b0c7c38983ef07e21e743b591fd0aae14fc4ab89e101f221b44ef852509291b9e17c8a4281030204b844527a3d20a2a1d3c0ad074d0d2e18c834b03e90e9e52482f983c60be41de80ad074e1b74526852732c6271a293c16703c61b74034844100520e4438f87268723059c03480ad13360e4494d927b13050e9e17c80ad02ce0ef407b8069074e266c4988a4d146a218446692670a4e271c11896aa8a4f059c03484410052205414743a782ce0be40348383888200a4aee828a85f3078c0cc83a701f6577460083810dba1b0c0e18b9306820be450489a505a6263c32886910cce19dc50582591ca24ad217cc19907060d0436183f70eb61c04466926705f10e0e37286e707ee26ec1c183850a4e263a373c75b07060e144ca852795ca149a334d5632472583a293c94107ee251a1d3c1e3074e1b7407d43a7874e06640f189e507ee149c4ef43a783c606641d3866918ce1b763708c008cd3078c51083f7140e149e1c080fa874f078c633878318021b8c37081c284c30304145425d83c6149a0ccc9fd03c609740cc8261074e149e36e80fa874f066412e89dd13ea))) (q (ReplayFast.packedGroup 6 0x5664ae4431d82ca4ffa18ac01d0c5611642269953294d0c36156833c860f112c0218423289e47ac38e950e85f760246f042f784ca3f3cbd242eb8b8e6012174c61d26e50b9e318829085c3035cc80426385ca0b9c3c74261a582417a12fc47d2dc1097630f954284a70154a8a80052a0508feacf8e1e84575654bf6420f803a5524a7c926483d30074aa48de324c9075e9a480de83a73024a5c41c5803a0f1c12f41c3803a4f64c45876a836f0cfc57e88bc82d31074908416781221414b104147a916191a099c05f04c50466bdf8290822f07f493540fb8c3e214432140f7883a491a059d6c32cbd02b60b08bc481071bf4267401d803a051a011c0553125007600e802301f501a6af49597082500a65a4845e804f00ccc334023815a008c00e8027149a130400e81b6804f007401186ff0386009c30684c3130624c401485ff146a2bec46692670c9e00744c18a350d8e0d144e3822f05f500a6011848f0dfe00740149739138e009c1f983f1060e494c1c840278dfe009c014c023097a12ec0e1402382ce25240114027803a2f6a011c023003a009c5ed4023ae6a008a013c023003a059c03480ad004e17f430481d6804f02b400e84410866070c30685ff0cc61a4433e898313660b444cd4023822e0076011808301ee071400e92c702cd0076013801d01ee020c1f185b2804f008c304801d01ee020c3f9401d804e10cc00e80b3055a1d240118167004e0364219801d01660a4c07b8083082e110421f8029087249d426084ab0aca074c36289870b66174c30685ff0bea1944949824d0d221a34159963123ae3db40059182804f009c07b9275023203dc041802302ce110421f843307e600a400e8439098212ac2b2813303e24a4c2e986c503c618342ff824d1da219449f381691cd104ce07b80830b65009e07b80830046059c0138203099a16ca013c0f70106008c21f8029003a10e401381d30ad6052410781330d8a183c30184b70ba64a4c12690a521ce0bda099c023023203dc04181d3041e059c014801d0c1a17fc76880dd0c7a1944606824b161e05a409990a083a7059c0f881c5930218242d9412f89ba475a07bc0f72bb603dc01184c7025e1b94041816708660d245fa8ae50ca20c0c9af823e825f03dc011801d2526020c01484c717ea602c2ff860d049503de011808302ce10fc21c80f703fe14ac258812f0b2215bc22080290da904be295934e81ef008c264808303a603dc263871e81ef008c25d80f70e321c1c0e9808302ce131c12981c5025e07cc11581e907b6422a115c9eb136e272c49186c906760de457184b4838b07144f589b71396248c364837906c65d1c25a41c583d22c5c0e2877913924ac449941c5938a275c36b8560825f25944ab877912d103de0978167038a03dc0f1822b1c02377403b81f3090508ae0f1894a81ef07140e980830046059c07b8bf5023218342ff822b0ca203bc2c7928c84a7284c507877913bd08ae014801d049a094c0b4909a838b020c17580f703a62fd40978023038a519460541c585061944115412f83a6020c0118167087e009c34c814d02921c640f980f7025e0a0c0e282ad17ea08ae34885f52e1507160418167321e19445fa412f88660074059843f004e059c0a481f3088200a413080de81ef1bdc36c93788107071409780f70df21c4c174802302ce10cc00e822b0106183c0258ed101c202cc0e381f703ca2ba2129c37113961c344da423f88523b42115c12f0df21c4c17480f72f6608ac0e2844107e600a458a85270c2508ae1f983ef244d07161c1812f81ee1be438982e90046110421f8433005207140f1860d0bfe57741c0822b0e9204bc29a422b82ce0074051969683d307a449c8373136907a61c2836f1275071607b8b1501ee008c0b381c501061be438982e902ce11041f98029003a1d143a486e30dc2184cb4b91e901460a4493a85b123d9071607b804b0e26059c07780dd038a07c419a923d26861d220e2c16701ee03bc3ce858f0e9104be2d893e081ef008c0b38441086607142fd80830c0e1834307865f045604bc26480f6825f1be438993790d860fcc220843908664f9c17481e9047e0c5c19983510ed257343ce86870aba16c42c682831296094c49789d7025e2592129c70111a61e6c49689c31622258a11fc2ab088210e414098bb180508ae14982650c7a0c5419080bd1d3e35ac14082af190a36a207bc1670f3a0ef407b41c588820fcc01483f1038a170c32b896e838b071437c871305d205a43288bf3146107a6328816701464d3c0be81fd07521e720e2c6f90e260ba4612863d0e9e008c20b8725088210cc1f9843902264f9c850909b24c20f5422f819990ba22043c441339e12428c6f4909f1bca3e6493082e0823310a40114113817a3972011c23f038604cc0cc81670046044c2c684cb097a07cc25983a5023217f40f4838d0a4a15241d341198332070c25e81330b1a0e9422084390aae17bc3028683149624b44bf875300d63c62089c1c30db21bdc12993790e32008c0e287070266071c0b3822b0226260410181f12526265a089c199074a071409981c302ce182c2fe85f3023207c42e984ad03d20e342a281128233046410784b90ba504660e3816703d6194c12e8929142a27445118979145a01ac1a186f501e6046417183af04ae480a12ec5790d9e) (q (ReplayFast.packedGroup 6 0x5b8c1c945d3803a1cec225935b25aa4f5c324842d0b3a53e4b25903d08fa15cc28a45bf8aae133c2e985be8bf721548fc97608ba7139c2d9c6070cce118442a91f924020acc9bb846110aa47e4aaf88452c0603e429e86f324020ad41d8885710764b549ad8799025a425c39d93d70c9210b43108623256a225c44e92970fc2065c2b984990a2a1b4c44784872eee38aa273c055225e42d420c97df0b6510fe21f84cf09ce452c898860f2289139e267844b07ca139c2e98799089600ec03b8427270e5a7c2ce85c90b7217ec3de955f2402235c0bf82b31c92513c24598da8bf74b54bc790968ba7112c89a90b530de4e1c88f859d053203ea21fc3e5087e17ec2e9914b2262183e29291488ba70f942fd84790c1e174c1ce460fa282149489f45fba07240d48209037207e0e749cf9782851b0fe41f280e10bf6523c267908f051a181e20c908c8c071cdc1ea85ff8a921e22146c01d08a253fc2ff828d10aa572484a428d88a20ab4347862b23f22114900853d05661764146820f0d0917fe89d91550832633420c84512da6449c01c96668bf70f94070948f0b870f94267843f211e170c20c91410baf3a1446b45d390aa47e4c8945c3ae9a644a21fc43f2289133e1f2901487f30f9407083f9096f12dc8499075211605742718427212e133614e873b163d0fe626783e501c213342ab83f90b7f44dc2d8d14922620a742d891230b5265522d8d131053a09f47d585618b3a65521fcc0e1202a41d41fc8ac5225e12ee89f873b2f2a138c25d45198ac211821fcd0750832138c1fc85b12fbe42d487580390832199c1ce86732f4a215c42a988126b61cdc28c45b18832015433385bf0b610fe631b841900aa138c13e93771f560acc2ce92010f7a47e441d885507fa0fe4af480050a1e510a2d8c41909c644ac2d8911e8b7f425c14e85b3aba25c4c88f45b182ba1cec1ce856190ae21549ad92d50a361464c4086488aaf0f948a2913b2076455c20c80552fbe5744b8991268a8b0f543c445278d5e5f0a267d07507ca038426684cf0a0b0f94282914b226245148a490390a4b5e0c14e88508a0b112c83a809507d6139c27185050a4a235c3de81e7212d149681a9821207d1416271913522ba05741f9c29d07e5139e81d91592266455c14e93870b3a03ea267c09507ca133c8a59137226245148a483e909c66082267c09507d610fc23c84e3096a608489f8433207d12d61f590412282457402a84192fbe0e74ae884b510ae0acc6c6842e899b0f9425b80e089875e5439b84bb8afe4e8a25bc03b02ee53b225acb2f22590f161e292b9059d126ec60828e88f311e481a4441888211e414a8483a25a10cc8904479a26a10cc89741378fb204da220d035052a40ca21fd13b20764564219c8d707df567c1ce43e587de10cc22583e5306510e6164830687e71cec2128b1e87df0fbc21992c107e60f9421983ef00865dec21c8ec7246648fc0a88293008601dc213843f0e762c7c26e8e432a5d10fe71a952e8873390403b952e87df10cc1f983351e720fbca9e8f3288670fcc31e804b21190fce1f283f30086525484b43f387e2569c025913e87e30cd478343ef803a112c6aa807707de1184b7184171e6a47acb4f84572a8a51321f7c61f10ae4b549eb8f2a87cb0cd40698f06817f00740209245277a0884c0280c5017e616c015872108f216fa1d7c3132e550e9e31898b487470074315845124421a3c22c8de3062a16dc2f39845253a5cc21a1c031009e0fac42a826310aa0d0c42286f32f110e4ec53903c86a715e481e4343812600c4027841d07d6215c42a885923f2211496c92012abe5e24afa807104b20ec407c826f0f9620943ef889f0bc2165c217961109c6065a19dd9270f990cd68479765211e0e4c19d833506860d4cc1b8fbe8727107401782fa8723124c021838d8b9a51ca1a9d08f06760cd4a9e8342869b44b48ae8691226a0f8c14e83d5055231ea1a1c3432eca0d321a1c41d06860bec7e1940500965bdc42a8f8123f2235c5b0434d86a60d3489f940510ae44bc1b8d2d52fdd0d361a98667083a00ccbd2839d2dee167442a826523f23eac1a64353871a0d4c027841d06e10d4e20e80332f4a5bdc2ce82651f560d4a1c6c41d228200cc02596f716c241021c4c4e72a350e16268860909a50e0e1ea82de87031714a124373af4a468c36987588677423c19a833b212e501442b87b123e23e5a19dd08f2eca423c19a833b00ce0dcca02885725aa425c84990992f06422a1b9d08927e2618219dd76506750bde17b96f686770cec027841d06e600cc1b8c37122410dce333804f083a5bdca028d4d04e2215442c884525b257d403780f306a60d8c1b8d3f126ee2e4481b4363990e5e921a9c41d2242012c5b0903286770cec019908c86770cec20e96f7280a099442b885525aa20ec8fc834d1f5616741fe913f22825e0c897434da24244b402588d720650cee20e9157227600cc74096f72f4a363c8934335a11e5d9419a842327ca422219ac33b211e0cd41a19762866b0cec847863d066a0d0e01780331f850cd620e833505f63f0a19dd577211e5d9419d433f80660cd219dc33f00660cea19fc33b211e18f419a433b85d6448219ac41d17d20e72103c41d073a5e948d18d4d10aa21643698593108a4b642d795f50b32223407982068667) (ReplayFast.packedGroup 6 0x46342288433073a412c42e972f2726203414982652da2458a0cdc19b006600e4784419b83721c5420c95f710ae20ec1fd847f09020ff42ce885f0fd6217444085810e4e168c3968f191a9e352c76a843308a218c415686630e4a0f6c3c4878d0eaa1d443a986a30f421f8c4658701266e0c240f0980702ae066a396c1b92bee320442c47278e2a57dc42b88550b0200a47844721812a562a014c41910760fec23f848108fa0ff42ce88450c7a0fac02796f71a9a5a74afa826504d2081c2ec86f30216125c1b9853f09ba1c7c0148615098e28941318625085d1c7e2c883848e2b0e7442c92d92146193e9098f1283df4ebc0f743c188aa1a0a19ac4dd061d06e60dc908e83af115c02d807704ca09fc13c82db2a4a0acc0eb80ca85f7621445a41e788aa026c96e87af0ae262820dcc1b903ce0bec19a864f07811c4e22a86ce8c9f037c3038f068bcb1bec37b861689cf05fc159943687831794273980905f60cd403b864f088e4b04b63848d1aaa3ca41e0859d0b9216e49fb97192b9e1edc2b888ad0ca75e4c299464f8bca139c1e099592125179617d83350bca4b04b6385c51e6d1796273980905f60cd41e0809b0bca184c8ab45e5a91e3c1a1e0c035211106e617d83350ca63c1c212805b007e01dc0dc98510bfe09f42e682cb11b2048409484bf098a17940a1952907820b320dcc2fb066a139c329864f1e0e422401a9959007e4b0484480352b9e01dc2bc8e4100b6455487481bb037211e2074d3f70d9d007600e80e88e1b0074ca746e9803a4eaa373c01d2681147e00e851e820f007408346e5803a616a370c01d24411b6600e94fe8daf0074c144553803a154a03cc01d00f11b5600e952c8d9f00749a846c5803a53e2361c01d260d1a6600e87148d2f0074ae54683803a5512332c01d2429197e00e9222847b007411e4445803a1112015c01d0055194e19a82fb09ce193c78392c12132187c849930d2115193e27382fb066a3c1c327842527ca425a327d2c1291e44ac8ab8643ae32184e3d888572f29181e21385cd04fa17fcbcc96e12e965a0a2ffc42706d9174e132827904fe0b6c9fc93ac8b872154b7145b7a97e4e7cbca45b180ee549466342fb85f6139c2d8908c8b670accaaa45b1853e60ba2abc3d5150914ee00d86948a0b1414149982e8a0b392c42b839c89cf079c7cb42fb866a0bec2738f2d28d644fa273c505006e139a282c2fb03ce3f3419a81e728d63b6217dd08d03ce10647cb97e505f5139e20c82fa89775bac9a54315803a1a3c315844d24420c542db86a90bce59442cd44b7803a378a21fc62b08320e74bd288550b3a51fca6643f19f5e4fca1f2c5d90d190e4e3b2868c83cf0e4c1f892c10726079c1f880432aa241d491f815107ca0cd47788eb3087e118442a8637119e389479a443f866a3cbc1f28ef100aa0fc41c98eb3051a3ce21f8d08f0726113c0f383f1007602bc27382a90ba50e4e25d83f1087e12dc29d8392887f12ec1f8853b087e1412273c53b212d133ec0a8460897714ec1f884bb226e16c48a244bb8b8614ec267855709ce12ec2d990748977139c0ae84bb09ce057427184192e0114ee1f8803b03ce5252146c2bd2ba1079e14683e501c24b040f344838e6a15e46f38648885715e4c9a83efa64e118a0f3d08f003a0a3422783e501c200ec03b81e7099e0fbc71c86372b9610ac0b784f52e3e0a1c07496ad003a00ec0b7971f09ea0a1c07496b30e9a0d9c00f8479a74e1a52215d13d00aa41d4a4d91f910aa023a1f7c3e5051a03840f384cf08564ddc15983ef240110ae00e841907ca0a3407081e7099e10ac273844f007618dcae590892fbe00e48ad98cd07f610a423e847902de13d4b8f945d0a760a1c2b88725168e03a4c5995e907c6129c42e83d519e622042ff4479a2b60d3483a442b81c200ec846842b073a1106a5d8854885700746f1844f055a5c7c83a842b00721064c6a97a4885744a41a6c18f0af262ca0f3c3e508f210ac22087990c0e079c2168483069a45046b488511b1e54ca1a6c22900aa1064ae882bd0699120e3038799090637248a0860f90a25482303d15d086644fa220c42b07ca00eca76946b088114ae10f82ce8883113c15684790882120c3038631211a00e41ce86732f4a21542ce91f9108a198c46b962507c614ac1ea8c7888570f9423c9041206e10641ce885725aa10ac3cc903f2fb254cc819859d04fa3eaa215d037083211e401d82ad2e3e137c21483e308820f5463a423780725e92009c01308561fdc11b45d38c0e4234bef9088896b046c15a92712569079e04984b50f7a47e442a839d227e079c8a044b581260f9446b84b48b7f109459143f988aa1a3ca66428d87f20f94070828d087e16fc1c9d09307260f9484b85d322621e6430784170ac247aa307c01d0e76112c230885726b64b54a7c864927ae451c2ce842d0ae66234b2545d38076174c20b91eb2d3e167423e860f0f321cec32488ad10ba5b8c00e844b29f24252307c44b00ee38d4c53944f09fa42cc26e8573274a0dac0a8814d18ca052a2e9c44b08c2215c96a85d30f321cecc2e86488ba700742308855108a580c29e86f310ae4d6c02a95d1056a0fac049844b0cce38c4a7c90b309ba15ccc1f84990c42188ca25847d0a2a1ce4ae1439387ca01dc6e2903b206a40fc3cc85d310ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x629a425c6472a8e5f3a40cc1b9085e1d0c85390c10c4f5c3442a91f92dfe480442280553126024c2c083eb08321f8c01c80692f0e580c2d182630de60964445920d10e6138444d86272b391d0e1378827103117c6213969f08964e1c01d80d300b64e4c04385f10e85209e213969f08964e1c31f902490331cf4860475b8076418474c96ca8e7b012c812464fa09e11ce0259172885f09bc0dc842f21b2193c39e844b270e17242dc859d084e5a7c02a80770532624cc3190db08e6435c31b84550d061d6a239c0553126167422584730b0a118c42b92d50c921cd485944738bda18dc2e485b908aa1b14341844508e61084a14868d1c4e0acc1ed81812e591cf622593870b9216e4213969f1cce112c02a80773126462439e881188aa1b3c34192248e7b4634abf88d68c9f43643278a752179193e02a9893016a45bc8c484190c9e0e7422a95d110ba21541598881108a18dc29e85d90d1a458c3a783db0b0a2fba217c26f03722044217844b270e109cb4f90210c7f00ec069805b0e7910be217803b00ee29d4748905d01a6016c8cb881908c2381c20b91b508ae18fa40cc85d101a5c5413297fc902300ec82580d300b6012c8b7844b084e4e1cb4f873da726021c2f88601095e2b5c55c840f158510be01d80771d9241bc069805b009646dc2258427270e5a7c31f9393010e115c30084bf23ba15ec565430782fe230a137c1b9085e2044183826f1e2e209c39e98870372362422580551ea61b143fbd89321651cf602a95831b123c72320c749193909be2c0993d10ae4d6c96a81c9214e4274137861f21361cec28e93090c8109be0e48055083a626403b90a91bd6629c85241c9b27a21548fc9201108a5e2412c86f3083a57d442c92d910ae4d6cacd818503120154c4c80930b020fac018963529fa098c13781c92a2d0c1e0dc8811085e1cf440c8827060e1fdc4254861854652a23fbc1b90b021fdc231484b9b123cea416c73b26790c1e0dc8d891dea06e4416844b00ee116431b82c92e060c1c367482d9b123d4a413c1b91b123d2a40cc1b910223c5c39ec73d103110e621c86ce9033206440dcd892135206639e90a68d3f5014235c41d00aa6264018809307d6215442c91f9108a098c96c92012dfe5b54bc495f52c6a1bcc12c826f104a227c43b849d0d3e11acc3c85e0902f235c15e95869023428cbb28f128fef215c96a82992aea54ca217c1b908321fdc2c095f710ae215441d91f9108a10bc3fe809300aa6264c9992012dfe14f4b01818904b21bcc784880b87d600ccb4e96cd04c6543408d47fd8096405a217d5f710aa21148fc88571076012c20c83eb0fc600e4bbb85a307f61ff4049805531324804b7f853d2c06098c44586f304b2483443984e1113610bc313c6270bc11ff639e8f008fef10643fe86670fee201602584191e862d8c82547fd8096193c20c87f78fee0154c4c839d10ae1f6c41d97771ee91fde0258a7520dd1fce00c9580882710a420980551efd1e763ce8edc8fc71064afb80392f41104e42b8855107621141fe941b08251f8622a86990eb51f6e019841910ae215442c883b108a4b64b6683fd2bea5e2c2d595188fb30ff43e9c59d0ed51f2e0bf97fa8f3b4bbc42b935b0f311e6ead390528f33058cb36476b88a218c490f46a38bce38b2327d18d0866412a081c1030c9e1a8a397c2c90515193e0dc864f291e1cbc7f78fe102c60f4c347817d0ed51e363f582748ed70f8c5d5475b88aa58e490d84448e5f01dca4784290d1e18ac25a872f0eb642ac0b1829507a61daa3adc4510eb51dae34783e326b91d6e2c0904522be058c59d91710db2656c877464f8d1e193c07187510eab3e6439e8ed48ea33fbc7728423083a2ae23a1c4bf095e2b2239ed93d0e2b56640b446a382061a8ca478f9d03721c54b86872e8e73523c861472fa91e42f238ad48f0e2a523cad390c3310e406a393d05307c60a5463a471590aa47e48dc88d72b4e4172351c10303721a8c38a970d01c61c54393841d1da91c9e42c92d910ae4d6c2c08f9902d23b7c775842308921714a849887156e102423e8ed30b22005cbe798468e2b3b940cd8fd88d4706e4327d5770c9e160423195770d451b4639292168d47427442c92d90d0305a4786464fa2de3d640cdc41d02d24b6442c8680820706e4081819b08321a3c21483db07c633da288cf8300aa6264a6684551fb512d622c963901fb00ec06980fc8337040c0dc819b0a22193c01c84192bee215c41d83fb07fa216496c868f01c6199c90984b51a8e3b4c22c93fb07b62abc5809941169e3b34c208a7c8c9f00e4bb18ee48a233b6c0148fd8833706e40cd80390d1e11443158667083214442c095f710ae21649ad883b25b20ff41fd92130b3a12d477698450dc21c9426d933d1e1514461ce885925b2193a0cdd0a31e1200a601995f710ae21542c08028820706e40cd8103007210a43518f990b0210a420c8deb215210cc39390168207066c20c81b90e2a040c2148f9b0a2205f41e9969482071064afb885710760ff42ce83fb2bee217c3f5885d110200ec228858100ce18c415694ed0cc6054439283db02060774368878c896b57dc42a884523f2106402a98993266480429e84b52c051cb692f92b48e2b066c86d87151f451c9e03b80d32ab2164455b47158866569c81046a39fb2) (q (ReplayFast.packedGroup 6 0x1c9c25a953d08e659143e087e903163c3401d98c72fa112d620e8055313211cea9e84b7217d119633384650e2a015420c9899231e13bc22a85892d8621542c295e888cb199c38a84b700aa1064c4c90a4874701dc25a83a30ffa11942398459258210a43ad47fd80ee54f43d4901a874706e41d184b50e4e013c20e81b900ee12dca9e87a920be15ec1ab451f885203f225ac1b9074612d41d180390a3e1cf23fbc44f0ce718dc34b451f8b0a1a3c3158419089e57a442b883b07fa167432d83e307b6147c2148cf68a3f1fdc555851f08b23bb225ac5010cce16140d943a380ee54f425a8673208a39541d144b5aa7a01dc3fe884b0c9e10a4315868f096a405a425cf471de6356c1d147fd8a0202942bd90a7096e4292103c033040d1fde03b80ef01c21ea6315868f07461164b1c479ba70e109c31f969e8337066c00e879b03721fdc3d487e305320af446b8a770f851fde0dc87a90c3e1f8cbb2953d07d601dc7868df52036544c214907b2ab25e7c85f47e3aa7a42723d4d53d21851e6e0cd8741086629d48544755864a07d23a0c4190c7a5f7c3fe419b803a0ebc0cd87268e7354f48824727aa7a4302339d53d22e5066e0dc819b08661c548c9442f883219cc1ce8237310221521d7c01d033606e41d7842f0e4e06e439c953d057a235c3e1880d2e4242aa39cd53d1ebe54f401d919b055a53b4b8f8151220e191c0c0858516691c9e0dc8433085e1c562c285d388320154c4c8039316657a4034818510ae215441d91f9108a0fec1fe92012c06168c12c888b24e21782217d53d085e3cf48ba803b057a235c8af87c307a6203416e829325e65c7c0a890ef0b0a5bb2217c41900aa626421984191e92464421485891c510ebe0cd81b9085e107403380b501c201546de87a523f2480415983ae885f54f484e85010b0a02920cdc19b037210bc39e852308e64b048604523883a013c85a8dbd0f5208b2239d53d1eb91196a9e9060885f413ca9e8472846f106411b422d84da5c520dec4ef08ae11120cdc1b90e2a06e42c281b9037a066c11682ad0c62113c03b842f082e5d4c232972f0a46116c6e686632cae1b92232c4172ea6066c0de8f0c885f0ab4227842f258210a4b97879b07ae1c9a217c22d085e0ab4318844f08ca217444087390e4a198c2e28f0c8337066c0dc422d8dae174a0dec039037208b40de8585007210641568631089e57a442b885d107622041fe859d0cc61c942918f190e73606478a4523855a113cb9792f308b6148c37241bd883201dc9508589089e06bc36b82ad0c6254dca2e873f283e009411395050d820cbc19481bd30211c56a9e909d055a14042c280a51e12113cb9790168c67322c9f645d3aaee406a217d53d0e723d7a1abd5af1b7908b6280822d0af61f6c1ce422d8e2a57a20e4d2d902d106ce018804f083a01a4af4885710aa21643ed883b108a4b645f296cd2bea01c42d58356835f1d04c4e4103845a5342052c04f083a00ccaf4806910ae215441d88452d9a0ff420886d310cd00760dc8103003a06bc0d9842f014a174c31981b9039201546c487f6844b624c77341c9837201543f18755084607242c0881b09f6115405a80df08c621548fc955f240205fc15993250562089240dcd891db91d5622986c531263fc2319c1b90b020a642318faf10ae4d6c96a9445085a22ea2e9cd891fa102960d781b9036610bc081801d0ba618cc0dc81c90b020294231885726b64b544308edd16161d52052c1b9014a3fa23aad45b2a9a1d0e2ce8e0e8c671f8c2c08ff508c6215c96a88611fc1174e081801d1f3109bec2497ec8223557c900817f056604440a740a7a7760a3c16382c3014d06be081801d1efe174c02d8633007e10bc0d98103003a06e403b874304de5c0c0d7426f8b023e6414c8fa91b0a09ba3a1c1b9085e06cc2e98103003a1d0c7d7858108c6217c3f5805b21d205fc1ed81dc8e871604231885725aa4d6cc0f8fbd1f5a187c14c94448c6710bc0d98103003a06e43198f830fc63e1a319c103003a17c60258f9c8ba706e42178103003a1d52217c103003a3e8a137c077084e016c23197dd10ba167440694352dc210c41379313097e18cc1588c2284df016c2e941b3820600747d341afa1d206cc0d78478803b06e4137842f0e8600742f8881b00aa112cc438d89312642cc36290b69037109cb4f844b270e17242dc80771096015422598871b12624c70e90b3102243f2313c85b08c517c600e8743085e09bc0dc85810be2173e6c49018803b1d0c0dc842f04de00742e740a585461cec2c0970d10ae4d6c96a8d80803b01540dc8581310e3624231989310aa47e4aaf920102fe0acc40d862710c642cc27d803b00ee466c73986370d8a10a4052822501520a1c5909333003a0d9c9d397da844b18dc03b93bb05160d9c11280a7aa6252aa052c0a7014a0a2c012933290c706e402a958320f51f8e2d487e28b9f36244318a7510d6173c829858108c621546c480d310da1374333891130f121b602d80d325f6466a2e7d0b30b9e414a435c86314ea1604231885726b6607c83d48698076034c02d9395267e0acc0bf82db16aa076a431cd892086012c8af4819a2e2012c8264743885e09bc0dc874310c62062425c581316e60f44254863884e5a7c23e88632996058c85a486380ee621c87090dd1c26) (ReplayFast.packedGroup 6 0x18f40258d891fc1174e00e800300e23dfc42b935b037217ec2c0801d000601c42e98fa708b218ac34794831546531423e872532611ff621387fc8bf7007400180711f4503f621b843108322e04afb407181fa06e42fd807090d3112c36245fb8b0217ec231484b90be1fac42e880d08b221a2038c0fd037201c46c493f1203103f60dc807101fa5d9c3f1841926ee0acc90087c3101a212a409c4292ac91f8e02a85cfae26574207ed76700ee173c20b8419083a417474880fd1eb1173e03887e31026173a425d3c7232d204ec3690208fc70bdc2e7d3f120b90bde31e804b1dfa06ce01982f680e306e403881b30fc64cec20b85ce8fc75b4c0dc80710366173c20c90c08b9f17ec97741b3ada64362038d3f12da64092014d5f710b24b6442a884510ae20ec20c804f00665b34bc483fd00e21204c0d4003803a06e4001802903663dfc2e798871f51173e7bf85cf008a40342e68b2f082e10742058ee504fa037c3f1808c8b9f3dfc7d484331f3911ee23d93090a3906ce0dc97670366173cc438812905b1ccc3c448138b9e362485b45cf8366436c21990bc8367173c8104029800600740d98029037235d4808900b310e3e42014c01d000606cc7d3801d000606cc0dc8813005251ac114988700aa3fd477584193132081a014c2291f0e00a4a358ed2902740347c684331fdd06cebb38813037206cc87098872049204e0d991df20de10cc8db41b3a8d606ca355c433204106ce070923a800700740dc81b3000620b42c086ab109621b4231885726b61c7cb6780450b9a204a436c84b07d6019c20e8fa90c3e038c7d2983f0846240a435c7e32625218e807948f1dcd148e80885231dd51aae35585d3803a06cc00188670ba600740d9800310c6219e0258ff290c700740d980031f3a20b400e8229005206e218ac2071fe1000e0dc831500065d9c31e858110c6118c025885726b61c7cb67980f1e95218e31e993d10ae4d6c025871f2d9e42aa38fcd892165000ebb3831500060bac025980f1eb9000e00183bb80964302001c41d037264f442a88452bea125c42b935b0b0208a41f582af29de171c0a888632d1e1c2c23e87252d6a0eec30e983f00065a74085871e90c7081c85f486180661074b7b825706e50c56bb383152ece0bac288c04b236d06ce0dc882d0a2200740d9885a9027204c76e485b9b123e6a425c63d0be120b600e81b31f45204e213805b04fa1ff6b70808b0fc75d2c9cd45118a221aae00e81b30d3f35d47d34511803a06cc288869f1fe651ac76f469f803a06cc02585d3a8d63b52288c53f0452081c7ce446baa924e0a0d9c1b308d606e223dc73b328620b2235d767062a18f40258d8921550c5631e804b217906ce0d9976705d643020d9c2eb0095066e3a7868480471164367401d837200740cd826f062a06cc7cc847b037200740cd826f036614442e992c108d63b9c0118ed288d7161420e845f08d63dfa2e9cff10b5b571cc498f8681ff1aac24780fe8a2306e400e819b04de06cc03b84ef08aa16249908511037216142c4863d01be16b41588a8c8a23111c24684232d8e101c2e480192a0a628a239c44708e511ee22c80771f3a111c96084232d8e16e42e4847b1a8e03a223dc447091a101c00c845908f615c404180e888f7107422c845f10aa361442293f72bea111424b847a896b0f6ca7382b31cda05fc0da881303b90c560d9884b1f4d0bf622c8314836706cc2c2863d083257a442b885510762114bbb804b1f060154c4c98b32c063f6c0bf849709de11542c485668367161403b82fd0832199c28085d3036612d428884291f0a0f5c285c0df0a15144622c804b062b18ac3479639062912d67748ed31a8e0c52232c4b700950bf620c8fdd1b2618ac34785852bd2215418a851084df066c00e81b905fa11947d48f99096a1a7c02a98930c3e09bc96084231dce59dc456871590ba5fb2137cfe1054609ba25ac4651f523e6425a85852d8e16742eec2992fb912d67c385852eca3b7c21482991b3a187c31e846310ba203445b8881096a3fc4348875307b619ac3c582df0bb21bfcc0944b58532118c42b92d510ba2034bee859d085218f42c481d70d22311c30d984d069e3332232c4190bb90bf60cd8fa7003a066c25a871505fa06e423282bd11ae1f0c40697212eb63f8238ac7e3202112d617e819b037212d42198714896b10cc7ef42fd85fa06e400e819b096a3e6442d8ff3201e4b042bd8ee9083a1ff242dc01d0336212ebad8f9c8ffb013c1ab47e3aeb63fd217ec19b1f321f8c11b8419073a217440684290b3a06e41f183db1f365c54132822f19860d3c17e83033056185a3f1c39d10b24b649098ed4896b12d47cc4523a91e3fd225ac4b50a463e44bad8f868a4701dc22b85232582147c7f9452388ae01dc28f85231dd112d620c8589096a1f6c214858501be2ada3edc6d7009512d603b84b508ae012c28fc58909de040e990844d0206111225ac53f0a023b4c3ed97ec88cb5d6c7e94103889a06bc081419b803a066c1d1c4b503720e8c23287f72a7a06e402a9893217d12d60dc83a300ee119425a87f72a7a5d9428f953d0fc6406ca898f0c8fc754f483d875b2155147e74a905f0a3e3d6a3adc57b08c64e44bf544b588ca1f8a239c4ef0d9d119653a84190e820154c4c87f721490e8e0dc83a308ca))) (q (ReplayFast.packedGroup 6 0x5d9477b4395a3f22114900853d056a165c2f08899103d01e603c8097000602bc2e7839520f61a048094395815e173c04b8003072a5d9c267468181aa4f0a267c3eb2036430426793f121850e5691d80d5072a406a2e7c0af00aa0a34bb385cf218501e604b807900050fe680b81691dd90fce340909c80f301e405783f9292e0fac3cd83f320f61d0480943f381b2138c26787fd089639ac0a8881b30660fcc85b481b87e640623fed0c32bda406a3cdc82721811d06225879a87f301e405783f907d61d04bb2909d20ee405c22584cf01aa60cc85447419e1a3c14776844b099e0354c198f1887f30fe485397651e2d0fe6abb88bc8213112c06a983280f3025c0018055015e1d04146846110aa2114b0184970a7a17648fc92010566557c0bf88570ffa036401d83eb07f20424843863700f1042601d80d909c61c8430e8079218642a485b842705321cec0ae8b1e80f3553c22a868d0df247b43b282912d4a4874012802100f204247a843f9aabe18f440d90a5210642cc43984e30e760fe240dc63d09ba063c83d907720f239ac439873b02a214623fec055051a02f402a846110aa47e4a4b90c1210a384c870844b2936109c9c3966121ba5a7c2e488108e83071c02a80af0e821ff4146805507d65d94a0290771bca37a442b885d10aa57446a68721110247e415c82b50b2e188caaf967f0bc2063444f889b104a239c1ec875d10351ff67868f090896010c14c87df88c21ff442b4741815e1aac3a09765214d1d066fc846101260d0c84e830d21511aae78683b1aaee3c5a057c097015e000a12cc03b01a611449d040af8762096405782f78d5661cc17b46ab80aa18f402586ab0b9e436a1d8c0af04b229d48514259815e1d0412c82e98c7a012c809843300aa5744b89908684b302bc0e38259015e1d0431e804b05d261cc77642e9815e1d0402a83eb073a5744174885684b30fac2678362832f557c900853d2c060ec412c80f9032e56f43ef47418e8222ec53a907691770fac26784e314ea426c39d815d053a1462172ca751e1102be05782e521b248ec06a86ab2da6436a172c0af0452071c19f82e4869b08841d342e5815e0b94c398f1685d30ba439042e5a9de48ec0a880d91e0a138c17240af815e071c44a42e5ae023c2a057c0af0096569c45d804a815f02bc1728eed292e4092172c2e5007603641a68891a92a43621a6c0d90b1a10a42bf8ab685cb10cc4488f16815f02bc8118eed2042572442b902526b61144a78901902a25bca10dc0d9292902be10d8f15015e114486e40af81b200ec05782ad21b9086e1a68f0500760364a4a9084843364fc018963704da481c3d387a518c60b9410d82190fe247e44228007240257d4bc482f305721bd407c8ba290cb00cc02794052dee468cbd2885510b209c4369884525b257d4432966a917f025c00e4399845e0e6245ec097000621b445e8f0d009e118442c92d91b7a427245ec097000618f40e3889511773af406a84511e1200e4bd2859d114f0ab4318831330c922861568631062662d2436c86d203618f40e38eed112b00ccb7b826d067d21b60e3886d1e1a2cbc84e809306861182436c86d0866224678482ad08a200e4904889090db10cc31e886d073922461fe859d28ee3c62293d23b01c20abe157923b017e18c4110852690e70a6414a90b49097623cb9781510526212a436c09306860cfa435c3432b91216e7808169209d20b61e08746903715fc416436388c2215442295f51a9a216496c80332f165bdc079827106c5201620c841d1eb11f8e333863d10361f8c402481b94ea5d947ac4805900a45ba405d7a92b911ff696a945528922c623cec73b27fa4f5a2fdc4f90889174ea6d91b48a3f0364a1e44bd9f964d7a249c41d1bf10fe60ae8518871b1074230885510b247e496c88d702d20cfc830431580663534b7b826d10c10bee43390111fe610cc7c84071808201c4249838c85d7409c323908680e3010422781b905d601c40c4c0e12cf501c602082a92e3e012cadc907b21561d6c85f400988ae147a001c01d000601c401480090c0e037c0c2c5cd084e5b8413e803d00b621aa07ec03d0b9a09f43fe4009805206e42fd801d000601c4b8680fd10aa47e4aaf817f2c8a002405a827d007a01dc06f8185082e10640468d9d1f623fc440984fb08aa1d9417d418581fa02d406f885523f25bfcb22884504fa1604b018429011a2adc53c84cb097e2aec8cc8ab481fb03f44368f7e81fb51ac06dc8671f2100a600e800300e2174c0dc85fb045200a407e881b083a06e42fd993d10aa2114afa84970ba65e2400e8229000601c401485cd008a02d406d8581084610242188437097a533207ec0fd1dd24f94a41841708fa1e7207ed93d10aa52ec7d3402980aa00a431e958308a603f49238ed731321b1477340fd80aa024c2c0841d327a566cc4c885710aa06140c4883b23f2211490095f52f12096437a880b1f621b147f8402980aa00a476f92471dd262dcc4c862b0d1e3b5c77380fd0cc900a602a8667083a64f4014989910aa3fcc18a862b07f1174e0dc85fb2e1a174c2fd801d000601c442d81b8897b17642e6804507ea088c333822900ee21cc2c8842330a210246c29471097a10dc1ed875f0c2e2aa45dd868c90e717645648ac70c1218342c98acd14f61b1c6cb88a090db) (q (ReplayFast.packedGroup 6 0x4b2014c097005201e410582ea80f3082c09680791d7a0b1c77681b320350b1e02a816b2ba20acc25e42af81d6053a105c12d2676105c157412d84160b1c096841921790b1e096841d04160b1c1b4948f21b10da6abb8f74858f04b420b80970006082c8f582c701b218f4858955d0c020b963a493f4858f04b4105841d1e25082e10582c7012e04b4001841905d6527480d420b858e025c096800304160bac06c803b08325254860420b858e0da404b812d0006036420b8419007642748558df51be60a6439d921d024a5574a5582651ad2430cca496470426082c2c6815105ca42fa1b4c2c7025a0bae20c841d1e190b9626e857327465b8a163c2eb058e0b94096841723d610642e2879a85d70b1c1728097025a000c20b91eb2d3e112ca7881511b1618fc80984e310350b1e0968417012e000c17282eb01b248cc225804323d602f414985c51c26049495e944f0c764874a55826506d235a414882c721c10bae096809700060b9406c92330526112ca7881511b16105c8f5859d30c65a7c23e82eb09c613349d28def1be242dc2b998d685d7421c83c8ddd1bbe629c26684dd21050ba62e28f0085cb04b420c841d0d560b940968417083a3c1478584e302ba1332172c12d082e025c00191eb02d64bb41498560855f04b40388097000605acaa0412d825a01c404b80031d7a4084157812d00e2025c0018ebd05ca0ba4aa9902500e2025c0018ebd14ea406a174c2e500e2025c0018ebd055e04b417488bd20490ba653a84ce85cb01c404b80031d7a04b480b42af825a025c00182e500e2362c0b58ebd00860abca768f00855f01c4096809700060b94bb2816b1d7a010ca76904e825b025c096800284330dac088412d855e08640e382e92eca428c038816b25da0a4ca02885523f22114b018d4d0de60154ae882b510ae4b549ad9765051a071c049812d07d6065c2b996110932188431185e1112e379484d888f0e761e74369864885d30154146976506c64272157c07100aa0a3415782e91b163c62174c2af0432015414690a900aa0a3453a90c2855f01c41578d8b04323c4c172c07102d64bb4149804308961f7a157c21908c221548fc955f02fe01c415787e300760b92157c46110aa47e4aaf817f00e20abc174803b1e110ba678482e581b20eec9b442af84320abc01d82e4855f086453a807108c221548fc88450a7a176402a95d1056618dcaaf817f0c7a05ac17290ab28be036439d8431086a4da4343868d0222007cb8d83c30e924edc24283d51561086610c82af05d20baa1f9c36b167d0ba60e38071025a0ba402a8093051a464c8ef816906861e94ae4838da3f221140cb42eb855e08640e380b505d60e3487042eb855e019c1758433327e22f48b742eb855e019c10c807102d602d4a76801b2e560acc90087bf25b258dc436918c85d301c40b594f48433199c038816b038e0abc174844b00864bb414986c529da42d4175918b2aea0862175c093214e21ac86e42e9855e01c40b582e92182199c18a42e980ce53b4016801b2e560acc90087bf25b258dc45e868f05d245ba157c071055e362c021816b29da3c5a157c2eb086a0abc038816b08c221548fc955f02fe05241ddc01f16ad0abe05a82ae85d701c405a945f055d0ba6a76876b00361674b9583fd05664b0a157cf1310da3c5a0c4c171089e579422a86e725c101c615783f9031201c4174907a80e302bc1f9846110aa47e41fc80710372191c175901930da42aa175c0af07e60fe4038844f2d4e0624230885d101a0fcc0dc93c705663844132829d10aa47e41fc885725aa4ddcb4882ea83130624157d53d015d062605783f9055e0fcc2278189055e0fe429383ba8313010403381888a4f019c1f980770a4d0e461ed83e318750abe0578391015e0fe415783f30372113c26f9105009640c4c558433223619cc88e439187220fe61f988be855f0fe41f98077015e113c45f82a90a560abcb978f168a5708848128eed277a0d34318924509361114be183bf0cfe1a9c29543f987e606e432391f910aa1f043f4818100aa02bc1fc85851bf90fe685a9757051a42cc25b90b687e702bca9e80af02e2503c0e3844f0a020fe49af846110b24b6443283f287f30fe40578171281e113c9af82e585ca3c321fcc0af07f21c9c1fa8739015e207c393c3f9015e503c3938f27220a012c818843306291c9e057817129de0fe4227872729da0ab4408802d003602c41d390ef01aa1a3c136902d0f76441a393c0af02e20fe4a0788111e3d0fe605783f907ea1c9c40fd241281e625a408c0af073a4b7ca76801b005a0ab4318881087f302bc0b8844f26be0fe41dd80af2ee60fe6057940f103e0fe496c95d2903f02bca078827103e3c5c853993f21c1207e318881e904f02bca07844f0c6e1a5c40f8f172182429c86e803304da62e240fc0af02e2503ca7682ad005a006c14582b324021ef43df883b25b20fcc408d41f28d902be04b8003104e02bc40f8079210239ac7058e0901b248cc14981510896118442a9387084e600c2ce85c90b725a7c81080fb119e436c40890d6904f02bc40f80d9008601e4448481f80f202bc7899765009e428c154923301aa4084ae8828d05664ddc86d47fd81aa48ea3a0c4550d9e18dc24d45d38ba64172057c0af00f242f2340c35f0469173e2c081b8899f) (ReplayFast.packedGroup 6 0x18f4ae784530ae215e48da8455286e111427b855f17c204940cd96b709a101ce014948f2e5200fc02a83f921465c6401a87af23f202e4159855900e6477476486352cc20bd41c6c91f037101ce85197190f5e47e402a80b905661564aaf817f006a109c01f80292b9e15c41ff8455302218d41c682ed02420494039876531b90e368fc955f02fe604422a805501720acc01f863505da0e343b2875f091604e4a3894292e9e0e521ffc3f921ad0e36213838c87f300a4a479729214600d41e8c5792f450e36b7098cf07190eee0b296f2875f02bc32181e7015e42741a1948f0c86429a1d1d48f214d0e562f3859b274e00844b0421989fe08621c6c427007e5b8420384d90bde63821b4c2972f450d0e2138119853e0baa057c0af02310bd622a8427007e0154092858d196609bc21a875f14da15940bf81a7035a091424b87dd2abe1c143df84d910920b1e201811b8f2a105208cc0291f4502be0f38119003a02bc05e8055005215fc231885523f2211405c955f056605fc08d8ff31fe218ac3478125085211542c694370d0e17642f38415092e066e2b384d70e06108208dc067291e00fc21388631b6e163409286352cc20b1a057c0bd00aa024c333802907d613742b9811b082e5b8c42b885d10aa4d6cb08888123f22114427861d0172557ca4d82b302fe02bc7f9868f0336180c7f040afa91e36dc7dd9661015e0544b7990b4823715cc26e80550126117c405885710aa4d6c8fc8845017214f4b0182b5072a165c24c86930e12178428a8897252e121a08cc01d03ce046408d42ed80aa47e442280b909ce557a08cc417023218dc31e8055005215fc231885710aa47e442280b92abe0acc0bf82ed08a63f4c7f88299024a11542c6943716321b3c3b2847d32461342176d63f05d715fc231885732aa2c6412fc59d04bd0b1ea1b875f04dd046620b8055012600a41f596e310ae21549ad961123f2187405c955f29360acc0bf94f731b211f40a88119053265542ce96e11f3904666c88d931fa63eb4b3080af82320daca3880ae833710540cd854a815f00fc20396e1086a02bca14419b8bb2066a09cc43509ee50a49c3411b88c221548fc955f108a580c07c853d0de605fc42e8881101a215c3eb935b00aa574415c82b5003a071c0f3866700520fac1638299023615c42b981970e42188431185e1112e227444f882910ea1274350846d104a09ac16f83cb07a20d8409c81512545046e014801d08c2215c9ad885d110221548fc955f108a580c163829901f214f437987f125aa0154ae882b9056a0bb46cc812508522c64caa94450416046c23385a10c4621bc175887685db0a64230885523f2557c422960301f214f442b80552ba20ad400e81c70cce0fac17681970e4218842f0889d10ea222c58c42ed884e118442a91f92abe2114b01885d1102215c9ad801d024a082a175c299111e209417a85a704d6001a163c49702fe36446c98fd3007e109c31b81250afe082c7ed84550b1a626c2b3420b8e66125ca7b854908fa1e1437f84d483cf0bac163820b017a01541768f431ae63d647ba9719006a0a5c22485c50c561a3c3d7865b23f2211405c955f056659840f38417080a1024371848b28e2006c38c87a283cf4b740f396030a863dca17bc4490b8a2a8c92e840485db0b1c175979510ae1ec4b8c8f0885d7087c163c2c705a300bc20e96f5280a378442a82d12c550b1e1058029016a0374163900b0d1e1d420c6c41d00aa024c1f59637006209b41a187a70f4a318cae491f9108a0e3405c96bf2bea063439082b50b2e0e542f0869d304a2272163c01d038e10740498667005250141a18fdd1fa61a3c176426fa8e23f12105c20b043e3c24789803532b1087e0148ed484171074038812d805e2022038c0292eca3e62014c029012e04b4a07801d00e2113cbf196a703670884154803b04fa092c9b385cb05fe087c18b82cf1ed24f2c9b8407180e2105c0148097025a503c00e980d2da600a4038812d281e4b0420c90c10052025c00e81b90832113c0d990532fc640b43ad867320bd06ce0148097003a06e42278055312606cc154822126ee1d0415990b32b0e02e2096c0710832107478684172ea600a2038c02900e205bc096940f0416113c9af809704dd04b6014807102de113c9af820b00e2025c0968ebd04dd082e014807102de113c9af80290416503c1d1420b805201c40968ebd074504b60968eed2eca405a096c20b025a00a4038816f29de18f405a8097075e05bc27a82ad0dca4bd4757845a841700a4038816f025a61ac163812d00e200a402a80b502de113c156820b01c202c2163c12d00e200a40b794f4841705bc27a940f089e18ac22286d929de0ab4a76967525ea00b400d874d2b6a05fc0f9867f016e14d4a9a87bd0f7e47e423e859d10764b6442a83ff08ba3d6c6de9170825b00a4227807102de4d7c09641b3afc600a2096c02900e205bc27a805508c221548fc80b702fe052c04b801d089e163c3ea8534815f03ac0a440798a2241ba014c1b300f202bc014812d012e000c0b594ef21b106ce014812d012e000cc3984172676201203cc097000601e401482f7025901e604b8003015e3af40b58029025a01e4aa0905c80f302bc0b5812d0a3e00a403c8f5909261f8c8dc4079815e05acaa0812c8053025c001802930e6)))) (q (q (ReplayFast.packedGroup 6 0x3cc04881150f9a1f3c3cf801508da11bc0ad90a2858f0b1c784948f209e175c8c542c785a2405a0f3c0e903ce4b0478441e783ce06e414f84bc83cf0b1cc0181e6858f072414f85b72095072630f829f00aa235c15e87bd2dfa361c96a84630ee64d62094c73b30be4c32039c071003a02bc09481c900523fd46ce8d9b0b1e01cc76f8125058e035caae831184fe09e497882e104265c141ef42c780523fd47c388d7057a1f0c40699351fc101ce014841d009e0d5c039993f092e3e1c97b85791fe1075e30f80291f0e571c46b82bd0f8647e4b7e880d10aa59920e4c129015e4b04bb2821e8253121c09480af003a00a4bb2818db0063b520b4c2c503520b82094c0af00e200a40948169201a402c7c688d7291e1efc0e48ee482d302bc00e81c700e200a40b48067075e175c2914169805205a4bb28ed282d3175c014818d0a4504a601481291f46109c14c82ea82535d9414c80291dd616dc772407382d25184afa4071825201c403982c70052406c0eb81b91b7201dc17e91732fd20ba62c295ce83af535c01481d7006a52846b282fd1eba573c2bc84851eb5075e79e8e5301d20bf40eb42c780e601c409482c700520ba41888395037212748b791b52e320a5c3db87b5101a1fa45f084b4893b0e540dc858102c25fa4bdb4395a9b63a4c74a845e862300a418881b9072a45bc9479718872b00a418881b90af60584bf297b68623116421492a5315a00b418880990f62215cb718e911d1e117a174d05d0c864112163c2c729425c643098f58858f00a48b78f3d083a15fc0178b6d25b9075e8b994a11eb904a603880730252108c223848d080e00b400b96c70b7217242ce92c12eb600a40eb82c701c64bec17494a1209d0b1e05e8423088e1234203802d2d8e16e42e492c12eb6163c04193f726c214cc0a880990f664b6442d84590d321d120ebd6bb2b9e0a7c07487b70ae222b404186490e4a14cc6a493f6825301cc03881d7084600a4163948f007e0e8cb8c82970f6e1ec44068857060e06e41ca906f1d92381c09491dc872b075c1d197190f62215c18381b9052e5dfa183d48f30065e5483742c780e601c40eb83070c8615fc12282c708c50c1e05e8423072a52847ba8d73060e3bf21cac4232316399c82583078c561a3ca8484490b8a2a8c22c8306858f215c3d8809b05260cf48534245805e3c220ebc395093a00d4ae78245092504a602d807703ae022c09481212a525f542d84245893a0a7c2119803048a0bac6ea4245806a573c15285790ae2600c3d78845068641b422a8423024a0c2c01f86352cc232cc13784350ebe4fa42b58497094a06b412287dd0d2a1c1402382c709b1139eb309470893b0a7c24e81b9097b5dfc851449d853e108cc0182eb20950e560f380352b9e0e54249c58503710e5601a95cf01d200a41ca863d090a5d0a1cac0e932b23bf20f3cf0901d310740964071803a01cc0148395003a079c2c78073091a5b1c21180830b9216e49608447005201c47698d4308b203a20f3c01d00e600a40f383959f0e3f4c6cd8d9d072a117e06b94d904fe5572183c69908120bde183947083cf108c00e802903ce02f41d782f709261274315868f2a1211242e28aa30922122c204801b0d461f847c78db508bd127601497651dd1124e7ee8d931f063f6c315868f2a1211242e28aa308b2124465987e1060f006c35142f788460bdc18343afa91e600c7c842f7817a108c01483af0c561a3ca8484490b8a2a8c248848b0812006c351849309ba15cca4f82f689273e346d8845fa9021b821d7c02920163ba420e833302d10c1e0148fdd1fb218aca47868f09ba15cc76d82f7083a1e4a0f3c423003a00a40f383af05325d9422f83070c7a3b4c242c1ab0c6e43a401082b10e5d117e7c798031dcd0ebe00e80291f06600c0388eda83cf108c00e802903ce0a64bb2821f060f600c1758f8c83cf14fc0148fd91f065b8c26e857308b2600c42a8edb108a213c20e96bf059218dc2ec868d0e9e4994183854e80e7079c039845f090a124c960849d037243046dc83ae893b124c96090c10c561a3c1d797190f5e108485f449380520ffe9608b6d0af20ffcbd1448588be01cc0f392c1053e12140dc85852fca5e8a242c45f092601cc0f3863d085200a4092858f06161274b8c87af23f2557c0bf84bd0c6e10840f18484899f3aec7e244bda58242fa24ec4290b1e0494185863d258200a472991710c6e0ffcb5d87af23f21084aaf817f0909124e22f807303ce00a41ff994a88bf01cc22f81e6890f00a47ce445f8052117a242c84108aa13bc31b858f024a10a4463974f0cfa4e9c158828b0042006c045445fa5823e7222ed663283223aa210c45500aa47e442280b92abe0acc0bf86872842504a1ffd2c12fd10ebe25b917083cf01cc1d781e687f34fdc32943af875e0b4478643af888e1234bad96c7084616742e485b9080e00b41d790a729423c5a1d7c055053e573cb5d85710f6e1ebc04188ad23f2192405c87250d625ae21cad7651dbd079e01480711da902be0148f9880e70ebc05781e700e645bc31b97190f5e47e4aaf817f00aa02e41598845052e00d47478e9108520e548db868f07a246d422a86890d0e1d942ec85e70bd21054a9897a3092e15c40cd439588525c643d791f92abe05fc02a80b90566211401a8e8f0052) (q (ReplayFast.packedGroup 6 0x1f0c45b97f72f2d12d6037846f083a127410f80150b9a09f409288d9275e0a4c2db449d8052402c2eb8f9088df01bc21fc46110aa47e401488d71efd01be00a8029009601bc21f8417083a50047928ede887f012c014843f1fe6118442b92d51fc22ddca90443f80de104ec1b801480df0054014806f082e10747928ed480df00a4236804b08c2215c96a806f1fde5e0c7f0406f802a10bc236846110aa21140148015087e57d424b85cd008a104c014846d07d6108c7d1846110ae4b5430f9783216627ec037443f88c2215c96a8ee52f063b72217c4271e49104e22b81ab07f3108c2c6987b0811039e07380150c7a00a46ba8ff506820c547754341a8d60052073c0e707f2013c20e83410c7a0a3401488951f0d0fe600a946b043d0e8e44087530af2113415586310cc63f843928544868335d400a42d38c5e17ea073c0e70c7a225400a8d75090d039e0dc801501ce087a131c41727ca491a130c03f0b7d08de42a91f9293608647db423188924e1a08fd2e529ca51c2057c19f2bf501ce08f81a725f901c68fc90e2803b163c6df4015802a01c4057401580e6005420c97df00e200a418a8ed5002a08dc1a08231052611bc130839d10aa21148fc885d1102106401c91a30b56168c2ce807300e2007401483eb07463dfc0498055085e4804aaf853d2c06098c15a82d30de6119c2f08897113a223c43a83f9201a1ca4560878887f31a3c21f43a388320fe21a0c015073a215442291f910ba203420c8039046e168c03983eb074611bc00a807300e200741ce885d101a1064014841306823e12209c39d10ba203420c803906820e7442e880d083200a47c9868f082609941c1446f802a1064bef807108db00a47d34261802a08dc2ce807308325f7c038802904c20a4c14a846d089a51dc7f4446d805219ea130c015073a215442291f910ba203420c8039046e168c03983eb04c20e8e04980552402557c29e960304c60ad415c86f30bc203e444f882504d60f6416f4261802a01c400e84190072468c23e8261058d01ce00a84192fbe01c40148433046e5d942ce807307460a4c1188ed5003a10640148f7f07f3035c214955d153a09fc13c8301246a1a94bd797ff26710e8e01480712eca3b54014801500e21064bef843300e600741ce885d101a106421980291efe0d0606b84292aba2ae454382650c16194416f8abb0efe2af2163c0291efd098606b858f024a10a4aae9957157101ce0258f9080e301cc1308071002a60bc14d8419006e202418a8f3a84c301c400a82610dda0b1c14d83a3068206e4ac791628747106401b8373901209121a0c015083200dc404807104c21bb404883eb280e5eac1ce91a310ba220436980bd07460dcc28985092b3a16542d7888d110a18a4466870f0f0a1e241a0870086e7463473383728747049423e85710a1e59548c6837388be412a163d82f00290986038801500e60984226982f2f560a4c14d859d28ee45a2130c419006e20241fa864f048b10641ce885523f22114900853d056a0dca039c6ed002901c600a8419006e20240488433073a3784a0397ab2346215c42c829705361ec496c807100e6016416382612c0e1b4c20c83eb067e11fc28785091ab20912130c855108a106401b91a32f561b4c04883eb1e86399413042c780b221544228419006e468cbd586d301220fac2808f3b1c9e09866a695f5040e176c1c440738096216a038c015083200dc6f08297073a217444091a305365eaca038433101202441fa864f00b201c403942458c4a5672039c6d3002a10641f5916308fe143c28985092b3a189437886ef0f0901c62198419006e20241fa8de1052e193c1ce885d11025eac2ce829b0526199c282872520861b5ca9a90b3253215e43a998190f1206e416b80d714fe183455f406faea2170a00ac24500e60054b8c87b110ae01c42318571052e00d46f084170f5e47e446b806f074615e41ca812506160984a6d901a84c33a4c13080d72aba099413f827924624bc416343a3ae321ec442b84630f5e47e446b8be10af25e542e942c785660b82122c073002a01bca508f0c83cf049c08f927680e301bc03890c280df01cc00a807100de079c96081e72e321ec442b8297006a378420b87af0f6e22b4a509827017a111c231857100521234b63975b080e020c2e485b90032006c9fb8533072a1234bae8f270562507c30e939715ee54147bc41e7ae321ec442b87af23f2235c122948f03ce5e5483798030729079e14b80351bc2105cb8c87b7115a54cc2ce9359116e187ca4787b110ae118c406829703cd091612297190f5e47e446b87b110ae52841638395afda06e2163c0bd2e321ec442b8463052e00d46f084170f6e22dc40686431ae63bf47ba84490b8a5424204801700365d0c22b8e150d060acca3882dd1c5a1decb734245852e00d46f084172e321ec442b84630f6e22dc40688ad0c7a187ca9993590b3a079e34887810ee60b7ca0e866a80df01cc00a80712e321edc4568297294200d403792c103ce5d6c7be41e79afa35ec22395cf0ae21234b63859d0b9216e41fc406f8c86436a00ad09d00e601c485481e7002a5d6c8534015802a06e403783a3048a5abc7a1406faade502a00ac2c73006091478481c707d61074027846128165bd46a6885710aa216413482710bb6211496c841100de) (ReplayFast.packedGroup 6 0x11720facdf51be6005413e803d000600a466b8461056621549d891f9112642ac1b3955f02ca05fc85e9409003e1a520edc06f03b6005413e8dc72035076e02f806f000606360dc815f2155040e2c78223118e1d7c267405f80ae040c0c684170006501c00a827d0c7a072414f809d0f6e1ec4456885703b60e5410f812511b2017c34881f523365dbc39a94152c9d087e20b80150446015c001829f013a1ec442b84630ae21ebc8fc920105661edc4198125043e15e49d890b306be089639a93c0843f0c2c8fc955f02fe231c3af86370842078c26741db80ae000c14f809d0f62215ca0381da83df47b417641dbaf2a42f2081c1db0832105c00a810300ae000c14f809d0f62215c1ca41db80ae063608080028287501c00141039e4a406a080c29f12a903de2e681ee80af005402b80f7084e1734b70827d0682199cb2786eb05fe5dbc348834a81ef0d04860806f802a09f403740b39d5e116c32f40a58cea19fc222405780ae4b040598057014a5db400140b38166015c0528003216a0a6c04e87af0f62215c4228055002a1734213827d01fa5b84b4186eb2ede4b8c30b85d9082a118c24b857109ad02ce02b80a5016641cc02d805701fa0052059c0572582015c0528003216a0a6c00a80292eda02743da87b10fd2215c13e84270b9a179405e803d060e06e430380df0596016c0a19313059a042c0bf858503b50296c3a801480df005401e80030442091a02bc05706824302034c1652155015e0018037002a08a412283410e79000e001802900ae03dc052405780de015c03481030052029420c88171fc1029602b8055051a040a034c0b3002a00a4a3582fa80af015c001c4130005015e16382f5020200a443380571fe200542e3802901663fd4037800307461c5202bc101016600a403788670006140400a82290b0a57a4052885d101a22dc44080571dce171c2c2844d1f52519cc0c942329ce1c9430e82930cc5015e03781c7002a171c20c8229007a09f4214805b01160f6c1f1839119ea132c25f861719f233c42ec83450d921c0403488d100ae63e2080c2c705ea0402081c02901663ea2080c0b30006140403781c700ee0054114802902023e1c2c28419014a3b4c1ed84290a1504062c484ef10ce115c08140b38006104c0c6806f002a00a4059821f083203dc7f885ad038e040210fc0b300de00a410f805531323fc4014806f00aa62646da80b5031a199c0e38077002a037c18a84612ba2089442a82b3262e00f413e91f90c8e3ee41b388128167000c03781c700ee005401484ef043e02cc20b841901ee162413e803d1b3a02d406f88132f72591c45a40b3843e1154059421f80523dfc0c682628167000c27785890165063600a802900de071c1f183db295a037c3478aae800701bc0e380028203016c01e82212ff64d1401581012765036e2e3813c80df01bc33380db043e063418ac41916c506360dc818d0b1e01bc06d821f073a21548fc955f02fe10644229603092e504c02a95d1056602d400a8029062a0494214827d0fe650247ca818f1f490c5624b817f01ba3b9c53592652761087e10f8486827b0aaca3b40db827a107410f818d0a0200a4237821f01b60bd631e8263805217c2125c1250b8e09f4347842931d6090ebb7855a846f5dbcb27421f88260632105c7372169065e2b9943a831b00a40cb818d083a01bc33383631f39065e10f818d00de005402282230b9a108cc2884090916124420e83e4831b087c0378015005206340cb8ee51fde09f41ce885710aa4b5441791f924020acc31b946b276230d4805835f1fca0a4c39a97f30c920bc42ce964e832f063410f82370c7a00a403781b9002a065c13e81250852082c20c979510ae215496a882f23f2480415993b106be3f845bb97e12fe61674178855a8417065c21481b9024a0054037863700aa199cae8846105660ad442b885d10aa30d49ad888123f22114149955f2c0614f42bf99551632082c396419780de18dc02a8667002a00a49238d451a823b7cae8846105660ad442b8855186a4b548fc88451dba0a4cb01853d0e764f5cbf0842d0486146424c815d032d08de10f846d002a00a4a3582630629063603780150446087c02a81b9005201142e6842330a210242458491086e06346d88daf1dca1b0417a90090af208dc231418d875e00542e68423008a00a41108ed504fa063412543e5886e10c402a801508c2574442a82b3108a4ec429e925307c90ebe00a8d7508d90c5600a844108c1087e0148f7f01b618f409e806f002a00a422c831508a635349a28637059217649d9868d041e087a18ac13d00de108c00a80450b9a102421b98510922122c11180291a9a17646c18d8528e208841648bed043d036e09e806f002a199c01480db1f2235d418a8f8681b701bc00a80290d3e52b406d413d805204f47bf418d85260baa09ec06f002a06e401483af0c7a063409e443f8b1a1d7ca3a43af80de06e400a8029075e52b409e43af9aea0ebc774413d8096366c6ce813d1dbd10ce3a197e0843f116441041d788fe2e32073c4e325fd01be0148fa901ce06e4037821f082610cc014843f0832075a237c8651f0d10ce00a80291f2210ccc1b8ff2843f01bc014846f0832127410f81d796ee075a10fc01500de00a4237841d082e127410f827d0b9a12d47c688d7057a))) (q (ReplayFast.packedGroup 6 0x595ca9c414b81b6535c089c0db002a044c00192c12175044e0a580db002a000c04b868f0852044c0d690a10b8e52dc01e827d01be0224c7581fbaede5a0a0a5c14b002a000c0fd9091052e000c5cd901e83f70bf435f86ad0d721af410f414b8006434409ec4b70029036e001862b002a113406d8297029604f41fa94a303f63cc417e8efb00aa534c34b8f6c8297036c14b8015012e000c315813d07ea528cb3481fb0f5e47e434782fd01ba3bec02a955f084205fc7b6949b1e46163c27a816d02960d9c9db413d802a000cbad90ba81b7000c00a813d1e82113406d413d827a106c001863d0cce42bc14d9669190a4aecb1d87af04d21b4c42287592d7d087e7028e010d8104f600a8003089a5d6c10f813d22d901c664293c500e21eba0fdce8b294635aa0d6c6fb065e0ca437b8e6103f663fa089c63d1bb2044a09dc165073d03a60d688b4802b000c00a90ce80af016cbeb842908b21a3c31586872afa03442f4855d2a4a158ca98813a802b005402b80e900aa1a3c31580031c0a380485d8449067a523c2e28aa305263c4499587af0f6647e496c9201056635d4b3090a11b7a105c204840500364df4a3841f582fa4cca074c01500ae1a3c315800301d23c4420d94a32142171c155947f2c46066e14d90ae81d3000c00a80571c02381401b80550d1e18aca3590a1052e5c64a7187af056647e4aaf817f085203a483f81f52936049486884550b1a1a1cabe8243048a179c2af819a81d310a402b80031c02381400a82c701d2434491590ae858f02d404b97ad01be05f43599384843f171c2e2916c81d31b642c681a30485015e00a868f0c56000c7028e01203e116402b8f11009e00bc07490bb08920cf42e28aa305261a6404d87b325b235d48508dbd082e102417b840481d3000ca5194ad2141015e0018e011c0a0054a3590a108be5eb484880e92e31005600190cf043e015c00a81c884c75cac10dc01b29d90056b69868f000642847888015061a42ea00ac26d00aa005202bc21f039200ec001805720fe098c10d909084c7055c0c086470f821fa40eec3db0b06077202bc4512aa61b6484890d100ae42ba123c74728c61aa47e2424588aa1112121c4550d1e10d453688b50ace5d3c3af84a3274e4abc30a861b0bd221fa10fc21f0486072434780031e220914abb90ba848b000c850826d009e005620d87d30029090e001901f2bda3e8210fc0032da63e82103c18118c507d6001909104a641fa09bc18f026d076e02a800323f25334a838455200507260018fa083334ddc159962c831b19fc24d844482030584b9287b70f6a20343f483db24d903a62c183db0f6a1fa43e581dc80f31adc353849480af15dc5cb4029a4ca4ef200ac0332ada0ff2001c015005217340018057005e1074022930e80af00a403c8057002a60ec789802900f2005402b983b0202000c14f861301d20272080c02900ae00546ba8f1681d33c2c0b28f1280f3596c0018079020200a402b80032b1237dc78581652eba3c4a03cc0571e2e00540018057005201e47858165284e3c4a03cc09d05363c2a014c00300ae03a40fa8079083a00a40c6841d2cb5063623080032656107442a885923f24b6498c402980f21074b2d802880d3171ca9a4029817a01e4001932b052603a4017841d00d200540148b77053611348298e730b8e52dc31886d72336198c85996f708c21c942bc875305ae0662074c18d00f203a4001418d80f2000c0c687b12cd243dc03c800300d2140402c81c8831b1074b2c411b866e4d1a03cc11b00f2050e02a8419051a000c01b8419002a08a41b940798006106402b8079006e2024103407980d201e4001982f0832000c02c803700ae0054114829b1dea35847a98461248a1b5c8d197ab10ba0acc85986d3116e15e4a1187530c4a10b424c92b680f3000c02b8015305e0a6ca568ef480d301a403c82d1000501e60c6806900ae3c34001940700f247e490082b30832059401b8015248a202485a40798832000c41c88552d92143caf4406980ae000c03c8069232e3d64402829b309501a603c800300d2050ca058002828701e402b80031eb23d2c14d81da80f3000c20c80371012087c0a18003048601e40b290b48487000c02c81c900060054114958f067d087e0a1800300ae087c7a7829b305d087e0b28f0a840f012c78041f581d23c320edc613013907260278003006e1064048801504520fac23091a32f56353442a86d30de621842c98845040e0e24208418d80ae3c4a08dc0571e1901be21385cd3215017e22386c480af017c00a806f00ae000c014811b016a07240c6827d084e17342f296e12a7e594c0a881250fe60d0c86d822328e25304873411b80be01bc00a96530006046c217902102ca406208dc029161501be02f8057002a000c014829f0202027420b87af0f62211442b84630ae201bc02a827d0b9a5b8408d81db04fa049412184d683b702d40c6c0df0c0d04a614f809d0f6a48a43db88ad086604a2037c05f031a01ba08dc497095a046a0c6c015085e594c02b800306864082037c00300ae017c00a829f013a1ec442b846303721604b2981852041017e03781db00be015c00181c9053e005413e8029000606340a88df31bea430c110822303ea105c09288d90fe6224c855805d2982059485e94090b1e3aec0d084d90e0a) (q (ReplayFast.packedGroup 6 0x57fc6364057850e020400a811300ae3cfc34781db22d6040620f80332c821f62040c057002a3c3c04081130d1e18f405e87a900ae052c00a80810226076c197810083b70204089863d017a1ea402b9896820305bc01884b70c7a02f43d4820704da040482c96d718c60ab40dc817f028b4bd4a0441018c7a02f43d484b7040e09b40188dcb20aa0a541214081810218f405e811300ae005431591791e7e45840a29047020245ec15681da8203012413a885523f2040405c977121e20acc0dc82ad051605ac10d42758ae65724b42841729e645aa0edc4510c56115422284f70d1e58e40ed4207862a419a040c27502260204228862b040d020617b8113002a02048328313061a469a189c26d0062372a040c113061a1a3c00a811306260c54040832f883e42e218ac03116b646a2189d05920ce1f4c598430f883e5e92125c24b18790bf691992ed02d6038217bc1450227044c14342cd96d21e045af424b98961dd4626411380ae005412581131faa3cfc166975b22d50b36017841f05ae3782089c11304eb005402b8f0e84870f542bc93288227092c31e80bd002a00c41218da505fa3e2413a826d2c6e1e948fc84b71ff659fcb6b8fb3022606e213ac41f2eb63faa121c2430062098614b83d0848700541258243096e5d6c8d442438c7a02f417e841f052e4cac3d992d9096e58dc83341c1853642ca080c15d119d02be20b94871c290206199963680af0a1c00a909f0102569c0408015059a06e405781c104861194b8c82970f6e20340808ea90c7a02f4a0880568203070404082cd052e06e402d84590b020402121c081059a06e40e0863d017a005412182fd218d090eb8c87b50fd21ebc427805b2ff605fc13a41c1802a3e7a057c081059a18f405e8015015e12dc0e091a71d5209820e0c01503720704b8c87b50fd205841648cc702fe0772057c015010202bc16681b9038218f405e97190f5e213cbfd817f0d1e523c17e883721fe46a48d3874f09c6605a0e0d48f1fd502be0409877015e0204121805b002a0704b8c87af0f6a213c3f497fb02fe09d48e2919d0af60c4a13ac58104ea42cc3478334838302bc0408243002a016c7fd8ff90d1e15ec26e97fb061e05fc443878d1fc502be04080af037102061438015203a0c5401d82cd037218f405e8015010207048bd818b0af653b40a89161271a1fa431341c1862a1144166863d017a02041568eab007653b40a8801503721c9486482ad031615ec17b90ac810310a4228868f0c56115425b8665078258e422284f7255e61140e0882d0e0605dcbe6861b01025032194c0a316990bde14a83d3271a1f9c3f2882f23f20e6c17b80ba862b005416681b9062a3f54a47916b006e0b5c48f4315862a36e40dc431581be005434781b91fc60f4c1f18aae86270f4cab5430786320f72166d49705990bee14d922a85ef0acc34042f5852e0a6c82142f382ca5eda168c80d28f50b3614382cd002a523c7cf82d1006e0b5c25b83d121910b5e14b829b22c10b467cf84b707fe46a2166c01504964312143c0152189092e00a8f9f049645e4309971d22c1092e00a8f9f0c86431a123c0bb11da0b72122c03f084a122ccae4243889a13d4370421788a20ab410b816b0161085e22888a0839315f49c64075806a428200ac0152da601d207ac15d1f6901d603a81c8802b03d400a420788aa111427b8206838318ac2288455088a1a3cb1c83c108524abc0e098450aa220b4a31870309a9081e347862b08aa58e42288ba9055a076e1e092af28ed0706347862b07824abc123865a81eb01d407a81c10006051480f41c180063e2c6d482fc8297113415681ad074e05c4070831281eb113407a80b5029607040b781db01c253aa0edc68f0006163c857816f30a60ab43b594a50dee1be47308295164907060a5975b0d1e03d403a80030c5636b47eb8ee31b523fb4089921308363f1c0ed87a4829703d403a80031f4200ecc69411389ea11342c7816d2b6e529429c8489091e51dc39f86c1050e1a8a07ac0b5089a01d4001862b0d1e12dc07a811305263aac39f90af052a3f5c0d698951d2d044e03a84b701ea5d6c34780030296044c7b69183222246bc8a78033083609b41034113816a01d425b80f50d1e5d6c089814b8006052c80181bf82e206b20a5c14b000604f40d6414b8006052c7f641ad889a0ab4a76801b074d052e0018fd71dc63ed4018826d083662e209ec1711f4103d603a800301ea04f48578295224a460c87981550afa2cea09ec07501ea000c0a580b5229e44440c0813c829702d403a80f5022706fc0018111022504f685781bf0d660f8c5348be701be028c5a693a92121044e35983e314d22f9c15680de8223062c0e040f5800603b6a078fa081b7056483f407581b601d4125811280eb036c0898015258204f40a58003033642ec001858f024a10a4185901f00aa016496097e50d1e18ac333966929c61edc3d782b3056a0ae435887f523f22114aaf90af02fe06b421d82430e7e03b434281e9247a4eec10986570c2a044403a82c681db015418585d90bce105475d949080eb0c2c132807b00ea03b426b84d10bf2539475d40ed908a02441f5849701da105401582170f1e03d412242c7a1e6526c8c142458de608cc8f982f328fa4ad2121c44d0cb634c429941ad8d1e113431586cf0d0e) (ReplayFast.packedGroup 6 0x4a0c1a341c181ae07020e9c0d715bd07063b6973f035264020a2c38f00d200540a28015020211ba0a2d0c30af205140e081011fbd07063fe8fa8828b118c42b87b12cd20a6c85b410181aa085a034c10121a2040400a8069028a1d4c0e08171215e0f5413181712e7e0ab410b81ad1a164bd40f8874c83831d4c11a8015215e0f540e0973f03a6342a0e0ccb1303a329a034c10100d2407a0c9c2a1245a64d2034c101028a064c13381c1057a42bc1ea82fb00d23f5a17dc29b08d9099e7d082bd0ea6016414b97192f0a1b743db87af04d6099c40688b723f20b74bd8866f2aae0f3437985970bc60644a3e42f59d6e0bec6d441c180d241220c9c14502023fb482d8069057a45b4b8c87b7101a64d48574145871e040600a8069038204040a28171281e42cc0c983d505ea417c8268eff06270a5420f826d2c5e0b7a17ac63d017a0af417a8e191e8a35dcc9a880d10ba118c2b894a50ed50bd68b88f5b052a64320c9d1bb232241c41898f7a828b04040a2800320cd051600a8069038204040a28193292e0bd4bca8461083e3dca17ac85523f216ec78a4193857a46d48b8979510ba2034c9a90b2828b000c8e64101838201a400a857902021d4c0c9940f028a10ac1ab904305ea3bd2215c57920a60d5e1ea858f09310516a0781710af20af40cb846310ba215440691f92aae53840bf835707aa10ac16e8f1b052605121abd40f02e23c741568144832f5a6c2dd41938202070403481930ea615e4228800308c62174440905507aa1b443c441938ea615e422882bd00060d5c231885710ba21549ad883b101a22dc44091f9109e5ec433795570b764864a7086f30b2e10b40c981910002014c2a584650856178c44e889f10ea065c7a7955321f5119622884652e4e43d4a2f8f4288cb3cecaa990ec86af0af43a9835708560af48cb973d2dc643e442a945f23f216ec7a543578af245bc8af96e330865c9a080c1c100d200541ab940f0202418c8288f0305eb00e42324101802a503c08082f502e218f405e8e9d2f921daa080d17502023d22232c41f0fa65e921abc1c100d2005400190a9233e10ac11ac2b308a20ab4318876b0cc208d438c928685eb0d5c78c41c185ea3e9403482f5002a437c81182bd03825c6423295f883830af48b890b303820f54236d3d52cd110063bd8773073d0bd603480150af211b417a848708011266695981d19fd12560018f88890f15e4afc82bd000610ac7f142f5802a01a423682f508ef000c7ea42f58af2118c42b87b108ee411417a966888ef15e4231885523f2215c3d88003057a0b5c46d446d8af211b4237c5792bf23ea2236cfdf22ea00dcbd1829b22d111963db880d326a63ca200d5f91efd065e00188b1093e065c20086a10e4a1674412865d05265c8a22fc003213d0d5e2bc841f00920d5a22dd61f2655110698f8c9e871f005486a437d8ede5cfc11a42f38afe0bca1bcc3452de50dde9de82ab248a0efcc6282cf26de52d418c871686eb0dd45bd8c6b06f231c21bac375071e0df465e437597420ddc5cc411382260dd43c1877b1a750dd60898d0b0eee341a034c01506ea4ef41559245077e6314167831900d24ef438c82ab250e576c124443f87aa2ab2219c63132890dee5528add06f62a7a217c43130a90a1e25183ae802b0a1c00a44138826431a210c3e5237a15d48df405795962b6c3bb8ade802b015c00a85c7277a0aac922841d902a57cc12443ff88b251e2112c29d044904e627c8138869b0aac1a643dd853a5fca05fcba9017d069e35b81a6875f115c1d7439d80320e72037c27d00dd0d0e27c843e81ef09f407b427b8886126a0d7c44d035d09de37e87dc801b024c00641f58dea483203fc6c700fd06c614d85b4834f1abc5f640298126214a00ac05728d600a425b868f0c5600a422a963900ae5b4c06e80150b8e18f41ee827b04ee0d0c3b281f504a20d0411082ab07fe507c00c81a703610d0e34797310bf20d0a13dc0570b8e10740fa827b2489107602b96d301ba1a3c0fa83428053015cb6981f501ba1a3c01441f580ae0aac0fa43a99fc642bc8ca90b3006e0f420fac0570b8e1a3cb5a947728fe11341d497310bf252c20d8c1b103e9069e2c695ab034e084a014c0290685104e7cf815b20f9104685990af299646721ffd3bd24e6076a1f2c57f0af247121eec0bd1d3d0ebe0d59438875b3fdc2bf8ff8874f06e48a143a382b241f219fc3d5067d0e7623b8106872b3fec2bc8ff6872316441b98ab6820f041c253437585565ad21b9c37306ea5f1c8a7438b89ee2cb21c4cc5b0ee61df462e437f955a2b443bc8ad486eb15f42ba914c86e716142bf857922a90d8e8d68575235d0d2e6958d290eea33fa0a0c02b02824ef21a1c343155d0d169dc90ae86872b6c3bc8ade86832b7456d877f155d0cfe66c8cc906f6342219ecbb1175e1dc45d6433597562d9416a8b848667297416a8a56842b0834c548214865f0dfc1c58cd4862b325c64a877f18f10c3662d98e518910bde1e481c2850f52b402b4285977e09d65ea8bc317a5093e68295fd1a5a1dd468042438486333c672424384860e1c1bd8cd4848732dc1ba8cc4840f0a145538375070e2a620edc2210556093a07ad0af2a9603d4800414ba00215d480141139a56349c3bc8cfe8103020463683ad19960ddc66d40818796))))) (q (q (q (ReplayFast.packedGroup 6 0x237c44488d50eba161caf1878a898f42bc39a84c507aa130c0d184c689871d241a284c315b9131686984c5099742bc8688fa107b241fa262d0bb098a433c8578fa1218a01545a9817f098f10a41d244c5a1a613140929871098d1326c9790d0898f1ccc7d090bb214216a40f644c58a0242bc3a4873707aa4ee4261ca9b179d12f63998adc8973000c83244b7808e4862258cea7096112d626c84d10e0a129413b966328320cc49d3801b11c112c612291c886270fac189411fa852047a24ed0d5218a407c36f90ba8937163409284fb0346052407492a326d61fca24cc6372cde4c5a243c0d9042d11d627184dd221911c600191c888df000c7ff446d806a1a2a232c6710cde1fb42cb889b0bc511069b2809c821f043cb344433a2d64164c8691aa885f06e40af91948857203445b91f9048908c6274818f04610f66b5087af0f8d0f5e0198dca879f0b5467f423f8af608fa1dacef91d02411a1d5d7df213d0e96092858f02da50240c392a32a4e1fca1d0c125003e23621cec2b12c7e2a42191c09b0f5e5a8485a43218c3e19a2032c32306420194361423f847e118a1c7c00321950de6001836383720d5e6c49194868f00cc0a5841f1b1e5be219fc74915b9041e26c810709ad00a61f480290b75041e2388106863b000c85c43138052235a187c30f00190c4617f90ac861f23242a3955686030a7407d42ffafc24c243ce42f580063e7a179c00325823fe20b2c1650ba20c72009cc8b15d9003e1368031002654cc40e800f11510b8e58d9418804b00941ce42e185320a7c7eb412982ca04a2150c4753185099e58e8265057a0a7c3dc859d0c2a1764bcb88b311721ec43e288da84c70a642d480fa84af45c420f8f44848b0a7c30f82bd0f722c7490c88c911ae555cb91866d04ae5b6c02883b528f908d60bf95568463555c014c7c5005107b601b829f295e5aea0e9c2450b7a08c201cc03921a200e40d6c0032191052e019830e828b06e48a7411d855a05bc27a844d25e602c497a80e10e9a030c3724039828a113408e803900d200541c78753215e0f8c1ed81ad1a161db43b798c9029506b62268015263e342a0a2c11d0afa01a42c88144823b01a4848803980d2005401c8451035a0f6c0e5875307c604720e5c003037f005486641ad80d206e20d4d8c90ece1c74222411d9a160ab498f40398af201a400a811d089a06e41ed80030352381c42b885d0f6220ec4068881035a1d4cc0c878b0e4a1bfc0df86310866196c1f18fe31faa1674685971500720ff43b68265082e1d520dfc44d006e59a4af7829302a2197495f973a835b381c42b87b1000600547ff80032cd20a6c8cf41a980d2047400a81b9000611348618feb000615e4afc8e0710ba22048b598190e4a10ca08ec069002a16440dc8e07023a215c3a987b121863ea4b0390da823b15e408e414587c60f6c67f411d9a5612643b6876f303a1d9c94c83d7079e0f246708707329a30440c181cb25a2000c599882b097213144388d1f11623472080ce63004a069a07ac0df159501a607a90d101ea01a40808ebd028a3e92080c63d017a047422680f500d2051485983d502020d340df8db503823b9c1898fda820304047f8414581ea01a485983d5053604f401b96690f6e203416f82dd04ca0acc6f08417074a035c1708aaf03da023209ec0032351047607a90d100d2051475e80f51f4a01a407a8145027a42cc08e8003238904f675e8ff1236a42ccb8e92db0279051607a90d101ea01a40a281a9020240220d4c145020242cc88b8fb909c6130a0a2d0b3012e445c14d8003013a1ec442b9795238904f6bca91b4823b00dc17940f5823a03d4226814503521d4c03480151d7a067c72d9549215e0f546858fa1076e42bc00a954905361104141936b05560b8462c90a104da3c4208ec11d01ea06a409e81ad1f41047607a844d028a06a400a90af069a04743b6876f303a1d9c94c831704c5047685783d50ea6342c06d811c82974a6418b833f2ab6196a08ec23517a103d60d490af01ea05143a98069023a3af4800814b2e4e23a49ad8378823b1d4c08e81012001047685785752e4e23a49ad8a6f2de503d60a281a90ea601a400a809703a642bc1ea82f5053648ac07a811d0eda1dbcc0e876725320c5c35382ff067d04760cf8eb9215e0a6c6858c9f18120aac8c091bd29463dac02d80d7315a0b8464582832be60474be58019010903d685783d50ea6005407a876d0ede60743b39299062e4ef4131c6a706020cfa07ac09701ea2f44685823583fa2b7a0e9c14503521d4c8d68363215e5c9c1dd935b11d1070606b858f2aba049418841a9828a1d4c03480150af207040e9876d0ede1d9cb9f8327074206a435b8707094e163c13341c184c60514034801503a61db43b798c925325cfc0e081a9046a15e43a9800308c63d8c42e88812e4e3d32133c49919c232a46088d1f07aa0f6417182b70dea03e441f42358066107cbd2859d085e4e2a0e9c263028a15e43a98069046a074c3a985791a56000c56f8f4d04120f5468542358066107c11a91a284c70054133844d04c61db43b798c9303a4a6498f83170cb6000caad833f2329099e2bc81450ea6000c8d3979510ba2204b93919484c705142bc87531a56000c56f8209180e342a11ac1c71a56346426484c709622d0c69d8d230756) (q (ReplayFast.packedGroup 6 0x163c08c801d108211542779321003601f4039807b2f860a2c22e98bf0cf21c1430b411b802a434a00ec05d281e005463982b1215e01a40f1811910821a5c00e852f0a5a3e8406d8bd682333e84b3487af23f204642d48735261503fe034805d002a503c158863703c613d40b6819d024a163c09d811b0032006c03e807b28122c6c145830b03e20b0cb31858f0e0a0d7407f8302823701740b68069023604ee214849a8237163c092816d09ea06740f18429074a0c2c0d093a70d2a589c0108705020d017609d80d900765254034805d00b604ec06c92fb0d21017602e831d0276036401d949500ba04ec08d84b901b200ec03481e300063aa48e38b5730e65574214801f0042011c8bc869104ca182c300921d0b520a64aaa82b30c6e591cca4829126d247b41bf411b827661cc08d42138006407208dc05d0006046c1d590ca823701a402e813b01b2105c08d84bb0006199c3a4821304171ccc105421395420494aae8a550bee182c300833915b22b8456985930d8e1c0439585de83db000c8d341a5800645e41f295f8801b5b8c26e800d10a904ee09d831d00b904ee02e813b02d3000c863414da38e5aec3d791f90f6e22dc4068ea30962471a09dc13b05ea017209dc14d28d604ea0a6c05d0006130c865413b846e017208dc69100d102ae9b190b5053e3f8a02ec11b01b200eca4a90bb00d21a4408d80d90076078c0929873085255745ab94ab0c02017405591d31d724604c6f85a9329210fc85740aba1a601a408d869130e642bc09d806903c60364aae85f716ae017413f81250852514cc39803b0c6e02ac0a8814d08aa163418598df2cc60e4a0a6c14d214102ae09280d90076503410a8431086a163405590a114de05362d484c8815702ac31b9369029a1f24988413b852a0a748c2411ba176046c0258fa1006e035c09284292aba52ac132827904fe05a406b90af068a0f5414d809f0f6e203416c82b332020b9c0d2819f24b5046e7d0819b0236005424e411b806e01a40338691042604ec8e9906b237a0a7cb5d86dd0c6e1edc15982b5101a20cc98a835f215e0f5439a83dd05be046c0f6413b8426434c092842904fa00dc14f873301364c2c3db859d1066156c17890af07aa04ea109c21323a646042d493cd03d9084e86982130e66397c98542778f6e10ac3d7421385c20a5c8c24119858e4122050c29b14e501a6050948f0142005403482130232536c001901d0b1611341398051069a068cadb818703d20e94255856880a3000ca078f9f057a000c16b8d8708c65f9404d87b70f5e203445b91f905ba5c8c90c83d5079a1dec02980511cea39e4232427380064332133c29b093909561ea993505ba0a6c7eb42138142121ca3581190006028403494db04263e24823864320c9084e08c8003014200547cf800304260af411b91790326467211bc0030c86427a109d17f0c86472208cc11928d6028208cc119090e028208ccfa12142028403494db002a0a5c24e40a1823202841c741f980063ff48be8643238d046686980a18232028413e85cd046e60d208cc0a102320364a0787491cd6109495e91eb0c0a07e4964834083f310948f580d9257a1814092830b09ae07e4921992b042507e673581f901b2512c21292bd0922122ca5595f326d60c7c1db87a28263000c1758ff8823304c408c847705320464050842502620bac179411981424b04212813104aa04648514255806a6564ca597190f5e47e43db88b7101a000c9608425300604947548ea31d4a41948e284b10b1a115431b966104de04e43af856b2b7e1a22098c2e101424b0485787350261091ebf387b682630ac432040a182620284a0780d905ca000c3a484bd15ba1cd48ce40a1814204c61c782e4803b163c2148125003a1364252870504ed0286172800321720b94050829d053e000c7f140a180960b9420c81310142012c24a40a180063f8c39a83d50852049405084c5048e00f446c827d008e09542ce861b2ede4e6a12ac0031b42163c18580fb0c923ffc45291150205091e158839d193a31ecba098e3258e0dd2050c73507aa000c2c783951ff62b2c6498cff1a52120c15880a1252616749ee41318852012c001813120aa59a43db8881101a22b401b83d50e6a5af416f82dd26164c1413282552b9e167431185790c361bfc3c383b3057e200c3ae4131acd21ebc8fc87b7101a000c01b842900ce099c6f097a30af204c4c7984c509de000c2c7812508520c2c73b919f08aa210431b8445093212d4159852f048d04c6b3487b7110220cc40687b5006e0f5439a82fb05be4c2c9828255057209942ce859f0b5216941fb842d0c46186c37f87870de21d7447188e510521fec4388273060a0c2419b888f09420f7420083ed02620d9220cc2e50e92106426384cf80063fe2263c749009600dc00196690f6e20348ce83d50e6a342416f82dd193a2b74985930504ca0acc15880a10b3a187498a88152735106621481250afe1ccc2618d29193a345c158841930e23f8c10483d51a11130e01b995885cb434c26180d9281e0b9485742c7858e01548bb44c38986407c02590ba8987434c2618fa0898b068c1d244c3898a42bc1ea829d0e6a130c280853f038e019c26380db013a1edc456880d10662204b5e86450c920b7c16e839f0c4608bc12a82b9066e09cc3fc87ff1002) (ReplayFast.packedGroup 6 0x56c15e809500060fa4146943329aa000402984eb09da5e94b6c85a52fe9059e01b816502ce064e14f861f2d76573c98287b7116e1dcc46441658006052c0258ef882b3052c0968159029604b4001804b07d200dc77c82bd02ca059e0a58f1682cb5aecae787b70f5e22b440688b723f2059c0b28d6f048904b6001804b083e3864834812d1f11052e0a58118825f18c409782ab08765ebcc18816d0f5a067400c819a8297064c0ed814b0b3a601420f846110ba20340dc8003215a08b484f41db8396064c0ed80031c3240720edcebd01aa052c2ce81c588a2229a0c9c19305e907063a99726834b64a46f641a184b61b2a0cdc2ab277a4914a5a81db05820efc6474193800600cc20f8de1053642b20b2c6f10de619c20adc3f5248d05660018ee0829b18c42224149800641f42c2987e828713bc227871304e504ee37c81c482731b147d941318066107c1f480031ffe3e2423080932346215ca19992925aa141a05fc0bf247504be11082ab277a197c13d8367296504a60018f668223044493c4125808a2dc42e084ab0811047e21194290809046e0b583f28233000c787410f8b9250a427e939706d62c82083c227051503fe00180fe82070a9c0b240ff802a432a07bc4dd2bd503b6001916a81b354ec96b9556816f0f8c3a49330810b31845bf80a3152d004e02d863300260212053d783057a22bc40793c680f7058c2bb807a80fb0a6c14e900480f7062c59a8e1e80e705348324069846e069202ec05d00d20074039948f2582109403d80a7291e4b0421280f7052601f2053cc7300fb000c0988ffc80f700740348fa100e7109406c91eb0c024af202ec01d291e01a4348805d00060074a4780a525821094039919d05d642d2039c01d2582523c0348749014a025c2128125007e078c039827d11b21734a918223004201f4a1a824d0bca1244a388617086a10dc17886770cf21c8c0d3835f21ce02743db88330f2101ce00e92c1291e0174001809703f204a4863405d803a523c052809700d24b042128125007e017413e88d90b9a548c0109435049a179421a8437068a01f4178809d0c2e1edc4198691012e0d1485780a503c6088c33b874928e21c8c1af879080bb0074a4780690d22025c00e948f056242bc05292c100d21d241a2805d00f62df4039873523a501ee01f81e3084a04942c6830b027203a490e8455258205ec0f296010ad6128c33b875f023d017600e92c1012e01a41a2948f014a01d404f87b524521edc45690af084a049401f805d257a52ac3058601020e4b942b8847d219e1e74097851680bb00749608097068a523c0528075013e1edc419880d115a42bc02e91d32302064c159807a80bb0074960809700d20d14a4780a500ea027c3db880d0e920ac48578425024a00fc0f1807303fe07f4185805d0c6a09942fb86012dd60b6ca1a8081056610c4a2840738e6e2df202ec01d024a25840108069291e025c212803f03c60c2c083870505c50146271815b2c2657c200ec01d063a42ec00ec01d00e6014402e80a7281e1254a0781431f3d029e02880ed00b901f62fe81fa80a3014400e8073a8d6012a028c01d00d20144a35869080a30074028805d00fa18dc00a8003006e01a40f180a501361edc456880d04fa41a46e890552b9e20241ea8735329615c420b82dd0c92419c0929871056616744208073096a040c34b88d903ca4ec4b41976f205e14b48f681590509029614d829f216901f6028803700ba503c00a80030156026c3d791f90f6e20cc03497a30ae2007403e841703c6049446c830b008e02e405b82b302fe4ec41d2810306be0f441d491cb0746089203ec80921ee3782028c01d00d251ac348819b203e59a43db880d215e5f0400e805d28d659a43d78637262a01448e0807d23ae162c03981ee80fb59a43d791f92abe05fc01b8323222613d40b683a10291014600e8637262a0d7c857805d2cd21edc41987af00a2162c03991ed05da44240ac822480e705b409d4051803a01a402e80730b1e0142039c05d281e132a028c637262a4994a35827d044200f40b6836b021e5e342ce868d273617cc2fa82bb020d007600e805d00d2078c092858f038210a4185401d80e60074001901d00ba01441394073803a0174039940f1f16401c15e8ff711ae42bc3e1880d04a901ce00e8267215d007600e831d00e501ee00a90af262e1cd41ea835f0c920e6416f4073a176007600e801500ba01a4a0782b10b1e049431b81e32aba10a413f860b061652ac053821509b22c6c42194b30a5e029200ec05d281e005463982b1003a000c034863703c601cc7fe90b522fa3ac401b966906d21edc2bc880d07aa064c8e582df05662104132828b004214ea039c05d0b1e0494a07801518e601a400e800303c601cc6d28fd51fc610a42d48735090619247fd88a9108220f47bb84b480e7007403d805d0b1e0494a07801518e601a4158863703c600dc4048417061601cc03e88410d2e14bc25a407d806e573c0018579219101ce092858f006e202420b830b000618dca0781e300e6043c42086970b5212d48b083a30a5a2f5a03dc05d0b1e503c00a8c73000605b409d80731ffa45f48e5803704c101ce00180731ff63f547f185a9090501ce0018037021e573c2d4857922f5007602e940f002a0ac4639806901fe046c857863703c6))) (q (ReplayFast.packedGroup 6 0x652c8e240af801a01a414f802f01361edc45b88ad012e009c001842301de08a402285cd0ada5004204843501ea038c2c694750e9e033430f95332c36032c33586cd056e02ba066c02701de108ca0080cd00d200bc0019959239103d6034829f005e026c3db880d01ea5ed40d5858d075e0acc257948505b903d6034829f005e026c3d88857000603d423140cd812e009c07780450846173420484350ada12442459401005e000c0348223019a038c9818343025e1b02066c0ef0446009c02284230b9a102421b94010ada01a414f802f01361edc4068003025e6564754947106860e9ca73943f0596115c04b82b3198e0334b2681b50376549401081750fa20944ca3833281df009c034829f005e026c3db880d000603bc08a83a7025a04a48bf412d80d2009c077811500060e9c211829f005e026c3db880d115a3b3c73e917902530f6c0264115884647c43db88ad022a3b3c1a181ab0b1a6044017800302520acc70a801700c604bca27812d086a03a4ad5412fb2b23a92096c021002e108c31a826f0b724782094c02f00063704cac9178822b108c001917f1b820acc70a8017022247242239456822300bccac40ef80d200348f887b110ae1edc45b88ad053e009c001863d0c3e612c6eb8463082e16742b8967701960acc07780f58b9e431a077c66708ae06ac70a80170812102c1fc8a6d095a1d3c33585d90d221842065cdc1019500c6136804d079600c2065c29f1bae47c43db88ad2c361b3445b880d00065e5c16d8269015f370cb6c40318062012493c96fb2f4501a60348129000601a40068f552aee01a40068f55015e35d479f40af80d200347aa80af2eb63d8a057c0690c863b82034c38f015e01a41c08026815f01a400a800d000602bcbad91aa815f01a4bad800d00d2000c7448feb005e02bc8b585c7019604bc0dc842f0455032e2e38003001a3fac06e82ab277a49148ca841d0536155a057c00304da57e4bc290590dae15e48d44069801a01a4abb831c814b0354ad14069804e35d4052800300d23e7a052c1cb014a02bc2dd91f910aa000cbca8ff8815f0af40018dc1015e065a052c003203a009c2e284490006115cc1684fb0846104c2048017014a06e40718175019615542c28a5e814b009c22b982d09f6000c2098f9f0b8a11242118409005a000cbdb80a5015f15fc8bc40a59b820a5c15980af309501fe2bf8196804f0c74006c119001a052c20f80a5022a03bc07a802702860f5c230826d10aa47e493c817f00fe04440a48347225101fe0b784f5258a5542013c1a50092000c01381b931263fea013c1a50066107cb2083fd009257443cb83d7004e118415c82d510ba215444091f924f205fc078846f08aa162403f934d03721d3c0e6878a81eb052c08a80a5001a03d4019841f2c820ff4024804b00061e5c1eb802708c209b442e8855110247e405c927905660ae4078807f027206e40968a41026104e620f846110aa47e402480b90566000c9ba90e081eb052c08a80ef014a00cc20f964107fa012402581390f2e0f5c01395d1057216441b983912b4203d430480f100fe2b3209cc00d029602940d2811508de0fd42298003083e06e426798b7027104560e380a5083e012400195d10f2e0f5c0138461056a09c442a91f9022a49e2098d37722f1045607881151bf60cea096c41f00662024740800322fe47241a38130825716141a940d9889e1b3a052c14b00a7012c109400d8296014c052804b025a059c00680ef02b20af40c9844f02b605bcaa8852901620064149874d2b5a05fcc58828301b25cb40958a5b1e520744529415b80a6064c227815902960034077967d02ca056c0b3812d014a0fd41f4825704623c6a006c19b02ca00340298171089e02949af8f0882cb098c096400d833604b4052800d02ca3d3a006c167025a003429290b28337052c0258167014a3bfc096861f00a6076c77e844f02e207bc777858f28ba11f4334819a83df113c025809509d255c40cd41dbadc6215c77a92d52f05059e096814b014a014c0ed80ef0006059c227815903de05bcaa8852900321d340bf80d91e7d07be0ac82bd03b6000c09680a503723c840c095570f8636cc7a6416783b6000c09680a502ce07ba0adc12d057a000c0ad41ef8296012c09680a51de23bf46c48ef483b7014c0c995e508fa000c096861f0cd205c422780a526be3cfa0cdd35f1de5064e09680a502b2000c0b3cf630a4a3d320adc0a529aa1bcc6b3800082b3052c02580a51dd904b60a58f17014b014c0a5812d01de012c0ac80a5089e59f40a5804b02b2000c70c83b482b3012c70c9024825b107c01991a308fa012c70c873d1d0202940b8844f2d02136c27a83e9286602549af9028814b38640529057083e11841b88856814b107c230885725aa3864bc1901880a704b400180a51dc1000615e809300060fa4230828d2866535442e800100a622dcbd291a3119216942cf96d908d24c02052c14b009604b4052803702b20a7c30f96bb2b9e1edc3d7880d116e47e4426815b057a09dcaab82dd039e35420adc5851de105660a58f17025b052c09640a582963b440ac812d02b602940258ed31dd23b740b2c29d0c1d029601b8165032605940b6814b0b1e0af405290b52cd20bec3d783cb23f208d4108415b829604b402581671dd235146a08ed71da6) (q (ReplayFast.packedGroup 6 0x133c001970d1f12215403991f90d8a022423784b70439026e1598077a78e467200ec00700ba06e400e8003004e0d5a00ec02703d90006277800108aa036417a4001803a000403b8272812b00ec04a4077813601dc02580ab800e00ec1548095ae3e06ca03bc003000e01dc01396730129026e04d804b000613bc0dc80350b12407413182bd0006113c8b083d310a25cb49ac81810e4a43c40b785388137000c0038077004e00d404ad1951d1210a4aac860f20b100060038089003a009c0dc846f00063fac6cf8da30096643c7c48001057a105c1b680472afe02e2044c02708de000c7ea8feb0096098c7c4401d800e009c00e408785464f4a037c84b1c0d009e03780ff004d0036536800c80df00c4001806f00ff3624856406f800601bc86340739706000c7d9406fa582001a013c0072582009a036c4f5016500d614c829d22c1009e036847100da009c01a8003000e01cc03795a71ff101ce7548449000e01740dc98570af6471422b807280df001cafc806e806b000c0368027006a001c02e81b91d52615c213807f0af655648e24035800e009c036805b238e3fe414f800700ba06e48ce80fd07a606c40af91790562028411d8035045e0acc2ce8239270e0d7cc73407385a6074a036c00300da001c02e81b9010e01cc055977e810f009c003805d0b9e01fe069844b00b600fc21393870112021cb4f84bf0c022b2a039c00700ba06e47f18d891ff901bec3a9178804f009c0b4406da91e001a013c007291e009a034c003215a0af4b904027804e00c6003805d0371009e0018027019a473a013c0032196009c2c0846310ae4b549ad847b0896000c003986f270e1674bee829922c1009e00180272f023e22013c1c701be160423188550c3e00c407b80030b02001c037802705265dfc7fd4031800600c48d0977e8063000c0778fd4804f109c2e695232f3217fca1a84af008e10c425f89092c3100362b5856909ee0032003c0070231003e42e8855116e47e4187400d89f20492003c03100063e7c039800d000601a400780072352416402480270af2118c42e8855101a47e405c82b326ee45ac8ca967304da0e0a013c00d000641640768068800f003c03980032a7a108cbb391eb2d3e167423e802700fe0254003842108c5001e0348049312609b414c800310ae217442a885925aa1fc440691f925b2192400382df24f201b41c3819115f2104204ac00320ca15cc04d905480ff000c8bc857301364582013c00300d24714065917a801f009c03980032a7a108cbb3969f08fa003c08483a700ee01fc86380691c0e215c9ad94f680ff1164211969f091647ac2e4844b1d5a4e3c21c400fad3e11f48f5859d000601a403f80d51d7a48cc91f829302a2104404a91c9238a45e488584e9001d02560348475099901fe00183a700fe173c2bd91c480ff000c034846310ae4d6c96a8311000601a48e485dd22f101ce018800300d201cc04a807f004e3e247ff80490b76065c30f828d0f7a105c96a9677075901fe04a8073001a000c034807f20b203b68d580f508660a6407640f5801a000c03480412ce603ecb8882a9044250b203fd53d012a01cc006800301ea41648d3807f235503d604a8073000601a4bb380f504e6108c8f5969f0b3a16e42e4848b0222467418090648223000c0348111053209b4007971109c65b7c08d902e822301a4823852522c103d60018069074e0384919829301ea108c8f5859d0b0a5f7207ac003074e01a4078d1c9019b36248cf40958062000c7cf845700e600340018069012a13bc2279707074e01dc06691ab1d12608c8b5829927321a0c75d9537232a1c9411696c126b10336a9e809580e600340018069019a469c8d5809522d603be14c85b6812b0034001806901de035475e90ff232a59cc04a84e330420aa447b40ef80d200341bc40cd88ae000c021844b08465d9c8f5859d019a06ac2c680d530225ed491994cf0d060a0c3a5944f03c60dec73b40cd80e6000c03480770d06513c75a8ea91cb2173c2ee407380e613bc22a939d004d01ce01882f500e600340018069019a41648d38e831d0e012407781c701ea0acc15a937701da0a64136979510ba215442c880d23f24b6416f927900da03c40db40f59d0a02e2077c00d06c601a2066c00300d2010c211976700ca47acc53859d1d523964065c29932a9026e034846310ae4d6c96a82fe80e701cc04d40afb0a2088ca38409b800600c47cf4073a71200340018069074e01dc03991a70b9e4fc48b583db053209b41f782de80e75c0cc53403180d2025c14f802f0136009c3db87b1115a215c01884630ae2032c21180690c7a111cb63848d0b3a16e42e480830c921c94066853300ee4fda018c069053e00bc04d87b7115a009c0188073088e5b1c246859d2f2654da039c0af00d200bc001863d32b201ca018c069053e00bc04d87b7115a009c2118ecf005e000c01883a705d201a2018c58d012e009c22a80af01ba01a414f802f01361ecc96c87af23f21edc4068003025e03bc75490652cc218dc02480b924f200c4159817f22f20114c2893b11966122c248925314d903be0888068815f00bc01380af084601a414f809b0f62215c3db88ad012e000c31e80cb2d8e1674324872508c647fc066c447091a101c00d94012eba163c29982b104f5032e001806932b2) (ReplayFast.packedGroup 6 0x2e05680870066002c098812d2d761ed491483bb0429002e04383e9026202b4096818709ba044409c8033009215d400580f12cfe063cabd87bd0f7e1f04310862326b64b6444180e729ee15342a7847f09021d5c3d0888f10461f34437882b06c247dc072849f08361664b0b8c62801704c4056812d02521ccc0438187022a00cc0b582150e920a741ea8199001621ec034847d055250f4286820918f9066620d80b8830f5dc43de935b2d9e0852075c29d2f3902b604380ad012e012403381311da20a7ca69845b022a05fc0c780f10b1e05b427a81872812067493280eb094e29aa056c087025202e4227943100d20664c348114810f021c095408d87c61d245d740878292021c01b8097017201540468453025a017408a826f015a1b14098408d8172076c08c81a5006e025c02e990f022a654414f826f0f6e1ed45cd84f5101a1fa4098858904620232099ce7d0135023621483db29ce0b7c1598265011a5ee4085813303b22d2ca9840878252021c13e81a4801f06b410a83d3001e065a13ec05d017204b408a828700d20a6410a816304f90a1e31b9377277e0acc1af92010f7a20bc10a8163053a0f4c39d839a84ff0a7413ec3d304ef08543a483e30e6a4cc2043c1a50252017405c811500aa0664034863704ee085409895070f7a4b540434199842a0a741e9819884f30ca45f341338bd204ca13bc44f0d2d05d602e817484e713d4222417982f23ebc52e41dd82ae607c43c81dc84df02e4a8180f084bf175412f851c810b2a140428a8084cf0af414e93c7100e4b54a90416980ba05a2092c6fd0249098e2be9818832b0aac0ca41a78d72069a130c4f7050d095e211826e84ab4a643b3871d0a6505561a78080829b16ec03b4085a9720ee41834047838e06040aa8047259e0212044c4fb029901f69af80888007000c2b34001800201f2126c0010689036e00080da80eb000403a424580021aca11fc0011061087e000821e8477000417c423980025eb211bc001159d08d60008a6e84630004a64422d800235aa115c00123b5089e0008d6c844b0004760421d80023ae210ac001215d084e0008da8842300046d341fb8002401a0fcc0011b5507be000900483db000475041df8002454a0edc0011c01074e0008ee283a300047e341cd80023ed20e5c0011c7d06fe0008f6e837300048c241b7800247020d9c00123ad06b60009150834b0004869419b800240020cbc00123a5064e0008eb6832300048e8418d8002400a0bac0011ed905a60008f5682cf00048d84165800246920adc0012359056600091ae8297000489c4149800242ea0a1c0011d1504f60008e8c82730004701413180024342097c00121a904b600090ce82570004788412980023e8208cc0011c0904560009090822300046ff4109800246ca07fc00123b103f60008f7081f700048ea40f78002453207ac001220103c6000907e81df000488940ed800243ca06cc001221d03360008f228197000488440bd8002470a05dc001237d02e600090c4816f00047b040b3800245da055c0011fed026e00091bc812b00047b5408f80023cc2044c00122d901fe000918280ef00047a0407380024492037c001230101a600090a080a700047eb40358002461a018c0011cc1009e0008fec803b00046d640078002407a001cc310ac90006034807f006e00c4b578003000e0074000946b1b7245e200ec0690062007401b80270af6000c00080072f6e57e40af946b22c1009e01a8001002a18f405e80090359007603780270af60004003946b003a57e40344027806a000c000802700a501be003803500ba01a400080270dae51ac89e91210af257e2034c00700020bd4ad38035806a084a029c6d7235100d6000800728d600d2023ca6717c500d601a8003037e000201ac03108be1614231885d101a01a200ec0030111003e39b80b680030e3c000829f00fe00dc003805d07190006000805300fd0006003801d00ba000417a8035001e06e4037818b1c0e21548fc80bb0566000c9bb804680df01bc0dc400f801e08fc037c0030e3e4712007c06f001e023a037c00700ba425201ac0b5003a000400382f5006a00c4037818b1c0e21548fc80bb05660aa49bb809480df00c4001800704fa00ec859829d07a647341548fab26ce01cc2e5927f18f500d617a801d0cce02d4055401d806a01bc00e80030096411c2d4829932aa4192037c03500020bd422780310006026c037804b20ce15ec703885710be4b5441d87eb208e0a642d495630c9211f439297bd205e5fac82a406f8006009c0038077235641642bd806e813700d4018800300fe012c04d8e0710ae4b54a9d90468137001c000805d006a01fc025802710320a642d4812b2fb90226013916a80ef009c8d44047800e017407881b8806b001c02e81b900ee062c2bd846310be1fac42e880d3126011c00182f5007600d41ed81df02160b7c132924c80ef000403b90b3000e01740dc800322f60a642c28463273e4f4a03fc027063901de013813c80e7113c154822126ee18dcb8f818c8003000400e807300ee001c02e81b9000601fa03bc00700ba06e4001804b20ca022411480b308c6217440680772392026c0984077857a01da059c00700ba124a044c00322f20a64bf6885725aa4f4c8ce4073800e01740dc8001003a012c0138453321e)))) (q (q (ReplayFast.packedGroup 6 0xa2cb7782cf065a01b42c78631055a53b400d8ba908a20194a0f958c80ef0f8c5c7404780ee08540b7817102a2017c05a82ad025e03c415e829507a606040238085078a02b203bc171022901c603480770349019635a86392f8501263e088830f8622dc3a9857d03165f4ca1140418ac611aa018c05f21bd004627c871b088900160498011000a085408a81030c7a01ec03281308023001410a8011114a47e40778103014e0452008c10300be5e0c047807b00ca06ca002c0b7034a017400280490255001602f80b5000a01040344005842a03f411a805d006203c414a810324321f0c40687bd0fe20af4451807102560044002826d04660dbc04a4031806204c207ec16b29de017410a810300d20a546ab826d025502de10a805d02065e0c45291f90b76235c05b40cda72e041c360406580ca0692059c41b07f901960328115020601dc10a806901720af414a83d32c5901de049805f016a0102032c09300630174018805f0256066409785bb0f7a20ec019993f0f760ff4132859d1f5601a2018c14900ee024cbb380cd020600c4c9680b28063017406681030086112c05a8065325a00c4189944f09c6046c07640cd812655dc0d24093801604a203bc14900ba002c0e983b100ba08b405b83eb00be03f400581d30086112c11380932ece108ca27807723d60a642ce881d09c6046c066410f80920af4b7e404180820dda005c103001604ac15e88c501bb0a6c10a4075813a47d4b0d400b80ba01d41fa800b025e02e411880dc80eb0524960805d0206045411c80b911ae1ef43d8812d2b62027403a829f30ea0692081c05f025d04060d794d081ef1bcc37a841503d903be02f822b057a48040db40e9891660e2073d60d05cd039635386b506d6040206fc6a7034d03768fd88d6815f0ab40bb821b04f5025613682de811f077cbc181ac80e3057409b405f802a0694038808f0016017c06f805d042a0a9c072809702f6439c00a80b5015e037404a40af8846085402e858d08aa005402298510b9a102421a932300ca02bc3af85650e921cd425682751781039600598af01bf023c038821501e20f64098408f811e04a4005844b0782108cb4f91eb091612442dc821e812b0ac452c408f8252002c03884232a7a08540438735025a08fc11a8b1e80e300540d2800b00be01c405a809700ba5d7400a812b01ba023c10a829f0e920ac439a8a92811f01c4005842300be017405a804530a217342048065092210c421b8221053e2314159964d034e02ba038c00b00e221a402f805d00e211540d1858d09f615ac3af932507ce002cbae8015016a07bc0cd80dd0e6602bc02982990e924dfa038c0b9002a069402f805d00e2002c05a812905fa0a4c211813123d61674b4f847d115501c6005805f2eba066c005805f2eba362c0b58423016a0bf414980952d3e122c8f58193043a0154bb3806f04da16cc087405f822a005404781b702c639f40b1808f00be0394038800b0196063c0e7408f80be03940b1801500e21154005808f01de06040a9825308e6040a047c05f02c60054038800b0c6e389473e814680bf017c1d3805f002a06dc0b18e7d00be01c40ce800a80bf03940b18097016a037c00a800b00be06b40e58e3d011e60248f887af23f2086405780e680bf03940b18097016a037c00a800b00be03a4112965d037e56cc3d791f9043202bc8b380e681d3058c02f8501012e02d406f8015042a09141f18749279d017e00a80e900be065a074c07101ca058c00586371c4a025407491f080bf017c03840e582c6005400592c101ca045407b800b2582058c00a8071028e094c73e80ee828f065c06c818f053e051a07bc00b2582058c00a80f701cb03940db40f78016058c04b80b501be005407b81ad053e181c073c2b101cd03de00a81a501ee058c038800b084a062410a40f780e2002c9608163012e02d406f801501ee065c04d860700de0a94074c7b70f5e20cc8fc955f02fe03a20b1c0710016061c0058163008607620b1c1d7002a058c0f781cd03020772111d47130722dc20ecc11903b6002cc52807083af04a403888690015061e0e58e3d030d058e038800b02c6066c10e8193314d073e0c092ad016d067622a84730135063e0a8815301b2111c8b2418982c2140404b82a70e765c9422087b70f6a05fc41992291d960d7c1cd81cf04bd03a610a8015032e0a9c04b80e880bf017c00540e99d960d7c0744187b14e07420b1c07108aa11cc00541578e3a513a081d2ad012901c608a8131031601c4081812b04624ab2081c11502ae01c40988015034a15dc26e81030429055e0058133a58204b2038c13300e104d60ab80f080e300540d2859106e6005410a874900e104ce005953d025103a60af813481cf0f8c1228a8481cb04cc1d340ad87c60f6c13c4087853a0852038c24507c61cd4681400b802a05240d2800b010e03940e38111027200cc05c841b015a04a4b5d829f00e102b605c841b022200cc1f48667031204b4a188069015a03c49bb82b324021ef43df883b0e424b6442483fd07f6188cb1a8e4d0b4a075a056c2230b1a076c08c80ac81cb03940948087022a002c22a8033017209bc20d84fb2d761ebcb6186cf0b12114a072c11500161fdc096821502c609fa056c45509f6068cb00816b167e0674074856b0946494c12885cb1f55) (q (ReplayFast.packedGroup 6 0x59c399802880eb39bc2c681ab14da2c0c0a890e701aa14a2039ce6f035616342b484a528ea13e4c0894db03b6115c03a98bb00e60d641a8811280eb311c62c877318ae1ddca618c5480e706841984071802e0354b3d4053a7120b24bda887d00420754b818073003e01c427d80df25f207dc0ff805280e301c40ea81ab11865c0c039845723da16340064071802a121202fc0810429014eb30825680a34cac3db880d048a0132015c02b0f021dec62f4049a7b65524581403b8ed206ec01d40478b9a01146af403d806615d4098403388ae0012009c033042a0014ad382ad0582137c01e81c7002618c4002845108ae1b540578444802701a41e98013038e09b414a80f10262060c0238c2117ce62ec9e88280808f65045a798f117b100f615680052b4e00cc10a811501aa085c0e2812b0c0201a4136829514e100ce01e9577000a3af4019403d800a3af408e403b878e033a019c451025a00cc08a402b98861dcc620401b95e22ed40358b6480330854009c12b00260064034946b000a014c025848d02910066002801300d200f402d8053003205240258221055600aa00cc1850009004e095800500264b040a4804b2b4e012400281c700264b040a4804b007605cc00c8631003600ec0e38173000a4b040a4804b089a09cc06180c5000a071c9608149009600ec0b980530a420a54073835f07b60e5c41987b700bd00ee0e3822900a62e54023801b852a4b040a4805308fa006a009c12d0256014c23e80050026034c0288128802704ac00980710251004e002805b00a6071c01d80751d8e01dc03d8149084a5e44a2393930c0a180425f80132bda53a43b6811280f700140e383f5009611440194077800a6244a06814908a2012a03ac00504b205dc0259891029101c6095812d00a611f4028d6790f6a48a43cc4019803201260af8128803304ac0028053258211f414a81490096006400dc1292b7608bc0d840198452014c2478303052a011c00d805309ea011c298805b01922a0c141814f040e0064009401b80a614c427a865f018e04fc173801b0091011e1228076806700140a4804700e200ca023c0510292012c2808b0b025257bc3da922900ea1404098812308fa014c023407588ae0222028c14900a2001409780150095014602880f080bf57bc09440518a0201d409580050292012c12c866700be11f4094858300a101d60a4806700660012015c2a10055014e029800500be01ce00a807a80bf01cc02f805d02fa017408a80730252017c0298073010a001402e805b02e601d4034803d0442050203ac05f02a2014c0a495ef0f6a1fa403a8131025e1edc440880d042a04e408883d30afa1d4c13181c90e6264d40d881e10f160adc135869a810b001403dc04b029101d610a805f02a201cc02980050dae012c0b38109004e1cd4014405f80e604a403a812d000a017c0258631042a0a6c02e8231022a0f4c03d808507c62eba042c21500ea01f639b812c80f710a4002805d022a00dc04f87b52452012c392870b026201ec32a865916ea2dcc1fb8b7880f7001422b844509b6160ca374075800a017c0258631042a0a6c01b805d0462027c3da87e90f6e220422686d7022a04bc09880750e4a098a03ad1190a6e09cc2b897eb01e101ce002805f00e3569c025405f8292014ec41944b0266017c0029857007e0174a478427080e102c21884370b3a01ec03981b900a6058414f809d0f6e22b403a807080f704a4a47800530ae00fcb8c82970f6e22b403a859d034a54cc0974075800a016c16497fb2e06543c1e4847880e306e4a99803480bf4b04002805d00b64b94212812112c21814c2784250242129426a4055852a0a6c02940498026081a023c033029204ac0198047022a35c402181292b661ed4914816100d2038c00b826d2a1211f46ae821502fa04c41e98a5d14ae5ba40dd93ec808f35d40a440338066012c0958115008e046405f8068808f02e4094841b002a0fa4048805902c256cc46094fb0f5e1ecc23f8481108a4b642cc810d027204bc31296bf2bea1fbcbaf85db09c207d2019c11502560f6c10a8295017209b490995850f55001e01094c6800b00140034031826a04b2014c29f00e9002e01082e6800b0014096807d008e01ec03880310092017c00581fb03f2084402a81d30c3e0af4b7e9219006600a412e87110f7a1efc41d92d9109202ac20d85992eaa176c1fd83fd01e6119c2d2920a80fb00c4005805d00be07ec04281d080f74b04018804700be002c0fd81d3325a60dc02940718062002c0134031842a01c4018807b00fa50bc0b4407d80e2040ca9e80470296205c0b2407b808e040c15e85bb0f8620349e3807100f600c4081804700e264b42278171285e01f2038c1030062113c023808f281e05c4af292e108fa1c94190808700e102160428214811f040c10a8085022900c6024805f0062437a042c267008d00c60188049008e05d40a28267216500c60248047216600c415e85bb0f8620340754031809200c203dd53d029501c69af804700be00d40a692d726b101b63c08d148093011c02f8049025e187c3a9810e8093017c097812b00ba012408a4065888618b4317864b1d85012670f82bd0091011e023809280ab002c02a80aa808f01c40d28005025a114402f80b5008e0ab431894ed01624bd4979801b01c2) (ReplayFast.packedGroup 6 0x19422684450052000c24681490012004c09481e300ca11342228029000611f401b853902a239fc3d9883d005e510405c4037801200a402b80150e7e194494c803715162a3454a8541026100de00481e300ca113422280290006123c24480950199000e02b80130252002400a844d0a6a14cc12a81510ca2000cbad8385042a0524085829b2bde1ecc96c8599017602f43a98beb01362a52014c44d0012078c032844500ae004c0948015092e01c429a853304aa0544392864d0ca25d6c10a8149053600dc04f87b70f5e20344198845000600a4033809b258e071c0fb83d505362c1c63b804d073e2c345f3402995122a3c54a83f72bea02ec3a980bc8007004c094821505360024328801500ba0064001824507c600a40ef407180ae0094009847d091a122425784a7020a01c408080fb02570174093c019022904060a8874d041a08da07dc013025205240cc88c080e3113400481e300ca111404a80570912129c19384ad091e00543b6807100ba2d3c040873f0ca20332038c48d092e03ec03880b881f702e40098129089a57d44238ec5029103ae0fe80808013076c0044003802a113400c80fb1c7a072c0a280eb09de000c2518100824b30fc3c08c5682475cd40aa40e380ce00640e8406780ce038a090c0670501022e045812a823b1094095411b824204aa02ec05d025500fe01f812a815f02bc0954099813204aa02dc05b0255003e122800e8123071c04840238df2008a088c0d70445002600a800880cb10dc032410f80661ba2001c0330005039635780e4821b02d4a87410781664c5a081c0632fa903f6019856e812702d4049402d89f600b2008c033002103ee006817481ef00cc34140f580664c92045c05b011503ce7f3973f015503b607681b881e360240e84087810e21cc0dc400f84ee003a077c05d1cf604aa076c06f23e20a7c123402b8056092a024d5850f6d00160248004800f001c002402d805a0012075c1bd000903861ff800481bf2c0c00240d9a4ee001206bc2ef00090356c19800481a7564c00240d183aa0012025c04b0009033ebcd800481974bec00240c9a63a0012063cebd00090316b728004818720dc00240c19186001205fc0c9000902de068800480c7018c002406180c2001205ac459000902ce164800481630b14002405b80b60012057c0d7000902b606a80048157033c00240a7836a0012052c19f0009027606080048137030c002409981a6001204ac0c50009024e75f800480a7014c0498b450f022caa049c7730ef62ca2048c3e307b605e2022c045328d023e9e4800481132dac5af877316d1020612780810efa1ddc3c18d10810302043bd87811a7d020668687731a1d01ee11f819109d20362011c00502ae008a03bd703000901d6c778bcc80130014004975b007101ceca680730f021df468340739a121e0c69c4059ac9613048f540578dae0012029cb39166e1dd45934051800a00340be8834809f008c002403b80ae4a64c0e8340806b0f6c559402d836a0aba014c75318fd003600281db00a606ac22b800d2a92163401480d5014a50fcbda803b003e005c010813b00221c6c147812701520832014c12900a600a4a6d812b005a01440069549009e02f408494a3277a00d2027c0dd0052013c39b8214809f00b40a48073005a00a4a6d812b2656014c028805901721ecc41e87af108a00bc02780b32946510407b977480e706ac006874f00a65524014802d29b604ac0288091265601cc1f487b3107a1edc44088b70f5e00bc05c8c8528821fbc33782d50a061e22039c1650f6e22dc3d783eb0fde19bc26d84e30566039c07a40518096059c0848027053e1ccc30f8e7a805b014c2c6800d0df2076c0d58457005a1ad427c80110e361d8ca62974f0d22079c93b83190bd64c6a016c053001a552437c81db00e500a600686f900a6115c014802d09de579c38d8769263a005c22384ef08ae579c0ed8261091a54dc0809403081900b60068029005a014caa486f903b6536c0d5812b03360144039c769263a0f1c00b80212c16513a028c0fb08461be43a7845709f21c6c3b194c50d22065c30f829f23e21edc45688b72a66505c335859d0566176430a861106b21b2a016c05308ae03542258011007500a6014802d02b6066c009804a805b06ac22b93530fb6009a014d4db025600a414b80508053014c0069549005200bc02986d7009604240b3861f053e4c1439a82148053056c6ca806e801b014ca6d8e6f025600a43488013005a066c04d802f001a056c03994a3013201d4037400da9b639bc09581ab00a6163453680290d22004c016819b28ea110c581981103b6115c0068cb300de439c00b826d052e11b470a82d10f6d00b60298e6f0b1a51d427c81db0356604413080290d224abc536801308862c0c22b80771966047c8738017005a11f470a82b30252136c04c87b70f6a2034914851b0a2e1c94bdd82930f020b7203bc05300521a4400981290b1a2c0ca6d812b00ee03d406594a300e603b403a95ee80ef536c095802f1af202e4039c7af108a536c09581ab0b1a15a424b95f500e3106c0a4402980a604bca6d812b005201cc1368068805306ac2c68a6d005201c4052402980ea39bc2c6947509f206ac2b4826114da076c09280290b1a51d40d58a6d03b6110cc08838b293100a6025815b004e))) (q (ReplayFast.packedGroup 6 0x660ff8080801f0014007800307c60064002801d00e6078c0338013010a1a44021844b0045007600183e30032000437c800500ce004c2c880850066010c225801100760c7ca27401980020014040924303c6019c0098591010a1a4403b98a6801f0264016400b80ce004c225808480070014001800b03e20112005c001000a000c04e800b015e07ac05681f303ca029487383350c12003c00c806b059a2d7200ccaf515ce1e04575400f976e2e943c08bb28017003c00280030136021400c802d0896002c015803c8033000c0538018801f005402b8003000a003405781eb03e63f9c01340038002001400f800f006202b400180150eda1d9cb9f981d063e00dc072817a8007007c0079265018200040028031015a003c04280af003e1db43b38691303a0c9421186b50bd618542ce85cd006e07dc0ff801d005e000c13680ec8063000400f800f24ca16441b983e100ae0304b9f869119520f3c017402d80a60012007c005001a015400f80330dee0214018804300b2112c36d803f2a92003c00c802d063e13ec087403f81a2008a018c00d010a00cc37b800500ce016c01f811d01921b0c045811b06b6036200fc01f00ba014400cc001001a021437b8005022a006401883db00ce010c22580f700be018600081770416023202fc0010326513a02ec00d00af001402ac01300a7019c093405189f6037c25980fc809f00e4042401f803e00ae06185f30125007e002812b003e00f401b81f703fe009e01a802b00a618240134037800200140568037042a0f54025c07d175d00f6000812b000a019c2c880130d2200d200fc01f0002012c1aa8005042a0f8c1ef92c72ede08241db808900422e7c9de826d007a01ba025c001000a093405683e2803f0d5400f83de80431a445de8bcf0ee62f4200fc001000a02c41db80b7003e008414882e70512110c3488117029e0f8c05690e7042a5dbcb14404586aa4a7a013c06b004d002e00581a88077003c31b8552805f04946234027804e33ec0178cfc804f009c689877b1a35009e3ba806c803b2d0468b806b18ad003e0e180110ed1001e1c4830c800b001400e8007002a003c0068027008a2a52013c015303a4994079876d31924a6421883172f5e017c33098fd24b100760038013006e003c0068007002a004c00e802714ca03740144027801e00340038015303a009a00ec00f001a001c0098015000a0074013820106a20d241aa821500760154c7e8248803b0074013c027042901160988753025d00a60c6875303f5009e007800d000e004c00a800507aa0a6c0c681fb06fa2aca00ec001000e004c002821502f60f7ca6e805506ce4dc2007c0010052001c009800f01e2160c1ed801d0b220f8c555401d80020144048400f800e004c0028001001e01441f8400f800216441b98a8c800f000400e8197000e066c14f80051522003c348401d834a001c002873302520a7c73e811501de187c097800f811e00840654007800a48cc0424005800a001c009923f0109001e01b800514c20a4c0958037003a39fc3db8833001e00a4348800706be5bc410a401d800200dc007804b000a00741098003004e08543a482b107aa2f3c110808d175e1a4407085cd008900de000824c801f00041268029000a085439b8a630ca22982002c001025a003c0a8821507aa001415980a102510016000800f006e05f40bd80a5042a0054002815102560a4c055843b007a039c1af96f1106620bc3db88e91cfe06340e081fa806f00040078037016a05ec0be80a5016602aa003c007019500de10580010d220cfa007c00102a20a4c00980a901aa08543a4869107aa003c00680c700f600a41058a47148a34241008d290aea06ccc1080fe80530004096400f8002004c0074025800201742c84005800200340be40038002066c39981ee8003000c00084470109000600180852a7a000c01480010d22163c095806707c609145574001800a00a4001800104aa123404240018052000c0008691009e009402b969f006e500404382b1042a0f5463d83e303fa2a42012c00300521a440258005025612342448159021205943a98d351a32103c69184a7004a12b4030831b0656184430c823d0241013e0018423010900de027936103b613c401b405780060212027c003009604f42468423010500d6027834b0f021dec69e400180061bec00086b70d7613c45a3803480031bec00180010096076c0a48037891a50ac386811e800300a40018691042a0f54000804f006e0f8a027c34b1a161dcc684403782da085400180290d224b1c60485eb0d521ad493f95e106f5000610a83d5000600a4348804b0a6200dc0b880010292013c60485eb0b725b1a027c003022631ec2f78b6f056100de10a83d5000600a4348812b010a0f8c08985ef155e01640334035800614cc2468ebb0096050a017c77319e90016017858909de0034014812b0006019c042800502e64d82017c0032a7a0212014c0030096052422380d100ee34bc027400b85ee002693280c08007000c004858f024d0026001858f022a000c009858f00ce015c00a800903d256a4b9f800b017d002600180130b1e019c02b801507c604bc01a81308007046400184f509e6065400981290256000c27a821501b6004c094829b1cfe1edc406806907aa0132001c12b002604a406e800903c6) (q (ReplayFast.packedGroup 5 0x634014972726da23a2001c001001e0014056800b000e07f4104800326d609341db83bd020e0082005c001000a001c00781fd041202b40068003002a6074005824d050a35d4305803880170014007800704060824057800d00060d44090832b0016183430584e525a5002e001800706a2001400780af0242096c0f88063016e10f4006800a801f0f8c003400b954600e2003c001000e08541ea800b049a05ec025400b800208541ea8005015a004c11d8177011a018439a8196800f000400580070006099400282150b2200941ea80ad03fe09345d7873703360a6c007400b801a029c00584fb01ea035c0198005024e019c00980f727320214a3880e9023d002e0058004800f001400380110017002c0934011802e037c00880a73022034c27d8033000e001410a812700ce033c0099399041e1a440208085022201cc0518122802f00040038003002e49940168013042a0dcc04282430086112c1209488802f005c0014007800600340039265002f02043058034800f000400280ad049a085400380090536002400280af07aa000c132800f809239fa004c001000a02b4006818d0aea066a003c21507aa000c6818243065e6004bb783148007007c00c800f001a000c211801d002e006c0f18691004e02d400380090cee1d8430b8403038500260078003000a03ac1424007800a003c348800d000607fc0f98009000e008c16a802b0c2e19e45c38b8b171100ae2f68092803700642118005001e000c30c861b005616e40ff820900ea47a419a4017801e006400f801d084600140578017005607fc102801a8057003c001800500e607f4c7640178032108c002800f0006078c348810300ee005c26c81f72b5607ac14283c30181005e31b80b3016a003400281f3018a030400b9265021a102a013c4230916009c348811909cd009eaea94290c35007e007801d00321124002800f015e007c003826d008e01a200fc00f002a006400680030eda1d9c19286b50bd6108c2e2861680330004002800f001a000c042801500320074003981d0eda1d9c19386b700f2129c00f8b6716d21dfc5ae401d80020014056824c800f003c0028003000e07fcc8c8b6680330004002800f015a0934122800f0006001400e802303fa0062011c00f0006001419e8209050900760008245003a1bbc002800f015e09a4138800d010a00540019549303a3f9c3b68767064e1adc03c84a7003e2e745d38b4d095203e4723401f83ee07fc269401d80020014007800d009e021400a8003003a60743b68767175a0c9c35b807903ee07fc2538384803b003c0018005003a08240fe8284803b003c0018005175a) (ReplayFast.packedGroup 2 0x2450002000c3a480570002001c10a829b012e093400187490e4a001400680af1cfe1edc3da880d106648a41cd835f009a00241dd93bd00fd002600080030e924ef403740078002000c3a48725000a005410a801303360934071800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41655 : (runProg 6 (evenMask 217) (s41655,get4 s41655 0) p41655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h24 h38 h39 h56 h64 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R Z7010 u104 104),(R u1 Z3 1)⟩,⟨Z819,Z4584,Z819,Z819⟩,⟨(R Z1737 u38 38),Z5245,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2686 116),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z184,Z3750,(R (R Z7182 u10 10) u74 74),Z184⟩,⟨(R Z1036 u88 88),(R Z4799 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2134,Z5466,Z2134,Z2134⟩,⟨Z2850,(R Z6526 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),(R Z4008 u8 8),(R Z7354 u104 104),(R u91 Z550 91)⟩,⟨(R Z1357 u74 74),Z4945,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2329,Z5735,Z2329,Z2329⟩,⟨(R (R Z3076 u44 44) u52 52),Z6745,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z726,Z4304,(R Z7540 u104 104),Z726⟩,⟨Z1510,Z5108,Z1510,Z1510⟩,⟨Z2450,(R (R Z6033 u10 10) u74 74),Z2450,Z2450⟩,⟨(R u64 Z3280 64),Z6886,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3577,(R (R Z7047 u10 10) u74 74),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4652,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5316,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u37 Z2706 37),(R Z6258 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z285,Z3801,(R (R (R Z7207 u10 10) u74 74) u104 104),Z285⟩,⟨Z1112,(R Z4836 u8 8),Z1112,Z1112⟩,⟨(R Z2195 u44 44),Z5516,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2928 57),(R (R Z6571 u99 99) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4076,Z7401,(R u108 Z600 108)⟩,⟨(R u91 Z1384 91),Z4997,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2362,Z5829,Z2362,Z2362⟩,⟨(R u121 Z3150 121),(R Z6770 u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z753,Z4380,(R Z7718 u94 94),Z753⟩,⟨Z1553,(R Z5134 u56 56),Z1553,Z1553⟩,⟨Z2548,(R Z6066 u99 99),Z2548,Z2548⟩,⟨Z3341,(R (R (R Z6909 u10 10) u74 74) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,Z7080,(R u65 Z67 65)⟩,⟨Z924,(R Z4709 u56 56),Z924,Z924⟩,⟨(R u101 Z1899 101),Z5371,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6328,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z334,Z3837,(R (R Z7254 u10 10) u74 74),Z334⟩,⟨(R u85 Z1186 85),(R Z4876 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2263 108),Z5596,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2945 121),(R Z6620 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z650,Z4156,Z7451,Z650⟩,⟨(R u27 Z1401 27),(R Z5052 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z5953,Z2388,Z2388⟩,⟨Z3201,(R Z6798 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z773,Z4452,(R (R Z7773 u99 99) u104 104),Z773⟩,⟨(R u91 Z1591 91),Z5176,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2577,Z6106,Z2577,Z2577⟩,⟨Z3386,(R Z6935 u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3703,Z7134,(R u65 Z125 65)⟩,⟨(R u91 Z980 91),(R (R Z4764 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z5420,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2803,(R Z6372 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3881,(R (R Z7290 u10 10) u74 74),(R (R Z404 u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4901 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),(R Z5689 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2977 121),(R Z6722 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z686,Z4236,(R (R Z7513 u94 94) u99 99),Z686⟩,⟨(R Z1469 u21 21),Z5082,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2425,(R Z5987 u94 94),Z2425,Z2425⟩,⟨Z3252,(R (R Z6848 u99 99) u104 104),Z3252,Z3252⟩⟩,⟨⟨(R Z803 u8 8),Z4524,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5205,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2616 u52 52),(R (R Z6173 u10 10) u74 74),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3465,(R Z6982 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7022,(R u1 Z9 1)⟩,⟨Z823,Z4600,Z823,Z823⟩,⟨Z1761,Z5256,Z1761,Z1761⟩,⟨(R u116 Z2690 116),(R (R Z6210 u10 10) u74 74),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z190,Z3762,(R (R Z7188 u10 10) u74 74),Z190⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4804 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z2144 108),Z5474,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2856,(R Z6536 u99 99),Z2856,Z2856⟩⟩,⟨⟨Z560,(R Z4023 u8 8),(R (R Z7362 u99 99) u104 104),Z560⟩,⟨(R u27 Z1365 27),Z4956,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2336,(R Z5748 u56 56),Z2336,Z2336⟩,⟨(R u57 Z3110 57),(R (R Z6750 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z732,Z4324,Z7552,Z732⟩,⟨Z1514,Z5113,Z1514,Z1514⟩,⟨(R u108 Z2462 108),Z6041,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u64 (R Z3288 u56 56) 64),(R Z6892 u99 99),(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z7054,(R u65 Z33 65)⟩,⟨Z883,Z4664,Z883,Z883⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5333,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2722 u21 21),Z6286,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z293,Z3813,(R (R Z7213 u10 10) u74 74),Z293⟩,⟨(R u85 Z1127 85),(R Z4849 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2250 108),(R Z5568 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2932 121),(R Z6580 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4096,Z7406,(R u108 Z611 108)⟩,⟨(R u91 Z1389 91),Z5010,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2369,(R Z5848 u56 56),Z2369,Z2369⟩,⟨(R u64 Z3161 64),Z6779,(R u64 Z3161 64),(R u64 Z3161 64)⟩⟩,⟨⟨Z758,Z4396,(R Z7736 u99 99),Z758⟩,⟨(R u27 Z1560 27),Z5142,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2560,(R Z6070 u104 104),Z2560,Z2560⟩,⟨Z3353,(R (R Z6915 u10 10) u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R Z7087 u104 104),(R u1 Z89 1)⟩,⟨Z931,(R Z4716 u56 56),Z931,Z931⟩,⟨(R u101 Z1937 101),Z5400,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6344,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z347 u69 69),Z3854,(R (R (R Z7260 u10 10) u74 74) u99 99),(R Z347 u69 69)⟩,⟨(R u85 Z1190 85),(R Z4884 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2267 108),(R Z5604 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2949 57),Z6664,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4172,(R Z7458 u99 99),(R Z666 u69 69)⟩,⟨(R u91 Z1421 91),Z5059,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z5958,Z2401,Z2401⟩,⟨(R (R Z3208 u94 94) u128 128),Z6804,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z778,Z4468,(R Z7785 u99 99),Z778⟩,⟨(R u91 Z1598 91),Z5184,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2581 116),(R Z6126 u94 94),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3403,Z6940,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z155,Z3713,(R Z7142 u99 99),Z155⟩,⟨(R u24 Z995 24),(R Z4773 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u57 Z2070 57),Z5436,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2824,Z6384,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z3888,Z7301,(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4913,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z5695,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),Z6728,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z697 u10 10),Z4252,(R Z7520 u94 94),(R Z697 u10 10)⟩,⟨(R u85 Z1488 85),Z5086,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2431,(R Z5994 u99 99),Z2431,Z2431⟩,⟨(R Z3259 u128 128),(R Z6854 u99 99),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z807,(R Z4540 u56 56),Z807,Z807⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5212,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2627 116),(R (R Z6179 u10 10) u74 74),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3472,(R Z6990 u94 94),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,Z7034,(R u1 Z15 1)⟩,⟨Z827,Z4616,Z827,Z827⟩,⟨(R Z1787 u39 39),(R Z5294 u56 56),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2694 116),(R (R Z6223 u10 10) u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3780,(R (R (R Z7194 u10 10) u74 74) u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4809 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2157 108),Z5488,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z6548,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z4033 u8 8) u56 56),(R Z7372 u104 104),(R Z586 u10 10)⟩,⟨(R u27 Z1374 27),Z4984,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2345,Z5752,Z2345,Z2345⟩,⟨(R u57 Z3117 57),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z742,Z4340,Z7559,Z742⟩,⟨Z1518,Z5119,Z1518,Z1518⟩,⟨(R (R Z2485 u104 104) u128 128),Z6046,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,Z7065,(R u1 Z38 1)⟩,⟨Z901,(R Z4680 u56 56),Z901,Z901⟩,⟨(R u101 Z1889 101),Z5347,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6305 u94 94),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z297 u69 69),Z3818,(R (R (R Z7242 u10 10) u74 74) u94 94),(R Z297 u69 69)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4857 u8 8),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u108 Z2254 108),(R Z5583 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2937 121),(R Z6592 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z624,Z4116,(R (R Z7435 u94 94) u99 99),Z624⟩,⟨(R u91 Z1393 91),Z5030,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,Z5852,Z2374,Z2374⟩,⟨(R u64 Z3171 64),(R Z6785 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z763,Z4412,(R Z7745 u104 104),Z763⟩,⟨(R u27 Z1570 27),Z5147,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2564 u52 52),Z6080,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3373,Z6922,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3668,Z7093,(R u1 Z99 1)⟩,⟨Z935,Z4732,Z935,Z935⟩,⟨(R u101 Z1941 101),Z5406,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2794,(R Z6360 u94 94),Z2794,Z2794⟩⟩,⟨⟨(R Z352 u69 69),Z3862,(R (R (R Z7267 u10 10) u74 74) u104 104),(R Z352 u69 69)⟩,⟨(R u24 Z1202 24),(R Z4891 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2271 108),Z5644,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2953 57),Z6704,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,Z4188,(R Z7465 u104 104),Z671⟩,⟨(R u91 Z1425 91),Z5067,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2409,Z5969,Z2409,Z2409⟩,⟨(R u64 Z3213 64),(R Z6834 u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z789,Z4488,(R Z7803 u104 104),Z789⟩,⟨(R u24 Z1617 24),(R Z5189 u56 56),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2585,(R Z6136 u99 99),Z2585,Z2585⟩,⟨Z3437,(R Z6948 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,Z7165,(R Z164 u8 8)⟩,⟨(R u24 Z1006 24),(R Z4784 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u121 Z2093 121),(R Z5450 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z6495 u94 94),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3980 u8 8),(R Z7311 u99 99),(R u27 Z518 27)⟩,⟨Z1307,(R Z4917 u56 56),Z1307,Z1307⟩,⟨(R u101 Z2307 101),Z5708,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6733,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z712,Z4272,Z7526,Z712⟩,⟨Z1502,Z5091,Z1502,Z1502⟩,⟨Z2435,Z6006,Z2435,Z2435⟩,⟨(R u64 Z3265 64),(R Z6861 u104 104),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z811,Z4556,Z811,Z811⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5221,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2677 116),(R (R (R Z6192 u10 10) u74 74) u94 94),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3489,Z6996,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R (R (R Z7042 u10 10) u74 74) u94 94),(R u65 Z21 65)⟩,⟨(R u1 Z833 1),(R Z4636 u56 56),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1819,Z5300,Z1819,Z1819⟩,⟨(R u116 Z2698 116),Z6238,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3787,(R (R Z7200 u10 10) u74 74),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1108 24),(R Z4826 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2181,Z5493,Z2181,Z2181⟩,⟨(R u57 Z2918 57),Z6560,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4048 u8 8),Z7385,(R Z590 u44 44)⟩,⟨(R u91 Z1380 91),Z4989,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),(R Z5785 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3138 121),(R (R Z6762 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z749,Z4360,(R Z7694 u94 94),Z749⟩,⟨Z1522,(R Z5123 u56 56),Z1522,Z1522⟩,⟨(R u121 Z2516 121),Z6061,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3331,(R (R Z6903 u10 10) u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7073 u99 99),(R u1 Z45 1)⟩,⟨Z908,(R Z4696 u56 56),Z908,Z908⟩,⟨(R u101 Z1894 101),Z5360,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6312,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3825,(R (R (R Z7248 u10 10) u74 74) u99 99),(R (R Z323 u8 8) u39 39)⟩,⟨(R u24 Z1156 24),(R (R Z4864 u8 8) u56 56),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u108 Z2259 108),Z5592,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2941 121),(R Z6608 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z643,Z4140,(R Z7445 u104 104),Z643⟩,⟨(R u27 Z1397 27),Z5041,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2379,(R Z5869 u56 56),Z2379,Z2379⟩,⟨Z3175,Z6791,Z3175,Z3175⟩⟩,⟨⟨Z768,Z4432,Z7757,Z768⟩,⟨(R u91 Z1584 91),Z5163,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2570 116),Z6094,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3380,Z6927,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z113,Z3691,(R Z7128 u99 99),Z113⟩,⟨(R u27 Z954 27),(R Z4753 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z2000 101),(R Z5414 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2799,(R Z6368 u99 99),Z2799,Z2799⟩⟩,⟨⟨Z390,Z3868,(R (R Z7280 u10 10) u74 74),Z390⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z4896 u8 8),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u108 Z2275 108),(R Z5659 u56 56),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2973 121),Z6716,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z679,Z4220,Z7477,Z679⟩,⟨(R u91 Z1429 91),Z5074,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,Z5975,Z2415,Z2415⟩,⟨Z3225,Z6842,Z3225,Z3225⟩⟩,⟨⟨(R Z798 u8 8),Z4508,(R Z7810 u104 104),(R Z798 u8 8)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5193,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨Z2594,Z6158,Z2594,Z2594⟩,⟨Z3446,Z6953,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z176,Z3743,(R (R (R Z7177 u10 10) u74 74) u94 94),Z176⟩,⟨(R u116 Z1025 116),(R Z4789 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u121 Z2109 121),Z5457,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2839,(R (R Z6499 u94 94) u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z531 27),(R Z3992 u8 8),(R Z7343 u94 94),(R u27 Z531 27)⟩,⟨(R Z1330 u10 10),Z4930,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2316 101),Z5714,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6739 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4288,(R Z7533 u99 99),(R Z721 u94 94)⟩,⟨Z1506,Z5096,Z1506,Z1506⟩,⟨(R u64 Z2443 64),Z6018,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u64 Z3271 64),Z6875,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z815,Z4572,Z815,Z815⟩,⟨(R Z1733 u38 38),Z5240,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2682 116),(R (R (R Z6198 u10 10) u74 74) u99 99),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3508,(R Z7003 u99 99),Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R Z7011 u104 104),(R u1 Z4 1)⟩,⟨Z820,Z4588,Z820,Z820⟩,⟨Z1755,Z5252,Z1755,Z1755⟩,⟨(R u116 Z2687 116),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z186,Z3754,(R (R Z7183 u10 10) u74 74),Z186⟩,⟨(R u85 Z1070 85),(R Z4800 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2138 u44 44),Z5467,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2853,(R Z6533 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z554 91),(R Z4009 u8 8),Z7356,(R u91 Z554 91)⟩,⟨(R (R Z1358 u74 74) u94 94),Z4947,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2330,Z5736,Z2330,Z2330⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6746,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z728,Z4308,(R Z7541 u104 104),Z728⟩,⟨Z1511,Z5110,Z1511,Z1511⟩,⟨(R u64 Z2451 64),(R (R Z6034 u10 10) u74 74),(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨(R u64 Z3283 64),Z6887,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R (R Z7048 u10 10) u74 74),(R u65 Z27 65)⟩,⟨(R u65 Z866 65),Z4656,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5320,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u37 Z2708 37),(R Z6262 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z287,Z3805,(R (R Z7209 u10 10) u74 74),Z287⟩,⟨Z1113,(R Z4838 u8 8),Z1113,Z1113⟩,⟨(R u108 Z2197 108),Z5526,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2929 57),(R Z6577 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z608,Z4080,(R Z7402 u99 99),Z608⟩,⟨(R u91 Z1385 91),Z4999,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,(R Z5834 u56 56),Z2365,Z2365⟩,⟨Z3155,(R Z6771 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z754,Z4384,(R Z7725 u94 94),Z754⟩,⟨(R u27 Z1554 27),Z5135,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2551,(R Z6067 u99 99),Z2551,Z2551⟩,⟨Z3343,(R (R Z6911 u10 10) u74 74),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7084 u94 94),(R u65 Z68 65)⟩,⟨Z925,(R Z4712 u56 56),Z925,Z925⟩,⟨(R u101 Z1901 101),Z5372,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6332,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z335,Z3839,(R (R Z7255 u10 10) u74 74),Z335⟩,⟨(R u85 Z1187 85),(R (R Z4879 u8 8) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2264 108),Z5598,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2946,(R Z6622 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z656,Z4160,(R (R Z7453 u99 99) u104 104),Z656⟩,⟨(R u27 Z1402 27),(R Z5053 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,Z5954,Z2389,Z2389⟩,⟨(R Z3205 u128 128),Z6800,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z774,(R Z4456 u56 56),(R (R Z7774 u99 99) u104 104),Z774⟩,⟨(R u91 Z1592 91),Z5177,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2578 116),Z6110,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3388,Z6936,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,Z7135,(R u65 Z126 65)⟩,⟨Z985,(R Z4766 u8 8),Z985,Z985⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z5431,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2804,Z6377,Z2804,Z2804⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3882,(R Z7296 u94 94),(R (R Z405 u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4905,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z5690,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),(R Z6723 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z687,(R Z4240 u56 56),(R Z7516 u94 94),Z687⟩,⟨Z1470,Z5083,Z1470,Z1470⟩,⟨Z2427,Z5989,Z2427,Z2427⟩,⟨Z3253,(R Z6850 u99 99),Z3253,Z3253⟩⟩,⟨⟨Z804,Z4528,Z804,Z804⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5208,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R Z2618 u52 52),(R (R Z6174 u10 10) u74 74),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3467,(R (R Z6983 u94 94) u99 99),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3548,Z7024,(R u1 Z10 1)⟩,⟨Z824,Z4604,Z824,Z824⟩,⟨Z1762,Z5285,Z1762,Z1762⟩,⟨(R u116 Z2691 116),(R (R Z6212 u10 10) u74 74),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z191,Z3763,(R (R (R Z7191 u10 10) u74 74) u94 94),Z191⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4805 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z2145 108),Z5479,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2857,(R Z6538 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z565,(R Z4024 u8 8),(R Z7364 u99 99),Z565⟩,⟨(R u27 Z1367 27),Z4967,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2339,(R Z5749 u56 56),Z2339,Z2339⟩,⟨(R u57 Z3111 57),(R (R (R Z6753 u10 10) u74 74) u94 94),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z733,Z4328,Z7554,Z733⟩,⟨Z1515,Z5114,Z1515,Z1515⟩,⟨Z2465,Z6042,Z2465,Z2465⟩,⟨(R u64 (R Z3289 u56 56) 64),(R Z6893 u104 104),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3593,(R Z7057 u94 94),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z4668,Z894,Z894⟩,⟨(R u37 Z1883 37),Z5337,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2729 101),Z6293,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3814,(R (R (R Z7238 u10 10) u74 74) u94 94),(R Z294 u69 69)⟩,⟨(R u85 Z1128 85),(R Z4852 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2251 108),Z5572,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2933 121),(R Z6582 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4100,Z7408,(R Z612 u74 74)⟩,⟨(R u91 Z1390 91),Z5011,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,(R Z5849 u56 56),Z2371,Z2371⟩,⟨Z3167,(R Z6782 u94 94),Z3167,Z3167⟩⟩,⟨⟨Z759,Z4400,(R Z7739 u99 99),Z759⟩,⟨(R u27 Z1564 27),(R Z5144 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2561,(R Z6071 u104 104),Z2561,Z2561⟩,⟨Z3357,Z6917,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,Z7089,(R u1 Z90 1)⟩,⟨Z932,(R Z4720 u56 56),Z932,Z932⟩,⟨(R u101 Z1938 101),Z5401,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2781,(R Z6357 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R Z348 u69 69),Z3858,(R (R (R Z7262 u10 10) u74 74) u99 99),(R Z348 u69 69)⟩,⟨Z1193,(R (R Z4885 u8 8) u56 56),Z1193,Z1193⟩,⟨(R u108 Z2268 108),Z5606,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2950 57),Z6666,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4176 u56 56),(R Z7459 u99 99),(R Z668 u69 69)⟩,⟨(R u91 Z1422 91),Z5061,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2403 u39 39),(R (R Z5961 u10 10) u74 74),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R Z3209 u94 94),(R Z6829 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z783,Z4472,(R Z7788 u99 99),Z783⟩,⟨Z1606,Z5185,Z1606,Z1606⟩,⟨(R u116 Z2582 116),Z6130,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3408,Z6941,Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z161,Z3715,(R Z7146 u104 104),Z161⟩,⟨(R u24 Z1000 24),(R Z4776 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u57 Z2076 57),(R Z5439 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2827 u39 39) u56 56),Z6390,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3890,Z7304,(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4914,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2294 37),Z5699,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2982 121),Z6729,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z699,Z4256,(R Z7522 u99 99),Z699⟩,⟨(R u85 Z1493 85),Z5087,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2432,(R Z5998 u104 104),Z2432,Z2432⟩,⟨(R Z3260 u128 128),(R Z6857 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z808,Z4544,Z808,Z808⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5214,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2646 u99 99),(R (R Z6180 u10 10) u74 74),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3475,(R Z6992 u99 99),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R (R Z7037 u10 10) u74 74),(R u1 Z17 1)⟩,⟨Z828,Z4620,Z828,Z828⟩,⟨(R Z1788 u39 39),Z5295,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u116 Z2695 116),(R (R Z6224 u10 10) u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3783,(R (R Z7196 u10 10) u74 74),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,(R Z4811 u8 8),Z1095,Z1095⟩,⟨Z2160,(R Z5490 u56 56),Z2160,Z2160⟩,⟨(R u57 Z2915 57),Z6550,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z4036 u8 8) u56 56),(R Z7374 u104 104),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1377 27),Z4985,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,Z5772,Z2348,Z2348⟩,⟨(R u121 Z3132 121),(R (R Z6758 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z744,Z4344,Z7564,Z744⟩,⟨Z1519,Z5120,Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z6048,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3321,Z6899,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3603,Z7068,(R u1 Z39 1)⟩,⟨Z904,Z4684,Z904,Z904⟩,⟨(R u101 Z1890 101),Z5349,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2738 101),(R Z6306 u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3820,(R (R (R Z7243 u10 10) u74 74) u94 94),(R Z298 u69 69)⟩,⟨Z1148,(R Z4858 u8 8),Z1148,Z1148⟩,⟨(R u108 Z2255 108),Z5587,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2938 121),(R Z6594 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z634,Z4120,(R Z7438 u94 94),Z634⟩,⟨Z1394,(R Z5038 u56 56),Z1394,Z1394⟩,⟨Z2376,Z5854,Z2376,Z2376⟩,⟨(R u64 Z3172 64),Z6787,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z764,Z4416,(R Z7746 u104 104),Z764⟩,⟨(R u27 Z1571 27),Z5150,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2565 u52 52),Z6082,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3375,(R Z6923 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R Z7118 u94 94),(R u1 Z100 1)⟩,⟨Z936,(R Z4737 u8 8),Z936,Z936⟩,⟨(R Z1957 u104 104),Z5409,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2795,Z6362,Z2795,Z2795⟩⟩,⟨⟨Z380,Z3863,(R (R (R Z7269 u10 10) u74 74) u104 104),Z380⟩,⟨(R u24 Z1203 24),(R Z4892 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 Z2272 108),Z5650,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2954 57),Z6713,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z673,Z4192,(R Z7466 u104 104),Z673⟩,⟨(R u91 Z1426 91),Z5068,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,Z5970,Z2411,Z2411⟩,⟨(R u64 Z3219 64),(R Z6837 u94 94),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z790,Z4492,(R Z7805 u104 104),Z790⟩,⟨(R u24 Z1620 24),Z5190,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2586,(R Z6138 u104 104),Z2586,Z2586⟩,⟨Z3439,Z6949,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z172,Z3721,Z7170,Z172⟩,⟨(R Z1013 u52 52),(R Z4786 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u121 Z2096 121),Z5452,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2834,(R Z6496 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u27 Z522 27),(R Z3984 u8 8),(R Z7312 u104 104),(R u27 Z522 27)⟩,⟨Z1318,Z4918,Z1318,Z1318⟩,⟨(R u101 Z2310 101),Z5709,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6734,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4276,Z7528,(R (R Z718 u74 74) u94 94)⟩,⟨Z1503,Z5092,Z1503,Z1503⟩,⟨Z2437,Z6008,Z2437,Z2437⟩,⟨(R u64 Z3267 64),Z6869,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z812,Z4560,Z812,Z812⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5228,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2678 116),(R (R Z6194 u10 10) u74 74),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3491,Z6998,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R (R Z7043 u10 10) u74 74),(R u65 Z22 65)⟩,⟨(R u1 Z840 1),Z4640,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1822,Z5304,Z1822,Z1822⟩,⟨(R u116 Z2699 116),(R Z6251 u94 94),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3789,(R (R (R Z7204 u10 10) u74 74) u94 94),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1109 24),(R Z4827 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2188,(R Z5503 u56 56),Z2188,Z2188⟩,⟨(R u57 Z2923 57),Z6562,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4052,Z7389,(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1381 91),Z4994,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z5788,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3142 121),Z6765,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z750,Z4364,(R Z7695 u94 94),Z750⟩,⟨Z1524,Z5124,Z1524,Z1524⟩,⟨Z2537,Z6062,Z2537,Z2537⟩,⟨Z3337,(R (R (R Z6906 u10 10) u74 74) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7076,(R u65 Z62 65)⟩,⟨Z909,Z4700,Z909,Z909⟩,⟨(R u101 Z1895 101),Z5363,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6314 u99 99),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3830,(R (R (R Z7249 u10 10) u74 74) u104 104),(R (R Z324 u8 8) u39 39)⟩,⟨(R u24 Z1157 24),(R Z4865 u8 8),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u108 Z2260 108),Z5593,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2942 121),(R Z6610 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z644,Z4144,Z7447,Z644⟩,⟨(R u27 Z1398 27),Z5042,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2380,(R Z5870 u56 56),Z2380,Z2380⟩,⟨Z3178,(R Z6795 u94 94),Z3178,Z3178⟩⟩,⟨⟨Z770,Z4436,Z7761,Z770⟩,⟨(R u91 Z1585 91),Z5173,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2571 116),Z6096,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3382,Z6929,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3692,(R Z7129 u104 104),(R u65 Z115 65)⟩,⟨(R u91 Z967 91),(R Z4754 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2009 u99 99) u104 104),Z5415,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2800,(R Z6369 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R Z401 u104 104),Z3875,(R (R Z7281 u10 10) u74 74),(R Z401 u104 104)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z4898 u8 8) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2276,Z5661,Z2276,Z2276⟩,⟨(R u121 Z2974 121),Z6717,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z680,Z4224,Z7480,Z680⟩,⟨(R u91 Z1430 91),Z5075,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2416,Z5976,Z2416,Z2416⟩,⟨Z3231,Z6843,Z3231,Z3231⟩⟩,⟨⟨(R Z799 u8 8),Z4512,(R Z7815 u104 104),(R Z799 u8 8)⟩,⟨(R u64 (R u24 Z1626 24) 64),Z5195,(R u64 (R u24 Z1626 24) 64),(R u64 (R u24 Z1626 24) 64)⟩,⟨Z2606,(R (R Z6169 u10 10) u74 74),Z2606,Z2606⟩,⟨Z3456,Z6954,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z179,Z3746,(R (R Z7178 u10 10) u74 74),Z179⟩,⟨(R u116 Z1030 116),(R Z4792 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2112,(R Z5460 u56 56),Z2112,Z2112⟩,⟨Z2840,(R Z6510 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z544 91),(R Z3996 u8 8),(R Z7347 u94 94),(R u91 Z544 91)⟩,⟨(R Z1331 u10 10),Z4935,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2317 101),Z5715,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6740 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4292,(R Z7534 u99 99),(R (R Z722 u74 74) u94 94)⟩,⟨Z1507,(R Z5098 u56 56),Z1507,Z1507⟩,⟨Z2444,Z6022,Z2444,Z2444⟩,⟨(R u64 Z3274 64),Z6876,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z816,(R Z4573 u56 56),Z816,Z816⟩,⟨(R Z1734 u38 38),Z5241,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2683 116),(R (R (R Z6199 u10 10) u74 74) u99 99),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3510,(R Z7004 u99 99),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R Z7013 u104 104),(R u1 Z5 1)⟩,⟨Z821,Z4592,Z821,Z821⟩,⟨Z1759,Z5253,Z1759,Z1759⟩,⟨(R u116 Z2688 116),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z188,Z3756,(R (R Z7185 u10 10) u74 74),Z188⟩,⟨(R u85 Z1072 85),(R Z4802 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5469 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2854,(R Z6534 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z557 91),(R Z4012 u8 8),Z7359,(R u91 Z557 91)⟩,⟨(R u27 Z1362 27),Z4949,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2332,Z5737,Z2332,Z2332⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z6748 u10 10) u74 74),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z729,Z4312,(R Z7543 u104 104),Z729⟩,⟨Z1512,(R Z5111 u56 56),Z1512,Z1512⟩,⟨(R u64 Z2455 64),(R (R Z6036 u10 10) u74 74),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z6890 u94 94),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R (R Z7050 u10 10) u74 74),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4657 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u108 Z1859 108),Z5327,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2712 37),Z6270,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z288,Z3810,(R (R Z7210 u10 10) u74 74),Z288⟩,⟨Z1114,(R (R Z4845 u8 8) u56 56),Z1114,Z1114⟩,⟨(R u108 Z2203 108),Z5529,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2930 121),(R Z6578 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4084,(R Z7403 u104 104),(R u108 Z609 108)⟩,⟨(R u91 Z1387 91),Z5000,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z5844,Z2367,Z2367⟩,⟨Z3158,Z6774,Z3158,Z3158⟩⟩,⟨⟨Z755,Z4388,(R (R Z7733 u99 99) u104 104),Z755⟩,⟨(R u27 Z1558 27),Z5138,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2558,(R Z6068 u99 99),Z2558,Z2558⟩,⟨Z3351,(R (R Z6912 u10 10) u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,Z7085,(R u65 Z71 65)⟩,⟨Z927,(R Z4713 u56 56),Z927,Z927⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5398,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6338,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z336,Z3840,(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),Z336⟩,⟨(R u85 Z1188 85),(R Z4882 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2265 108),Z5601,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2947 57),(R Z6624 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,Z4164,(R Z7455 u99 99),Z660⟩,⟨(R u27 Z1403 27),Z5056,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,Z5955,Z2392,Z2392⟩,⟨(R (R Z3206 u94 94) u128 128),Z6801,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z775,Z4460,(R Z7782 u99 99),Z775⟩,⟨(R u91 Z1596 91),Z5178,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2579 116),Z6112,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3390,(R Z6937 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3708,(R Z7139 u99 99),(R Z139 u99 99)⟩,⟨Z989,(R Z4767 u8 8),Z989,Z989⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5432,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2805,Z6379,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z417 1),Z3883,Z7297,(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4908,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2287 37),Z5691,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2979 121),Z6725,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z691,Z4244,(R Z7517 u94 94),Z691⟩,⟨(R Z1473 u21 21),(R Z5084 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2429,Z5990,Z2429,Z2429⟩,⟨Z3257,(R Z6851 u99 99),Z3257,Z3257⟩⟩,⟨⟨Z805,Z4532,Z805,Z805⟩,⟨(R (R Z1657 u88 88) u128 128),Z5209,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2619 u52 52),(R (R Z6177 u10 10) u74 74),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3469,(R Z6986 u94 94),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,Z7025,(R u1 Z11 1)⟩,⟨Z825,(R Z4608 u56 56),Z825,Z825⟩,⟨Z1763,Z5292,Z1763,Z1763⟩,⟨(R u116 Z2692 116),(R (R Z6221 u10 10) u74 74),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z192,Z3775,(R (R Z7192 u10 10) u74 74),Z192⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4806 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2154 108),Z5481,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2858,(R Z6540 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z570,(R Z4028 u8 8),(R Z7365 u99 99),Z570⟩,⟨(R u27 Z1368 27),Z4979,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2341,Z5750,Z2341,Z2341⟩,⟨(R u57 Z3112 57),(R (R Z6754 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z735,Z4332,Z7555,Z735⟩,⟨Z1516,Z5115,Z1516,Z1516⟩,⟨(R u108 Z2468 108),Z6043,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u64 (R Z3290 u56 56) 64),Z6895,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7058,Z35⟩,⟨Z896,Z4672,Z896,Z896⟩,⟨(R u37 Z1885 37),Z5340,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),Z6294,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3816,(R (R (R (R Z7239 u10 10) u74 74) u94 94) u99 99),(R Z295 u69 69)⟩,⟨(R u85 Z1131 85),(R Z4853 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2252 108),Z5578,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2934 121),(R Z6584 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z618,(R Z4108 u56 56),Z7409,Z618⟩,⟨(R u91 Z1391 91),Z5021,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2372,Z5850,Z2372,Z2372⟩,⟨(R u64 Z3169 64),Z6783,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z760,Z4404,(R Z7742 u104 104),Z760⟩,⟨(R u27 Z1565 27),Z5145,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2562 u52 52),(R Z6072 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3359,Z6918,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,Z7090,(R u1 Z91 1)⟩,⟨Z933,Z4724,Z933,Z933⟩,⟨(R u101 Z1939 101),Z5402,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2790,(R Z6358 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R Z349 u69 69),Z3859,(R (R (R Z7263 u10 10) u74 74) u99 99),(R Z349 u69 69)⟩,⟨Z1194,(R Z4886 u8 8),Z1194,Z1194⟩,⟨(R u108 Z2269 108),(R Z5634 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2951 57),Z6668,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4180,(R Z7462 u104 104),(R Z669 u69 69)⟩,⟨(R u91 Z1423 91),Z5062,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2404 u39 39),(R (R Z5962 u10 10) u74 74),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z6830 u94 94) u99 99),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z784,Z4476,(R Z7789 u99 99),Z784⟩,⟨(R u64 (R u24 Z1615 24) 64),(R Z5187 u56 56),(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨(R u116 Z2583 116),Z6132,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3432,Z6943,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3716,Z7158,(R Z162 u8 8)⟩,⟨(R u24 Z1001 24),(R Z4777 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u57 Z2080 57),Z5441,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R (R Z2829 u39 39) u56 56),Z6394,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R Z455 u74 74),Z3891,(R Z7309 u94 94),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4915,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2296 37),Z5700,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2998,(R (R Z6731 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z701,Z4264,(R Z7523 u104 104),Z701⟩,⟨(R Z1496 u94 94),Z5089,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2433,(R Z6000 u104 104),Z2433,Z2433⟩,⟨(R Z3262 u128 128),(R Z6858 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z809,Z4548,Z809,Z809⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5215,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2674 116),(R (R (R Z6189 u10 10) u74 74) u94 94),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3477,(R Z6993 u104 104),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R (R Z7038 u10 10) u74 74),(R u1 Z18 1)⟩,⟨Z829,Z4624,Z829,Z829⟩,⟨(R Z1791 u39 39),Z5296,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2696 116),(R (R Z6228 u10 10) u74 74),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3784,(R (R Z7197 u10 10) u74 74),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1106 24),(R Z4812 u8 8),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z2168 u74 74),Z5491,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2916 57),Z6552,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4040 u8 8),(R Z7375 u104 104),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),Z4986,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),Z5773,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z6759 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z745,Z4348,(R (R Z7688 u94 94) u99 99),Z745⟩,⟨Z1520,Z5121,Z1520,Z1520⟩,⟨(R u57 Z2493 57),(R Z6058 u94 94),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3322,(R (R Z6901 u10 10) u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7071 u94 94),(R u1 Z41 1)⟩,⟨Z905,Z4688,Z905,Z905⟩,⟨(R u101 Z1891 101),Z5352,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),(R Z6308 u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z300,Z3823,(R (R (R Z7245 u10 10) u74 74) u94 94),Z300⟩,⟨(R u24 Z1154 24),(R Z4859 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u108 Z2256 108),Z5588,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2939 121),(R Z6596 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z640,Z4124,(R Z7442 u94 94),Z640⟩,⟨(R u27 Z1395 27),Z5039,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2377,(R Z5865 u56 56),Z2377,Z2377⟩,⟨(R u64 Z3173 64),Z6788,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z765,Z4424,Z7754,Z765⟩,⟨(R u27 Z1572 27),(R Z5153 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2567 u52 52),Z6084,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3376,(R Z6924 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R (R Z7119 u94 94) u99 99),(R u1 Z101 1)⟩,⟨(R u27 Z941 27),(R Z4749 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1998 101),(R Z5412 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2796,Z6364,Z2796,Z2796⟩⟩,⟨⟨Z381,Z3864,(R (R (R Z7270 u10 10) u74 74) u104 104),Z381⟩,⟨(R u24 Z1206 24),(R Z4893 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2273 108),Z5656,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2955 57),(R (R Z6714 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z674,Z4204,Z7474,Z674⟩,⟨(R u91 Z1427 91),Z5070,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2412,Z5972,Z2412,Z2412⟩,⟨(R u64 Z3220 64),(R Z6839 u99 99),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z793,(R Z4500 u56 56),(R Z7806 u104 104),Z793⟩,⟨(R u64 (R u24 Z1621 24) 64),Z5191,(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨Z2587,Z6146,Z2587,Z2587⟩,⟨Z3441,(R Z6950 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z173,Z3722,(R (R Z7173 u10 10) u74 74),Z173⟩,⟨Z1018,(R Z4787 u8 8),Z1018,Z1018⟩,⟨(R u121 Z2100 121),Z5454,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2836,(R (R Z6497 u94 94) u99 99),Z2836,Z2836⟩⟩,⟨⟨(R u27 Z524 27),(R Z3988 u8 8),Z7314,(R u27 Z524 27)⟩,⟨Z1322,Z4919,Z1322,Z1322⟩,⟨(R u101 Z2311 101),Z5710,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6737 u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4280,Z7529,(R Z719 u74 74)⟩,⟨Z1504,Z5093,Z1504,Z1504⟩,⟨(R u64 Z2438 64),Z6010,(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨(R u64 Z3268 64),Z6871,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z813,Z4564,Z813,Z813⟩,⟨Z1712,Z5232,Z1712,Z1712⟩,⟨(R u116 Z2679 116),(R (R Z6196 u10 10) u74 74),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3495,Z6999,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R (R (R Z7044 u10 10) u74 74) u99 99),(R u65 Z23 65)⟩,⟨(R Z852 u21 21),Z4644,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1825,Z5305,Z1825,Z1825⟩,⟨Z2700,(R Z6252 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3791,(R (R Z7205 u10 10) u74 74),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1110 24),(R Z4828 u8 8),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R Z2193 u44 44),(R Z5504 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2924 57),Z6564,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z596,Z4064,Z7395,Z596⟩,⟨(R u91 Z1382 91),Z4995,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),(R Z5798 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3143 121),(R Z6768 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z751,Z4368,(R (R Z7699 u94 94) u99 99),Z751⟩,⟨Z1525,Z5127,Z1525,Z1525⟩,⟨Z2541,Z6064,Z2541,Z2541⟩,⟨Z3339,(R (R Z6907 u10 10) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7077,(R u65 Z64 65)⟩,⟨Z913,Z4704,Z913,Z913⟩,⟨(R u101 Z1896 101),Z5366,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,(R Z6318 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z331,Z3833,(R (R Z7251 u10 10) u74 74),Z331⟩,⟨(R u24 Z1158 24),(R Z4866 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2261 108),(R Z5594 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2943 121),(R Z6612 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z645,Z4148,Z7448,Z645⟩,⟨(R u27 Z1399 27),Z5048,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2381,(R Z5871 u56 56),Z2381,Z2381⟩,⟨Z3183,Z6796,Z3183,Z3183⟩⟩,⟨⟨Z771,Z4444,(R (R Z7770 u99 99) u104 104),Z771⟩,⟨(R u91 Z1586 91),(R Z5174 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2573,(R (R Z6101 u10 10) u74 74),Z2573,Z2573⟩,⟨Z3384,Z6930,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3694,Z7131,(R u65 Z116 65)⟩,⟨(R u91 Z973 91),(R Z4757 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z5416,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨Z2801,(R Z6370 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3879,(R (R Z7284 u10 10) u74 74),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z4899 u8 8) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u37 Z2278 37),Z5669,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2975 121),(R Z6720 u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z681,Z4228,Z7486,Z681⟩,⟨Z1446,Z5077,Z1446,Z1446⟩,⟨Z2418,(R Z5985 u94 94),Z2418,Z2418⟩,⟨Z3237,Z6845,Z3237,Z3237⟩⟩,⟨⟨(R Z801 u8 8),Z4516,Z7834,(R Z801 u8 8)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5196,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2613,(R (R Z6170 u10 10) u74 74),Z2613,Z2613⟩,⟨Z3462,Z6956,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z180,Z3747,(R (R (R Z7179 u10 10) u74 74) u99 99),Z180⟩,⟨(R u116 Z1031 116),(R (R Z4795 u8 8) u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2117,Z5462,Z2117,Z2117⟩,⟨Z2841,(R Z6513 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z546 91),(R Z4000 u8 8),(R Z7351 u94 94),(R u91 Z546 91)⟩,⟨(R (R Z1354 u74 74) u94 94),Z4939,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R u101 Z2320 101),Z5716,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6742,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4296,(R Z7536 u99 99),(R (R Z723 u74 74) u94 94)⟩,⟨Z1508,Z5100,Z1508,Z1508⟩,⟨(R u64 Z2445 64),Z6024,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨(R u64 Z3276 64),Z6881,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z817,(R Z4576 u56 56),Z817,Z817⟩,⟨(R Z1735 u38 38),Z5242,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2684 116),(R (R (R Z6200 u10 10) u74 74) u99 99),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3512,(R Z7006 u99 99),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R Z7014 u104 104),(R u1 Z6 1)⟩,⟨Z822,Z4596,Z822,Z822⟩,⟨Z1760,Z5255,Z1760,Z1760⟩,⟨(R u116 Z2689 116),(R (R Z6209 u10 10) u74 74),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z189,Z3757,(R (R Z7186 u10 10) u74 74),Z189⟩,⟨(R u85 Z1073 85),(R Z4803 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5470,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2855,(R Z6535 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z558 91),(R Z4016 u8 8),Z7360,(R u91 Z558 91)⟩,⟨(R u27 Z1364 27),Z4955,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2335,(R Z5747 u56 56),Z2335,Z2335⟩,⟨Z3105,(R (R Z6749 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z731,Z4320,(R Z7544 u104 104),Z731⟩,⟨Z1513,Z5112,Z1513,Z1513⟩,⟨(R Z2457 u44 44),Z6038,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u64 (R Z3286 u56 56) 64),Z6891,(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7051 u10 10) u74 74),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4660 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u116 Z1860 116),Z5328,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2714 37),Z6272,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z289,Z3811,(R (R Z7212 u10 10) u74 74),Z289⟩,⟨Z1115,(R Z4847 u8 8),Z1115,Z1115⟩,⟨(R Z2222 u99 99),(R Z5538 u56 56),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2931 121),(R Z6579 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4088,Z7405,(R u108 Z610 108)⟩,⟨(R u91 Z1388 91),Z5005,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,(R Z5847 u56 56),Z2368,Z2368⟩,⟨(R u64 Z3160 64),Z6776,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z757,Z4392,(R Z7735 u99 99),Z757⟩,⟨(R u27 Z1559 27),Z5140,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2559,(R Z6069 u104 104),Z2559,Z2559⟩,⟨Z3352,(R (R Z6914 u10 10) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7086 u99 99),Z88⟩,⟨Z930,(R Z4715 u56 56),Z930,Z930⟩,⟨(R u101 Z1936 101),(R Z5399 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2778 u38 38),Z6342,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z346,Z3841,(R (R (R Z7259 u10 10) u74 74) u99 99),Z346⟩,⟨(R u85 Z1189 85),(R Z4883 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2266 108),Z5602,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2948 57),Z6654,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4168,(R Z7456 u99 99),(R Z665 u69 69)⟩,⟨(R u27 Z1404 27),Z5057,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,Z5956,Z2398,Z2398⟩,⟨(R (R Z3207 u94 94) u128 128),Z6803,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z777,Z4464,(R Z7784 u99 99),Z777⟩,⟨(R u91 Z1597 91),Z5180,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2580 116),Z6114,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3401,(R Z6938 u104 104),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z141,Z3712,(R Z7140 u99 99),Z141⟩,⟨(R u24 Z990 24),(R Z4770 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u57 Z2067 57),Z5433,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,Z6380,Z2806,Z2806⟩⟩,⟨⟨(R Z429 u10 10),Z3884,(R Z7299 u104 104),(R Z429 u10 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4910,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),Z5693,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2980 121),Z6726,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4248,(R Z7519 u94 94),(R Z694 u10 10)⟩,⟨(R u85 Z1487 85),Z5085,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2430,(R Z5993 u99 99),Z2430,Z2430⟩,⟨(R Z3258 u128 128),(R Z6853 u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z806,Z4536,Z806,Z806⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z5211,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2621 116),(R (R Z6178 u10 10) u74 74),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3470,(R Z6989 u94 94),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3551,Z7028,(R u1 Z13 1)⟩,⟨Z826,Z4612,Z826,Z826⟩,⟨Z1773,Z5293,Z1773,Z1773⟩,⟨(R u116 Z2693 116),(R (R Z6222 u10 10) u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z193,Z3776,(R (R (R Z7193 u10 10) u74 74) u99 99),Z193⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4807 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2155 108),Z5487,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u116 Z2886 116),Z6546,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z582,(R Z4032 u8 8),(R Z7371 u104 104),Z582⟩,⟨(R u27 Z1369 27),Z4983,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2342,Z5751,Z2342,Z2342⟩,⟨(R u57 Z3116 57),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z739,Z4336,Z7558,Z739⟩,⟨Z1517,Z5116,Z1517,Z1517⟩,⟨(R u108 Z2474 108),Z6044,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3599,(R Z7059 u99 99),(R u1 Z36 1)⟩,⟨Z898,Z4676,Z898,Z898⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z5341,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u101 Z2734 101),Z6296,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3817,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),(R Z296 u69 69)⟩,⟨Z1140,(R (R Z4855 u8 8) u56 56),Z1140,Z1140⟩,⟨(R u108 Z2253 108),Z5579,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2935 121),(R Z6590 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z621,Z4112,(R Z7434 u94 94),Z621⟩,⟨(R u91 Z1392 91),Z5029,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2373,Z5851,Z2373,Z2373⟩,⟨(R u64 Z3170 64),(R Z6784 u99 99),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z761,(R Z4408 u56 56),(R Z7743 u104 104),Z761⟩,⟨(R u27 Z1566 27),Z5146,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2563 u52 52),Z6078,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3372,(R Z6921 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,Z7092,(R u1 Z92 1)⟩,⟨Z934,Z4728,Z934,Z934⟩,⟨(R u101 Z1940 101),Z5403,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2792,(R Z6359 u94 94),Z2792,Z2792⟩⟩,⟨⟨(R Z350 u69 69),Z3861,(R (R (R Z7266 u10 10) u74 74) u104 104),(R Z350 u69 69)⟩,⟨(R Z1199 u88 88),(R Z4888 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2270 108),Z5636,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2952 57),Z6702,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4184,(R Z7463 u104 104),(R Z670 u69 69)⟩,⟨(R u91 Z1424 91),Z5066,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2406 u39 39),(R (R Z5963 u10 10) u74 74),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3211,(R Z6833 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z787,Z4480,(R Z7794 u99 99),Z787⟩,⟨(R u64 Z1616 64),(R Z5188 u56 56),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2584,(R Z6134 u99 99),Z2584,Z2584⟩,⟨Z3433,Z6944,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3718,Z7160,(R Z163 u8 8)⟩,⟨Z1003,(R Z4783 u8 8),Z1003,Z1003⟩,⟨Z2086,Z5443,Z2086,Z2086⟩,⟨(R (R Z2830 u39 39) u56 56),(R Z6494 u94 94),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z512,(R Z3976 u8 8),Z7310,Z512⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4916,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),Z5705,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6732,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z706,Z4268,Z7525,Z706⟩,⟨Z1501,Z5090,Z1501,Z1501⟩,⟨Z2434,Z6005,Z2434,Z2434⟩,⟨Z3263,(R Z6860 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z810,Z4552,Z810,Z810⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5218 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2675 116),(R (R (R Z6190 u10 10) u74 74) u94 94),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3483,Z6995,Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R (R Z7039 u10 10) u74 74),(R u65 Z19 65)⟩,⟨Z830,Z4628,Z830,Z830⟩,⟨Z1818,Z5298,Z1818,Z1818⟩,⟨(R u116 Z2697 116),Z6237,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z247,Z3786,(R (R Z7199 u10 10) u74 74),Z247⟩,⟨(R u24 Z1107 24),(R Z4815 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2170,Z5492,Z2170,Z2170⟩,⟨(R u57 Z2917 57),Z6558,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4044 u8 8),Z7383,(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),Z4988,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),(R Z5784 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z6761 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z747,(R Z4356 u56 56),(R Z7691 u94 94),Z747⟩,⟨Z1521,Z5122,Z1521,Z1521⟩,⟨(R u57 Z2499 57),(R Z6060 u94 94),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3327,(R (R Z6902 u10 10) u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7072,(R u1 Z42 1)⟩,⟨Z906,Z4692,Z906,Z906⟩,⟨(R u101 Z1892 101),Z5358,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6310,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3824,(R (R (R Z7246 u10 10) u74 74) u94 94),(R (R Z322 u8 8) u39 39)⟩,⟨(R u24 Z1155 24),(R Z4861 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 Z2257 108),Z5591,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2940 121),(R Z6606 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z642,Z4128,(R Z7444 u99 99),Z642⟩,⟨(R u27 Z1396 27),Z5040,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2378,Z5866,Z2378,Z2378⟩,⟨(R u64 Z3174 64),Z6790,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z766,Z4428,Z7756,Z766⟩,⟨(R u91 Z1580 91),Z5155,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2568 116),Z6092,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3378,Z6926,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R Z7122 u94 94),(R u1 Z104 1)⟩,⟨(R u27 Z945 27),(R Z4752 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1999 101),(R Z5413 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2797,(R Z6366 u99 99),Z2797,Z2797⟩⟩,⟨⟨Z384,Z3866,(R (R Z7278 u10 10) u74 74),Z384⟩,⟨(R u24 Z1212 24),(R (R Z4894 u8 8) u56 56),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u108 Z2274 108),Z5657,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2956 57),Z6715,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z675,Z4212,Z7476,Z675⟩,⟨(R u91 Z1428 91),Z5071,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,Z5974,Z2414,Z2414⟩,⟨(R u64 Z3221 64),(R Z6840 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z796,Z4504,(R Z7809 u104 104),Z796⟩,⟨(R u64 Z1622 64),Z5192,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2592,Z6150,Z2592,Z2592⟩,⟨Z3443,(R Z6951 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z174,Z3724,(R (R Z7174 u10 10) u74 74),Z174⟩,⟨(R u116 Z1019 116),(R Z4788 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u121 Z2106 121),Z5455,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2837,(R (R Z6498 u94 94) u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u27 Z529 27),(R Z3991 u8 8),Z7315,(R u27 Z529 27)⟩,⟨Z1329,Z4922,Z1329,Z1329⟩,⟨(R u101 Z2313 101),(R Z5713 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6738,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4284,(R (R Z7531 u99 99) u104 104),(R (R Z720 u74 74) u94 94)⟩,⟨Z1505,Z5095,Z1505,Z1505⟩,⟨Z2439,Z6012,Z2439,Z2439⟩,⟨(R u64 Z3270 64),Z6872,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z814,Z4568,Z814,Z814⟩,⟨Z1726,Z5235,Z1726,Z1726⟩,⟨(R u116 Z2680 116),(R (R (R Z6197 u10 10) u74 74) u99 99),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3496,(R (R Z7001 u99 99) u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R (R Z7045 u10 10) u74 74) u104 104),(R u65 Z25 65)⟩,⟨(R u65 Z859 65),Z4648,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1831,Z5310,Z1831,Z1831⟩,⟨(R u37 Z2703 37),Z6254,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3792,(R (R (R Z7206 u10 10) u74 74) u99 99),(R Z272 u38 38)⟩,⟨(R u24 Z1111 24),(R (R Z4834 u8 8) u56 56),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2194 u44 44),(R Z5505 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2926 57),(R (R Z6570 u99 99) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4068,(R Z7400 u94 94),(R u108 Z598 108)⟩,⟨(R u91 Z1383 91),Z4996,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2358,(R Z5819 u56 56),Z2358,Z2358⟩,⟨(R u121 Z3144 121),Z6769,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z752,Z4376,(R (R Z7703 u94 94) u99 99),Z752⟩,⟨Z1526,Z5131,Z1526,Z1526⟩,⟨Z2547,(R Z6065 u99 99),Z2547,Z2547⟩,⟨Z3340,(R (R (R Z6908 u10 10) u74 74) u99 99),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7079,(R u65 Z65 65)⟩,⟨Z920,Z4708,Z920,Z920⟩,⟨(R u101 Z1898 101),(R Z5369 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,(R Z6320 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z332,Z3835,(R (R Z7252 u10 10) u74 74),Z332⟩,⟨(R Z1174 u21 21),(R Z4867 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2262 108),Z5595,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2944 121),(R Z6618 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z647,Z4152,Z7450,Z647⟩,⟨(R u27 Z1400 27),Z5049,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,Z5872,Z2382,Z2382⟩,⟨Z3192,(R Z6797 u99 99),Z3192,Z3192⟩⟩,⟨⟨Z772,Z4448,(R (R Z7771 u99 99) u104 104),Z772⟩,⟨(R u91 Z1590 91),Z5175,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,(R (R Z6102 u10 10) u74 74),Z2574,Z2574⟩,⟨Z3385,Z6932,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,Z7132,(R u65 Z117 65)⟩,⟨(R u91 Z979 91),(R Z4761 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z5417,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z2802,(R Z6371 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3880,(R (R Z7285 u10 10) u74 74),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R Z4900 u8 8) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u37 Z2281 37),Z5688,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2976 121),Z6721,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z685,Z4232,(R Z7512 u94 94),Z685⟩,⟨Z1447,Z5081,Z1447,Z1447⟩,⟨Z2420,(R Z5986 u94 94),Z2420,Z2420⟩,⟨Z3251,Z6846,Z3251,Z3251⟩⟩,⟨⟨(R Z802 u8 8),Z4520,Z7840,(R Z802 u8 8)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5203,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R Z2615 u52 52),(R (R Z6172 u10 10) u74 74),(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3463,Z6957,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z182,Z3749,(R (R (R Z7180 u10 10) u74 74) u104 104),Z182⟩,⟨(R u116 Z1035 116),(R Z4798 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2122,Z5463,Z2122,Z2122⟩,⟨Z2842,(R Z6522 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u91 Z548 91),(R Z4004 u8 8),(R Z7353 u99 99),(R u91 Z548 91)⟩,⟨(R (R Z1356 u74 74) u94 94),Z4940,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u101 Z2322 101),(R Z5734 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,Z6743,Z3052,Z3052⟩⟩,⟨⟨Z724,(R Z4300 u56 56),(R Z7537 u99 99),Z724⟩,⟨Z1509,Z5104,Z1509,Z1509⟩,⟨(R u64 Z2449 64),Z6030,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3277 64),(R (R Z6884 u10 10) u74 74),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z818,Z4580,Z818,Z818⟩,⟨Z1736,Z5244,Z1736,Z1736⟩,⟨(R u116 Z2685 116),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3514,(R Z7007 u99 99),Z3514,Z3514⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41655 ok41655)
