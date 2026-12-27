import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s26668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 19999309882) (lf 1135043454868357240) (lf 19999309882) (lf 19999309882)) (node (lf 1098999269653364884) (lf 9297996781644673400884) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114389) (lf 999876089398984716) (lf 16712114389) (lf 16712114389))) (node (node (lf 7379454317793297612932) (lf 13087637532) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1368215) (lf 1026907583170199580) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 1062947927477813256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224522429) (lf 120956211920916) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330428896601853558792) (lf 13087654060) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1135012671898730668) (lf 1135030259721961500) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 61029942616135) (lf 16577511494) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 8781587017975575740452) (lf 3318163) (lf 3318163))) (node (node (lf 123158188507288) (lf 1144021520219095098) (lf 123158188507288) (lf 123158188507288)) (node (lf 1794255) (lf 1035937876733116456) (lf 1794255) (lf 1794255)) (node (lf 15906480301) (lf 936823494653018120) (lf 15906480301) (lf 15906480301)) (node (lf 3391803) (lf 140750776959046) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 20401618984) (lf 1026904284635299864) (lf 20401618984) (lf 20401618984)) (node (lf 1108003719927611542) (lf 9298167921729048674362) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023639) (lf 8781587004781436207116) (lf 2023639) (lf 2023639))) (node (node (lf 14026907785) (lf 123158389325852) (lf 14026907785) (lf 14026907785)) (node (lf 12416622761) (lf 116559775957020) (lf 12416622761) (lf 12416622761)) (node (lf 9371950412022486253726) (lf 990868890009886732) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457101795695841518534718) (lf 8707601877799440515098) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 50031738724379) (lf 136350985707640) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 9297915704756752678942) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 16577691740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244303) (lf 8117459208518689669180) (lf 3244303) (lf 3244303))) (node (node (lf 125905424130211) (lf 116561655914580) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465223) (lf 864790096044884020) (lf 5436465223) (lf 5436465223)) (node (lf 16040960233) (lf 120955406614536) (lf 16040960233) (lf 16040960233)) (node (lf 3293509) (lf 140751448047696) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 9328680988) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337364) (lf 6862999526919656341528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070875) (lf 9298167925027583557696) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 9445777877827245113356) (lf 8523833403) (lf 8523833403))) (node (node (lf 46731190542357) (lf 837756401438113822) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393243) (lf 963869282075574300) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248821457) (lf 90164517298212) (lf 17248821457) (lf 17248821457)) (node (lf 70927023841345) (lf 8707800036183045177370) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 33537051025421) (lf 125356003647588) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 9297996769550045495326) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 1071978769118249054) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408159) (lf 990906273405468740) (lf 3408159) (lf 3408159))) (node (node (lf 2751782947) (lf 1035944475614822484) (lf 2751782947) (lf 2751782947)) (node (lf 1712209) (lf 1144031964640034902) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 81373255860236) (lf 958547) (lf 958547)) (node (lf 3359063) (lf 140752253354076) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134560903) (lf 109964250251288) (lf 10134560903) (lf 10134560903)) (node (lf 466967) (lf 8265105198911463276568) (lf 466967) (lf 466967)) (node (lf 139103322218701) (lf 9150621006130030886998) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889361469) (lf 103364025614356) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1237015) (lf 107214062026792) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 954868679756480540) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678058756990325784612) (lf 114361222430788) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304358969537) (lf 11006410788) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10671579287) (lf 1035935128759353396) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147913) (lf 810743601713020968) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 7305604282303086018568) (lf 16040960235) (lf 16040960235)) (node (lf 3260721) (lf 1071978764487606340) (lf 3260721) (lf 3260721))) (node (node (lf 3825541129) (lf 1135030260728823904) (lf 3825541129) (lf 3825541129)) (node (lf 14698586323) (lf 1116994973847191610) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 7674584201973245181964) (lf 1859763) (lf 1859763)) (lf 3391845)))) (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 130303739076749) (lf 1144052853146370172) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 1144024268595511348) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 108861046964236) (lf 16980549813) (lf 16980549813))) (node (node (lf 147336437276676) (lf 98965375057948) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515577) (lf 95668786233372) (lf 1515577) (lf 1515577)) (node (lf 123710025162911) (lf 76970377764876) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104127525053) (lf 130851816718356) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1261038683667218440) (lf 105564660129856) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362592287) (lf 1135032458745249820) (lf 4362592287) (lf 4362592287)) (node (lf 108203214755541699262988326) (lf 13959299123) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178761) (lf 127554355527716) (lf 3178761) (lf 3178761))) (node (node (lf 811043) (lf 963877535526600768) (lf 811043) (lf 811043)) (node (lf 1925315) (lf 9298167911833444024360) (lf 1925315) (lf 1925315)) (node (lf 13503584176538450182222) (lf 1044909887320522760) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3178813) (lf 8560289158177139441734) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 20401618984) (lf 783713206781853720) (lf 20401618984) (lf 20401618984)) (node (lf 6376104027) (lf 9150620990736868098106) (lf 6376104027) (lf 6376104027)) (node (lf 13872528070710259515448) (lf 127552744914956) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1812111379) (lf 126456924258332) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 98967723868188) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 1062947927746248716) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887615) (lf 8560136011600552755226) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10404369013426501148690) (lf 139649520590974) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362592317) (lf 963865988372807710) (lf 4362592317) (lf 4362592317)) (node (lf 57731273498665) (lf 15570231400) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277077) (lf 122058407919676) (lf 3277077) (lf 3277077))) (node (node (lf 95119098552453) (lf 126457260105830) (lf 95119098552453) (lf 95119098552453)) (node (lf 6375989319) (lf 109964049088576) (lf 6375989319) (lf 6375989319)) (node (lf 16040927441) (lf 140746616209416) (lf 16040927441) (lf 16040927441)) (node (lf 3162443) (lf 8560289163674697580624) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 711652313336627224) (lf 10000343173) (lf 10000343173)) (node (lf 103916265447573) (lf 8412526029114077249560) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 1144030867007455316) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 84672327663636) (lf 16980599003) (lf 16980599003))) (node (node (lf 83417800140907063963435012) (lf 954870333990141982) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126003273486450842) (lf 1116991671687872540) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504007331) (lf 11006271524) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590881) (lf 122056126218266) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 51129237020685) (lf 136352529498232) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 9298122870339612098590) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835670185) (lf 1071986465699643500) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227941) (lf 1071971067906097220) (lf 3227941) (lf 3227941))) (node (node (lf 11342766243) (lf 1144030866671910996) (lf 11342766243) (lf 11342766243)) (node (lf 184724396580942) (lf 1135030262943416416) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023669) (lf 6936669403027247153164) (lf 2023669) (lf 2023669)) (node (lf 3195229) (lf 140752387571806) (lf 3195229) (lf 3195229)))) (node (node (node (lf 13356032135) (lf 1035935126880305176) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123072213014) (lf 9150593950447406153752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135030266232520908) (lf 9298276029010826690656) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 114852565098911132447113276) (lf 9932668948) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080563207) (lf 109962438205480) (lf 2080563207) (lf 2080563207)) (node (lf 106115557187757) (lf 1135012667535654940) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497681061) (lf 1466436) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751841) (lf 1153011673150816292) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14966841503) (lf 864793392365174842) (lf 14966841503) (lf 14966841503)) (node (lf 127556839325832) (lf 1026916383827197992) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846282987) (lf 8707556831907562078216) (lf 16846282987) (lf 16846282987)) (node (lf 3391797) (lf 114362497499206) (lf 3391797) (lf 3391797))) (node (node (lf 128104447402149) (lf 1144037463741677664) (lf 128104447402149) (lf 128104447402149)) (node (lf 8043744303020015894674) (lf 139651399925886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 8560027917512914272268) (lf 8389599349) (lf 8389599349)) (lf 3408231)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 129753983254668) (lf 94568200765464) (lf 129753983254668) (lf 129753983254668)) (node (lf 12618104422856248672278) (lf 9298276004821570879540) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 8707754992490189996044) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 11610988677) (lf 105562444922908) (lf 11610988677) (lf 11610988677)) (node (lf 8120639541) (lf 1026913080728420380) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 891789696731340812) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513899808129212) (lf 8781641052375011262484) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268876937) (lf 116559776407636) (lf 10268876937) (lf 10268876937)) (node (lf 12953575611) (lf 1144050653250650140) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 990906273405468723) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178765) (lf 9445732855025110859812) (lf 3178765) (lf 3178765))) (node (node (lf 55528894308389) (lf 1026927930309902400) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478226382986) (lf 9298275998224501112872) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 17114718443) (lf 8560181037701221892104) (lf 17114718443) (lf 17114718443)) (node (lf 3440961) (lf 8781713137456840015942) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 417811) (lf 8412426949922274918424) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 1026930679088971840) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 8191345237617185357836) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 138551552344092) (lf 14161191059) (lf 14161191059)) (node (lf 9150449853405299277976) (lf 117659421818908) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1585337444088922192) (lf 135799618699284) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 140203773386943) (lf 10335322138) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 837756402512576650) (lf 107214867382330) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11806492703664705601592) (lf 8412526032412612132894) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108608659625) (lf 16577822828) (lf 128108608659625) (lf 128108608659625)) (node (lf 3490073) (lf 140750105870396) (lf 3490073) (lf 3490073))) (node (node (lf 125906229436549) (lf 138551888011388) (lf 125906229436549) (lf 125906229436549)) (node (lf 778319) (lf 1144019870012129344) (lf 778319) (lf 778319)) (node (lf 17248919761) (lf 8560289124092278980616) (lf 17248919761) (lf 17248919761)) (node (lf 3342667) (lf 8781695128555888640080) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 94568201674776) (lf 11074183301) (lf 11074183301)) (node (lf 134702859460757) (lf 8264979098121896673304) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725718556701) (lf 1144037464077221984) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816699) (lf 6936714443421567451156) (lf 17114816699) (lf 17114816699))) (node (node (lf 117110136316053) (lf 1026907585788018718) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738222026781) (lf 954865381221548060) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930430971973) (lf 1062947929356861476) (lf 59930430971973) (lf 59930430971973)) (node (lf 14167680482238421467200) (lf 140747824168986) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 10478164998020038606868) (lf 139651064381566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12027736546106338197510) (lf 9298167906335885885470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742819) (lf 76974940848136) (lf 7315742819) (lf 7315742819)) (node (lf 3522857) (lf 15570108484) (lf 3522857) (lf 3522857))) (node (node (lf 15503515811) (lf 1117010368419266646) (lf 15503515811) (lf 15503515811)) (node (lf 1712333) (lf 1144050656337707128) (lf 1712333) (lf 1712333)) (node (lf 2007219) (lf 84671790792716) (lf 2007219) (lf 2007219)) (node (lf 3318163) (lf 130857722298476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098481635332) (lf 1135014318682636312) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1515671) (lf 9150620972045170425880) (lf 1515671) (lf 1515671)) (node (lf 53332690034775) (lf 9298276032309361573990) (lf 53332690034775) (lf 53332690034775)) (node (lf 139105067180253) (lf 1071938082557165588) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429659287) (lf 1008913530189774888) (lf 14429659287) (lf 14429659287)) (node (lf 139100906021037) (lf 138551887888412) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081079461) (lf 122052099473459) (lf 134706081079461) (lf 134706081079461)) (node (lf 17249018081) (lf 8191246171619522560036) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100797081) (lf 963877535123947578) (lf 15100797081) (lf 15100797081)) (node (lf 876635) (lf 8486313014205142695976) (lf 876635) (lf 876635)) (node (lf 1639378441399517284) (lf 7674584199774221926408) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522869) (lf 8707800060372300988486) (lf 3522869) (lf 3522869))) (node (node (lf 128105521160329) (lf 1117018065000661092) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995510293) (lf 1117019163103002726) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566565) (lf 7305757406889440149516) (lf 8389566565) (lf 8389566565)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 130854635823270) (lf 864774695634042904) (lf 130854635823270) (lf 130854635823270)) (node (lf 118211661586583) (lf 1144024268998164538) (lf 118211661586583) (lf 118211661586583)) (node (lf 974935) (lf 8117504218126684389388) (lf 974935) (lf 974935))) (node (node (lf 148439304486918) (lf 116557561364508) (lf 148439304486918) (lf 148439304486918)) (node (lf 3825541145) (lf 98967589650460) (lf 3825541145) (lf 3825541145)) (node (lf 8265145767599913156766) (lf 9395658764) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726687) (lf 738675005847797786) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 828746454143238280) (lf 123158389948512) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819325103) (lf 8264898036627138740254) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1062963873282097232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293453) (lf 1044938474622844988) (lf 3293453) (lf 3293453))) (node (node (lf 10773348927598900822020) (lf 1135012668542779456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832738445) (lf 126455515545702) (lf 14832738445) (lf 14832738445)) (node (lf 17114718415) (lf 114358336749576) (lf 17114718415) (lf 17114718415)) (node (lf 3178821) (lf 122059750096976) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 1466515) (lf 8486258962213521129496) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 1144024269400817728) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 8560289126291302236172) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 94568604327966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8254873627) (lf 138550143057948) (lf 8254873627) (lf 8254873627)) (node (lf 15101321425) (lf 135800021352474) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 108861986488346) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8043618172539877081226) (lf 116561320198228) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231151800) (lf 900822190659158046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915945) (lf 17180917879) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375389) (lf 1044943972181000260) (lf 3375389) (lf 3375389))) (node (node (lf 8412526037914533249156) (lf 1008922874092453972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040730831) (lf 136352865026168) (lf 16040730831) (lf 16040730831)) (node (lf 140753462198480) (lf 6936642381429482881036) (lf 140753462198480) (lf 140753462198480)) (node (lf 3293521) (lf 122060555403356) (lf 3293521) (lf 3293521)))) (node (node (node (lf 188423) (lf 878300893584719896) (lf 188423) (lf 188423)) (node (lf 9002857885867424759956) (lf 7822284261949826400280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492372788973043740) (lf 1117019164847833190) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 90169885884436) (lf 2072701) (lf 2072701))) (node (node (lf 954862087250813074) (lf 1135014319085289502) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723570860061) (lf 1116994970222805020) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162274341) (lf 1071960077420576828) (lf 59930162274341) (lf 59930162274341)) (node (lf 17249067261) (lf 846766894463025188) (lf 17249067261) (lf 17249067261))) (node (node (lf 2080595991) (lf 954870335466537012) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 9150620975343705309214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255299691) (lf 8559955857719852957704) (lf 8255299691) (lf 8255299691)) (node (lf 3309867) (lf 999920069864292420) (lf 3309867) (lf 3309867))) (node (node (lf 1384489) (lf 1026943873429831776) (lf 1384489) (lf 1384489)) (node (lf 1843409) (lf 1035926882019491892) (lf 1843409) (lf 1843409)) (node (lf 2056419) (lf 8707556834106585333772) (lf 2056419) (lf 2056419)) (lf 3490145))) (node (node (node (lf 13490004101) (lf 107212987154460) (lf 13490004101) (lf 13490004101)) (node (lf 1466519) (lf 95668115062812) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 936847137911209992) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719069) (lf 9445624759837960749076) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429708439) (lf 1116999921246863400) (lf 14429708439) (lf 14429708439)) (node (lf 139100905971885) (lf 1035945568885194780) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099005867797004452) (lf 130853897093188) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162371) (lf 8117504231320823922724) (lf 3162371) (lf 3162371))) (node (node (lf 1581209) (lf 1116994971498381370) (lf 1581209) (lf 1581209)) (node (lf 1794253) (lf 9150422822457658785832) (lf 1794253) (lf 1794253)) (node (lf 15906676941) (lf 846751501300236296) (lf 15906676941) (lf 15906676941)) (node (lf 3473719) (lf 122059079008326) (lf 3473719) (lf 3473719))) (node (node (lf 1044936279962468488) (lf 1144039662764933220) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785941) (lf 8264979113515059462196) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 891789696731480076) (lf 7852564533) (lf 7852564533)) (lf 3342701))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 163834346553378) (lf 1135043458626453624) (lf 163834346553378) (lf 163834346553378)) (node (lf 134154714497172) (lf 7822284277342989189172) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712114357) (lf 1044912086343778316) (lf 16712114357) (lf 16712114357))) (node (node (lf 1155211) (lf 11678081052) (lf 1155211) (lf 1155211)) (node (lf 2023591) (lf 1035914782559158300) (lf 2023591) (lf 2023591)) (node (lf 123710025195735) (lf 1071955126732570632) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527069) (lf 122055723565076) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1261021641035644936) (lf 107214464712756) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1135011022429913260) (lf 1144037459110920220) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 61029808365639) (lf 1112510067527876678) (lf 61029808365639) (lf 61029808365639)) (node (lf 3514795) (lf 9445669804630327558180) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 109964048818240) (lf 1335331) (lf 1335331)) (node (lf 1925327) (lf 1117002670025932840) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 9127362568) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440955) (lf 8560280150977884684358) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 20401618984) (lf 1116976278524887064) (lf 20401618984) (lf 20401618984)) (node (lf 1108007568553853078) (lf 9371954898024021098554) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 9445669791436188024844) (lf 2039929) (lf 2039929))) (node (node (lf 1712269) (lf 125353654517788) (lf 1712269) (lf 1712269)) (node (lf 12416622745) (lf 123156845821980) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 1044912086343639052) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 846761396904886298) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 32437673615379) (lf 136352529481848) (lf 32437673615379) (lf 32437673615379)) (node (lf 17114325151) (lf 963864888861179934) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 14899142750) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293455) (lf 8560181066288524214332) (lf 3293455) (lf 3293455))) (node (node (lf 99517413499043) (lf 117661167542358) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 1135006073687605300) (lf 6376005711) (lf 6376005711)) (node (lf 17248936173) (lf 127552476479496) (lf 17248936173) (lf 17248936173)) (node (lf 3342661) (lf 8560280156475442823248) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 105562444947520) (lf 4630683653) (lf 4630683653)) (node (lf 93091568007182266614972436) (lf 7084360455804573614104) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569883) (lf 9371954901322555981888) (lf 14698569883) (lf 14698569883)) (node (lf 8255266875) (lf 6936669407425293664276) (lf 8255266875) (lf 8255266875))) (node (node (lf 29138736029701) (lf 864777999202385950) (lf 29138736029701) (lf 29138736029701)) (node (lf 855787295844221082) (lf 1008905279020367900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564942032) (lf 98417297096740) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023808609) (lf 8781587012478017601562) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 51129237069837) (lf 125357413220452) (lf 51129237069837) (lf 51129237069837)) (node (lf 1728707) (lf 1008916278297755678) (lf 1728707) (lf 1728707)) (node (lf 16712016073) (lf 1062977067421630568) (lf 16712016073) (lf 16712016073)) (node (lf 3440927) (lf 999913472794427460) (lf 3440927) (lf 3440927))) (node (node (lf 6912548903) (lf 1117009268907638868) (lf 6912548903) (lf 6912548903)) (node (lf 184724396580942) (lf 1026943871886327904) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007699) (lf 8117234002149041668108) (lf 1007699) (lf 1007699)) (node (lf 3424599) (lf 127558247841886) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208302727) (lf 954870333587488792) (lf 11208302727) (lf 11208302727)) (node (lf 516135) (lf 9298122867041077215256) (lf 516135) (lf 516135)) (node (lf 9298167940976811344076) (lf 9150612004428334268512) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68726792364093) (lf 8117414150532183326740) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2080579607) (lf 878300894658461736) (lf 2080579607) (lf 2080579607)) (node (lf 11658900736126696767540) (lf 1008911876090232860) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 107598678076773038304034852) (lf 114357195898948) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 17249067233) (lf 990882084149559332) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095707) (lf 1116999922052169780) (lf 12819095707) (lf 12819095707)) (node (lf 127557309112518) (lf 837765199477293096) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906726115) (lf 7674539163777948139528) (lf 15906726115) (lf 15906726115)) (node (lf 3309873) (lf 1071984262045827140) (lf 3309873) (lf 3309873))) (node (node (lf 7046766601) (lf 1135030259721961539) (lf 7046766601) (lf 7046766601)) (node (lf 14698602707) (lf 125357748764772) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 90169349013516) (lf 1728691) (lf 1728691)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (node (lf 130304812884109) (lf 1144052856904466556) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232641470535) (lf 9298122882434240004148) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547861) (lf 8117459182130410602508) (lf 16443547861) (lf 16443547861))) (node (node (lf 17985282052) (lf 107214463729692) (lf 17985282052) (lf 17985282052)) (node (lf 4362543157) (lf 837761893560287260) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862863) (lf 98415686483980) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872513900345131228) (lf 140747421515796) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1261038683667202056) (lf 107215270019136) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8523358271) (lf 1117019159478976540) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563297027211302) (lf 13960110160) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211529) (lf 129753378816036) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1008911878976176192) (lf 11208532131) (lf 11208532131)) (node (lf 1925339) (lf 9371954888128416448552) (lf 1925339) (lf 1925339)) (node (lf 1648378493627318350) (lf 1152996279988027400) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3350935) (lf 8781650087062056714310) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 434227) (lf 6641539518842936737816) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 9298194943326812946490) (lf 6241869851) (lf 6241869851)) (node (lf 13872496543863466164280) (lf 129751768203276) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127763) (lf 136348770959388) (lf 1812127763) (lf 1812127763)) (node (lf 12416524441) (lf 102266258800668) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313297) (lf 1071955127001006092) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358756543) (lf 8781496940485470027802) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120407194820755) (lf 139651064365182) (lf 120407194820755) (lf 120407194820755)) (node (lf 8657575999) (lf 1008901984646594590) (lf 8657575999) (lf 8657575999)) (node (lf 66527500754985) (lf 16577790056) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375385) (lf 127555966140476) (lf 3375385) (lf 3375385))) (node (node (lf 125906229469349) (lf 126457260564582) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449731143) (lf 1008911881190768704) (lf 7449731143) (lf 7449731143)) (node (lf 17248936145) (lf 8191345235418162102280) (lf 17248936145) (lf 17248936145)) (node (lf 3195211) (lf 8781650092559614853200) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 878288798956634136) (lf 11074084997) (lf 11074084997)) (node (lf 101716973625493) (lf 9150395792063801491480) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057749) (lf 1144031966519083094) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 8117261028144852451348) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 963877533244899358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126004372998078618) (lf 1135006070465789980) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8634112179769926238370) (lf 11006828580) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590849) (lf 127553684439066) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 51131384569877) (lf 138550143180924) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 8412724190796216795166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150634525732254580904) (lf 1112519965682810988) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309861) (lf 1153035862406725700) (lf 3309861) (lf 3309861))) (node (node (lf 11745435815) (lf 1008923973604081750) (lf 11745435815) (lf 11745435815)) (node (lf 22549364817) (lf 1144037462198173792) (lf 22549364817) (lf 22549364817)) (node (lf 2056437) (lf 693631312992616460) (lf 2056437) (lf 2056437)) (node (lf 3277149) (lf 129757942218856) (lf 3277149) (lf 3277149)))) (node (node (node (lf 891803995751907463) (lf 1116976279800709144) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1515699) (lf 9298167903037351002136) (lf 1515699) (lf 1515699)) (node (lf 1135028616763703500) (lf 9372063005305799114848) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304224768237) (lf 990873288056537108) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 5838725143) (lf 109964250382376) (lf 5838725143) (lf 5838725143)) (node (lf 139101174472891) (lf 1144019866924613660) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081112293) (lf 974916) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751809) (lf 7674737337554715590692) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 999903581552459926) (lf 878307492936286266) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127557309112456) (lf 1035923583081955368) (lf 127557309112456) (lf 127557309112456)) (node (lf 1941613) (lf 6936714436824497684488) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 8117504250012521594950) (lf 3424565) (lf 3424565))) (node (node (lf 128104447402121) (lf 1035953267949748324) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 1035951071275303008) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 8707601870102859120652) (lf 8121131109) (lf 8121131109)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 129754989961356) (lf 95667712393240) (lf 129754989961356) (lf 129754989961356)) (node (lf 12618104422856248573974) (lf 8265006138411358617658) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 991351) (lf 8781541968785162420236) (lf 991351) (lf 991351))) (node (node (lf 13758734477) (lf 107215269134364) (lf 13758734477) (lf 13758734477)) (node (lf 4362543145) (lf 1035920280117379100) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579599) (lf 891811141905858572) (lf 140202699579599) (lf 140202699579599)) (node (lf 9335178535360133824700) (lf 9445723839029763080212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393365) (lf 116561320181844) (lf 12416393365) (lf 12416393365)) (node (lf 12953575599) (lf 1144052852273938460) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 990906275217506384) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195149) (lf 891816085010546748) (lf 3195149) (lf 3195149))) (node (node (lf 55528088969221) (lf 1035935129564659776) (lf 55528088969221) (lf 55528088969221)) (node (lf 14832771277) (lf 9372080988917983051816) (lf 14832771277) (lf 14832771277)) (node (lf 17114718439) (lf 8707754990291166740488) (lf 17114718439) (lf 17114718439)) (node (lf 3506497) (lf 9445795924111591833670) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 1482931) (lf 9150296712871999160344) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 1035937878343729216) (lf 8255135771) (lf 8255135771)) (node (lf 1153058410315284664) (lf 8560280119092047478796) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403111059) (lf 139647305891868) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 123156980039708) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 1112497969544347668) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881521099734106302) (lf 1044919782925172762) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981871590588432522) (lf 105564794347584) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575613) (lf 8486313008707584557086) (lf 12953575613) (lf 12953575613)) (node (lf 16712016103) (lf 15973376110) (lf 16712016103) (lf 16712016103)) (node (lf 3522841) (lf 936857579513495620) (lf 3522841) (lf 3522841))) (node (node (lf 6641602578041397330052) (lf 138551888470140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 909391) (lf 123158725492832) (lf 909391) (lf 909391)) (node (lf 17248886993) (lf 9445732839631948070920) (lf 17248886993) (lf 17248886993)) (node (lf 3178833) (lf 9445777915210640457808) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 107213927677976) (lf 1105927) (lf 1105927)) (node (lf 134702322458773) (lf 8486340027006813945880) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492374438441861204) (lf 1035953272043389028) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250171) (lf 738671707312914452) (lf 16846250171) (lf 16846250171))) (node (node (lf 117110136283269) (lf 1116979578335592478) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723839311931) (lf 1008908577555300380) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930430971941) (lf 1071955128611618852) (lf 59930430971941) (lf 59930430971941)) (node (lf 14167680482238421270592) (lf 8191345245313766752282) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 10478164998020038606860) (lf 878304193998700596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027736550504384708614) (lf 9371954882630858309662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 6051198663690790535176) (lf 8255283307) (lf 8255283307)) (node (lf 3162411) (lf 15838576708) (lf 3162411) (lf 3162411))) (node (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 15101206729) (lf 1144052855360962684) (lf 15101206729) (lf 15101206729)) (node (lf 2056439) (lf 8117261023746805940236) (lf 2056439) (lf 2056439)) (node (lf 3342687) (lf 140753327095916) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1188963496369373188) (lf 1143997877564981272) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2023609) (lf 9298194924635115274264) (lf 2023609) (lf 2023609)) (node (lf 53332690034719) (lf 806221308240166920) (lf 53332690034719) (lf 53332690034719)) (node (lf 139105067180221) (lf 7674737328758622568468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671546515) (lf 1026913083346157608) (lf 10671546515) (lf 10671546515)) (node (lf 106115557138605) (lf 139651399532572) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008067021611234) (lf 135804584968260) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17249018049) (lf 8781541981979301953572) (lf 17249018049) (lf 17249018049))) (node (node (lf 1581215) (lf 1008908580441292858) (lf 1581215) (lf 1581215)) (node (lf 1486246157188972610) (lf 900822191330246696) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 200119438647396) (lf 8117306057544056471560) (lf 200119438647396) (lf 200119438647396)) (node (lf 3359031) (lf 8781587036667273412678) (lf 3359031) (lf 3359031))) (node (node (lf 828755251310133384) (lf 1135032459752079460) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135043605) (lf 1135033561612517478) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 103363488743436) (lf 8389566549) (lf 8389566549)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 15973343398) (lf 954846689523630104) (lf 15973343398) (lf 15973343398)) (node (lf 122609976533143) (lf 8265105217603160948794) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040055) (lf 8191291194421656813580) (lf 2040055) (lf 2040055))) (node (node (lf 18120032262) (lf 116561319460892) (lf 18120032262) (lf 18120032262)) (node (lf 8120639529) (lf 102266124582940) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194654) (lf 12013633548) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747998) (lf 7305649328194964455450) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1269787) (lf 125355869429860) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 8412471989217083588638) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 1071971068510322768) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326221) (lf 1071960072789721148) (lf 3326221) (lf 3326221))) (node (node (lf 10773348927599102173188) (lf 1135014321366990912) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15906480269) (lf 136351120195704) (lf 15906480269) (lf 15906480269)) (node (lf 17114718383) (lf 8191291192222633558024) (lf 17114718383) (lf 17114718383)) (node (lf 3195205) (lf 127557308317776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 9150341748868272947224) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 8412724209487914467392) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 9445732841830971326476) (lf 8523849851) (lf 8523849851))) (node (node (lf 1220629) (lf 95668115955742) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 837768490630152220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821471) (lf 936847139119169562) (lf 17248821471) (lf 17248821471)) (node (lf 2105473) (lf 114359544709146) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 117659422253142) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 8264979101420431556638) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 1044956071842349148) (lf 16712016101) (lf 16712016101)) (node (lf 3440925) (lf 1071965570347876420) (lf 3440925) (lf 3440925))) (node (node (lf 8412526040113556504708) (lf 1008922877850550356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972615) (lf 138551888281724) (lf 14966972615) (lf 14966972615)) (node (lf 140753462165712) (lf 666609715228344332) (lf 140753462165712) (lf 140753462165712)) (node (lf 3342673) (lf 127558113624156) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 837753102903230488) (lf 319495) (lf 319495)) (node (lf 9002839869819446395028) (lf 963880281621315608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890978005) (lf 1144040762612105318) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889607277) (lf 8117306064141126238228) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 7822230218758660702340) (lf 1144001176099864606) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738221977629) (lf 1135009369000722460) (lf 35738221977629) (lf 35738221977629)) (node (lf 107598678076773038304280644) (lf 108863664209988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304359002337) (lf 8117414159328276348964) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 4228112411) (lf 1008905281906409524) (lf 4228112411) (lf 4228112411)) (node (lf 8486466154191170060422) (lf 9298275992726942973982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909419) (lf 6051225685288554807304) (lf 909419) (lf 909419)) (node (lf 3326251) (lf 1044956066809086020) (lf 3326251) (lf 3326251))) (node (node (lf 3825541157) (lf 1035951072684589152) (lf 3825541157) (lf 3825541157)) (node (lf 5839167571) (lf 954865387261558842) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 9445426597056309575692) (lf 2056403) (lf 2056403)) (lf 3514795))) (node (node (node (lf 11342651529) (lf 92368305192988) (lf 11342651529) (lf 11342651529)) (node (lf 1564839) (lf 810734797835190300) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 12013600776) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719037) (lf 114359142055956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7895918115861830975622) (lf 1135014319756378152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864795044787683500) (lf 1026943867054456860) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1099008066820260004) (lf 135805658841156) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3187075) (lf 8191291207615796346916) (lf 3187075) (lf 3187075))) (node (node (lf 1843353) (lf 1116999922454822970) (lf 1843353) (lf 1843353)) (node (lf 1925325) (lf 9297996775047603634216) (lf 1925325) (lf 1925325)) (node (lf 15906676909) (lf 103363220307976) (lf 15906676909) (lf 15906676909)) (node (lf 3506487) (lf 127556637229126) (lf 3506487) (lf 3506487))) (node (node (lf 1044936279962452104) (lf 1117019164512288870) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 134705007206549) (lf 8412553066105004310580) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 936825693676273676) (lf 7852433461) (lf 7852433461)) (lf 3162479))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 103915460010125) (lf 1144050654123114616) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364884) (lf 8265006135112823734324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 1071933684510654476) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 11677491228) (lf 1269899) (lf 1269899)) (node (lf 2023575) (lf 1116979577059786780) (lf 2023575) (lf 2023575)) (node (lf 140202833862875) (lf 1153019920025387016) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527037) (lf 127553281785876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1261038683667218452) (lf 102266125246522) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1135012671898681516) (lf 1035953265466703900) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 61029808136231) (lf 1044943977214443590) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 120957285662756) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 109964250579008) (lf 303139) (lf 303139)) (node (lf 1695883) (lf 1144024267790204968) (lf 1695883) (lf 1695883)) (node (lf 9298226494919463764140) (lf 990866690986770440) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3506491) (lf 8707854103567829532742) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 2490408) (lf 1134990677302804504) (lf 2490408) (lf 2490408)) (node (lf 9076798001593970114710) (lf 8486529196882861523002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515496) (lf 120955675049996) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1712265) (lf 125357412614172) (lf 1712265) (lf 1712265)) (node (lf 16711622837) (lf 136350985551900) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 1044933529236733964) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985951) (lf 103364428267546) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10404368998033204142098) (lf 138550008963196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9371810785588751483038) (lf 1008900885134966814) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1908841) (lf 15570108467) (lf 1908841) (lf 1908841)) (node (lf 3326223) (lf 114361826410556) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436579) (lf 123158725681248) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449747535) (lf 864793394579767354) (lf 7449747535) (lf 7449747535)) (node (lf 16040960209) (lf 129751499767816) (lf 16040960209) (lf 16040960209)) (node (lf 3162439) (lf 8707854109065387671632) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 83572212072472) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025196665124454420) (lf 7896017195049270280216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16846119067) (lf 9298276011418640646208) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 693635711039127572) (lf 17114833147) (lf 17114833147))) (node (node (lf 46732801155093) (lf 878307491057238046) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261234) (lf 1026919677798285340) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 135800692441124) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808577) (lf 9445669799132769419290) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 51131384569883) (lf 126456924848230) (lf 51131384569883) (lf 51131384569883)) (node (lf 1859779) (lf 1144024267119116318) (lf 1859779) (lf 1859779)) (node (lf 16712016041) (lf 1071984266676387944) (lf 16712016041) (lf 16712016041)) (node (lf 3490079) (lf 1044949469739221060) (lf 3490079) (lf 3490079))) (node (node (lf 6912532515) (lf 1135023663659057236) (lf 6912532515) (lf 6912532515)) (node (lf 184724396580942) (lf 1035951071141085280) (lf 184724396580942) (lf 184724396580942)) (node (lf 811091) (lf 9445399575458545303564) (lf 811091) (lf 811091)) (node (lf 3490135) (lf 129757271130206) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355786375) (lf 1008889888743620632) (lf 13355786375) (lf 13355786375)) (node (lf 516119) (lf 8412724187497681911832) (lf 516119) (lf 516119)) (node (lf 1008927827197329612) (lf 9298185957018279116896) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 114852675792889672658419772) (lf 891794094777991188) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910023) (lf 878304193193394216) (lf 1677910023) (lf 1677910023)) (node (lf 11658900736126696767516) (lf 1026926274868150300) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 130307766132963) (lf 135803645329476) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249067201) (lf 999889283538518052) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966579355) (lf 1135014320561684532) (lf 14966579355) (lf 14966579355)) (node (lf 114362699792520) (lf 864786797241565224) (lf 114362699792520) (lf 114362699792520)) (node (lf 16846266603) (lf 84671522357256) (lf 16846266603) (lf 16846266603)) (node (lf 3326257) (lf 1153049056546455620) (lf 3326257) (lf 3326257))) (node (node (lf 89464347826474012186542088) (lf 1135030264486920288) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14430134419) (lf 126457260392550) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 8117306059743079727116) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3539301)))) (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (node (lf 103365704188044) (lf 711652306021744664) (lf 103365704188044) (lf 103365704188044)) (node (lf 47834326425623) (lf 9298167918430513791028) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443547829) (lf 8191246158425383026700) (lf 16443547829) (lf 16443547829))) (node (node (lf 17985404941) (lf 102263909990428) (lf 17985404941) (lf 17985404941)) (node (lf 3825639465) (lf 864783491727163420) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 76973800456204) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 8560280123490093989908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84122774184073) (lf 13423181963) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 1135033558256893980) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 13959618640) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227913) (lf 130852890460196) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 1008913531800387648) (lf 15235063971) (lf 15235063971)) (node (lf 1794187) (lf 8486529186987256873000) (lf 1794187) (lf 1794187)) (node (lf 1648386740300103758) (lf 108860778528776) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3375425) (lf 9445732873716808532038) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 483379) (lf 6862900447727854010392) (lf 483379) (lf 483379)) (node (lf 6376087635) (lf 9298276008120105762874) (lf 6376087635) (lf 6376087635)) (node (lf 13872528070710259417144) (lf 130851279847436) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 136352529055772) (lf 10134659219) (lf 10134659219)) (node (lf 16711622825) (lf 13423198236) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401457348688) (lf 1153019920293822476) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204578824415) (lf 891797393312874522) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 120409073901723) (lf 107214464729140) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362575929) (lf 6862999530218191224862) (lf 4362575929) (lf 4362575929)) (node (lf 66527500738601) (lf 15839158380) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408153) (lf 129754989428796) (lf 3408153) (lf 3408153))) (node (node (lf 125906229502117) (lf 136352864755832) (lf 125906229502117) (lf 125906229502117)) (node (lf 647239) (lf 1116998272247857216) (lf 647239) (lf 647239)) (node (lf 17248919785) (lf 8560280116893024223240) (lf 17248919785) (lf 17248919785)) (node (lf 3260747) (lf 9445732879214366670928) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 756688309610414104) (lf 10000375941) (lf 10000375941)) (node (lf 103915996881045) (lf 9297969744653746339864) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332555767837) (lf 1117015866312949856) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816747) (lf 8707556838504631844884) (lf 17114816747) (lf 17114816747))) (node (node (lf 83418980840616371454885892) (lf 1008893187278503966) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 864793387331960860) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 16577232932) (lf 1876069) (lf 1876069)) (node (lf 70926889394241) (lf 129752707727386) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 51131384569869) (lf 138551552753788) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 8486511167091189219358) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1153051258992459884) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 14764703812) (lf 3326245) (lf 3326245))) (node (node (lf 11342766215) (lf 1008923977362178134) (lf 11342766215) (lf 11342766215)) (node (lf 15101206735) (lf 1117019162968784998) (lf 15101206735) (lf 15101206735)) (node (lf 2007267) (lf 7305604284502109274124) (lf 2007267) (lf 2007267)) (node (lf 3293533) (lf 130857453863016) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1122313) (lf 1116999920173121560) (lf 1122313) (lf 1122313)) (node (lf 1564857) (lf 9150611964845915668504) (lf 1564857) (lf 1564857)) (node (lf 1135030266232471756) (lf 9372081019704308629600) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224768221) (lf 1044916484390289428) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10268893331) (lf 954870334661230632) (lf 10268893331) (lf 10268893331)) (node (lf 103916399665325) (lf 123158724870172) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 2023492) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249050849) (lf 108862657576996) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302681) (lf 109964250529850) (lf 1302681) (lf 1302681)) (node (lf 745551) (lf 1116988376374771752) (lf 745551) (lf 745551)) (node (lf 200118431989860) (lf 738665110243147784) (lf 200118431989860) (lf 200118431989860)) (node (lf 3473717) (lf 8191291226307494019142) (lf 3473717) (lf 3473717))) (node (node (lf 101716168319113) (lf 1035953271707844708) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132995625029) (lf 1117015864568119392) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 8781388846397831544844) (lf 8121131093) (lf 8121131093)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 810731499300290584) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609976631495) (lf 1117002671233892410) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040503) (lf 9445624755439914237964) (lf 1040503) (lf 1040503))) (node (node (lf 918828891447050372) (lf 13422911516) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543129) (lf 1116985074618007580) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 1112497969007476748) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872510601273245884) (lf 9445732846229017837588) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101715094446217) (lf 117659288035414) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 6641584558137745408030) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 999913478498795600) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244301) (lf 12617023548) (lf 3244301) (lf 3244301))) (node (node (lf 10773132748219717271556) (lf 1116998270033264704) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15906513101) (lf 13423198380) (lf 15906513101) (lf 15906513101)) (node (lf 16040911055) (lf 8781541966586139164680) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 9445804931310846591046) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 1532083) (lf 9297870665461944008728) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 1117002671636545600) (lf 14967087323) (lf 14967087323)) (node (lf 1121531563521933496) (lf 8781641047976964751372) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161207443) (lf 139651063988252) (lf 14161207443) (lf 14161207443)) (node (lf 4094124059) (lf 126455514972188) (lf 4094124059) (lf 4094124059)) (node (lf 141302345490653) (lf 936847138716516372) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099733975230) (lf 1062934181703090202) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 981886983952621706) (lf 107215270035520) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953559225) (lf 9150395795362336374814) (lf 12953559225) (lf 12953559225)) (node (lf 15638257865) (lf 15972884590) (lf 15638257865) (lf 15638257865)) (node (lf 3162395) (lf 13288128580) (lf 3162395) (lf 3162395))) (node (node (lf 8412526040113757855906) (lf 139651399639166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027448519) (lf 125357748748388) (lf 14027448519) (lf 14027448519)) (node (lf 140753462198504) (lf 9445777875628221857800) (lf 140753462198504) (lf 140753462198504)) (node (lf 3211601) (lf 9445795929609149972560) (lf 3211601) (lf 3211601)))) (node (node (node (lf 73735) (lf 95667713302552) (lf 73735) (lf 73735)) (node (lf 6936804533563976614036) (lf 9150422813661565763608) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12839366271999406669852) (lf 1117018065336205412) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 7305649324896429572116) (lf 16846119099) (lf 16846119099))) (node (node (lf 810731505810817156) (lf 1116999920575774750) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064504349) (lf 1026922976333217820) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731139018789) (lf 12617441340) (lf 57731139018789) (lf 57731139018789)) (node (lf 14167680481138641207360) (lf 8560280126788628873242) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 10478164998020038557708) (lf 878307492533633076) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 127008023060679) (lf 8486529181489698734110) (lf 127008023060679) (lf 127008023060679)) (node (lf 893035) (lf 666607516205088776) (lf 893035) (lf 893035)) (node (lf 3195179) (lf 15972810820) (lf 3195179) (lf 3195179))) (node (node (lf 15503515783) (lf 1144031966183538774) (lf 15503515783) (lf 15503515783)) (node (lf 15101206729) (lf 837768498414829620) (lf 15101206729) (lf 15101206729)) (node (lf 2023635) (lf 8191048000041778364428) (lf 2023635) (lf 2023635)) (node (lf 3375457) (lf 140753461313646) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1188972292462395396) (lf 1144021517937393688) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564851) (lf 756691601501437980) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 806234502379896840) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067049149) (lf 108861583835156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642899) (lf 1026927928699289640) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472885) (lf 1008922871206674460) (lf 139101174472885) (lf 139101174472885)) (node (lf 9003074085041039229092) (lf 127555362160708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17248821441) (lf 9445624768634053771300) (lf 17248821441) (lf 17248821441))) (node (node (lf 1843359) (lf 1008913531397734458) (lf 1843359) (lf 1843359)) (node (lf 1695949) (lf 8264979106917989695528) (lf 1695949) (lf 1695949)) (node (lf 16980484331) (lf 8191093033839028895752) (lf 16980484331) (lf 16980484331)) (node (lf 3408183) (lf 9445669823322025230406) (lf 3408183) (lf 3408183))) (node (node (lf 1044936279962468516) (lf 1135032463510175844) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12544308438262509879364) (lf 900822192135553076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566517) (lf 8117414146134136815628) (lf 8389566517) (lf 8389566517)) (lf 3260781)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 15973466287) (lf 963853888912588824) (lf 15973466287) (lf 15973466287)) (node (lf 1108007568553951430) (lf 8486511182484352008250) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089207) (lf 8560226075896518934540) (lf 2089207) (lf 2089207))) (node (node (lf 18120032286) (lf 117660831105052) (lf 18120032286) (lf 18120032286)) (node (lf 8120639513) (lf 105564659515420) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161129118) (lf 9396215820) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747966) (lf 7674584209669826576410) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 32437673631771) (lf 125357413204068) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 8486258965512056012830) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 14764703795) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162383) (lf 1153024867290349628) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552483) (lf 1144019867797536832) (lf 95119098552483) (lf 95119098552483)) (node (lf 1062970472298815628) (lf 139649655079038) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203773452463) (lf 8560226073697495678984) (lf 140203773452463) (lf 140203773452463)) (node (lf 3227973) (lf 129756331606096) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 3277185) (lf 2483134469) (lf 2483134469)) (node (lf 33538661720085) (lf 837765198403551256) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070931) (lf 8486511185782886891584) (lf 14967070931) (lf 14967070931)) (node (lf 8389615675) (lf 8707908114877520871436) (lf 8389615675) (lf 8389615675))) (node (node (lf 29138736029715) (lf 107214061944862) (lf 29138736029715) (lf 29138736029715)) (node (lf 105016045559963) (lf 864790088797028380) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305041) (lf 1044933530176258074) (lf 15101305041) (lf 15101305041)) (node (lf 70927023841401) (lf 8117504225823265783834) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 33537051025429) (lf 123156980392032) (lf 33537051025429) (lf 33537051025429)) (node (lf 565315) (lf 8486340030305348829214) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 1071977669606621276) (lf 15638241481) (lf 15638241481)) (node (lf 3490077) (lf 1153030364848504900) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113757855876) (lf 1026937272601968724) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16040714439) (lf 139651399909502) (lf 16040714439) (lf 16040714439)) (node (lf 140753327947984) (lf 7305577262904345001996) (lf 140753327947984) (lf 140753327947984)) (node (lf 3391829) (lf 129757136912476) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 864774700667502616) (lf 581639) (lf 581639)) (node (lf 9002857884217955877012) (lf 1008916277895102488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218715) (lf 1144050658216755320) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492573) (lf 846758098370002964) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 954862087049461892) (lf 1144021518340046878) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723839311925) (lf 1144016568389681180) (lf 68723839311925) (lf 68723839311925)) (node (lf 107598678076773038304280612) (lf 135802974158916) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002305) (lf 891802890871013412) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6375596059) (lf 1008913530995081268) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 1008900885806055464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 876643) (lf 6936669400828223897608) (lf 876643) (lf 876643)) (node (lf 3178801) (lf 1062970465587003460) (lf 3178801) (lf 3178801))) (node (node (lf 2751766537) (lf 1117015862219309152) (lf 2751766537) (lf 2751766537)) (node (lf 6107603027) (lf 1026922981299617850) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 738667309266403340) (lf 2056371) (lf 2056371)) (lf 3539297))) (node (node (node (lf 13490135177) (lf 107213658325020) (lf 13490135177) (lf 13490135177)) (node (lf 1564823) (lf 837756396002066460) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 1044933528968298504) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 8117504222524730900500) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 1144021519011135528) (lf 1253401) (lf 1253401)) (node (lf 9298023808194401697964) (lf 1035951066443415580) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611172) (lf 936857586157355078) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3227907) (lf 8560226089090658467876) (lf 3227907) (lf 3227907))) (node (node (lf 15101075609) (lf 1135009370007896122) (lf 15101075609) (lf 15101075609)) (node (lf 1679499) (lf 8265006128515753967656) (lf 1679499) (lf 1679499)) (node (lf 16980484301) (lf 8560136001704948105224) (lf 16980484301) (lf 16980484301)) (node (lf 3522871) (lf 129755660517446) (lf 3522871) (lf 3522871))) (node (node (lf 19998916642) (lf 1135033563021803622) (lf 19998916642) (lf 19998916642)) (node (lf 134155184283858) (lf 8486340042399976734772) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980582645) (lf 9395798028) (lf 16980582645) (lf 16980582645)) (lf 3211631))))) (node (node (node (node (node (lf 286727) (lf 3359091) (lf 286727) (lf 286727)) (node (lf 130304812884133) (lf 1144050657881211000) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184283796) (lf 1135017069340753972) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980549845) (lf 7674737324360576057356) (lf 16980549845) (lf 16980549845))) (node (node (lf 1155085) (lf 13087653916) (lf 1155085) (lf 1155085)) (node (lf 9076653869361316282518) (lf 1134993975837704220) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 806234502648332300) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664395965) (lf 129752305074196) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330428896601853558792) (lf 107214867365946) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592315) (lf 1117018059967332380) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 1062958375723958342) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3383707) (lf 122056797306916) (lf 3383707) (lf 3383707))) (node (node (lf 319523) (lf 954870336271843392) (lf 319523) (lf 319523)) (node (lf 1794243) (lf 9150593959243499175976) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 999873890375729160) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 9445723866517553774662) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 2490432) (lf 6198817661073102192664) (lf 2490432) (lf 2490432)) (node (lf 1794139) (lf 9150611983537613340730) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 122055186694156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13959790728) (lf 126453166161948) (lf 13959790728) (lf 13959790728)) (node (lf 12953526441) (lf 138550008840220) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 1044912087350706188) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 8117414153830718210074) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10404369013426366930962) (lf 138551552737404) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1581121) (lf 1144008873956327454) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 15570722920) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227925) (lf 120958896275516) (lf 3227925) (lf 3227925))) (node (node (lf 99517413531813) (lf 125357748936804) (lf 99517413531813) (lf 99517413531813)) (node (lf 663631) (lf 1135009372222488634) (lf 663631) (lf 663631)) (node (lf 17248936169) (lf 130851011411976) (lf 17248936169) (lf 17248936169)) (node (lf 3227975) (lf 9445723872015111913552) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 107212584484888) (lf 9463472261) (lf 9463472261)) (node (lf 103916265447589) (lf 8264952076524132401176) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 9372081002112122585152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 7674539170375017906196) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 109964250300446) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 1035926877187244060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 936847139790258212) (lf 15504023779) (lf 15504023779)) (node (lf 70927023611969) (lf 120956614574106) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 33537050976269) (lf 136351119925368) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459212463387459588) (lf 8265105202209998159902) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638012073) (lf 1153049059969204328) (lf 15638012073) (lf 15638012073)) (node (lf 3195173) (lf 1062963868517138500) (lf 3195173) (lf 3195173))) (node (node (lf 6912532487) (lf 1135023667417153620) (lf 6912532487) (lf 6912532487)) (node (lf 22549241934) (lf 1117015864433901664) (lf 22549241934) (lf 22549241934)) (node (lf 111830139851395718072385586) (lf 6051225687487578062860) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3539287) (lf 130856782774366) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355901063) (lf 1008913529116033048) (lf 13355901063) (lf 13355901063)) (node (lf 319511) (lf 8486511163792654336024) (lf 319511) (lf 319511)) (node (lf 1135030266232520916) (lf 9150621011627589025888) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658288700) (lf 936830091722784788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 878307491728326696) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187765) (lf 1116998268757737500) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108474425509) (lf 557107) (lf 128108474425509) (lf 128108474425509)) (node (lf 17249050873) (lf 1071946878650187812) (lf 17249050873) (lf 17249050873))) (node (node (lf 14966579351) (lf 1144021519816441908) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476249747592) (lf 1008901985317683240) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943843) (lf 8559982879317617229832) (lf 16040943843) (lf 16040943843)) (node (lf 3375413) (lf 1153052355081388100) (lf 3375413) (lf 3375413))) (node (node (lf 92919941079177) (lf 1144037459983581280) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 136352865042552) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 8191093036038052151308) (lf 2007157) (lf 2007157)) (lf 3359079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129754989961380) (lf 756688302966538264) (lf 129754989961380) (lf 129754989961380)) (node (lf 52232641372183) (lf 9150620987438333214772) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 8560181039900245147660) (lf 16443416757) (lf 16443416757))) (node (node (lf 147336437276676) (lf 107214866432028) (lf 147336437276676) (lf 147336437276676)) (node (lf 3825639449) (lf 1008898681950502940) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 135799081828364) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345000124) (lf 8707854076080038838292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893321) (lf 13423370412) (lf 10268893321) (lf 10268893321)) (node (lf 8523341855) (lf 1135043453861691420) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643271) (lf 16577593424) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326217) (lf 8191345250811324891172) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1026926277485690944) (lf 1351717) (lf 1351717)) (node (lf 1925259) (lf 9298185926231953539112) (lf 1925259) (lf 1925259)) (node (lf 1648386740300070990) (lf 8191246156226359771144) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3408193) (lf 9445777909713082318918) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 8264852997332330070040) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 1008916280579457088) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284712) (lf 140746884644876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10403094675) (lf 138547794247708) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 116559910174748) (lf 16711622809) (lf 16711622809)) (node (lf 1585337444088922204) (lf 98416223354900) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 140204578824383) (lf 936833390257668122) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 120409073868947) (lf 102266259464250) (lf 120409073868947) (lf 120409073868947)) (node (lf 8657575997) (lf 8264952079822667284510) (lf 8657575997) (lf 8657575997)) (node (lf 15638257893) (lf 15838666860) (lf 15638257893) (lf 15638257893)) (node (lf 3424537) (lf 130854501072956) (lf 3424537) (lf 3424537))) (node (node (lf 125905692565637) (lf 136352865214584) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 1135012670757371968) (lf 7449862223) (lf 7449862223)) (node (lf 15906709713) (lf 9445723832432693313544) (lf 15906709713) (lf 15906709713)) (node (lf 3293515) (lf 8707908152260916215888) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 878294296514854936) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460773) (lf 7822257240352062128152) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057693) (lf 1135030264822464608) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816731) (lf 9445426601454356086804) (lf 17114816731) (lf 17114816731))) (node (node (lf 117110136283283) (lf 1008913529518686238) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738222026805) (lf 109963645501468) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162520133) (lf 990882084149420068) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926620958785) (lf 130852219371546) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10478020865789331144716) (lf 139649654808702) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12027664488512300269574) (lf 9150593953745941037086) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 1153052358504087662) (lf 7449976939) (lf 7449976939)) (node (lf 3457321) (lf 14898937924) (lf 3457321) (lf 3457321))) (node (node (lf 15503532199) (lf 1035945575126450262) (lf 15503532199) (lf 15503532199)) (node (lf 1712335) (lf 1135043457082949752) (lf 1712335) (lf 1712335)) (node (lf 2007251) (lf 7674539165976971395084) (lf 2007251) (lf 2007251)) (node (lf 3342685) (lf 140753058660456) (lf 3342685) (lf 3342685)))) (node (node (node (lf 22541666164741) (lf 1134990678310223896) (lf 22541666164741) (lf 22541666164741)) (node (lf 1515687) (lf 9298185917435860516888) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 9298276031209849946212) (lf 1826911) (lf 1826911)) (node (lf 141304224768189) (lf 1062930883168206868) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10671562903) (lf 963877533915988008) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021045) (lf 136352864600092) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 135804450734148) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249050817) (lf 8117459195324550135844) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953313433) (lf 954870335869190202) (lf 12953313433) (lf 12953313433)) (node (lf 876623) (lf 6862999535715749363752) (lf 876623) (lf 876623)) (node (lf 200119438647402) (lf 7305649318299359805448) (lf 200119438647402) (lf 200119438647402)) (node (lf 3506485) (lf 8560226107782356140102) (lf 3506485) (lf 3506485))) (node (node (lf 128104447385737) (lf 1117018061242564708) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734814781461) (lf 1035953270298558564) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131061) (lf 846753700323491852) (lf 8121131061) (lf 8121131061)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 12752117926) (lf 837753097467166744) (lf 12752117926) (lf 12752117926)) (node (lf 122609976631447) (lf 1135017069743407162) (lf 122609976631447) (lf 122609976631447)) (node (lf 974951) (lf 114358605185036) (lf 974951) (lf 974951))) (node (node (lf 18119639046) (lf 13423370268) (lf 18119639046) (lf 18119639046)) (node (lf 8120705081) (lf 1134999473395925020) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194702) (lf 936847138179645452) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 9445777882225291624468) (lf 2089087) (lf 2089087))) (node (node (lf 12416393353) (lf 123156846174304) (lf 12416393353) (lf 12416393353)) (node (lf 17114341567) (lf 6862945487022662680606) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 1044949474772582480) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260685) (lf 990895278289092668) (lf 3260685) (lf 3260685))) (node (node (lf 10773348921001831055364) (lf 1116999922857476160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906611405) (lf 116559910895700) (lf 15906611405) (lf 15906611405)) (node (lf 16040911023) (lf 9445624753240890982408) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 120960238452816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 8264898033328603856920) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 1135017070146060352) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315186360) (lf 9445723834631716569100) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 878294296917508126) (lf 14161240211) (lf 14161240211)) (node (lf 4228341787) (lf 136351119769628) (lf 4228341787) (lf 4228341787)) (node (lf 15101321437) (lf 98416626008090) (lf 15101321437) (lf 15101321437)) (node (lf 9445881518900173848766) (lf 7674737332057157451802) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 981886983751221386) (lf 13423370414) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17248559293) (lf 9297969747952281223198) (lf 17248559293) (lf 17248559293)) (node (lf 15638257833) (lf 16577839214) (lf 15638257833) (lf 15638257833)) (node (lf 3195163) (lf 990900775847247940) (lf 3195163) (lf 3195163))) (node (node (lf 8412490009117514285188) (lf 139651400097918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14966989007) (lf 126457260376166) (lf 14966989007) (lf 14966989007)) (node (lf 130857723298000) (lf 5682263784414951669772) (lf 130857723298000) (lf 130857723298000)) (node (lf 3244369) (lf 9445804936808404729936) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764803079) (lf 107214061895704) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759972) (lf 9297996766251510611992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861148) (lf 1144039663100477540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9372081034554964132026) (lf 7674584206371291693076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 954846693886673028) (lf 1134993976845107230) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570860085) (lf 1035930175722176540) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328745918533) (lf 1044938479656304700) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304359002361) (lf 9445723842328297963546) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1302559) (lf 109964250480692) (lf 1302559) (lf 1302559)) (node (lf 7896134315035445444742) (lf 9150611968144450551838) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960547) (lf 81372987424776) (lf 7449960547) (lf 7449960547)) (node (lf 3244331) (lf 17180917828) (lf 3244331) (lf 3244331))) (node (node (lf 8486285992611741450374) (lf 1026943869671735392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712329) (lf 1008905284255219764) (lf 1712329) (lf 1712329)) (node (lf 2023603) (lf 8559982881516640485388) (lf 2023603) (lf 2023603)) (node (lf 3440993) (lf 9445777921807710224476) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11342520455) (lf 86870746972188) (lf 11342520455) (lf 11342520455)) (node (lf 1466535) (lf 94568603435036) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 98415418048520) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719085) (lf 8117459186528457113620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671546503) (lf 1035935127954047016) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472877) (lf 1026938369496236060) (lf 139101174472877) (lf 139101174472877)) (node (lf 1062977070778040484) (lf 135805256138820) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9482770506747171569856) (lf 114360215797796) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15101075615) (lf 1026922978950807610) (lf 15101075615) (lf 15101075615)) (node (lf 1679555) (lf 8486340035802906968104) (lf 1679555) (lf 1679555)) (node (lf 16980484325) (lf 9445471630853560107016) (lf 16980484325) (lf 16980484325)) (node (lf 3424567) (lf 120959567364166) (lf 3424567) (lf 3424567))) (node (node (lf 1044928033423917192) (lf 1144039659006836836) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544308438262509879316) (lf 7822257255745224917044) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564565) (lf 8560136003903971360780) (lf 7852564565) (lf 7852564565)) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 130854635823270) (lf 1008889885857382424) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553951382) (lf 9150593969139103825978) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 8707800028486463782924) (lf 2023655) (lf 2023655))) (node (node (lf 1155209) (lf 123154631229468) (lf 1155209) (lf 1155209)) (node (lf 12953526453) (lf 13423181852) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918370892693662) (lf 16577036300) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634616894) (lf 90170288537626) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437539397651) (lf 126456924831846) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819226783) (lf 9150341752166807830558) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 14764925020) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211535) (lf 108864268189756) (lf 3211535) (lf 3211535))) (node (node (lf 99517145063587) (lf 1144021520621748288) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695823) (lf 837768498280611892) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 9445669789237164769288) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3260741) (lf 130855843250256) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 3309953) (lf 4630618117) (lf 4630618117)) (node (lf 93091568025198314593337380) (lf 1135002773810544664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 9150593972437638709312) (lf 16846151899) (lf 16846151899)) (node (lf 8523833435) (lf 8781695091172493295628) (lf 8523833435) (lf 8523833435))) (node (node (lf 29139004497941) (lf 878300893987373086) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528627387) (lf 109963242799132) (lf 138001528627387) (lf 138001528627387)) (node (lf 17248821469) (lf 1112492473059868708) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841377) (lf 8560226083593100328986) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 51129237069845) (lf 123158389964896) (lf 51129237069845) (lf 51129237069845)) (node (lf 581699) (lf 9150422816960100646942) (lf 581699) (lf 581699)) (node (lf 15638241449) (lf 1044957171353976926) (lf 15638241449) (lf 15638241449)) (node (lf 3359007) (lf 13959299140) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 1026937276360065108) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 1008923975818674262) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 7674512144379207122956) (lf 958563) (lf 958563)) (node (lf 3490133) (lf 130856648556636) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4764917767) (lf 878307490654584856) (lf 4764917767) (lf 4764917767)) (node (lf 516153) (lf 1144024266716463128) (lf 516153) (lf 516153)) (node (lf 139103322218709) (lf 1144052857240010876) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 7305757411287486660628) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 954862087250813060) (lf 107213927809064) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723839311901) (lf 109964048203804) (lf 68723839311901) (lf 68723839311901)) (node (lf 107598382910851810972958756) (lf 114354578554931) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17249067257) (lf 936838887815807012) (lf 17249067257) (lf 17249067257))) (node (node (lf 10551960982613777399830) (lf 1026919680415924276) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614601) (lf 1026915284315570216) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007723) (lf 693629113969360904) (lf 1007723) (lf 1007723)) (node (lf 3211569) (lf 1044957166320730180) (lf 3211569) (lf 3211569))) (node (node (lf 7046766629) (lf 1117015865977405536) (lf 7046766629) (lf 7046766629)) (node (lf 14430150867) (lf 1035930180554375226) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 7305649320498383061004) (lf 1859795) (lf 1859795)) (lf 3375461))) (node (node (node (lf 13490266249) (lf 11543863324) (lf 13490266249) (lf 13490266249)) (node (lf 2023615) (lf 1008893184392282140) (lf 2023615) (lf 2023615)) (node (lf 105784551419033653416149022) (lf 1112516660436992008) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 8707800032884510294036) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759285257) (lf 11678351499) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135012671898730676) (lf 1117015860944044060) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892455) (lf 1112503470458011718) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 8707800041680603316260) (lf 3252619) (lf 3252619))) (node (node (lf 1843393) (lf 1135014320964337722) (lf 1843393) (lf 1843393)) (node (lf 1695939) (lf 1026930677478359080) (lf 1695939) (lf 1695939)) (node (lf 16980484269) (lf 891787497708224520) (lf 16980484269) (lf 16980484269)) (node (lf 3359035) (lf 130855172161606) (lf 3359035) (lf 3359035))) (node (node (lf 19999309858) (lf 1144040762276560998) (lf 19999309858) (lf 19999309858)) (node (lf 120960574963860) (lf 9150422829054728552500) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712114405) (lf 990868890010025996) (lf 16712114405) (lf 16712114405)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p26668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125a88ac2770bc21472889c03300e94446353849c8cdf19bc33d85e4a21f085c2cf510d83be40d2885c18f04214426881808aa20f198c0a6856f1fde0232882c239046e00ba881cfef0add41be019906ea10b166c37b506f83c640ca3b1c7d10ec5410601f904083e307c408a80808fef070c7ed449f8fa21fda24dc49f0702126a504c5990b220e42500c0f5083d267630e831d20dd1ad630e86b492fb0bc4325868c858708d4161497992fa1b2c4bc4999940228244cc86bd1339282636286cb14111c7638e881f0e11418e8818995932a421483189dca20705d4880c8c311ae1b2c46950ff896e11a23d8c7b106e543f63cd87b4a1f700fc87cc08b21ef0f1487ac71b0f161eea161c31b058518ce30d8632a1e7241408e88b88a93186c2a4470d901e1c32859d0b3115518de30d82a90a8618da878c61b0c6d43be38f90ed90421fc2807c61b201d43ae157900ea1d3227c35f88b2a1cf151487140ed804e0094009801b070a03c407642bb845a047415d50e5845a0aea46dc307061623043b888da905f20c44174995a10a2652871c61b055a18c2870c43102ba049286fc0a902491e6e410879aa1bb1a2423450d7824a1cd43885041a1ae02222a4c5492081436e07c90d987be108286bc34721ab1c6c3c587a2a1a71e9c40787208f2b1e543cb882ca1a3020c1eb807f014d1dae40b876aa19f0314120477f90621dfa866c31f042d43168628928a197050c72250c98a6e430a863c08505de414a862c9090d8a2482861c1cf0a3d43068398240a16f0c4c85b44e589ca179285fc0c51cd942f68438240a0d3186c83450bb82ba3d7a834c2ad20d142e605f90770481150630d85410c614116116830d023a184c14e80e3208942de0e58216a113184c1489088a15b186c15685fd0a8a18c2846c6052119424e0419092a1470a9c84ec3170671101e84e84068f83184c2f68fe70c5642b43e0504582be09a48228742a13b427485150b58296374a859c89f0d9222ba855c6cb12951dc618e90aa8e0b1c143b8424184560902858c8270f7942be11982f5053e182412c477384d218ac3b990ad906220423a7c8050e9d42ae04290a9846a194416550a78106084c0418025002615ec0dc820ca14b031c226811d1c95428e4ce86cf13cd272e3c88815902e2052466c0e701c6272c83388cca143042484fc70310350976119825ca13b1b0c362898aa13714f484cc3d70b79425e2cd821aa12b021483dc23520f5423e119829f04b1420e8479082a12715fc10950918af606e2847c6c30d9e267448486450afe1a32846c5770d19422e17a82f912121b3c48b50898c5608fc843c7691025421684189e10d96262a841c6c90d9e2662840c9170d922492833c32320cd390e72181431cc541fe304868ea0fb1c143ca472f902e1cba83dc3110585419e04280f920cd1fae40287eaa0f3186c30182a50c6141de8398104900f209c39647078e0e201c2e35075a0ba1caa839c7690e5941c6263851e8ed3209c3b4506f8ca21ad2836c7070ee609a23f3c8310fcd41ae72d84ab1cad401613490050e5514860e985970a4141a62fe86308e63183412d47038e061cc2833c49502d53f8e11a8fe2a0cb08d430e86510bc9095e119825684b708cc12d4a058106009400981b9036e0be41094a019402281436089949fc719447f150638d9a2802830c21105e606e282fc5550add417641887c0843b1914359421b843609ec10e505b81e2046282cc18b03ad1ca63ff8728a0af0f7c2015055887604ca34ac16302c204dc11a82c50ba60a1a12ac23304a91a4634a85cb0d21414e11a864b0591414631080f107be107a827c2350585413630d904ca077186c81d44fd8b96176c20044f789ee173427e504d855a180431a504b8c1613ca3f9c7f30f3b203c3ce504984f60ce2209c6190825411e1548636a08b205c3bb435986820d62821c61b20830ab431b4407940a2774363899487c718842c8839107c6123c327841f04fa1ad21ffc3ff0b9e101a0fdc5cb0bb60ff20fbc1f704de07ea076c0ef01da12641c6802ea07f0344201503d855e18da81dc2af0c6940e60e984c70a3926a62ff862e91d323a429589a8a06f03e424a8323083e176c35a5035807a40ce0459031844a40be38988210ebd40b640f8752a0570cf42688039069140a6268856ca04f1c5c3e5c7ff0f951d6619e84d9008a0d22380c7010eb1409608880d4a0470d2437fc6ff0f3940863d0874b8fa21d2a80fc43d0bc940761f580d71d15406e04d8ff103fd1d564108754a033026c7f8cff10ea9405e2208390a02b01140ee901380ae01d237dc7110df61d4c808c55b03fd403e2fe8632a01b01140ef84d5032d402e41388088dff1bfc38a808a8f4b207c3d247478e8e208438550098aaa15b2803c2690ece40164188772a0071d4c40f8710a003017404d4fff8e3e026a7f2c3230c8a3f927fec09b06de07fa7fdc09b1ff31c447fbc81f0e393fd608782868e6b207c39a4ff38e6e3fc6410871e9fdf1fdc3e887188e93203c3a44fed89a615b27f5c26104ca0cc27f4c44b0be6199a3c9c7930fb31f6c3ec4fe787b610427f2c61d091a1b6c35a4fe3863a0b2a7f0c31d0ca20b1a2cec61d0b3a3f7e0e985229fbb03c420f4fdb898a141a7ecc19d035200ba312c6130c49292e145829514952f3630986171799) (q (ReplayFast.packedGroup 6 0xc643ed4f1d9e3a46ae8b39122a08305241f89040a353057404c51a78e2246967fb9114a34710fc2f2483f8e321c443808ff7107d468601e86fb830a1bec047519f87e20d1a35cd1150e3e1c4c046451d8e22023a275c31d0ca21ae2272c4eb09c9131e263851c8f5713743f187aaa33b1fac3bb519b87be107a8ccc3b32259465e0f1807522eb45d41a34ff5822e3fd28cac41b01f5464e38d8088a32313541a4518f800e025a2b8c4d9030a15c489c81fea31b1a9c24b42c78caa0b1a07bc0f301ee00ba8c5cff7013146260628070a30f19742b95185830a07fa80bc3bf202d460e032802e9fff19742b7400d9ffe1d542aa87a9001a07fa8c0d175069145fe80c9082a2570efc895517d83fe1d6c3d844e7831a139a8bdc791066145e60a4803b011d45b6220880c822701440895151885645428afc50106a1451e0578132a28b00cc044514180aa0262286c3bd06ad139e273850d099544b602a809aa22302bc06b50d781164226000809aa1071554100503f8ca20c74162502382ba438400280989ff700a406a4fe7896e10d41df849c9fb714441ac4d9580aa3fea41fc09b000e07fa0e0c1c104491a56042869487c716641f145d38ba6457a41ec6bb210520c601f9022904f00ec86b482587420f1a410c33d2289207e2f79088902f1aec319480f867a45b20f8c04903e120361df911090170efc6ca47f78c2e1fda404c60f207d201e30b8fda8a13185c284450b8c2e142a283c6170a0d0d1e19e834686970cf41a54349867a0d22208c6190821201630c8fe68c53184c314462d8c2618b2313c6130c4d18ae309862a8d3f185434f469b8c2a1a6a350c6150d411a7630a869c86a70cfc1a94351867e0d42122c22b048908fe115823e848708ac121434f867e0d3a3edc23522811e5e8a383a1100d1e2e1df912c8f0f1e5c3c347518f2e1d42399c7970e651dd640b87748eb71e2c3ad474d8f161d32392c78b0e491ea641087a88f8b1f6c3e247bf8fb61efa39ec7db0e791f8e40287e28fff209c40447fb904e20923f0c8270fc11e0641387808e7f20c439f47d18fa220fa3d7c7ff1079003e407800e8f4f203c3d34779903e1de237cc81f0df11eb640f87fa8b8f20342e347ab9016171a1b9c7ad06e51ea63d583728ef71ebc1b947798f520dca134c77b04d11dde3bc82688eeb1ddc13446fd8eea09a2007c6fd001d1be637c800ea22b0eb480050eb8c3643aa31bc6f30c6d430e30f90c2a193187c8644a0187ca280210ec61d0439150615685408a43187c29050718c3e41c2851c6e5214541560429054a06f187481b503d8c3640f24d4c61b1351411e30d9046a073187c81c4135810a04d2098c085026104de04281368273021409c435d86820d72525c29714950b2e11a82ca859308d416446b98c3a1ae2359c61d0d6504ce042813287d30d0c1f440958106025231ac61b0c6918c630d86308c5f186c31746b78c3a1ada05cc2390171096611982588a3f187c28f4fdf8c3e3f7a291c61f0a45146e30f851a8a3b187c28e435b86820d6a1abc34106ad132e1a284ca9fbb18847ee441d8c421072212c6210849107e310841e8847188421145d78bae4452856c6e72159236e18488daa2ef0fac23250d7827602a486b808e82270a1c089824b01a945d63cd870aa2e70ef41c8516b887245aa8b8c37507021192400c7d1100145be34c858ca2db00fc26c902280c701840318286a017153c2c647f38fe615b2387c78b0e1d06f613485c720161dd20dac1bd002e06d28b5c4370bc9451e8a383a907563eaa8b4c7dd0efb09a43cb877c8e6f208439b51678e161c4e4108712a2b70d0c1c84f1d8066456a78bcf170cba3c727f0c2351fc145964c6899f0d86265a769c43508c937567698e31028a3752769c141029a3b4a8b1c64f0d692e4e331856e97232e445c486c3172545868178226858f08d418d82c6a2bf17642b4851f0b3d45262f29149068a0e426c9c3ad1b2544ae896912a8ecb1e2c3b2515d824e002c101515b83c6404a404c8090b8d456615a8d62a2af0ad47625155803e06da3a2c7db0e89452e266856ca28b00fc26890228f931f243da47f18fe220843da4d939e3e3df46c9914b228a0ec47bc50db8c42436a8a2cd930cb24514259839322a710d42344727901e1c9a8a8c0a9024d453e40a87d68f87205c3e1514d83960862162c2350589452e3318f76a1b3188486c51498ad2159c2f250ff886a43fa8a3c8071ee60ebc7b64807874a0e8c7c547bd900e1ef26c9cf1f228a028c6c95145874e3da28a1c02b0721444625d91109b2b1ac424e4d93874e450c0528d9310421d7c11383a7228602946ca4f9190f205cc4494d958766365419785ab1f21450e7b88e07223600fc79951418c960b1289fc3450bc944f62538456a2770a9c19c513186de44c289cd02d0fdd44ce08a8286a1bf0db486f4f91a266365a6cacf911b291c6e3c5871aa26f044406b5135828202323a9c753103e1d723e4c8210f9110863108420a2673e4c8928e149f233e448928e12a2630ad4100512d886a1a9c896512f886a44b625a849ca25712dc1cc8435093a119423486ad2253181c3465127810a02bc82a51258066446a6c9c7130fe20dbc2b78d931c22448e019808aa2430f2c88fc229223b1d8c3dc511b86de442288cc6210c3a128288bc6210c3a) (ReplayFast.packedGroup 6 0x448aa52fb8e4620042c652f987560d423adc75b10054bde1da835f25eb01941ac52f38fa64bc63928098a5df0e9c02a83c725db489c03a5113878e489c88942e58cc20b92975c0b302c204ca12ac2a104a94ba612681b2a5cf0cdc18252e5815a043406d52e389e213a42f252e1894a0e8c1e452df866e16ea96ec36b076a0da296dc22d061a1df296cc1c3098a142296bc2f70d21404e01c87b50f661edc3cd87a50e1a404c1a452d5874a0f228a1c085088a0b048a151dd875a47722acc54f0ab21eaa93ec8350d3d49de01f8346a3bb1e947fb805d24ee0264204927c86a3015c1a850398a5e40e28c9c4570f9f464c3e744018c0e1002629c28f18a5042e07588048207042c13081028d3718ec34d5173852218a287bc06723b943d601d808921ea2092570d1991fa1005e014801701b5290e1ed83f694332b8450c80c11485300e87b8088948702fc6014a199486286252cc34122e5290e52180c714b14b4e0788420a5a306e410752cf8f721d8c11347e18c561f844095143a28604da3d3c7a7078d4b3602880db259700a40dc52c98a8e07da570ca19157a031457052c7874e0f12962c15d22814b0e79684d91e294b062f68628a57f117c303868aa57b123419186b6a5770e6404a52178842485c20f4ba18c260a740718774973f2e7c5d08a99059e2a725d0cb9f05a20b545d04ba780aa462c03a4ba582ba0ad459c4b9f95362e7c16d8ba497474aec5d78ba3059e2e9a95dd2bb174a0b5c5d052bb85a60b745cf52b984560b5440f52b7807e022a95ac3a701354ace02a8c74a56300e401b8cc2a55f1a0423352ad8f660f1a811c7351fee0ec481152ab8e261ed41e352a980fe07da8eac03f23a938f630f861d0b3d37a66f484d91c794a9e02a8096a54b11d440252a3905e1f52950c049009a029a60bc2e105aa305a56acb09158a0b5c56a529f874e0f1a94ec3c7008649ba94dcac315a64a6616b8b00a3ff17bc8ff52978e0a20b294ac03f0dfe0d1a949c05500e94a4602880d4a32f00e48cb4831867a20c2947c2271b2648963b19224a51b13442698cc2a5172a1c53d82d714f94a268e390e19fe64382943cf9d1e7e4a164108f9aa507018c040528183de029a93fc54f074a1de293ec157093149ee19b8180a04f05248bc902708a911b602e835088cf119c1bc846ca31f089c3af875d0eaa3fdc8c79202a4f3089c3af875d0e263fdc0458001012d440e881808ea4ef01741a752758882059424c5151a2a2033416b8458a4e71c64391808b00020262938c057069d49be87e8346a4db00fc044526b838614a40f25269836606dc29d9078a4cf039c14781050e561cb482e8769082217041205265888204d2324c0e30211191e323864907213f6e1b080651fb5498e1cc84648db7191436d868aa4c317bc315525f8c761a7210ec6d90642166c10e525d8bda041484f8628a4b71b0492cc30b0661495e2c986b6a4ab0c241984c5994121aca62ac0e318a703140824b838afa11843484b8198a62e0c5c0852716fd314e62a852d0a56314a62acc590a523152929c30913971b2c14b862913960cc2928c36f0f6e0f1a927c3a7249b0f1c925c7bb0135492632286b4a27b10a489e520f82ba10c49078098a48f10d41df8390a48b00f40455243874a0f1a920c7bb222948fe25583c2a47b141c2e284108e9f1d3c3b6431b8636451a91dc43b08c948e61c58464a46f12d48c65235809a0252919c441228d48c621d81368abb09a43bb87450fd6057c283842b0aba1de28c6c3bf2319462e8c5870886e70dcc3e58452a45f05948a351b7888246da916c00f0e2948ae7fc9198a453462c3d947bb8e4a1eea3a6c74d0ff1489e38787baa027404c1a84197830a065a3d3c7a70f6d48963dc83c6a4473fbc0455221a1ea022a90fc03b0115404e2949012a43b089404e921b9fee1d7290cc0072405485e1dd8358a42b0074040521380aa420c3808723012d48461d6917ea41f1c943d8520d83da079c7ec80ad050d482e0038074a02b00e480a5021a042065a8c0c70f00e9405680a84d92301482602284d90695481e02e83ad013148162aa87a8a40715540ff51d9826e476409952018766026a8ffc2910c4d47f623484650c0e191c2f251fb88ca47e61f58346a3ef194418e86b286370c6c09b5019a03246ca8cfc043233d47d63fd8664a3e746cc7f89114a3e313648f7442381f2108a8f7c54f0ad947b62aa9028a3d70a8c12c51bb87f246ea8f4c0af026d194e1c881370ca60b128a2c70b0e2645121f4c41507d1479e0d2802e8f0f43943c385c6a2bf0eac8af51e5803e06e28f1c52f0b3d47867f8809ca39f0d048e751df821a0a1a8eec069050d437e86f8098a3b7158480bc085202d476618d87daa3af015403951d5a1aa02227edc3bd1fb5474e0c28ffc837b0adc15c81bc817b06140ca80bd001d47461cd8209009e02528e7c56122e5473604487290e2d472e30191b0a393415409b846902c61f6a413c15d104d46fe8df9114a38f0ec40ae809ca38b035430780d6a38712fc23451c1807e135404590d5a1aa0d228dfc71f237b1c4c04551bb8aca158c2f251b981aa035c3078256a36f059409951b5815204ec87051b38ab646128d4c3b1235146c6152863281bf00a40db40d981be005406c51af888617928adc6830ce245ac8ad85e4a35b))) (q (q (ReplayFast.packedGroup 6 0x20c1d884c11d4a053476384bf030211a433e86dd042624a423c8916898302140478005066e060425184c1097e3aec76381491c9209341408e9e83a71a0423441958c821a7a047c08f10f6434444a4125806601548a2807481cb0a8430681ab04b5023e44a81d907ae1ae4009801b000a020c05380810106029c0028085011a1c6438887130ec61c047fb87b5253e3aec7b48f3f007e065400382270136023c1b08185226221449438ef7040e3c92047c195030e065404787111fee1cd4003800b024a056c802829501ca055c811822f071a074c04d83b30a161dd43c88cc88a17348c6bd8d3883a7065443f900505660c9c35d81d3030a0ad46658cd5035a091c12793250c664c8a0e9c195045e023c3888ff70e6a001c005812501ca056c802829520461dd48368777106a1cac3f5810903120ae48cc91150d42142c45988a711060c840e98216a09f180c4205005811e1c447fb8735000e002c093836d013535ee4068d3499930ad4198455d8d761b343678925124218248d84125a65604920cac19510fd0d7e02c805b0ee9039639a8ff701c90656002808f032a0bcc82d835e832b15740ca808f0e221cd47fb87190e020014042884511220a5480282ed040e223474f8ccb19920adc0ff836f06e2026c89680ab1af5401682d8005011e0d7e1af904e9af7042402d900486bf1c4c3da87111fee1c64380801300361ae40fe81ff056a0dbc78f912d1af602041af83c71e49413e38987b50e223fdc38c8701010a004c00d86b903fe3ae41b7912d1aca02041af83c71d751576041855d042534be152825890830a9431a40e581ca4cb22aec08f000a08ec041932505e60bb44228891052a08440d381ad049a21ec961889111462234183822d0e321c0438a87110aba1c6438092028abb161c42087271fee0e341be80851d9a34bc7439023015203340ff8883001e0fac1b7859700b2016c235809d114e3ef4294855c832b023c38c874b0476020c0c78199099a0654992887f04220bb417982cd209e4b0e10d8882a09f168c2d0907926451bee3c78330832b023c38c874b047606642668195031e0e3c1be808526624cd4490852d26661bec82785cb0c120b242c28905056a4b0a827c18f010a095c136904f120a0ad49618f2b0b423cba99bc7190e0246ca999c7190e0246cc9995335854a180c12b5333810a3b3c490852d1d96168476684d91d614cc60c7808304194cbe22f80d6a1034204490532d81c602ac995c36d0131416e04181a7041926e617390948e8f27144f0845113710a0601e90f881db15541e287f10add001607e800502220e34068837d02f61194076823b01060a046a88e2500aa416c1268de3030a077401b81950e8e01c282dc085010637cc15a81451277223444183198632413a140c0fd000a04441c680d106fa05ec23280ed050203246d042818286227c43f89c505f2424a076c085010637446b280c98066015404587150e1a01ca002c2a3010a0014064816d014a05ec82d811901da09f41408ec9042e24ec45d84771279032600282a3019209f499640c9800a0a8c064932c9aaf04ec0a18e80819303240028281042e220c077813b02863a046ab88bb02ba3a0a6abc4b301d903266ab8083010a37446e0800505460e341be80c9027e389425e8469215e0be4340900f1c5e101c99580ed265b029408c532b810602146e88e272492057419188b88193020c0428dd1000a032425c81711c4e057443b40c9810602146e8800505460e341c280a502da416c43b84990191355e04180851ba23704151932a800b0a8c0428083000a37046e88d57265709646f985cb056a04f4164888c9aaf020c04280051ba237041c6837d1aae04fc712932b02f611a2995c083000a37040428dd11aae04fc71282a30d0238bc80782f9124205ec8454d57810602140028dd11b8202a470b92891c4e355c992c2f910fd355e1c6837d0106220c87f816d02f6086c712889f101a12ac71740c982ba389a002c23b01fa02146ab8e491d7600ec1d3932501121c4438a8ff70e4e0324002809aa64b0a8c0428149028e3b1c752817b010a0e341be84690c120be43408ed10c66473684589209aaf08ec07e91cd1cf60e9c6ab932526531c6438887011fee4c9e04d809d000e04740fe5325811600fc7344d57811a08ec07e91cd0e22408c74187130f6a3fdc38c87011cf60e9c1c69115013639d443f809d225a001c0ab8d57202207f474482b51fb620347308e8b20f20bcc17c899509460f2286ec38d06fa12dc86e51cd807602a409d91cd01914c8e45588a30bd62244457888d060e272a990c13f1ba12716990844d089e2712990c899089622ba98fc34106864b4a979c2a90dc2427281dc6012075457e35581690939434e869915e88ff4bcc23f531d839e07d298dd1dd0f654c6604e9317a436089a98ad24110494c4e1128293044d444e1d3805503c6444a988c1e90a2a4162343c6870bc94c3e21a83b7261d02ae05580e302494c3e259849ca6174c2c8cc52ad9fee4ab2962c3b125894c3604d930ba4360892983c04f260d4c261c4859ea60f081404a42e5865e0b92982c55b04014bb602b92ed10494c0e0ec9034a603156c0c2858b0eb607fa97dd2fb01351f263e48456a317462c0394443815e451c221905525ff471497ec3fd01ad45563638c348023) (ReplayFast.packedGroup 6 0x127408e84791d9120f62d18817843625023cac2970bd20b4c31e83310f2a1992406c54520851f5e2f7823e8fab0a7c12bc60904ad1f4e37582a9201d1e4e002895e8e8f17bc8b946fb8ed6090218cc0850631190631e90e48c6b0c8435b455d8d82120631d869e82ef05dc11f447f804a004c8e5904303710b8e002838d06fa02140418013004638b476792c3027605040a18e891e5e3efc06a8f55007e05ec23486590d1213047e842a5810a0bc4829419584de18d20bbc7690df5049e0ae88ba811f40b439a820103fa0dc40058126800b001443f8083011e02146e88177115e06546f982f311220bb444683070a1622ac15286030c6a18cc44182498b4e086a0cac085059a0ad449d4177800a020c042808f1ba2431c992888d056a37ca002c083010a023c6e8823b02ee1964002832705ea37cc15a82e30f123fdc8169131264d00161248177218e020c042808f1ba2001416682b521262412002d0c7010602140478dd1000a37cc17c8851122e242448282950aba04741838e2f066222e434087910f1a3894397882f027e1134082891101c2039c48a906707be24a420f846f032909260bb824908fe05dc0418085011e37440028013004604f40a28dc1265e389223fd0c7010602140478dd11be60be4482811d11723f9423f86ed1c5d11fe35d91cb218909260bb8083010a023c6e880050026008c17a90af1be6035c0a2845f1c4905de0418085011e37441be824908fe1aec8e58481028a0ad471290ff1c4e057483189b902ee2302240c083011e37cc12480851ba212044dc82f302ee43ca240c083011e11fc35d91cb049202146e889990ee219044bc811d22021a5c2518083010a374400d838502ae4af424690670b26389c1ae83b10862120470487d300ba4bc2320c6bb239626643b88083010a023c6e88969023a418a23fc2490946020c042808f1ba2326464e80051c5e1d1c37186f10c8212fc25d8e251c4e04fc215815d08fe21bc42e887310d60c2c285447f82ea0ec446188db052a0cc43c8872f06be0414073847e8e8f020c04780851ba238bc32083371be51a8631486670ff6204a320c145097e3892124c083010a023c6e8838d06fa11a4712813f028a1d1c6e08df30c1e0924126808f0106378c00286411c5e0cdc0c081570d4238b43bac3b323c246ca350c0830b46169c1088841210a23fa320c8170d42265212fc3b325f5040e3dd91c6811f023c1c6837d0206097c25f84690d0219f432046b98282051c7244641871a0df42348659010a1ae40a08ecd0c823ac235ccf2d1e2a190601f84c181161c6415bc49f20bd097e08184c1011e472c12f8141056e0e341be846902ea05fc46b88c311a6236c285c5e913950ade047825f028204ec0818659056e142c82f808f0206097c0a091cb0892130400287f9093e1c6c939808b076200fc78a82f905ea22e449081752116190215bc609011e097c0a091cb0206130415b450ba396001400980231e5a3f4c74382f90cea035c49092bf21150ade344857f1e6222e4490817502e620f448b425fa396040c260838d06fa021400d83850a163b440ba817308d2101c32c906706461914359859324920d7475c805d075a026438f90ed20be3b3486e8ea5065e49e2081c4c1011e021408191cb04be142c7638ed102ea05cc0a690631d4a0be48e6425f8206472c260808f0282050c7938fc110f6418c17c88b9124205d48454103811e040c12f81410286355c7938fb9049a0ec4782803d2652022a12fc1030982023c0428ec71d9205240a683b11c923a941268e9f007a022c3888ff70139040e0478005071a021400980230976040c7638149029a392475291c501ae093474f803d01161c6438091b31d9e463408fc3df07f9040e1c284bb071a457c23786bb011e0014119813b0282050c6ab8f271a42347468f8337049209340c08f0502ce00f40c282870c821ae4176825f10ba210c4c58969095e047c3eb872f02060154916808a84bf06fc12f84af12e6219415b82950f261e443c68775105e23340ca89e684bf1f5c3ee872f20fa3fac3c9825f060e041442d479386620a540ed88550396213235cc085122e242418084af0ee20b2c3ea89290c7220bc185869e8c83431c17c891710a2242448284af052a0c1c3c983308983023c0028157098205040a1815d0c821ae47dc8f27097649ea35cc38d06fa0e1425f818108d20cdc36e912f1e5119068e584c102ba023c0a0813b02ae00143208d571cc23a2c35c8e828c83023c260864102ba04740a1814102ae2034793824d1e0a00f40c2808b0e321c040fe487b82fe1a82406c00523963c547ab8f4f0d7312dc35c4641823a00fc04587190e221c047fb932706de0802260c1570982142e28591cb010a3b44320880d10f60be447f90c50642492243dc999212e24cc8558946901b021404780050026008c75281471c92035c1f592951d61190604291cb1da2023c1c6837d053e05fc3508ea5067205341898ec711fe424c234450ba396021476880050a16190435cc1810d430bcc17a90808c83128c25c8ebb074e0f243da87b30e263fdc86b450b810a023c002838d070a3a940a68ec7096e060424e829f213913060428157011e00141c6838509823b2425d880d0302127410d89b9066e1b744978ea505b2252a260c085011e055c002838d06fa)) (q (ReplayFast.packedGroup 6 0xebc28e4efd9dfa3f6c7755095a12a1c6292ec2b5011d494e1d29022a053153c81447db86220bac3ed5251829219748814fef81163fbc8f652198d3e4a8c2574a43874a48622acc2d3044d155e2ab85588f7b04143de8a42a00714dc2db43af875e400a917c0b107f948b625b84351015488615a9304a433153c2c5521181c6332a22ac42b07e204fc22a47f18fe20f0a907c55b030a45f2810c4d52041482e25583caa3cf039c40251e1908209643048466a3a7072c0fa51cd8fe215ca8d8c313067146be014929090df153c1d587a88eb300e43ac84d903ba1e8c437870f241546b618b86b6a32b14641ae5189831a132a288c51106b94606331917b8a9e15ba8bbc6ad0cad45ce0dc802901b945be41e87eb103145b63ff87e90fed457e3f388110c55434e84a87a0822b04548695085a10a0f0a8a2c7ef000644fe81692028ae315542b8513185ba1f5a897c0b3005d447611982370371444628090aaa203447411250fd846608dc2e885e109e606e2879c049021a02b406b4a05a1fa281286ec3630101435e0f681e7050d434e1259290a1a3043405680faa18b15548c247f389a2155486280030fe5431e3ac804509b21e7492887f2a18b47b489c9202a1831fc48f650ab8ab6162a84ec0290365425624f9008a127155482c5085a4fe1eca82cd0932109144e2899058a12744e48c2508ba1da1d7a843c43b0269421626c856c92d30e644b4508180960842833c7ad0fdd06c60d891e681bf005406f505b846608dc0dd5041894a12ac6d94d8f87420e8c6c7502b807e408e91083c6a043061443750058c3e0d72801c4310ef103ce11c8235026d03be07980ef2521400622291ae9fd70d1c87e83ca9fa70de4764c38b0b093a9600c802d0365398612381b487070dd41c185849af7188407c82869aaf19fc9244d39872e1a2487f4d23875e45ba690d0fd25c1347e12681b4883303d420c486f808a21ba68ec3b1241d33561d390d68f2b1b2c3ca48278862209a665c29d24b931561478c54999317a49294c9d80ba484264cc3a5247d1f5e14887d688ff26a423f4b838976457a502c0452321019e033919494030cf4820481f8456207a4fbc04925c91576185855c88db0eb423649f38a524b624f7c4bf255d27ae3768b8293af0a4493049cb82ca45b23fbc5290fed1fce3f98348937b0e6498347d585ea1f524dcc6e921d5263e07890d889cf159c27349798c4228022a0c5ff0a8125de11783c692e70d041c842038ab6080a4b4c43b14b108be87e8348840708b4117820292bf10ec2344933807e24cc801808a801f003c390441981e2106497f4947809204448884231846208bc01f922d24d9250621a84b708c924ee02892e8926708b411781fc925345dc93b4921857a058c098491b888204ca48ac05d075a434c800491189da06da479c2af0c6523a6975828691b70eec1c848d18f663fdc3da8755119b486404d445d88ba0e42461c3eb252923061c888b9868644fa42ec1e310ba40aa459c54d07661a5c97d48a384121612446c36d078921ee300862e90e7110491742c7873248ea096c12d058d21be810834890d7077402a80370e1201d204cc3b101311c263848ff70e161d548e9485da3021e8a0cdd1890335216e17891ac8faf1f5c84391fe90ab0e6c04a4851815e04c2421c5f90481210630780d123d520f62f5852d10470a6c3134817853a4b023c9d05d10451bee07c816a870b039c08242a58efe1d9a124c0bf218204020bbc91b0f260e144c786fb13de0a5c15289f30d96205c0bb8977060e45ec3c98385131e1bec4f782a513e61b2c1248083102e08444a0821b031e17a414b876b102a1f5c313895f0a4a165c0d385bd07ae23a240bc6fb13de0e144c782a513e61b2c2f482970f2615ac41e89f70ee225dc31e8816907b17a431d88178cca20a43c7c8150c510a9604182a50afe0842152c57f04920e144c786fb13de205c0d38793052e063c4af87d70ed21e3c1528977060e020c19886cf13ae0f6494085bc902f020c2bf8a0504211bee12491cb01060094009880d0372084437d90f104de09b410b89408df7168440b43858492020c0128013107a0e144f787d30552411c31986010df608342a281b88df726f44f9895f071a0df4042801300460ba44bb88a301ba11ac22880c71c9605cc08e88d0870b20f44af879304920e1417b82e913e625dc31e817f114627cc2f78291071a0df4042808313ae11a4364844f1c6e3b5c333813b0df620a21c2c83d0492020c0128013041a42540dc817f12ee44ec18b8384907b09244dc829f05e625dc19c831702fe0e123c9c2cd107a263c84a88a312ee0b543c9483d81060b34109857f13e60b4c4bb83191281092635d883d049225dc48d81778ee227dc15289f30106084c10882cd05d20bb40c7898f12be0c2c14585f502ed0926124898f107a020c48d83370425092648d8307107a1aec041821304220b34124879106620a2c14988428493020c41e8211031e084c16686bb0ed6205412489ef052e1f5c4af82f9034e27cc47985e90c4e2504295821b0b2e27aa124c083107a08440c78213059a1b9c4f9824911e6069c4284249810620f41088213004a004c0ec81b9049e2504124884090a3257c14585f5047d21362fa8240908723cc0d3895e870b27dc4eb838d010a0e140b988a311a2) (ReplayFast.packedGroup 6 0x453c2574895912a225c0174b05960a4ea45834b05960a2a442938a92960b14ac2968b04a6130dfc98453b98d921afc5884afb8a4a147c5c04a8f95fe2bec2968a8ea2fb001c8be53b785b24eba9dac37506f212729d9cdd51e51158e7988f2909523c92253c4a70ac52c4e3618b12a7632bfc58086bd1605465603483bd23291e4e22587930cd14ebe3648f30a683375c6fb81451c65390e0c581b69b730ddc1c384649b6f36dc6dc8e4302924d026dccdb71b713b560a0814d1da94eb61d9854f107d2bbe5768aef0d922bc29d5c47d021542d685a8f171e5942d6330865f1eb936de9d590b51b6e05146e150b5827a42d29d5c1471c853c9e2558f26a7532c2c2948a9495bb2b4c56c86c315b94e9e228844f13750b1618882c4a70312948f241cd86aa10820e4c1cd0391072e0e59380a6f704449bd53a58b3608629d1c209036d24a621a8928a1ab00e486a9122a7430e9c46883c8a73f069c12b41c9839200ba9cec45f07fd210e16a80bf1085409e1f89026a4730dec91c51ff85524c128fac5ef23fe47d44095397a73a4e5c6b9539d83be07746d652dd9db20ad474c4489981a0b3c62044238912108a5d3c27b04da07ca42ec15d174d1d3601c885c832f065c3a690089183481c3dd92dc8aeb19c42ba8683118148d60b3816921ad46d604f83649fe746d47f992c4a097181c82b4bcb8736082c91a4bc18c1610142ef904a977f14b40c8874e84af0a8412b4b2784660a841434b258bde42f48ff4b2396462efc592847d17952c8e5e08b2308ea2c9a5e0c47708f22f02385c70b00e94e6e3da8824a6ff4dfc9ccc1dd272f078c784537f9afa077c6b551c38d8a4dfa289c397238507a60f4851292d302144b44795860e1e529cac3b32015498e25b9262a71b13a49c65131855244c218dc0af063545b62fd916ca45b05a491650d180c2434208fc601023d466e07c919a9a3331ec68c528f8ad64a3a329c0850ca506f611681bca3fb0e2c8fe53938c9a0e42944c0a9027e4a22931c43524c54e4623b8f28a71f00040018ffc940b28141e3538d831a145c265538b8e86057a8ebc3b3013940e62cb9038a2eb45d48eb519b8912466a9c4c5df01714e1e8e580d4a70b14042a783ab0b154e0e2cd83210d65178e2e485e321ad4e0618f821ea6ff1af43618c40a6fb3f047ab83f11d1537ae15391b09bd337a426884d51bd54dee02484428443088404d42c1888a0b028e1c67d23854de61df859f0d4e16f246dc441010a0d0446d53779fee4802264c1d10992147a9bac24102a21cf43b751318de614ec318474f8d9644c20f2c23f0e9e07928b6c28f018a090a86dc53b1351175630b84c522d917262e485d48bc7178c2e883fc9beb12a42b14dc980a209340dd4db99bea36e409f8dc8894f129c7e084a51f41129e25384a91f2d158e7e48f9909563ee2265c5630995404e02b83a120260f1a3c5c435231a436c3c551e5a4021eec1e5448b809647940404485891612141c8512f809606dc15090d700c644ba1f2c143011103d61f280f50171026602a8098a6e718043195371807a49e29b7c37b06f20c5c9b6c3110cad31ee63d8ce8a6d7490c3da90230eaa4da60019010a04b0124812536184ee09ac0fc936119494d9e01f9032a6cb00e49775363a12206ca810c1df20414d8611b8233009e08240d9535b83c64bba63dd35b249a31ea9afd2430f764662926c3a700aa49329aec561072e491a9adc09f2666326a9acc18503ba4d5e8088753044933563da87b30e263fdc66a5355840e0bf290dc51f0b3d088690d8220a6a70e9c4688824a6a33fc486241999906077466940478106011a020c18500820662023c04723054d3e1cb91cea30708dc11c834123052b3657482d715992156105885481e710ec079534d801249fa160c0af058204da9a5cffb1275478615191e0a2cf00cc0399167243d1a1e1cb8686a693000c901534782763aea11ec903032224720ccc23d03314d169a28dbb008237729a2c03d0076394a9a1c0451bc54d0609d8ea69a9735246a582869c87390c0a0814d1c951f0607387c0a67f064478446878d12257a33ac6750d0d4cf65718b010d822c0a99dc2dd154d4ce61fc80b101ad4576220849692530e4c8ae84b30f3224a296ec3a1078902de05b8402a50f00a409949738f3603041a34369a5ba25cc1b4515d876e12cc9435041a3323f1a6d7c5fd0d1d36ae8208dab095236ba34ac69502650db61b6836f22b943ce02490f301ba08e4143513d895243ea3e7c03f029a1f3c330913ca66700fc93c52738ab649ca769c4b31da54cc605780d4a65f10f4250532d86c20d5a995c689072e16122eac5d507f94ca620b8498a64f472c31985ff037149ce01f9272a64b08cc11b81b2a6473be45008e56a60b403c319860108d51ba637491ca9d7b05340a08ebca5f71ee492152f1874640aa975c4a90785488e9118572a5d33f3c6d48fdb1f014b963e5845886b701941ad52d994023eea63fcc7f18fa0a1a961c4bd072611a28c5c05523154abe26c84d11e114a8e0a3814d1d254a1e21a91dca207197c0a39102a5030dbc2b75279874e408a911c03f244549de7cb83f11cf549ce1d9883f907e022a466c08b0e321c443808ff7119949be93783c68a3b055c0c0408f856a0504047851ca4c31e6c49445898c2a185c2c443af8276)))) (q (q (ReplayFast.packedGroup 6 0x9e42ee81e300aa06a41dac3b51a95177611b819903f2149413b82750b56087c5af85d104d632041dac5b10c620f5c418423783f214942d58237076a320c69d8c730baf153c2b687ef0ff23fdc38d92010002022a1dac1e300aa06a48378caa846f07e429285ab0ad6014c13b8275043e17842e8823709e64f2211bc5250b564f2c11b84d319a64acc0d442378ad614942e885e109ea4f2c5b4419996be16ac13b85e10a46175c2d7852f09fe014c0cc8047197a01ac6a48cd107664c02035c5ab046e32ac6698cf909b201aa11bc3b30a9e162c3fe871321da330c64391f1191506665af85ab0bae16bc29784ff00a606646418c810766153c2c58b950ffa31cc87693c918fa31d20ccc2750bba16ac5af85d70b661acc2d7805304ee09ac13c83b51a96353c0cc8cab22461c447fb8719093e155489692a71ffe0ec40ab82368333175c13a85af04f209dc1358d4b0a5e4f240cc8cd32562345c67c41f980a62d7c2d5827704ea09ac13c81f9125e16cc2d88d4518fe350c1d9919900aa4c3438f872327961c4c8768763044e448c65293c9009e1334992857322fe08141698cd6876b01540d483b5044e07744a7492f83f216ac5af892f19062e540518c72972b49cc63b492f83f2014c2d58b5f125e16bc1da8227044a0774699894fa3321c7c391871321da2004891894f0146321a4a7c94f0a9e4e545ca8cad22964f225cac6c122f5253e6a68ca9065e013c7968205264924be02a85ab1a8a16d40d493cb26c249cc67a43b580aa09d42ee86b304ee09ac13c875f0eba43b47fb9199254e026c6a58d4f02ae0dbc1d88fff046f35049878d3c83f302945af406b8b5642546a492731ea5014e5af85ab204a09ac13b805303f24bdc0ec8275043e174411b85b121c60ed4035883197ca2e545f3857b0a4e2f8a1dac3d716bd08de2d58b5f03b2014c135827703f2409497b806b046e43bc6838d3f205108de13b827504d609e46a58cf909a220c40508caa80d724bc68240538b5607645af85dd0ba209dc13a826b04f214fc2a285b30b5e1acc87e81ef00a6352c6a78c8300d60ce43468cd9065e197c1ec8c4723863112035c06b046e32aa035c04f040a416a029c5ab16be40942a3806b076a0d6402981d9035108de818912283530ecc986406b83b22d7c2d785ab0a7e15142d990fd03de341c1ec854f04ee09d410f827900d6177435981d9044a1d7c38990ed0ade028c11b81a917362e744a7895122092e7635e86bf17d92e6e6569123190908de11b823303762e6c5ce80310d7a022c65650fd84ee09ac05281f2a1df24bc66d4d07925e341a812c5370bad351e2bf86bd1335346624f91ee9a2f13640cb4589874a153c3f787ad0b121fe43b28ff7272a480404e822726260c2c9a6847b06be18fc93e4d0b874a153c2c48ff7272a480404e8227262618ec185934d08f60d7c93e4cbd8096447263ed1f118ed2d961978226847308cc11c902496bf31ec6854753a3661d4c111492f80ba0eb498645ab8b5616942b58c7b125e32f48e88cc710d64f322d5ccbd125e4f1c13b826b16be34649e68d430b5607e40f18b6510d633425b2cd4d04ee09d413582370466013c0d98205042e0ce4796832f16c92d7e65e892f278e09dc13581f91a8e2d7c63e8d1700aa0e9c87793cb261943be9e484cd16ff4024877809a96bf351c65e93c7125e09ac13b81f916be013c87e4b5f84d609dc0fc93cb0ba2178427a8b7f01060d9c946834116be024488280532226493c63c5113a5621d349778ce096ff4a345bf4d47814624ba65ec09f125f4f1c65e8d47193631ec68b892f19fa01741d69115261a1c7c9b187130eaa34649a4808a925f4f1c65e8d47193631ec13b8275042e24ba0ffc3a70aaa2334001800103fe3fc67f892b4925f345c11a910d198e012c8c1808511fe24bc65d82b51e4a081c68c909509a233826a3ccbd1a8e325c9268c729a8f32f49e38d4718f64f348378d169a8f32f49e38d471a2e41bc63c4d47a78e351c63e80332789351e9e391131a76425265ec0a51979330e0459245007e330a65ec5ab0b4a4f1c65e8ca91a8641bc9e64cbd997a351c6399095a0121fbc3fc8ff7205a1c6c845d38f0115351e6a38ca5212a448a6a3c1e3201234fe8458224997b32f469dc27704ea09ac13c8c7f09a231da65ed3d1194a448c38c8711093e15547fb856f0cb24f446a38fff1a760e4c0798cbd258a34fc8a9c4b322a54f46268906f19154f3e3af875523094d8e63d8237046607640ef8cc700964d8a9e6cc7b18f2169464053cba73209dc13a826b04f231fc0ef8c74a793013c88e53c7a78e16842d48d1911a30e9c46853c78b52342a9e2c3a71199234646883c6a6a34d4488a53c3892a0c8c07c86b50bb610929e0c48f22c54efe60f811d169d1bfe1a284f90b5a13ea1a5c03f0dfe0d2a9dec34306ee11a420250b18cae22e2721c3170d6937fe327901e8f03372c6ff813f1b751d06075847702be1d0c3a087c30f0210442e182ba9033012c72143f59032204c3f190b109c217141fa41f5871a0e1c01741c9839207d2721c1e71c854eee7638e4902924c82749ce93028604fc6e24e939c6e04ec749438f86fa0e3c2c253219b824c8471253a986ee0e242c24ec987064ed4764849ca43318ec23c830f24310aee18682baa29f11e41878480895f) (q (ReplayFast.packedGroup 6 0x1fdc5ee40918a5614a46134079862e1b9466890a3214e05e40b9903f27061acc51885910b26161c35a926508de0ce4144826f04e205fc979861d0d2e014c19385dd144e02442d0857f0af643fc03c88b91412123c6ff8113231209a49cb40798d6a40fc3598a310afe43fc2bd85a10b4a161c2ee859308de014c3088079048609a604f820c848716842c98587272e044c9e082428227070c3f48113160a14ac637844f18c5044e186822d0c2e28ec52480e30efa09a43f687c70e8a141c0af85c5023a104457b40798c22179c87f81c30b0e499430e818f23a229b424787e914de029c0368079037200a40898db7158a2c1456a81e494df2e047e78ecb023a2bba536c3bf0932090e8e790d881230c9c34b86e5062e334497990a302fe05e419c828927061acc35a90a702e640fc93285870bba289c518861d00a6084c10780a3012244ac2de92d709ce090c504802d117213bc64542438a4a063c0e1830d045a185c237861d091e37fc3f485e709de28ec52480e320da1d9c121823f017e2b52524ca6f144229945368a458d920b847984a3b94920c34116861701c61df413487ed0f8e1d14283815f0b8a04742088ac08fd3070c30b87f70fda4b6c07180eb0fd22912518c0930b02084a3f4c7f70fce20443f487690a5206442fc823f05aa275c5114a2796c2289c5b6852715120b5408e8f311d5208a42d085a90ebe1d8c7968f2521da1ee41e583c70d924a02513ca311e6208a43b08a270f5e2a545c38a3b0da204742278cc2944f289c5b34a3185aa0b5c54b908d1521289e79886c904521d7c87685731e5a15fc2bd8b8e8bbb177453a8b1f162a2c6451382d51e622b5c36485271642423458d45dd8bba29ec5188b4f14662d5c54280bf0af6423416a8b5b089e2a044264a318bde14ac5188a7f169628bc16a857b211a02fc7988f2d16a2090432e8a818ede1cf40aa8087042528c65188a81211a2a1e543928b275d28c616a8f310d922b5c518908d14692b5e2f780bf152742f44eb4a7b966a2cbc5988a7b211a2a0e9db8b368bbb14a43fb87e90fce1da44088a830bba2cd2541c5f9032208fc16a89d7150928e6359859327061cb451c8b59163a2ccc5418b550a5a064495c4a3995ae2a4c5b88a39171a02fc42180e320ed2b5e5ec8bef17e206442968a53a5722ad2396cb3d17fa294c6148ad716ee307407185ef017e118408286c90e5a30ac3b48645211a090c0c88c24967b40fc59e4cd1853e0bcc19c4cc3817e17d41709374997b0f4c656c53d06c532a6264851f068a00ba466c65d095632a22dfc3f907f64522271c8cd0007155400180012035137e26f85bf09c52ec616b8a98975b2eb45d847f189561fc48c3410382064b8233fc67f049a081c9734cab874e43e2654d11b21f10c7618e82ca83a712fc0e94ca582f60202635cc6b268e324e01d92789183164c37b477982ae2302004cff70a9e1de4004920098d704ec63580a51ac931b67e9846898d704ec02a8eb1252a03048b34c4381163fe49004bd398d631b43658c4297a304ec0a48ec6979f3a040a18e48878739ec74383a7179e3a147ed8e7500ba492c1e14bcf874e43041e14baf818e09025d6cbcf175e1af45d64bcf8d8a1b045e74bb197a62ec43658bd099170a7c15381b8990f04843bc4c85a3b2414a641cc7f040e4ea2640c2071b9119de30383fc8cd719ac33b88b880d7082499a903f00d6265a63fc6730d0a22e263ed3cf044931de304825898eb02a421583f1233e1e643cf87350e521f2c8a84c738c8e44a253bca7705862a6a623c30d21ca057c3a28784911b10d40e944538f3e1e743e587b7111a114a622c00124512fb6032836101012f9e913929297cb1d548d94be39fee026a5cec6e10d652e6e31e82ba96230edc1e88390960702c4028824d07f2037257fcb0316221b1c57f4b038d8a1b3c581474d83c64c2a28cc0550e990d66034851906b12e6628093008f5b0154949871d240116263f787f9093e16243d687650f724e5411386c725a92e569b4808a96d7198c8c94b6984560c2480387be929f112c35f92188f7b039c26184490f79118605f8105213e1d1a1fbc44f05c2031c1fb445d88c21172350c29d0bd21a82497c29724a9142e14b85ed18aa41cc867426581821b2c2858265199520e6154863090630c5c8b147c5849a01448b947bf8bea0b7411f47b18c0223ca38dd16d20e6314a084c0e702111b7623e830f275612043e288388be71b7417a83388bc3180c69745dd8bd618aa083c0e7020d16ae300905689eb0f7c90b43f78be609043b787050f7e20b41fb85c30ccd134e266834a876b117c1fe42378a9e0ecc3d84047992e011c67e40a1814245ea0fcc529267d06666ca91228143127c97d406b8d7a267a029c27704ea16ac10f8b5f0ba209ac13c819903f2149403583b500d616ac5af8053033207e411b92f704ee09d410f80a109a6324c9398cda89a714942e8826b0a022dac5cc8d2d0b6215ec3188bef0a5a2fc2050cb5f014208da035c5ab16be014c0cc81f9046e4bdc26980a10ad614942f085d109ea40a42798cdb197a140403544f58fde1fe43d693770e364e14000808b1925134e13b8275043e134c65e84cd0142425465544d38ad614942f085d109ea334c0ef84d316d108de11b819903f2149413b82750b56087c5af85d104d6) (ReplayFast.packedGroup 6 0x24f41c844ad87a2024c2c0839c88c319746ed4289823a11249618469012616042dc828918d602fc0a98c0d0e721dfc5cd42899c8a0f0c053424382e605fc84b8b2a824304d40bf83170dca05e4193802b00320ddc06a8469048646b435985cb0c724ef40908867119e22844f289bb018204749d38e4a824311bc1bb8469003200ac06a833b026a0a24230844d095e236442588bf0bea0304147884d1d22392c3b787050242089c3ec882d0eba12b493f8668895f1134852811d10b2030472544619192218c08e85c48513211c7c8888b1162226c1478c55018a41cc426424386ee11a400c802b01aa04d42cd893f0486221c226828907ef031c06088588513392c08e88bc848724fc00c802b01aa090c46c88791096232431e93bd00f2180446a4243910e0ddc23480190056035408e824310ae02fc4b289590c7a4ef403c860112c5090e725844f1299087e7a98f3326a23b7a0f2d3a11ea5044e43e888b03222292074c5f903220792048c17300de0ba404880e9212e2f82074c0e9062e1b940bc806f05ee0ba4668817f0226179c2e586012706119c06c821f04862aec6008bf917ee113c133c0c11d01090e03782e9059a090c3b7870318aa2f6a121c28f0482433c05f8ad0843f18042338b2d167629f45a0844f017e3a02089c6e5055218ca074c06f05d20c5c372817919a2024452a82f702fe03a452b8a1714a2113c520846701b2293c0638e8081d30aa49b94091862e1b940bc806f05ee0ba466880e90d6a4e0c359846f0b2605fc51e82cd053a044c0aa8acf0122038c59c4091853a02446008bf90bd21b2422784af0c51044e5ea8aab16c6044c5ef40e980de0ba418b86e519a203a4148829d148103a60bf80e8822717bc05f852b152503a603782cd05d20bdc18b86e519a2044c5fc8ad3167603a4528415580fe151c96482072131044e31c85cb0bb60b340898abb15b6285c36486a10e8e1124225881315a21da442680bb0809044e31c85cb0bb6044c5208a570bde1b2422783f70cce293c414876b109a02ec201411380f22d0460080e981c602462f790b880f31b2422786a080df0c5c3728cd1064e0ce497990a302fe05e40b9826f051240fc03c864f0c8a04d404880e900de044c0aa8bf915a62dd452880bf0a56038c121415582aa4e94555415582aa1774520411382262c5a0aac0e302aa2dbc600852b0bd21b243158f3110361c0c082813d1da1055605f846104861b242958b7a80df2ffc52a8b79183e2cfc56c8c2d017e038c22782e1109a1dbc381873d044e04040aa875f00de46f2074c09100f21914326864f062e1b9466890a3214e05e40b9903f06720a240bf92f301d2087c8d6859914620e4423489df0bb2129a10fc64f026a1914326863908de1ab410f92c301462c440158019115a03546db421f8c2e04d42dc85bb0ad615ec2c0852508d2087c54a8a85160e2b2451181c3032213142fc82690fca137210fc267043e2d3c9df8a690b8b038c623426785b20b54608421f9e623c9450784ab023a2d5c59a8a3316b617e442192970cd103a604883170dca428c66890a7067209bc03c864f0c9a191431c85db02f205cc144827102fe1cb48d680e907a21712074c46f207e04d4234877d079e124c2dc85bb043e15ec2928267103e288479880e9145e1b2451a40e99e4a04746238eab141e03a48f24a2185b20b545264a0f9e623c942558ea6903f283c5108a25142a064416b881e84cf08b430b826715662a1c18680e3115241b4408862b13ae17ac56248a983862a22134c0e325b5099e133904504d22cbc5a382d5147109a654182d515ad099e13381c304d22d823bec49907220d04210472d8c8a1934327859b0b3228c4356839108d21764253893e8bb31694263c0a30425024618b86e521463344853833904de01e42ec864f0c9a1df4322817902e640fc144817f25e6131c39680910b3228c41c889fb11ee27b429688a881230c5c3728cd125e6428c0bf817902e60ce414490a7207e09bc03c85d90c9e19343be872d098e19148d6846f0fd2160451385bb0a4a22a41c88493043e2f640488a2d161629c46308a39817e499a516c0911e6228b453386c914e528b60488beb0d922b5c5864a2787ae2c445c088a9915227ec4fe886912c20b6456b47e98b7216d41eb854a8efb164c92b852306820eec1c88b110b8b16042dc44c7862e1b9466890a302f205cc81f8339051209bc0bf92f30b8a1cb42c9852f098d17162bd80790c8a193432783170dca334485190a702e640fc19c826f02fe4bcc2e291ad0b6a16e4292852f01462c4410f821513f625840c78a528b8b04d42c98a31141211a445489fb13fa0b642e24079862e1b9466890a302f205cc81f8339051205fc97986b527061acc9328593146201e43968a390af6423487f877d18ce303c5858a7116b231c422780910bea047405f93748efb2fcc2e282d905ae2b1a2e2cf311e5a19743648ea7169a047457e409185aa0b5c5864079862e1b9466890a302f205cc81f93830d660ce4144817f25e601e4048857b211a426c5b98113182a14ac2e28bf48e8b428431545c58b8a294450b85dd948a295a2e2c0e3048602fc5554269817e090e4eb909f0209044e5968b3f14fa28b45a0852b05c22b5a048cb6301222f842c3811317f61fdc2f5915e8227161c4eb88110fce))) (q (q (ReplayFast.packedGroup 6 0x3c05d86e500f220c4237848f012205e403782f7059a0c3408e8093010e053c39c877f0e7e2e6c0af80eb14c5024e048811d0dca05e403780791062123c0bf82cd01260f5c08e830d14b61d0452e4093801e014c30e831700de0cd403c83810dca20c4247864f0d66164c0aa8173270611040bc8cd1064e4a8405380d500c64344014828703ae076475d8eb907420174110400f80de01e4372883105ee0de487f8441012601b404f81e9001d04865978c0d023a038c12140c3a4ce2ca2007c3170dca01e432786b30b264e0c418846f091e05cc048822d02f201bc17b82cd19a20f445548a1314f22ae44428ab515620a3c071830d0c7a311c93386490246030c395905d20da104c0e281c7001e4452049c09300a6187418b806f066a01e41c086e51062123c32786b30b2605542c38173270611bc17b837921fe1104213838b012205e46688327014e082c102937902420e7453c852507a22aa45098ab515620a3c07181f304d21fb43e3923c83e706fc0f988a887a3185c30c8af8873b04741ce83d1027e395c73f93511ce50f468c78fa4873b04741ce43cfa59e20921cec3a72631055687b835c824304840aa8d611d3607741b9c055074e4c320aac15526a63a820aac3a102aa35a402b81dd261905561d0833f240a4e6a090ce9d1d824d4475b40938dca01e4327806f270620c417b837921fe11041eb80a303d22ab203cd0970dca01bc18b8cd1059a0ba417b809102e60484049817900f2029c1e883cf039a4b0c0d78155117507369c98c58835f008c00980d48127082c05180930b710556085817300de0ba409a8091023a4eea03cc10b02aa0c5c3728cd100de0b3417482f7012205cc090813502fe05e4052809f035e4b7c2de858108d22824011801301aa411c03c811d039a113c4a5407991a6235c424863d00f107367258c6b1ba506be04f806f014a042c0aa809102e605fc0bc83170dca334416682f7066a06bc0e642498e7a054e0a88c6b02a509165158079166d07361748135066a0bdc18b86e519a207342c085a108d21acc0fd80d903d34c846358bce839b187402980630b7216647ed8493039a0a1c0f48210839b09142ed86ad094e107423390d10399091630e86b5265217920d7c52500da18742e785e70b961ad4359846f0b3216847ed849921021084070824504920dcc0d7829d0e8906be51581af14990dce60881af16690926029880d0a864a0a122c245051e0922122ca29035e28fa121c63d188d06be31e8177823a311a085c3170dca334403782cd05d20bdc0488173024205fc0bc810b0b3605dc2e586b5035e284c2cd80930b22090c12280a711062c42122c5910b36164c05293790b02220c5044243851e166c2cc84990bce173c04985250b52090c053806d1fb610840708745156d090e2d485a1012618042338461073a28220d7c59b155105de18b86e519a201bc16682e905ee02440b981210216024c2cd817f035e390c31c8177110628241e88aa900de0bdc12186e50b7a166c0bc82cd2216284c292828f047e1da4409862b156e150c55641778b261b942b5857b0b0216845048839111222bc45388ab216605dc29391f4835f0c5c3728cd100de0b3417482f7012205cc090810b012616642c8859b0b2605fc0bc861d00a61ab424c824507be17940d7857b0b02132c0128a08835f06bc10840938106024c50441af89ce46249bc81af25862c445e0802301a909160b9817f021616442cd859302aa0c5c3728cd100de0b3417482f7012204840bc846701b209141b985a908c22824049839c8927139c108446181062114444887711320844071818f0e350dce233883926f22c4444c90b326f9091623385930dca15ec2c085a1141220e40bb88a7138a22ac85985271fad042e0aa83170dca334403782cd05d20bdc0488173024205e48d686b308de176c2e586390c9a09144228a25142a283458885f50b7215ac2c08d390722124c50e83fd14361e4c08542458dca0c5c668806f059a0ba417b809102e604848d686b30bb6172c326909708de0b345548883162216e42c08d390722124c5589267017603142028aae848717e42fa85ef161244c4587415582fe055484b8ab2839b176c2e5840282ab01bc19a817f02e60c5c372817905ee0b34668861d00a6090c05d8245145e2cbc5a89097051e0a243b78703070a2d1c08280e1050e2d0c06c83df084201a41eb8155039a4a847fd81d6848b0c5c372817919a201bc12180d907d602ec0bf809105ee0b34186811d048a29ac60689e301c6118439d87430f0605440af82bb076210a4321837288c30a3c3b58241108617bc63290db18d10916048811d062e1b940bc8cd100de090c06c80bb02fe0b345cd87830ed6118452385f5109a091414884ad14d111863b580910c7a0c5c3728cd100de02ec166817f01c6311c23791ad0b362f5c144c28f1099090e14480910486047418b86e519a201bc16682e905ee05cc090813502fe05e4535863d17361e1439e85c50b0211846358e4f02a2197472644618126054c23084ae8b8b21943728317141231648d6864d08de0e44623849301d62982257c0930b023762256c6012262439c5328191146d0a260488243023a0c5c3728cd100de0b3417482f702e6048409a817f01c60a2425684af235a1acc2378639188d12be2cd85910b32) (ReplayFast.packedGroup 6 0x1b244fa47938a4a1cfc0fb872d0f2201fc397c72f134d1e46406873f8e5a1494016801906821cfc2bf87910a5214ac4f889a720f221ec0dc83630a5226fc4d389f5070e0ddc1e989d908c6077c2258ee28f2314941a088eb0efb0f5c1b1473f8e5a247429488de8e5b15ec27f873f0a4a13e4396476d8a5626ba3a2c44b11411d0e18190a28e7f1cfc2d2857b0a4a243c1b3c34100fe0d9a3a0c9af13661af44db473f8a8215dc2bd852506921ce42dd473b847e24d239cc9271246243c36483d312311cae39588fa8a030d0478985011e3513e61a2802d003249a42ff84f88e5f149c4d745d184d6174431847058e0a27f2396c923123e14ac46f472b91ce1b2c47c470593f61b2c4c946eb930a26bc36589b28daf0eb427146a18d5a4b8a349c8a107aa225a333c05d0a9e097a327d1a7256d192630481b88c870e1c015889305c232144cd463392160b3c48146198c3e09fc141861d221d17768b787f686933d5c2ee83410692149430c809f06ce192431981f70c86077c47546498a4a17742de46439e063bd48098d768c67082448746198c6617741a08e23262a38521a4c619262a0d2230cc3490c320d047c78f950b4223447c943498c3218cc7ab85dd06823dd47118fb31f6e027c6cf83491e0640542d08fb486933d5c2ee86331c46027c6cf803906823dd42d08fb5222a1c7c390879b0e1a0d2494984cd03b217743198e2306823dd41c3802d003200ac0db8205193a3cc4159813722ad18667ab85dd0b0e1864036803926b2466405387ad1fee07643d992430b763c0c2dc802d003213b49d14619876618cc2ee8619222a3fdc3d983c71b3e027c71146338c863d5c319864d19261922326c3ad007e49ba324c649003200ac80e4649810e1774053834306820444969817b02da01f47d0838706fe12644d189a5118e11dc6498e948c870d047c046418c1e100a319c5dd1f4118b61f8929c8c330d0470a809f1b2d17e61a083628bbb17e40518e2f0bba16a47ea922b224517e60518e2f06823e042ee8f1d1f9d17760528da88bb704f40218c748b8b181427945c380320d0c015811125fd1706449896b05b2266a2c8c10d00cd040607181008a130e9c1e387b31fee475c9038e351fb6382a27ec065265913de56682cf05ba2b6a26eca9926762a72265c08508764d3a257c16524c912b606c922f01a9124e028824d040e4d2a247c54124d1107e20f88db084111861f8844f80aa465a209c1e3024910461d8912c87c30e8c97543d197a2432c73543cd82ea04ca1cec6eb10710e2e93b8f3e870b10fc97142ab98f631e464b90d519c109a61d88429001906a60d480012065095632285fd0dae1a32122c2f50dde0a7c8d842438c961a4a11fc94d0d962522110c3e107f907ce2f6862a839317a4364862882a3039c62940ed8aaa31f2069c0d3019e317461c80ed18be054460486cb0bd20a5c31486cb15e60a5c40e907d24aa2d140f986cb052e207483e9255168a206c381826506623124183860f23362fa460c8c4b05da0e1405d825904de43320a8cc5d187203b462f86cb0bd22bcc06980cf052e054431381c9164905460698af301da317c0a88b4518ba30e436585e90442033a0a8c52518ba034c57980ed18be08ec61c86cb0bd20a5c49787910ed608fc120818f017e297c1218c5702a2149c5c28c5b05564c72121c5250af613da110c747052e204c3b48241017e07ce0b88a5e839302fc40e8a5f20fa05c492a8b4481db2bcc06980cf0dda15fc07681c91892117c30392bf12fa306431c8c5d181217bc0678c39052e13f405d82410ece1dfc15d81751689072662e8c39019e034c0768c090bde2bcc14b8baf0ed2204c315857f0dda14940aac3d90b7903b62bf86ed0cb2128c4db89b50c120be434689eb1e5a191c1cf83cd01da3c92069c0d31871033e61c8bbd019e034e0698af305a20552069cc5f05be2bca067cc51187231740f98c09019e207483e86cf052e0cc41838be918322ef4176885b0dee3cc2067cc3918a21b3c14b89b7136a4b0462486290c5a17ac2928c5704422e1407282a10356033c06981c884430a5c31485eb18ae18b42958c5b20722fa20f9cc5d18a230e4367874718ba30e4628822114be07cc3678297103a41f492a816d168908860f985ef0d9e0a5c3a388130ed2090405f8af283e70b6c57941d7874a42120e3c2f9273d07162f5862682bf069c12a41519812064462e852d177e317c0a887d70d761b3c628812118b62fa42cb8bbd0afe0f642dc4151977e317c1678c1902a22ef20aacc1902a3216c5f4409181d611dc367892f052e1e4440a87c30121053e2ff913082430a4c26281c3032217e411f87670eda1f9c3f187f70a1213742a783ab2016419c2b740c3a5560232049c0e7070a1cac399905d103a024620885c10c51003e03786e500f220c424783170c9e02440bc8cd1001e02ec9c1846f059a284c55492671561024618b86e502f23344037800f01b202ec03c883108de0bdc247833502fe05cc04882cd0126030c186811d01c605dc0af85c30c7a1d0c39787c3082204141478c0a81871b94418846f091e0c5c66880c3166e499c5a440c3862e1b94418864f270611bc668863d0186048412293731669030e418846f091e030a049c6e502f201e4327938302e6024c51441238c82054439e87848127)) (q (ReplayFast.packedGroup 6 0xd9229fc3450682165c7ef42ad843207640168019212201ac10642a783224b72035c17704320d24153806b12a90a9e2bd89910afe08240c882a71db101ae0bb857f133615ec4c885f10412086413d834906824cd403589970cd225ac364822d0c7a26341568323091a0eac9e192570b0e16844c489930baa3ce42058f5e855b25ac1c3802b118a04e42e0889304af047475141778d660ab41a481770a7e20ac2a18256881b103450586c713c9103636686c113d1095e4d986c1136d05de34b86b304320d2419782ad04f616840bb85330a76095c36689fd13ea04848e5896484af0ab435982190b4205dc2a18349065e0c9c20689e502ea095a206c6b304320ab42d081770a7614cc1a4832b052609ec2b583430682167449f89db13b24e0c30b81c30be2131431c865109b625d43ef822d0fce41b438389f301c2103421089cc8b3b0ab435982190b4205dc2a18349065e0c9c95e8257a396076411181d9070e0064010802b02f604cc04082571fc60bfa0bbc349065e0c9c1a283410e7616749c186350e0a18e4328846f03861adc3a9881f0d961394243897b11aa2744075817711591d4e501897f13ca05d40bd88b111b2411443846b78d9a1b3c50146b386920ab419387530d661cec190859b0d6e16ec25c8793903e280c36789e48d671d4c1a4827b065e3c6410c82ad20f21acc3669079207a1e4c49687e112b91e4e83c887b04f6006401580db1cda1e4c4dd80c510cd1e4e3c989390fc3166c1ec85ba8f27031406388468ea709ec1a4832f1e3208641568019005614fc41590790d661b044b3887b207a036c4e490bf10e91ace49389650af6081c99f89f48a7f1b1429f892a855b0ab46768ce918fd0ab678a832f0691095e6bc81dd1db1088e016801909da06e210cc22304ae17f430d821907120ddc1a280190686009c1bf802b201e472c875826b055a213c63f915b11c61acc1fe88e511da036c16780c51cb9095e1118257043a0d242b5827b0f2608643a982230afe0d1412b83410b423f7c49182970d8a27e44ff85eb098a1f8426d47538aee088a10cc2190f26239c2a38984876b181c1da422384321e4c1a482230ea520ae50386c114051d4e10c879306921cac2a188ea84af095c47046b38c360e241bb8345004e0dfc325915b1b5d19a64cb8d47133d14fe36586c50afe282a12bc2190f260d2412b89350a7e151439d453f869214fc4a8861d00a631fa29fc6c50a8a2522272c349103e1b2c36092bd140d0eae1a4899b132e1af4364899f257a263212bc2190f260d2412b8222854f266c2e0864300d6255212bc2a706921e4c10c825706ee00642bf809484af0e1c015820d0a8a14fc485892304ae1b3c3628919125640fc7f28907027218cc96e90351bdd0a9e3c9837700320a9c1048094854f07bc2d780a68447151c2a286ea84331e4c1c4838706ee0d0c10c82a70cd214fc111833904fe09d418b83110cae13942d783ab03de228c05343ab841a027c5d342238f260864334853f064e0e1c19d802b0682081c17481370d663b7474c90b70b423b9c2ad83ab044624c44438c870eb91ace3c982190cd2168429f820b064e1d4c81a8e048a7f14fc9d4466984320a9c01680190cd20ce417a82f710aa014c2bb8c7f0376331481a8c8e8cd30c4c2bf8900843308642bf88de8a0331ec67042198f260d2447d85a10a0223e435e86c911fa23c418b86b30d6e4af431c865108de121c45b88e511de03ac334826f04322382334c31706720b340bb887c8a031e4c47d827b0ad60e241bb85330a760aa447b858511ea13142f884db0fc620ac3348501067119a615482cd05d221f4472863d0cd211449b988ec90531b244c6481f8d961b344ef47d990da1b2c42f479384f63d423a0c3212299140618988e084f70d141a085250a021e4c3a0857f124609ec3ec852d1356430c47547d98e8215dc2bf80530a0214941c48377068a00b400c802706fe0d0413d852d0fb21874322915b18fe41fc0dd881f0a37164c28d481fa55223da3ecc5770afe014c1a487d90d8a1b0c3eb881f11ee276c41483d3261216ea414c2a7005a006412281bb23a5207e1a283410c3e147c63f881b84de41223ecc345068227fc86188fc8faf0d141a089932186239a13dc57700a60d241a2834113da187c28d851f0b2631fc137827b13f20ce436289908e830d0429283450a021e4c3eb87d90a3616942c9834906c61d023ecc349068227ec4fe852d0d9227b44d58cbd13b51f5e3c985010a4a0d243eb89fb0e0a27f4364817f13b51f5e1a283410a360d141a090c30b2623e447d86bd11f91e4e292834506821e4c28f826f21e11f1e47d86c111f91e4e28087930afe247a3c9c5250a020d244fe879313fe1b0482389928f2714044fe852507120ddc3c98993029e003c2c24793a0f225842fa834906860d0414586cd05ba276c81e887b10d22704867876f0e0605444e78791890e107239fc61d0e5b191445c45018e5a1cfc2928501275241a439783d706cd14063c9873f0e5a13fc29283490afe081c28086230a4e1f1c39789f507a61b2c2dd87d71321140639f872d0a4a14043c883670e5d1efe14587be8faf37ac85193088a031e4c103857f0e7e1cb41a485a50a020cbc3eb880d0e5d1f5e3eb880d14051f5e1e98349101a277c4cb86bf2146281a3e3c52713b2) (ReplayFast.packedGroup 6 0x492449546db8682327473246b782260e1c1bb84650d6e1b6c72e82db05a2259c4a984b713391b6e1c3802b0d663f940998fe10db6095c4a980c712dd095e16882568db722fc06388c88d6f0d141a182a70d66187402986748d6727240638966854f0d141a18cb1054d1926089810b06920d1400c83430056265c2ea864908be270c31a896301ba0b6c0638cb1195e1aca31ac3490226042c4cb85d508be270c0358387068a0d0c01582330d1a04dc4bd82d10c6a096c43680c119621ace33a8e5c84b718241198377068a0d0c15191eb04b619d49838cb9196204ec6474635803200ac31a80d68d1b182432582ef0d1918d62ea8387005604dc4bd82d10c6a3a8c08e866982e22352324c3430cee01ac34883490226042c4cb85d50be6192c2ec863585f2248a2ecc9c3003200ac4b180dd018e17622f9c9c300d61a441a481130216265c2ea801900561a2c304896301ba031c2ec82f1124517661c3802b026e25ec722811d02ea23522eac38706ee006401584db13be187432280531172181c304846501ba270c4b1844d0b6b031c735415582aa1e4a28dc3450bfe14ec27944db89b627a436289de89b71b3c3638a06898f269c259c3410a8612361e98362890f0d0c1a0879088af01ac0aa42f792461b14495821d12010ade30684fa84ab15244d94113821601ac1a4889304aa0bdc45681130d9a1b1c45888b50bfa1914345411385ee22b408991cb1115044e45082f7115a0954035838906ee00641a1837f005608ec089884701aa121c45886910bfa1014345889b228603147378e6b1c8a10ac22b82b70f99121e11d82f7115a0954085889300d60d241a283430cb21b0485a88b505fe3d4c832865d0c0239ac062889a82270bdc456825500d60d240168019207a26e447988b10bfe3d4c2a2865d0372044c77142f784aa042c449806b06921b2c36786c51162228445a86910db63f9416686070c1221e444d888b0a16211c0bd88a084ab042c4498349070e0d141a1802b05ee095445686cf0d8a228445a845f0c3a3f943228053113604cc43c867511723f84304888f11160b3c285817b108d0956085889305ee01ac1a483450686186c24388a10d8e22d4029867504a9121e085889305ee26e4423845f113600ac00c80d72396222c0628e6885ef0d241c3837700320d0c01588b108d61b2c456814f8f62472c300814e85d3181c20142ad82f20352153ccaf0ce9087e0bf846883cb00b400c86050c91042e08582a705d20ab429982a900d60d241c4838706ee0dfc1a0817302fe003c051849d0b72167c8d882f7260e11a410f8df503c90f460bc808085d30ab403582a7042600b4085853b0032151483042ad82160a9c2a1890e854f014c15382e902fe0ccc19a82ad00d60d241a28019068600ac491891911021b0c364892b124e187492486450be619d48db868b04f6181c06e42e990360ba4179c313042d0ba61538900855b0ddc00c8094854f01ac15684c700d616e415682a70d2205fc1c38377005605cc007846502663f9c303897d041e01ac2dc810b05d20c4c98485351e9e3ac45d28f1485d3206c1c4802d00320dfc19c821723c6322a153c34902fe0a9a156c34902fe0bdc153c00f04310836246899c82ef0d141a0851a821701ac08581770b7a17642da417780d64264487410b80d60d241c38377003200ac0b9817902fe04cc0bb82f305ee0354234810b04f6028c2de410b870e2284458810b0d7e22d20bbc06b041a22041bb8019012a00ac1c3813302ee09ee1e88780841b00641a4802b01aa0bd483c87390b7905de1bb801900560e1c1a1846508d2181c17a814f81aa100a035c27b0682053c79c806b070e0dfc015817302fe04cc75981771e8a20943d98ff723ba42ec90341778b4a053c10d85bb07ae24da0a7c177029e1684035820d0691086610c82a713d21af44f242a78d861b2450542199406281c35f89de841b086c4a689490d9205fc49f41778b5e1684029806b02ee08640ec8349070e0ddc013837f0afe15dc10687d5047a331476f8ee70aea3b8c9678c98829f014c035861b0552053c2bf8c7f236224020a7c06b055208640ec8019005a014c30d82ad11724c9c301814f070e00ac174833923620c541888139128624b4153893085d3014c30d82ad1172180c300806b029e0e241bb85850b5e16841c3801906fe00ac174820b066604dc8ff80dd173a05cc0bf849d094e07a445042ad80d6053c1c483770b0a0e1c15682e9001e195a156c2a907120e1c979936d067101ae10c81770baa265c14d861306920ab4334806b04f615ac2bf857b0b42266c4c883ab0d9217a4462898d126a14fc9c186351326194424381c3098a25ac4c484db045a12ca2eac06b02ee16762a1898480d701ac156820702ee086413d8f090b3a25540c8857b132116760bb827b19ea01ac67b8c7f13360ab41a48387005641e4176899712d6224c09b86c91d66263408e84df82ea2312156c177121501ae0bb806b121508360168019122101ae03582ad041912ce18687e301d61dda156c177126a09ec0c7856b02ee0ab40d6899109be1f7c3f3857f133608641a4853f13261fdc2c3859d1e3241e42dd8661132e19a47ad86c90c6a12cc4c6459d82ee0ab40d68991043209ec0c7856b09be264c3f2875103b20d042d791cb132e152c14d926b00da))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc4d1870302a109569d3845109662682124c0c705d20ffc12484510a862682124c2e91d0108fe1a08e770c9e01aa063c0c723960d243658327047e09244e180c10fb205ec3c942498686183c202423f870e0ddc1a18256818f0d24193838706ee0d0c063846b05d209740f9c4030b9605569c1873a818f0d24366815507fe07cc4ae80c7137507ce25989a1018e255a0aac6cb12c6031c089c3ff1385042e1fb8959017e218a035c34900d6044c0aa824903e609ac13d82e91ea6042c505865d1cd60ffc359410b80d60d2413d83d91ea6044c13581f302161b044b282db04aa21c405f823e84ab01ac0aa8349049209ec1ec851b13ea07cc4b2826b022600b400c82af0f62271c12a9327018e1f1c0c88e5287b3044c0aa827b04d60ba40f9810b00d60d244cd89551ea6197473580bf018e217c3d88986875710344cf899b0d7e263213dc26b03e6055430d811300d60e1c1bb8345005a00641a1802b0bfa09ec02988b90cea192c09b82a7012a42b428d92d0854f0a9c6358def027a372a153ce5d1c8a05046dd427b82aa17f4135811300d60e241bb837f0d221a2c8a1827b01460a9c25187511cde4e8473342a786ee044c1c4837f02aa17f4035868b0d22450c135827b021607cc04f9307068610141d5816d07b20a9c4c38a19089a39aa1ecc86712ba02fc8568d551ca6077447843ab868605542fe826b080a01ac345864b07120ddc089837f0d22450c0f983ab12ea25744dd88cf018e047472243ab868605542fe826b080a01ac345864b07120ddc089837f0d22450c0f9810b054e25ac4aa8987214a2312153c26b03e60d2436386b684d707cc0aa8019005609aa124c1f302aa0064015824904d703743d880d48493042c135824912aa266c0aa811300d60d241a2834305d242d417f90650c02261c22885b484d70554035838706ee17f4322873f0d1609ac982424982aa01ac1c38377003200ac0f982490f6211ac06e82a7022600640f9802b02aa09243d880dd021601ac4b289c705b6031c11f8e6e849307cc089806b003200ac06a83ab10e2259412480bf1cdd0eae0aa81f3003200ac06a82e900d60a9e1538f5285d30e1c1bb834308d6180420142a78692197408982df1cd61e0478b4249822607cc00c802b01aa042c4388965017e0b6c11fce5d05fe0acc36d41f3a3960556035834903e609240aa8249022608fc174897b05a2136c0158387026e0d242ea82a71fca235408e8cb70e7e0f6430483f485d3092426d83ab09be0ba411986090e7d0eae12481f30692115c3c9424989b600ac0898387047e04dc085806b069210044cd85c11ea6196c32e8249118a0eac2ecc59b0e751006085899709b607cc029873f0c0a18244c884010a5a149c3eb44df89b60064015872d01ba181c674873e89b707cc1a4810b08ae0a6a1fac3430cee17621ecc113068a00641a1802b0c6a117c33a896301ba270c0638cb0854f044c035801900561a4431a845f12c603744e180c71cb908fe089810b00d60d2400c802b047e0a6c1ec825d0c961a3495f80dd05d2270c4b180c705b617cc1538e5c87b30d24085823f053601ac00c802b132e267c35e899b0c961a3495f895501ba190c34882f112150a6e26d9164847f042c1a48345068641944ce823f05361e4c4cb882913350a6e089806b070e0ddc00c802b0d1a181c06e84650d220bc404a91b704f508fe1068fe283e7042c1a481f3047e265c4cd86bd0d92267c4c6820d1fc6044c08581f3047e266c1a489970d7a267c0358f530cbe196c32e86c9131a083426f824992d6047415d82490f0908fe1a481f304ba1e4c03583d90b72166c11f4251868a0d0c7f0825120c908361c3802b026e0834099425d90561b2c3628a0a84b70e1c1bb834304f6095e320846a83e71494089806b06920e1c0158649080208cc304868d026e1cfc39681f30d8a136c4c0825704f6096c22f88751392030473442578466182439f83770032025417c825702ea23720f9c2330c121cfc085806b06920ddc00c899f0d86263439c8095038e0be4473869104ba0a6c224845f031e06b44c3899103e617b41fa473982160d2411986090e7e267c361898d0056044c1c3806b0d1a04dc1a1834104f6096c22f84bd096e217c4c3841d053a17b406087bd13111cb6035868d0226042c1a487390d220be439686c512151ce611986090e7e00ac00c8739133e1b0c4c6845f01ae05ec4c647398466182439f802b070e04dc00c86c509b6260422f80d70e5a095c0b888dc8e5b08cc304873f05f224aa200c10b06920064015840101ba181c39c845f0e5a136c30e864500a622e2396c98d0d8633a4676872d133d1ce600c802b01ba17be303834307f91006089810b00d60d0c1748955052217bc3218691059a275c4098769175e10044c346438692042c08980530e72267c361898d08be261c06382a71cba0b54321896a8e73191430e838706ee0d141a1802b0cea22e4303898708ca031c7f28e5d02660b547f0896a85d30d241a186c505d21ade089806b0d6e1a4439c86b30f03044c035838700561d4409b8753a36e26723a8c37704f64c1c05187511eba04fc75a475186821d4479b93511dc51d461a0813f1d5a4d4c757473980d61a44089837706823994737873904f64c1c9a88e528e7301ac3488387005604dc15e82f1236e) (q (ReplayFast.packedGroup 6 0x5de0c88177126d05460a788eb03f626bc1a480bf02a226ca0fdc6f11019064605f86bb0bd21e3c41a4177861618ec05f86bb06860d042ae869d08de161c20e81cb134611f4463414f829e26bc0bb819113661bb41a4815182a21b144db821d126d06460a789af134e14b42f5861303b20d0c1a080bf0d761bd4371883d130a26dc408863b0fce20bc49b855d0a7e11bc2a589ab083a13144f989a308163494383417782ee26cc05f85e90d761bd43718985136e18ec1858937121e14fc2bd89ab056e14ac4ab882305ba47d43a7881120b220bc2a7869c82ef014c376860506921cfc4db86c502a305fc4c2414f83b200b400c802b0de2053c0fd91cb02ee02fc4d38957037226cc0c889b901b6054443043f78aee14f427943f5846618242f243db8bd6149c31343d9803200ac44d80d71b6d0f4e2fe873e876b0d0c1da43af8c0e1cfa1d5c963032227c21cec21d11c10d664f8852b13d90cfe1a085ad0b620d8a190c8f90a4e23d218ac3430c1e0ff215bc1ad068a0ada07cc38706860dfc1a0841d084203e424e430d86860d0407c84248613059424e429d853a18a217fc72f1355071650181c513e9031e06380bf133503ae05f80eb14150ba61a285e70be217a427d89f0855f11dc4ea428f86424e92144c0ad0b2109ee2fd8bae84d712d44464267851e433a132c2df04c909761cd88a284af1afc8a7425585b22e6a128c3931da501a60349310849317f41ce423f877a0d6205fc659017d08f6119912e817b1d2405e423180760eba116c03b2205086601d925083f30cf4118417d86f647f20b8c4b50f1505be19f886e82ab01f41b24153847a237a091c1c3128902fe0638123017e054c2ce907882a7031c05f812302a626340b8816f02a905c615789850a8643c20aac955003200ac42f8155130e036c22580c51d0105be0638123017e054c1c3837708c605560b8898482a7048c06380bf029e261c1c38377112611ac228817b1126261c00c802b10be035c133412382fe02fc075838706860dfc1a0812304fa09d418b8315062207e419989e91302237424e8603084a259c4ea82d72721048e05f82a90672048c05f80eb0c6e003c4db412381d602fc09191cb0605048e015892b0ea605ba05fc34901d6031c10c899f02aa0d2405f86c9018e08644c68175043202fc01583870272031c462896b0c7a224c2e082bb023a1e0c3c2876b0e7a054c2248451130e048c42f817d12aa0ffc14880bb1099048e186822d01d6031c4cf834902462e8210cc349017e1b240bf8219001e2462115c17f1141044e188829f05ce0ce205fc0eb018e265c5038317017e334449140bf92c602fc17088ac817f258c089822b10da0a2405f88ac8457031c0bc899682df0c5c8544113818e265c0758a07062e0e1c01587670efe044c436816f11aa04cc4568b9b215225ea089c0fd0ede1c0c063899712c605fc1c38377003200ac0b988d508d2035462a811281d7031c1a4869701d6086411586bd02fe265a115c34901d61a5c10c80c702fe266a0fcc389070e09fc18890b082fb0d0c4044151818a3962075c0eb0c6e26cc0fd83490d7e05444ec81fb098d0546075863702a205de0a789a082a30d2435f80eb055218541a18341134a411c2998545135623ac0e191cb12ae08ac146819102a2268c210931f0846038443088c722da0c3c803415186921afc4d285f10c760f6c0bb815102fa21820bbc4c50c2a171c115822d126e255c4b682e723610546399815081d71a5c0638349075612cc4c240c786920c9c06386970d820eac12e84b31365031e1938349018e282c0fc8a03047e27d407585250a4e05dc38240eb818e282c1a481f9064e17640638a0b069207e43c9832714060a5c11f89f50dd6121c4e983d30bd6184c95e91f711b225fc184822d01d61dcc1a482490e56151c2dd423f86920c9c0fc823f0dd509260e187050a7e1cea11fc1f906921e4c1a08cbc83f307ec0fc414f80320d0c015814e83f3031c0fc8543136507e60638a0b047e27f483c89b30a9225944fa802d003223ec0dc81f8847f14cc0bb41718a8621ea063c3490d9a031c0b88251047e10349c185cb21ce09242a189a484a30d24366823f127d092612889d903f707ec1244251899a23c4016801920f205dc0dc895d03f2276a124c5410a7613e211fc0c702e212cc44b41fb8af6146a0f9c345068226ac86488ea82e30d2436588ac824717640df8349068a0d04291870503861cec3a0872a818f006401580c7047e048c0f980d682470d2411f879304ba083419386cb02e2235409180d103f625ec0aac65102a9048e05d82df003200ac06e89c304a211444bd8307023a048a11fc019005608fc3d891cb01b908fe00c802b270d07ce0f9834904ba0c9c05d82df0d960d141a1844907f641944bd83070246047446a85d909c907ee05d82df003200ac4b180d5051621343b3877f173619a20f9c34904ba0c9c0fd8154818f031c124823f06920974193834303e508fe1a482df0d960e1c1bb846b138611447318255047e370a12ac3411cee0ddc00c8855260e3a3c9a88e5a8493031c8e582e907fe0b7c1a486cd064e0d0412485d104aa398c74682ff04ae123430d806b06920d141a1840d20ca17fc4ec84d109aa3a3c6418e5a84af0b7c1a486cd134a255c4d089b7207a0a2c426848710c2) (ReplayFast.packedGroup 6 0x42642dc85350b3e100c12280d481bb0e241bb8345004e0dfc8ad868904e609fc19c40c181260d040aa809500860374049838706fe00ac1a083650b8617bc07c8497094e26ec4508867020203040998e7b0ef239d206ec093003200ac074833f014e01f406e86050c1219ec0f291c50426054c72c8f051402378a06ec6ef012a024c053807d030203a40298387068a00b400c834306fe00ac06e80e704c219bc13f911702d604dc17782f102a606cc66640e7812a010c1c3802b01260cfc121813701d200641a085ef01ae36dc07383648203170c0f440e780da211c43e8299114222d42f780f91136227423a80e7021241d440240958dda0254049810105f20ed406d80190056042c06b8c768217025404986e90202071c304804307120dfc137826d052603742bf8535221e1fa2083cf2521f637ca080c0930086040437684b3069224ac362892282030254015809301b600641da80d7215e242a074c54706cd03761a283f6818b030466540958126036c00c802b068205fc04a80d501ba192c9ce889b1116224c42385fb053a0a2c13380c50ede1c0c0a7806d0202041c43c842311390376049802b003203549ce810b012a192c31c817f00861bb42598349041a03a40ba80dc81d303a44cb895512d6217c2f682d505760a9413340e9856e292c07486c512ce142c43a40e992c625ec2fd8241054a0aea06ec8d5118a1b1446e409580a6024c1a0836502fe010c06e86ed0692095c09180e901260e1c1bb8019004e0dfc015807d00fe035410e857f0aee025409082fb1d4a054c6db8cbf0ae908760158019012601f406a817f00860374376834904ae128c95f810b078616e2106c9c913861b144c3412381d2048c1a48235068a0d0c16582c904fe19ba091c04302fe1aec0498123046a037417b890a8247216c2bf82930b7214d498440e9870e00ac1e640dd8c3617f445c404380860e1c1bb80530db20ebc06e80e908ca1a42090c633120d03a606e81210c3a19140e58093052a151c29e81530db20d247528053068a0d0c33a89191dee0e1c1bf8341095612a47878eef2636209206ec1210c3a19140e58093052a151c29e81530db23a9402983af0cb20d141a180e90cea128c1a4869706ee0064015809501ba083415783cb0f721f443698327063a0bea074c21d0242187432281cb01260a542a3853d0db214d4021852500321a4481f92bb014e237c481891d120e01b40bf81230c6603a2090c043052a149430e86450396024c01680190a8e14d429e85430372083c1c38079059a191430e821d03961a5c32c894504f6222c4528893024221f213dc6590d2e187432281cb00a60ebc166821d1172179c4a282cf0db21fa42c3892d073a048c146827b0ece1da43f38813100e18ac4f842cf92b2261c4df812111d90ade14e888b05a2254a14ec2db059e223a021c0930682010c03f83648087010c5af83ae8447024c0a7c34106c9036e1a081548087024c1a081550c3a19140e580190056036c021814f0b0631ec65a89131206031442940438086187432281cb0afe054a021c02b0c3a19140e5801901b60a5411185250d2e19641c48377068a009c1bf829d0cd631fc8ad8349060e010c77c8f251cae0fc40a5889a80870d040218e511caa41ac19783a1078a1ee43e886d280870d0402182b71db63bbc6b9832f0742015c1e3926f25da1ee43d987b703c21f443d2870d0da21b4c938807309521f02183c61d052a19140e58223053a19ac1a48027068a0e241bf837722b600ac00c80db0cb2027c1578e591e0a0ade1f8919f0956114a157d3231bc10a7663d8cc6852b17e404942938afe16f2142c5f50f7e4a5c3324261868a0d0c13c82850cdd095e45a88ad0d8a224a074c28d01d1095612a89e9055e237212ac255119e11d4465425588f211f44e641fb870e0dfc07c849683970d141a183f483930c1c198414f8c0a1cfa072c0530dbe0f4c0634093829e03940108091a12e24da010c985134a26dc3638349039226bc37b82970042024c4d289b70682072c4d0898f134602440b688c683970a5c36392c1103a41f492c4021934a26dc0e481cb03f60b341c38377005a0064010802b112a119416d82d112ae243c4b686090afe090a0fdc2cd005a0064010802b1082225416d8956839726bc14b89a5136e1b1c049c8610396181c4db89a5068603e420189a3017611d404941cb90c226bc4db89a51342205c07c88111346417423a91e683931b1c1a4802d0032008401586e71366072416f889483931b1c1a486e71366072441d907d10661fec31d8fe91342496c149829511d621842a2903a8393157412b846f08ea231c0a8c30d13450396072800f121d0396072814f134a26dc37783490d861f4c4d740e5936602fc07286e1135e17a435d815102f2218414e88110efe0e1c0168019004200ac0b988c7112a04cc12a8fe112d905464d98337017d03964d980bf0d76053c4db80e511d603e44d1819113561bcc4d7876d0bd21894408882f02a205cc46341918a7e24da072c9b3136e02fc0a789a503b21bcc0f980d181f226bc2f480bf0d76268c23a8191106a20543e181c90c4a1d1c14e82610e5e255c43092a501ca03444d04191817e1aec0a8869b126e231c2c381ca82a30c3c23e8480829f053c47581fb135e054437a86ed0dc626144d989b7052e))) (q (q (ReplayFast.packedGroup 6 0x84013806b07ae00ac00c856b0682364c016854f0086017c063858d0d2e1bdc04980a100f2027c8838dfa818f009c1a0880310021c943dc92430183445479940938cc6009c03584bf1e9901e6013806b097e3d0202fc02700323c52021c02107ae009c035838706ee1bd478a8f3f0142198c2348f4c805b00b4013809300d500b601083d7003201e42b5802706823ce47a28d9324820f1a015c01900f2009c035802b005a3c642d38f1a805b00841eb802b0cb2006403c856b004e01ac35d8341005a1b646c9928f078e0cb419487b50f7243b43b1856f0ae608942a987f70fce1fac408883707b61a74503402d804e01ac7a285a71e9100ae32c80190ad60084013854f07ae010c0508f2500563b7c107891d11be064c0ee91091b02027c6fd402b8682009c01083d71e66339402180530a9e01ac0f288b90cda3d045c991a50fdd006603c8019004e01ac3408021070e0d1419d834306fe014c1eb86ed0cde33dc672911719de169c6798cfb094a031a00cc021004e01ac35d8019008600ac01680d1018201e40108043031e15ac013806b0d760a5c02f88110fce20bc06d88f511f6238440381bf04c60a3c92f88fc81b7070c3fb85070aa215b43f7902d2189034600c802d0056008402182cd004e01ac35d89f111f2265c49187f703b60eac3f682ed20fa07244bd40c193221774473405f804e01ac35d81c505d2189a016c019005a009c01083d71e7d00b62c3802c8057008403c801907ae009c035802b0b4e017a016c02d01232f943da405f864e009c02f8f49259e00b202fc327044e2f943af402d804e0d0492183c707423cea015c027064e00841eb83411e720f3c7a2401980f2017c0168021008613fc0688079070e006401581b703720934102824f05da04dc06d80910181036e029802700d60e241bf85a70b3e1a8c67b88b881a30084021805300f2009c0358389070e00b400c802b00be06dc0dc824d040a093c1768137012203042d3859b19ee42c2060c02107ae009c1a08f3b1ce238147a48c6b21e902462a780c1074a024492140c180420f5c029802700d60e241c3833b19ca399c6fd8eaf117208c432b86a51e850246029802707120e1c3da87b90e26200480586970cae096c45c808d191d017e01083d70c2e009c03586bb06823c2476e8cc11dbe169c1d08ee7078e140c28287b50f721ecc876876310021e948f7917b044e4c4c80585f10c760c2c27087df105e41b434f805f081e0d3a03cc4ff0042030402183208043009c035809100f21bcc0104079868a0d0406d90c900f2149417f80d10aee039a068c0db00f20d141a090c905fe26bc04889b7004e01ac4d980e512ae0a4406886f502ee2612068c0db03b226cc04889b703e603444d240e5804e01ac30681ab0dfd036e06d807911d61db40c889aa81b7009c03586f301ca00863788020818f10a40eb40bf8a9e16242b6407980f2009c03584bb012207ea03cc079004e01ac05f85b31ea102fe0138f3e80f3009c0358079017e1b8c0ba8f4f118e11f44db40bf80f203140138f51004e01ac2d68f530b4e0e8c1a083c7134a1ed42388f3502de3d5203cc0bf00f203160138f4e817f009c035834306821bb437886f502ea107446589d113a622744c482df199101e61a1834100f210744e64079804e01ac03c8f510127169c7aa40798b0e12940a8802700d60e1c1bb8343068210747a6825503a61b9427586d91e2a26244b882d313a5010e1eb80e8804f009c02185430125010e1a0809307ae0d8c04983d7008601e406383430682036c07580f90dc6107404980bf008601e406386bb097e05d40628109008601e406386bb018a040444d889d0dba21e2080c09306820d941c3802b0266027c0804109933e281c4e488b504ca21d207cc04300f2031c2d3809307ae03ac06d85ad00f2010c06386f70d2e0e1c1bb846306821e5c049836501f204241e38f690cce3e7a084c7b9100201e402180c70dee1a5c1a08109272a3dfa084c7b31fee024c03e80790a3a481a07ccfbd1efa3f447ce8fc500ba4e02075c0db01260f5c1c3804306ee11ac03c80c7097603e4075838706860dfc1a0849925a60602075c0930682055c1b28f97013e4ccc28440e3878e311493740db81260f5c06d8019068600ac07183fd238a0ffa071c04300f2031c07184bf0ded038e0218079018e0e1c1bb86e308d1009e049829507120e1c1bb8027014a0da203cc04302fe01e41c38377003200ac0718469055a0ffa071c38706ee11a418a40c5938e280c46c88711162038c06240bf87aa036a03cc0eb070e1b9403c80bf0086249a07cc0f9138e22c422689e481f34e9c3a2889a81d705fc049810901b60424021838706ee118c00c802b0682035c1b280eb064e0e1c015809f066e05cc0998db707b208ac07c8f908213010c1c3837708c603ac1c380190056028c0bc833702e6035c0998db707b221e434980f9916a253c45840e7868a1712021c04307ae024a06ec0a31c4903061ac852d0a5227ea021c093068246d4021409588560032021c095012600641a1802b018236e430380db0086186c20180d5039619b48e54043818202546dc82230126181c1f580430682039c06e83490cda22e46808c9f0c9a343a06ec0dd0535039e1a18239080503766dc80db0c0e0e2400c834306fe00ac35d805301ba) (ReplayFast.packedGroup 6 0x395c02a809a809b00d44358ef91e4a0b3c14681f705da020c1cd91cf009a3a740a28e9d1e4a039c15a8a8a8137099c76f404d806a21ac17680830736473c2208efb07620154167828d2619011602a83b125261c7404d40358b42028405e82ed010601140e2810b1de20e8c1678d6f273200d41178e9a806b10ec02685131caa3bd401a80ea821702841768083008a071416780bd061a363c6c88a051afd02862d082ed008a15844b48083038a0b3c050821d04164aec9958031099a0b449cc810b074625dc42e8e9885a30e9c4bb8d6c843b158416782ed008a020c4b480a1038a08746ba8d5b001635aa10ec2ed0106011405081c5043908be95692c4843b4e6408583a3062a0f1a085d3651dc9028616782ed008a020c2b08969038a21ac050820b0b464aec9958031099a042c0ef90211b0e0b7c6af410b9b6236d41178d8881430bb40418561008a25a4167886b038a0ca419085a303be40846c382f11b1501162d082ed01422f2c02282cf021635cc6a983a70c5a35b2085c0451e120bb4050885500624d6a050c5a105da042c02282cf014235cc6b5839b0396356c2d182af1aed028616780a1272e0dca050c0451e124e642d182d10142087477442d1843a3b62085c2cf05ee01146b98d751ad64b843d98ff70f721d8c3da87550746026c113800703fa0b44169810a85ef168417b4315a732440217bc0451e120bdc10e8ee285ef01142d182f725c2482c78842f78f663fdc02a92b4843b00e49ad404590d60b3c6d082cf05da01142d0886b0b462f2c42a8031043a360c26a83a712ed08766ac8db51b120fc42558fea81d72f9c1f04045808a0c5417b4045859e0bb402285a1062a0c741cd81cb0106473c213821d0b4603ac0ef80a12042362a075cd671b6a051407543299e5235749bf82de808b168418a82cf063a0b3c1b5821d0b4636ac2618045176619842bf8c4e864336c40058d66808b362c6da80451b6508766c2821d1b590c766bc82bb1af90c6e0b486b109350be617c8b7c862b1684186d39906e50c2e1978290860f0c8c92442ffa002473a17ccb890d822e2a17bc0bd059e3632178c32f09524482177cc0302863a7a176c2cf014d0b9624a835c854b10ac0a282a4808b011417242e980920a3a172cd2123210b3e04f82ce85b73ddc75c8e7525123de2167c2db059e385c77b8fdb221a3e6a117c22f07c10b7e1d3815d24390b6e16d933305b60b3c7ed8f51221a3b82071c0490222110c4a3815707d6038a16dc2cf1fb637f46f183a7140a38a2167c5a1017a0b3c05e82cd26660b5679c910d1db90b3e7758e071ede470479942cd9bf2383c6ef82bb874e281215bc0bd1ed10abe15a814505ca49743c442ad807e023a152c6610f9248fa14ec2071cc10a6e0a28dce80e3027c70b4037806e01c214ccc6b0282391a14bcebb104e39ea14ac033237d0a4e276820704c600a46e441dd82d2202a038c1dd01361c24038872084e70fbc1f987fe817b16841394071817a01c213dcdcf02ba386a139d3151f364c5413d82730c9e3cfa13dd1d1262a027c13d886b1ded0a4698b809a81ef132428f80431b9203dc9c4428f810a02bc01740c5837e0314347428da73236749cc81df1ae109ee13d8d80850b0f9c05c427ba04235c2139d3151c2d099e1f8919684cb130c0c04263849a4a42130c3330301096e400911084af32041268111235d095657f8ae2848b0fec8dd4243840e4caa120c6ad0ba508f61fc913684730054965420f8aca083a021c043195108d67df84a51f8d08c699b924484571c4c3aa8b94807b00f42558caa8447469c922410b885212943e492e080d70174085404da24e02bc21d8399009a05b40ba80d508d201ac8ec41e5896e079210ed0211ae507ce1df81f2841f10fc0a8420d90d63c320fdc2071a3d07ce21f856902a107961df8435222e0e6404181930ad216fc91c41d78eaa48820c8c0af063606420eac0152429073680f8150812302441e44019803207320e8c01918e5073e00c845c81ef006407b41cb8032476a0e4c0190909071e00c823c838b00649ae41b1803206c20dfc0190c8d064e00c9246832300643294177803248320b7c019202d055600c8a0882a700641f1415180320e420a7c0191fb100be00c802e8253155486291391fd9048e21b843925c63f4a090c4c90b3d042e87091a880170ad4218815d238e1c7c39b8755001604a2084c55b24421c0481687550e461dec3ae87fd23ae48048e38433044e4c4c2c6815b06be0cbc93e4101a48603e63da87b30eaa3fdc9008007202103ae33084ab0f924b1a074c4d1239a0f1a005c00b03f9039e32a82c881cb0f9c97140db886a48da068c32f0451031e7f891b2818b173c22340a1a4160cbc88f4093831a06ea03cc1cf0a6241c2035d23105de257a02fc851228e111416240578a72438a021c01903a20754017402b8032458c9c986b4804f2f145e1852916b9008616e828480330d0401080190a861df200cc02b014a00640158027005b028c6fe4019804e0d0479a802b0032009c6c1401980420f5400c802700d60e1c02b91230e221e941a892f906a60ea420480c5231a3d52015c0271e7e006401383411e6a0e843d3846c803300ac00c80271ea6009c2d6806a805700841eb834106c6008200cc021068200641eb8cac803300841eb834106ca)) (q (ReplayFast.packedGroup 6 0x168c007857d077a00d402b80a703da019403f822f03ce014c0e5812d04c9044e880804c80af003c1de80350b4615fc2be81b520fe06fc0098025036d01361e58f24808b0214029938d0ac206d4308858120022962007c5a3014e019401a804b00a20ef42b0800f0bc201146db8113010201340bf8173053e0ce48d883170b3e015c559411380ca012c0af819f00fe0e3c28680f5005d01360288db70b46047c026832f15ca2ba45738a8d0cc214b47dd404d9da23d5c74585db1f810116028800f0b460114193817f02e60a7c08991b124ca129c559804d028a045696783ca809b3c947948df325e23c52022c051001e17842d183bd014e01140af807f25ea164c5d6804c81672bac57486bd15cd0136798804d153d0116028800f0bc2168c0538065006a012c04080450166060408a826702ca129a059c5a3006a1584261817502de246c2c080de808b0ef4798810d009a2c142c98355008a2a3c8ae84a6808b130c0ba84410941003e2d180a700ca00d402880b31b6e01140bf8173001e01fc851907b0a1a03d40978147029e3b24075856315d9051e87488ae801f01140b9817f00a202cc6db8035014e012c2d180650ac206d40408581214e003c52c904701ce0adc56e82df028e2a3c79542b79e62043494d8b0500af129c1aa849a808b01440598db7014e00d42d18053077a019411782d103da01fc0f392f50a1a165c2c980f5008a060415b90d7064a0b242e58057058626640a78bac85873cc4161814f09b90b0e457888905ba2242022c1750586011404d81691e62158c99e42d19b6e00d402585a3036a06e42c08025239e039c04d811f9e4a3cc479383cb0f6a1c4c0468df28167029c01a85a300a60ef4032822f023e07b403f81e725ea14342cb8593025a02cc89d8311026249944bc41a3895612a471893331eb102c60588c1717ea0b64603412f9e620134058412d82c60112059c04b01663f4c94381ba8167021402983bd00ca08bc2c0814f239e04bc059832521ad047e04280350b46014c1de8065045e01449c681b50b02473c0e583ff094e40042618611208e060409681f71e4a3ca41e583a30f6a1ecc08387130eaa3fdc8458dee821b3a5c7b28e4114023f5a058caf1159e0b5c55f409b89ee2aec56582d3157901460288111014d01462d1809b077a01442be907f000a06fa050cbc9178e1b2c5d540518b46026c83c80350496094c029938d077a15840538065045e047c08688191fa6068c02882890302202c19c4051806a092c02983bd00ca08bc40c8fd3034615842c282530b4601449c680a103020ce48d8831726de179405880d707be129c559820b96464eca050c0350496068c2d18173219a0454253821d04ce028455941a3815e1a5208ac0650415043608f803500a6029c1de8065045e026c1258253271a15840d182e9021a0454144849d015a468a144c2c302d2059c16782870bca10548ca411580de0a6c0c0410d814e019401a80510136069c04081a305d2160408f83bd0b4641e42b084a7005606046688317062641ec2cf835504522acc9d98115021a0a2416882d918d214b463242d198462cec23e8c1a85132dd416c8b9084533c946f993331e2900ae25383bd058605cc015820b04ce02845808ad305a62b8a105c3bd0b2640dc1ae402b82ae3cc410e9063064600aa08fc03500a6029c1de8065045e168c04d90790496094c05d938d0ac205fc0ba820b023e20642618289015a0a1c1fe85e50d5e0b3c15982d1175a08a2168cbad1e6108a60508a11154229dc9088aa4835f1af461b411f877a0194117803504a6168c0298051271a160426180ad07fa179406ac0d7004607ca056c3bd082a10f41ae8593094100864ad802113c1026e01a8051014e04449988561035e4a4401481bb0b022964073857f01b20b440ec80ad00ca168c1de856b00fe4bd428685970b26047c04d832702fe08a406a810d224212ac71293331e9908a611482e585be4ec2114c2290ebe1c4c0468e2e85bf4ee45898b0e828f4a64561409b828e0c940b4919b01350b4601a8051014e04447fd81b8843b3c947988f2704cd02b601a80a70ac2087405642cf887e45da15bc06709850a6e1de859305c9026e133809b01aa12a49d9409b81de026a133cbd3238631a43608c3e845f1884802409b81363c9210ec3bd0c31082e057810a83ef07dc2448c2083ef07dc16e82d7182507de5fc82d31809062e8448346822b4d0476a8f2a81ab04cc79240ad81aa079c0f690f30bc6019402880ac81ab014488e81b90052062c06a811523bd051e79880a101dd043679880a1821a028471b410d829a050476b40ef89ee2b2455e8acb0f2a2aea056c0ad0832043407780fa828b051470c814b1b7d05160a681471cf904ce75e829b1c31042e800813281d72a9c5d88a9a814305146ed409b9e523cc42548254809b4a8c6e2814b1c6d005e00b89f7226501166bd90f70a1900d601a82b70b420bb402680830736473c21c856112d201145e5820b0d124cac04d82cb013609b418887310609026e1818301053e1cc2022c035059e0bb4026828d03ee15844b48083038a0e6c8e78f25008a358c6cd815d01ce456458b8b63219a0c7c37d9194808b00d416782ed009a020c0e2886b051a3b7c77d8039008901362d082cf006a366401a82ed009a2f2c4358ef91e12) (ReplayFast.packedGroup 6 0x26642cd88fe80af0c6447f4017806a00841de8065045e003c1cb8561271a456c52c8439086e4b8c2d180570b0a45ac03384cb002e053c022c07f0089005e21c8065045e10dc97180e704ba15ac00b810701de094c005810b011a03aa085c32f01660a9c08583cb0f6a1c4c95b8dd1027a3702077c61108b60fec07781f701ab043406a8141027a3712086c08d02170a6470b41079e62158c133804d08b605ec12992cc802f10e4032822f086e4b8c073825d009641e4878887b037209bc1368017020e3cc4005ced100163f22083d03d10f641e4026832f0136286435c8dc081d7385c14b8f98811b12a471393331e9d01367928f290ac601341d187b5020e1c4c6f782a70119019e1de802100ca08bc01a800f072e4e342b0820704861a24278916b269e0ef4032830508d6093482b835d0b2e23fa017cc8b245a0ce2010c021005e00d410480a6805f00d40078561005e0e5c9c683bd0b0a014c096915a805f09fc0174021806a13c4007938d004209fc13a916b00cd008601a84f1099a003c9c6802f01d600848b540eb801e019e096934e805f0ef42b08283042e38f2010d1d10555003e01a80f50096003c103802120b6168c1de8065045e4e3412b802f07fe04c408b80c500ce0ef4358816901d6179420a932e81d7158433982bf059d019e025820720b620641de8065045e3fd414381670836019c1ab807f01bd03961ff8ff503d2287c57a871b158500be2d184c3005d031612786850c2100be2d184a7005d02b6025820720b60214056824f033e40040e382bd02c604d2056c04b040e416c0dd830505f600a434282bd0216058486b402f81ea00d40078207005e01fc5d9402f806a03d40078207013e00842d181b503f6037c26184a7005e42bc1738fd3026e02b2017c03501ea008400781fb0096168c25384c3040e06dc01281b520f2093c04f938d005e031402b81e904aa2a3c7e7402f806a0084007820701be0a7407a804b20b620641de8065045e0de4075857d006a03d4010800f03f6168c25384c3040e06d483c809f01ca164c01740e5894e130c83c809f175a0394551402f8142009c086402b96a62d4435e8b4e804300d407a84f10af2003c2d181530c6200840158333005e2d7c1de8065045e15840bc814521ae29640b3802300cd00be10383bd00ca08bc0258561264a05e40a2849314b20ffc0bf817300460fa4350849c805700d404f938d09e2012c06283bd00ca08bc0178577035600aa017c2070b461584992814514b2008c012893b07fe0fa497186730d5a2664072887e804300d400785790b4613c407a81530c62008426180350aee081c2d1815f035600bc02b87710e8500be01a82070b46129c0d081ab02f215dc04f8303271a13c402580c50b4600bc09789e113ba279c44f86bd01c9057e01a804b040e027c9c684f1018a168c0bc8493094e02b60f48aa28043168c2618035001e081c2bc85a301ea129c27881530c62063c2b58577015a06ac0d082fd133a099c017898b13c2279c31d8020805f473c32a802e815b15dc01a800f040e15e42d180f5094e13c40a98631271a012c0628065122e015c133815f04fa0c1412680ac82bf168c8e784270096027c9c684f1018a057c1268e8b1c5e3f048138f5682bf081c0d982fd004a0b2c32a91ce82a726a408bc1ed048e0cd408b82b0828f0ef420a843d0932296424b801b0535051621e8384826341e482181b4825b020c05340f5806a474405340f180260094247899481d7248447440e59d2603566ed8c6b1c9d00ae1038304801f003c8e88034801f035401a80a70096003c278938d0056423c2bd85790aee03140bc8db701ca01fc0d98025239e039c075822881cb00d49c684f1009615e406280650a1a020407a81a1112900be1de8065045e012c8c1802f01ca473a015c0d5014e019401a804b001e13c49c6802b04b209c42bc80c5000a02b60d88285239d00ae06a80a700ca00d4025800f09e24e342d1857b0af215dc0628db721b602b40d9802b004a05ec8e7812d01ce2e7a056c3bd0096168c86d938d09e215e4062857700ca068403f92f50a1a164c07a80f0805715dc2bc857b0b46014c1de822f006a13c49c68561056206cc0158025051202b40f992e281e300bc4cc82c281ab03540538065006a012c00783bd0ac203c40d6824b02f206ac0d28081051e168c19c91b102fe05cc18b859f06aa0c6c253820b154504be02584ac81ab03c40538035001e413c032804b034a0a3c119824b0aee15e42d18035077a0194117804b09e24e342b0811100560a2405692e307fa0352015c4c300560602096cf31132a015c10e40f1801e03c4053411f973e3c92078c035009613c408884ac818b0ef4032822f010a460c0624015802a4272062c08505fd015e03283bd0b26054c1ae4051828a3c92022c9790a19003e0288035001e029c03d80450afe06d41518c76808b003c2d18051014e019403e850d207a05ec1de92f50b26165c11f803500f608bc029817902da045c7fa83ff064a01146db80e71566202c253404581e2158402282590b9e3f749da841e801f003c028803500ae15fc053804b03da01fc63b81bb005203143ed8173026236dc54f40c58ac2003c2be857f006a015c053804b00a207b463b81bb004a2964032807f0a1a0ef42d1811f018a12442418180823f)))) (q (q (q (ReplayFast.packedGroup 6 0x43405e8005006a1584028825d0022011c00580170b0a081c1df802b1036072c025810b003606740d3913b216e428c13e922d0b3e147c2ef817f03ba05e403b817f03ea02e400780d8803715840028011006a0144023800b002e161410383bf0c32206c02583d10036007c030815119160a1c21e817f08420c6a007c3eb001e019a028c011008e005c00583bf0ac2027c0288619003600d427884e9009600142b0805706c60f4202bc3bf03ce01e485b82410b3e1ac40624011800a0d8c2bc8047006a002c00b858106f2411c1cb8011077e15840b9817f22323b240ee85930d5a428c037918901421792008c04b00220f42007c2e5001e03ac94a809a8057206c41c92f3055217348d8921a802f168c023805700fe158400583bf006a023405a85850c32015c0d38207017a001412e810b03960764023805f016607140a880e70056018c3588017094602c4089406383da018c0bb40b5806a02f40028561011a09742c081310169034666e8d03192a280465940c580de179205acbbb17522ee4365810a8143095c1ff80c480af04342b0800b006a023402380bd000a097402f805702160284059c9b113061b2c4d640a18ac2161410381cb009609741df81c502a210f4073802b02220754245825325f9015e01a8005008e02342b0805f00160efc0258619017a0df42c0881901be004402b80430102167c3588ff48137381c2558e0a811b00141b18035008e001405e85790af6027c0858051011a15040d589990ee204ba046c57b0af200d40238005017a042c0468051806a002c1df8005017a15840a8805102890236025801b194a03c2037c1ed03ce435c91a80631fea105c05a80fa805700ac6db8acf15e20b4c56f40578a42166c5c08bad1f1d011e01a8561008e15e401a800b077e1584053808302a218640a2402b9be23c847898a011cbd002e2d180f5013e02f4002802b006a081c096856100160e5c7c0805701ea05fc10f895f070210e421b88310c324b8c03780ef00be0b940a0808d1d6d01be1b19047001d015e02b80bd000a02347b4405fa0f20d8c821903d0915015e05e8035000a00ac2bd8207025a0cbc02b805f0b260d8c7bd8c351862149c619405f86c6034c0d78c3480af03d4002803520f2017c0fb899d00ad017e83c817b06c6410c2454057a0f2310460282e1267900ae005802b006a0e5c2b0858509e213a410f83810c3245aa015c56100160e5c01a858509e213a4015805f0c3a26748b5830100ae055202fc0bd000a2eb40854051992a33749998cfe805715841cb89a90b09002e07a809f0142002c07a80bd000a00d41038107022e04b404d817f02e605e4059806f05ca00ac02880eb00be049c6ea815d1b9902ce83c88390b96180416280d900a24a6a04dc0bd000a00d4103810701aa04b408b80b3133a034408a81750b26026c02880eb10a2049c6ea81331c1637341d182a48137026c0d38b04822b164c1978c3d1876149c61f40d1a0f2130c0fb40b3817a001401a8207020e045c06a812d065e034405980eb024e04547034127829a4ccc7b540eb9bf2053479b40ad84724a42028c12d015a01441d3902b1c16052c6de40d1865e188c07581d901a21d843b187af0f721b5433083cb1ed503ae83c804b0372132426182f9187a14a461d40ad9e6e39940a58f128143002c2b08fd3006a03d400280bd01d618744ce8593231202840b98179026a02b4851825705b502b6025801121b902860108127025e41e4056811709860282056c257015a0b6a097cba326aa04b67898f25266637c2093c021103206d483c830101aa0d8c57d41178346158c7038f6d1e661f3c7b540eb817a00d400280f5001600841c18819071e012c08b817f024e01fc090907901d504862b081bb216e0482093c56101be004402182f30b3d00867ba8f871c2a3cf47c68021094a10a481382571cf1045e00581170986129c1334117826200d2005c57b000a0d8c005410d800a0d8a085cf751c2a4ccc79e41079eea385479e92f11f1903be70684a91c0d03ae253800e81ab383c7c18f891e721f3c79140679be24a54789404d9e4a37c479492f11e25011e12e80a680433dd47c38e151f1a3cc40a683a30185005e067800f23864552007cc51189e1af4626400b8986129c5d940058b4202f400784cb0042002c344800518f6011c2808cbb055a3c92002c561077a00140108065045e003c00586710d0600d49c685e5086a0e5c0e2802307d2117c0a3400b801e0e5c87f8005806a0084025800f0996001413c827504ee31ec8c18d15197605ac10b8126800b0ef40108065045e00d40078397271a1584002800b0d0619c48ad916b0bca0094032804b072e05e40bf846526720f7c857835700fe06e42c181b28017168c0078005072e087c2b0800f006a10e41de802100ca08bc21b92e3000a132c1218831271a45ac04f832702fe05cc233887b07f6013400582e501aa00ac00b829904f5005e0468114800b0ef40108065045e003c0028683006a4e3433885e5002e00940118067009615dc2bf81bb036e0a8411e8c76800b003c0028017071a144a002c01700ce00140758f31001e132c00540eb806a11fc01083bd1332164c03f92f4800b005c01a802101d600940258005037103ae00b80670af600d4278862f00af015c0758f31124a2424169890481d7) (ReplayFast.packedGroup 6 0x444024804700a6010c131824d003a008c01480d9095a172430386010c16372411c806303de0ccc09685b701861aa437b84bb0089010e01e81110092011c068804300c2019409783612006035697a835b077610644bc84f501ad03466f483a7268625da061d31511a23842030d3151c22324470980611bbd010e98a8fdb0b4e384470a8ddf074e13643f8403d808e4c540598111007e010c06980c30b5a00f40888049025e0d840f5853701a100f67c0803d1dd9030e08880d3000a030a069c2930cfe04b2021c0b30222012402380430b6e034c12681ef095a13bc05640d38b6e00fc088804901aa04bc1b0900303d6034697a835b0776188406f80d301a1035698a8081101e3bb2021c0470166044407b803f074e010c12680d501b103de98a806d0a4a3f6c2d392e901ee0202021c3a7007e010c083412ba6e23c12059c0b3000a011c07583a702070f1c07c8e2c81d74ccc02340c3807e494c06740bf817e38e2059c1110092011c98a80b301863ddc7ed8361016204bc10a85370a8a3ef497a8bcd073e0eec081803f256e43e438c82351a32136411a8ccf00ad030e05981110092030c0328361016204bc0f8853725ea0d6c1dd89792371030e02393151e3e020403f814d0cc6030a059c047016623447de40b3808e02cc0988f2c816703ac33180b3029a04aa085c10b1f7904c679588211be504ae33180b3018700fc88d80c28127471411080d68087010c87c4047813e011a03dcf090fe63bfa023c07b1bf604ac03d8dfb1e82024c7a3865d008d01ee03d8e1682270eec97a407b822601ea097c04902222fb2089c005022501ee04986bb025a16e47ed807b1f3a024c01f865d098104b62de80050b75024e0498f3e80af1c6402b8710825700140744127a21a3b7a049ce170126049c03785ad1f4101be95b87111fee1c64400876300de3e72093c5a71f41024e70b8093022749cc7cf4093800a024c7ce410d821a3c040898f08821b443408641218c9e3baa08fc6d71edd010e95780432445045e77f91c11f5d04561d39315013e04546f8922516c9045698a93711dd90086197802082272454775410d9e8a193c7b7410b83fe3892083cf0b05763f2a081cde51c6a328403040fba62a0b32059c3a7016503de01f88cc81eb052432e917904321c5c1b892e481e31b5c79940ef918627ba075d3331c5503a60008f4881cf014438c407b9f4a3dac1d6807a81cb3ed47ba86d71c4503860008f5481a7044402480d281bf4c547bc80b117da4c0c78340d587d649ba069d37b2662058c0b08b2681a30e8c252828105dd033e7e682bb1e1900061d9855b045620fc38f8000818b055c9bd40bf9c66040c6eb40bd86ea0e040e940578ec620047fb8056817340ac71540b5a62a431c6ef40b381d238a2058c1ef17d9028626c90d32411026e1cc84bf08760b1c4af867923b202bc05b400796fe1fbc003913e81274a1470b400180024802048c3bd0a21013619e804d2331023698a8df881034c547be407fa62a382203dc4e31c3101e617d811e80ef0154134406f9a12343402b8f9e80cf0ec4271406189b202fa02fc71910021d8c3888cf11a163d8202bc54f0766175c0d49201272a44548eb93130b16070c4f98059061e4672028c7010ec615540238559040101363928236808f155482f91452211010e225834a806b00e44bb402f80920202015c2730199009e922902f16c9009634c801a8043458495b401f874612a4048401b8ab646cc3ad858c802f38547ca92731e79004e7b98f490c9e3882008cfb71c4649cc7a540058b420012007c28b16d1002e9bc80058b4600d48e880bd000a003c00580210d12006c01a8011038a004c012802f038a02f4002800f0016160c1b1890c802302f4002800f00160084338801b1c8600440838363000a02f4007800b0afe09240138595003e005a013c0bd000a003c00582490ac224345dc8bbd039e1b0c5d94021803602f4002800f001600d401083bf014e012c2bb802703ce15fc02182f50242187401540438afe37ac85185d320fe0482015c04b0d0a19cc17a833301260312013c577009615fc2be802a804302f4002800f001600d400d80a70022009c2bf807f02fe008402181171765010e05e8035000a003c005801b014e0044013804b02e615fc17a83331aae0bac12b81bb024200a41c0813901a205fc0f3818f21ae038425380e4804f004401a80bd000a003c005801b014e012c083857f036e06d426482f5022e005c0bf8026803700d48e8800506c602f4002800f001600d4008801b014e012c2bf857d005641a4085857d0afe15845dc8ba9121a1b3c3628bb303922ef2015c3bf0ac206d40db86090c3200940c6820f0399007e5da8bb90a4e2eda00dc03523a202f4002800f001615fc05e8005003e003c0058689003600ac053401f817a0014007800b0afe02f4002801b014e007c015c107009a0cbc03f8ba8803f02f40028035014e004401084c3017a0014007800b006a15f400d90690022158403f802b0b32129c00f402b83ce012c834807700f6060486683070b3e101c02180f70256054200fcc4d185e1b14067401b806a474401a8005017a003c005857f0022029c1b1804b036e063440c81b520f22bec7bd40179ede3e2479c8e0f074e44f2008c0bd000a003c2bb800a801f31ec67e400b8b46)) (q (ReplayFast.packedGroup 6 0x155c3d4858d0b1618fc26287aa804f185430b858e804b10ec0c84021873243fc93184b7086a020c1df911703a200840b84023800a38b2010c3990106064c2b383bd24c612dc87f817d03a2105406d401f8ab6348a00bc165210d004e1e080051b4900461e080051b4d002e02b921e801300440048023013e002c00f93150026010c6fc40138096014c7ed80b106c2004c00b401f813e00446fd80e90022027c6fd800b000a3f6c0788f528017002c00ac011013e37f2005c00b19aa4a7a005c09f002237ec07480150022008c04f8dfb025a12fc0028f53004227bc19b8681005e007c27183b11e8609ac06d86a706f60d5437b800b0c0206548664021802200147a9809f1bf604b4792805109c61c641d891351e86272c75740158022005479983ad1e8a03047a4825b0e4500560088f33075a027c6fd800509c63d4a009c10f02f605e4009861f0a6614bc28a80151fe9007e03e81808023007c0088021074e027c0814021800a027c1d388d10171007e0088070802f0d840f7804b016205ec08780130a5e04bc04f91e1036a084c1cb857f21fe119c0248468802b00542dc83970049005634080bd13de1bdc27e86ab20a1004e03292f506b613d48b84011a666005c10d80090096008c04f8013003e02c4034817b002a0e5c2d684ed002200847928025840e1a246364015809602c40bc817b02da07bc0978065013e014c2dc8015017a27bc11784fd1fea414421a8b82802b084c8f081b5002a01e429d9055207e414c37b401f80ca014c09685b70cfa0e5c00f8f25040e02f40e9822f0245007e2db812d0cfa0e5c25f895f007e49cc0478ec28027005c04f8012802f008c00280171fb604b40778f251f3a039c95b40178c9e3da2004c09f002e00940048ddd013e32246468dfb069a0e9c0138e031fb60d84702855b23664c0400d8775018e31f43ab902d09fe070c187805903b2076c3a4875d25ea41b43bb812f044e0eec3c687eb1b7638044f9801f00824962013c18503be04a49ab8f53000a3812004c025004600f401483a7001201142d6800119aa3b9c7b383c9004e12a478d8d391ec101160008ee7221a3d8a004c017004a008c04f803d005216dc7a982110b72011c0044029800a00a201ec025002e3b7c66f8ce300c23f6c81a8f4903b2076c2ad91b30766011400d8775234204bc3aa90190b5a0c3c73387fd00b20d7c7a5813b1a464e2a012c0170046027c01e8de3013e009402f806306c20e9c19e806f0b5a01ec8d993010036483c07c8775205a13fc96a84730eba4bd411383bb0d8e38ea03dc09f1c5901be04f90931c55018e09685b7097e19f41cb895f00c604046f64063874e0cf415d8e3f194e328c6eb920f0212109c0e98df680bf00147ed80d0804b37840c290931c3e001471083b323664c043ab84ff0e92403470e83610b5a4bd41dd802480930e0482884fc808f12fc1b080bd13de0cdc34084fd25ea0f7c18083050a66143c30790650ded00f699980170046027c01e806f008e16b4008804904620614499803f1a364d9c04581db0e321c4401387630e023fdc7928227230a07f47fe8d390656157c1af8fab0f06471c8724047808e01269398f00808f49cc8e08fb0807b00fc1a680051fb600f477f8fef1df900f6407910d1f5d005e04f801700f6005c01e931500870e9c27180011ea6001479d403d9e66088c76f40259bc2386c71080251c45005e00b80430046027c01e8047000a16b41d380491a724c546ef8e151c2600947064047a62a377c8498e10807b005c04f8de11c0e017484983ad1c3e001480c8e20802f010c011809f00be018c98a803d008e16b469c801700023bca00bc3a7262a491414080170e3212a438091b31f15011e01e8023013e011c031403d813e018c002803d0101018e01f807f00c60014009d273002501fe8df8eea80c700fc40791bf1ee1017e999805e808f011c2dc405f8086027c792805f024201bc2d680270021017e00285a700420392021c09f0086018c07d8dfa8087027c02180fb1bc2381c70e9093075a2e6402f4043a666010a03dc08d1bf5018e030931505a901860938f4480bf387c0028e20808700fc0868005022e01ec957811f03be065a004c6bb06c2027c021934501161c64400800907764bd427f8a431ea900263888ff70e32200424f83a71eaa00248bd939523ae11ec02f4049813e4c5408a8e1480870d8409780430a6e044a023c03f01161c543ce804723f227ba023c03f1b26408a022cf5300ae4912021c36100ca012408881f1025e46e429b897906b500be1de80650a1a4bd4460903b209a00bc2d5403d813e07fc05a4023813e008c6fe803d0046038201ec023000a011c014c1ff1ea5008e0118e250052008c01e4029805200fc0239315004600147ed93c51f0900a60118029007b00047df4029804600147dd88211f79008e011804701d60e9c3168dc08047008c0598047262a00f47058029074e04447198a05078e37943da87b3049a1e6c7fb80d907d6062a01ec047262a008c01e8f77005304440248065005100f601180b3008e04b4095867f0215008e0888049008e00f403f8065004600a609783610a6e0352011c047007a0444059802301a600141d3812d25be0f1c3dd83a70222038c0148157030212ec05f8a051b8e471c6f34029a3ae033a011c03d0166) (ReplayFast.packedGroup 6 0x14405987ef0fea1fe4024824d1fee40b405c87cb0eca08147fe92a7153211649898187031205642fd83ed037900760318061003a01f2012cd650a323b2a010c025004200a479a80a5052a360a014c029005602d47be4029804200a40158d8d0a3216a47bd402b8c9e0092014c0a50041009601080a30056008405180251ba200a4712842b1c1201741d6800c8053008400780a31bfa382402e833d004a374464d8c9f222a155464e93510e3e347415a8de321da389c6f980bd23da139c7144025801e00b401288731ef20ec479a803f01161c440cc8ff71b1a031404e4025801e00840148025005a02bc04283b900723d4c2b0839502a246fc0188033012604446c140398c9e00b2012c4bd072603cc01280c31a6100b601080a3005200ae05a8e2a8053003c43980290056019c7bc402b875a138c014c00f0042028c64f8c9b004a3894704805d10e609a4713402587720092010c07900960eb4010802f00124adc6ca80468043003c01088730162012c02e83ad000a02345af81e5012a00d2010c07d00960174002808d00f2018c0308009008e1464029801d8b4e00ac032401783c601d2007c0b5001d00460528d50801f003c064801122461c643b180171ea2078c11240178b5201e2008c00f005a01e2007c00f1d0e005c00e8011001e032401c805509723f2c0108e2b14023ef421a839303c6498438540218146004200ec00f1d0e005c008800f0192028c7158fc51fe63f2c7668a011f7a0e4c25e923b07d6113a00bc5a900230234007c0c9001e00442d485191d090046038800f803a03240088021104200e402a808b0e321c543a5870d00ae063c96c808b0e223fdc38c87011a4a34a48419203012e0acc00b8c6b001e3b2a010c0110192008428c80a31c51008600880c90a32014a008c5a901920044043806d014d00462d4801d019200e419e8055005e008401a80110eb20d1c02487a10f321e7c3d1804f0e021ca4387929303b2017c05880a9027e176c37c80cd0166060c11d802880bf12bc159908280432d7c931802107d6028402440518aaa01ec100401d803a017c741401d80a2280402f801d1f71014602f80510146389a02fc06700bd01a628c8fba80bf032400e805100ee0372028c07d003a032402a8519010601542d3826900aa027c048808100570ec419e80c122fe00341488007085e10b4197832b09ae133c3c3401d80a2032400e851900ce16a47e1400f81161c643b181c102b2056c05487150e4e1c4439a870109c60db426081892626089c15c800f00561bf202bc039255e4e64784819b0695014600e806700f90076064801d0146011628c85a91c5100760648071008a01f41d8805500da012c00e8051016210c40064051a0aa48c40ab82b32425011602a83ad202a00bc02b8051008a169c4de806900fd015e80a83ad0a320cf402a805f00ae034425f804900ca26f4034c30b0165015e03485a700ad017e1d6803901524b140ae806b0e3e25cc8c5405780be26f402b80b281a30eb401c8055058e0fac1a38be30f31032606480c701a2360c6d292b70e32127c069d1ed0b52368a068c0a5018d033e95b8719093e138c8f683b11f85032606380a501463542063c009008d030e21d80af0d0e4722010c9bd0041020e134808280f744e482f405787620304185805680a301ec28c80508183155406040b9a05a3fdc841811d254d01d601c8055235601d2012c4bd0726009416080b8807b0e4c01e40ad807209343e280ad07d603f48ba402587260ee401240c1876210c48be8d1c817f0e4c128904b22a502f61c98b030cea454a05cc43b010a16fc91d402380461c7a013c3b7004d000e1d98003275902d62d280048137075c38f40418766406200ac0fd0191004e0098015014600d200ace250027005400980a3008e026c8e880408137011c2c38041137a02cc05a809b0b7102d68cc871f0eaa48840584041a6b20122009c02f002600546a884bd072637f42d780411c550046008838a8167004479240b180223aea04fc0111a2502460088d10811f0044258408d80223e72041c0111f4502060088fa680ff00447d6407d80223e6203dc0111e8501e60088f3e80e3004473d406f80223e7a034c0111d7d01960088fa080c7004468440618022343202fc0111d39015e0088ec480a700447cd405180223ea2025c0111ed101260088ef6808f00446cc404580223bea00ac0a50029004e00980a30026011471440418072466438f879b00820132022c0a51bfa3544021c1e300721eb2020c42723f5004e2c3802f002647442db40138022027c146801326163672009c09f0e9a00440098d70807b0eec21a8150806b00447cb402f8022385a014c2050365004600883c10011001e003900880232344008402788820542009c1df004d00460098010804f06149ab40118022360a009c0110026009c8e88f52804f00447a983c1000a00447aa83a500224dac6fe401380223d4c00883c1000a3d549ac8ee080232344008924d0025004692680111b4d007600e89790a1a02441b5401191a20042011c75521050046008935f1b4900460808011004e008c1e0800523a20832011c0290782008a013c0390ad60cf41d29243006a49bc3da87b90ec620043aa91b30bee156c01383dd0f51009e3aa8203215608942948026805300e493c4027804e))) (q (q (ReplayFast.packedGroup 5 0x4b0c1228659033244947e84015803e002c0018e8910e63b3c0a1801d002a3f442d784131f99005600f800b00063a244398ecf00660f9438a870d0e221cd438c849f0e2610ac0a1805508de005c09291d500e61d641b781d903c2133405581051e1a3ffc05687331e5e1f740478014800b007400f800b00063a247bf887312523b3c0028fbe803f0004052801c8033003c7aa40178e3e44b2005c001002e003c7e383b10331001601983e50e223fdc1d6912c8007000c00280550076310a001c01d000a015401d8019001e000c6218fbe8007007c001800522f21c447fb801f001e00640058fd50b6600a2005c56b01ea0fc4005401f80320094002805500423ef40078fbf004e3ee48cc8723100216c47e0801f1f7d009e1ca808509720edc2208165004e22cc24e4025800a45e43888ff7004a00b4010844102ca0edc25c849d000a45e43888ff7010a00640aa8ae1010a11041db849d02aa00aa016c00522f21c447fb802d001e4102016c00522f21c447fb8410804b0e540078ae0804300946358019000a015401d800f00160cf493681f90e321c4438a87170ec63fdc39a87270f9646647e880211a6a3efc767846f07e202a486f845501ea032c37c815b02b2023c07f81c122d1002e0078f5300163d52012c0250e223fdc00c8005016a00ae2d78029a3323efc7aa84611f990096635801922f249b47a64019803212f41c98005007602ec007802512be48ec303808b0e223fdc0148157016e4152014d14101320ecc7e34025801e006400280550076310c01040198032001402a803b017600940078c431d9d00961db84bd017e49d200cc03b0276022400287111fee00648378024803304ec00280550e6a3fdc86f81570236466425e83930b52001403680bb05c600841db8435261e16cc2d781511faa00647e8854d04fa09b4116811904c23cba012d199001e3f32010cfc71fe63b3a002c0c7014a00146c1401d801e01ba005cceb19ce002a00bc00f1b4d0016939800500de02946d34015829a2daa007c00500f2028c6fe85a91ea202948378d82800b02d40078005014a028c7158da50b52005c7e54005800a0232007c0210052003c052801d0b5200c44398025097200fc04587111fee1c64380849f01a615548f690c50172497402a80971a4e34ac7848f2b02ae00d40168fff0056005493d40358726250405e83eb0ace145c26991888063007401485a9019d00b60348da080573f3c28c8da8805300740048087014d007600e80a3014a01146a8401d8012011c28c805300aa003c0178b5f003a21cc0f280b1006a00a42d38064805310ac2aa805500c219741578fff0ae2) (ReplayFast.packedGroup 3 0x2c004807d00ee011a006c00d000e0074004808d0162011c5e59199013602ca006c009003a0ecc0588047085601540064007800e002e046800900160154023400b803a480438f875523a246cc0244007800e02cc004801d23021fbc7fb9199008d001e003808d23a2002400e83b300e2011c024807900aa0cf401b4007803a0ecc005806100c64c0402091f30036001c076877513e6016c02c830f03b64672005c049001e086c224820500e20ffc03c83f1172d0016220923323d2055c15980230139000e02a825e80030004007801f1b4e0064002801f001600740018d331d1234dc17180151f7e0e4c21a803d1282)) (q (ReplayFast.packedGroup 2 0x1400584b9076e00046fe8007001e38b4715854f001235440268003084e10ac34b83091ba1002e0008e27000e003c7168e2b1bfa10a4004804d1aa100260528004800f003c0028001000e16bc71440078002001c6fe8001000a010c0084007800238b2002c005000200ba002c01d000e0ecc006800b000a) (ReplayFast.packedGroup 1 0xa000c00080130039001605180030002004c0078e2c8007000c05180048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26668 : (runProg 6 (evenMask 217) (s26668,get4 s26668 0) p26668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h22 h24 h36 h38 h44 h56 h72 h78 h80 h85 h98 h108 h120
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u23 := (R u24 (R u21 (R u7 Z1151 7) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s26668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u23 23),Z4722,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u23 23),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u23 23)⟩,⟨(R Z2166 u108 108),Z5596,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2975 121),(R Z6996 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z191,(R (R Z4132 u22 22) u78 78),Z191,Z191⟩,⟨(R u91 Z1390 91),(R Z5067 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,Z6018,Z2406,Z2406⟩,⟨Z3200,(R (R Z7272 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4316 u22 22) u23 23),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1550 u78 78),(R Z5176 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2600,(R (R Z6576 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3326,Z7544,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4512,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u101 Z1895 101),(R Z5377 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2795 120),(R Z6840 u98 98),(R u120 Z2795 120),(R u120 Z2795 120)⟩,⟨Z3591,(R (R Z7781 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R (R (R Z1222 u8 8) u22 22) u23 23) 24),(R Z4915 u78 78),(R u24 (R (R (R Z1222 u8 8) u22 22) u23 23) 24),(R u24 (R (R (R Z1222 u8 8) u22 22) u23 23) 24)⟩,⟨(R Z2220 u108 108),Z5691,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7014,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4164 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1422 91),(R (R Z5093 u22 22) u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2434,Z6077,Z2434,Z2434⟩,⟨Z3237,Z7317,Z3237,Z3237⟩⟩,⟨⟨Z628,(R Z4358 u22 22),Z628,Z628⟩,⟨(R u91 Z1597 91),Z5206,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2645,(R (R Z6632 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3385,Z7699,Z3385,Z3385⟩⟩,⟨⟨Z913,(R Z4556 u36 36),Z913,Z913⟩,⟨(R u37 Z1959 37),(R Z5432 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2886 120),(R (R Z6863 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3639,(R (R Z7802 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3903 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1330,Z4979,Z1330,Z1330⟩,⟨(R u101 Z2317 101),Z5736,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),Z7033,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z472,Z4206,Z472,Z472⟩,⟨Z1483,(R Z5119 u78 78),Z1483,Z1483⟩,⟨(R u80 Z2481 80),(R Z6361 u98 98),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3268,Z7374,Z3268,Z3268⟩⟩,⟨⟨Z679,(R Z4398 u23 23),Z679,Z679⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5256,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2688,Z6682,Z2688,Z2688⟩,⟨Z3462,(R Z7742 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u27 Z938 27),Z4604,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z2011,(R Z5487 u22 22),Z2011,Z2011⟩,⟨(R u57 Z2917 57),(R (R Z6910 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3716,(R (R Z7822 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4084 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1365 27),Z5029,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2369,Z5829,Z2369,Z2369⟩,⟨Z3174,(R (R Z7241 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z512,(R Z4260 u23 23),Z512,Z512⟩,⟨Z1519,(R Z5139 u78 78),Z1519,Z1519⟩,⟨Z2565,(R Z6538 u98 98),Z2565,Z2565⟩,⟨Z3297,(R (R (R Z7524 u44 44) u98 98) u108 108),Z3297,Z3297⟩⟩,⟨⟨(R u80 Z751 80),Z4452,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1854,(R Z5327 u23 23),Z1854,Z1854⟩,⟨(R u101 Z2729 101),Z6770,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3548,(R Z7761 u98 98),Z3548,Z3548⟩⟩,⟨⟨(R u24 Z1006 24),Z4666,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u121 Z2096 121),(R Z5529 u23 23),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),Z6951,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1140,Z4730,Z1140,Z1140⟩,⟨Z2170,(R Z5616 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2979 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4138 u78 78),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1394,(R (R Z5074 u23 23) u78 78),Z1394,Z1394⟩,⟨Z2415,(R Z6061 u98 98),Z2415,Z2415⟩,⟨Z3204,(R (R Z7276 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4326 u22 22),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1559 27),(R Z5181 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2618,(R (R Z6601 u44 44) u108 108),Z2618,Z2618⟩,⟨Z3351,(R (R Z7548 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4524,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1899 101),Z5401,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2827 u56 56),(R Z6844 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3598,Z7787,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z4923 u23 23),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u37 Z2278 37),Z5699,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3075 u44 44),(R (R Z7018 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4172 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1427 91),(R (R Z5102 u23 23) u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z6090,Z2443,Z2443⟩,⟨Z3246,Z7349,Z3246,Z3246⟩⟩,⟨⟨(R Z644 u5 5),(R Z4366 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u24 Z1608 24),(R Z5227 u23 23),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2651,(R (R Z6639 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3417,(R (R Z7713 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z921,(R Z4570 u36 36),Z921,Z921⟩,⟨(R u37 Z1969 37),(R (R Z5454 u22 22) u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2891 120),(R (R Z6868 u44 44) u108 108),(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨Z3661,Z7808,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4054,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1345,Z4985,Z1345,Z1345⟩,⟨Z2329,(R Z5760 u36 36),Z2329,Z2329⟩,⟨(R u121 Z3137 121),(R (R Z7181 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z480,Z4220,Z480,Z480⟩,⟨(R Z1498 u85 85),(R Z5124 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2529 121),(R (R Z6373 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3276,(R (R Z7378 u44 44) u108 108),Z3276,Z3276⟩⟩,⟨⟨Z689,(R Z4412 u23 23),Z689,Z689⟩,⟨(R (R Z1735 u36 36) u38 38),Z5290,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2693,Z6702,Z2693,Z2693⟩,⟨Z3491,(R Z7746 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u91 Z964 91),Z4620,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5492 u22 22),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),Z6921,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3743,(R (R Z7826 u44 44) u108 108),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1377 27),Z5039,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2379 u78 78),Z5850,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3183,(R (R (R Z7250 u44 44) u98 98) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u27 Z529 27),(R Z4274 u36 36),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1528,(R Z5146 u78 78),Z1528,Z1528⟩,⟨Z2574,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2574,Z2574⟩,⟨Z3302,(R Z7530 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u80 Z760 80),Z4470,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5334 u23 23),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2740 101),Z6776,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3564,(R (R Z7769 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z1019,Z4672,Z1019,Z1019⟩,⟨Z2112,(R (R Z5550 u23 23) u36 36),Z2112,Z2112⟩,⟨(R u57 Z2947 57),Z6955,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z4906 u22 22) u78 78),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2193 u44 44),Z5650,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,Z7006,Z2998,Z2998⟩⟩,⟨⟨(R u72 Z285 72),(R Z4146 u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1398 27),(R Z5082 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,Z6065,Z2421,Z2421⟩,⟨Z3208,Z7281,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z602 80),(R Z4334 u22 22),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1580 91),(R Z5191 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,Z6605,Z2626,Z2626⟩,⟨Z3372,Z7560,Z3372,Z3372⟩⟩,⟨⟨Z898,Z4532,Z898,Z898⟩,⟨(R u101 Z1904 101),Z5415,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2834 120),Z6852,(R u120 Z2834 120),(R u120 Z2834 120)⟩,⟨Z3616,Z7794,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4931,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z5711 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,Z7022,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z441 65),(R Z4184 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1446,(R (R Z5107 u23 23) u78 78),Z1446,Z1446⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6196 u98 98),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3257,(R (R (R Z7355 u44 44) u98 98) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R Z665 u78 78),(R Z4376 u23 23),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1629 u16 16),Z5241,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2677,(R (R Z6644 u44 44) u108 108),Z2677,Z2677⟩,⟨Z3437,(R (R Z7717 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z929,(R Z4582 u36 36),Z929,Z929⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z5463 u22 22),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u120 Z2899 120),Z6874,(R u120 Z2899 120),(R u120 Z2899 120)⟩,⟨Z3670,Z7813,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4062 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1352,Z4995,Z1352,Z1352⟩,⟨Z2348,(R Z5773 u36 36),Z2348,Z2348⟩,⟨(R u121 Z3144 121),Z7204,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z501,Z4230,Z501,Z501⟩,⟨Z1503,(R Z5129 u78 78),Z1503,Z1503⟩,⟨Z2553,Z6390,Z2553,Z2553⟩,⟨(R Z3286 u56 56),(R (R Z7382 u44 44) u108 108),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4420 u23 23),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1788 u36 36),Z5296,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2706 37),(R (R Z6724 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3515,(R (R (R Z7750 u44 44) u98 98) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u91 Z977 91),Z4640,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u120 (R u72 Z2053 72) 120),(R Z5507 u22 22),(R u120 (R u72 Z2053 72) 120),(R u120 (R u72 Z2053 72) 120)⟩,⟨(R u121 Z2934 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3756,(R (R Z7830 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4116,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1381 91),Z5048,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2383,Z5866,Z2383,Z2383⟩,⟨Z3192,(R Z7255 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z548 91),Z4288,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1535,(R (R Z5155 u36 36) u78 78),Z1535,Z1535⟩,⟨Z2585,(R Z6549 u98 98),Z2585,Z2585⟩,⟨(R u120 Z3307 120),Z7534,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u80 Z810 80),Z4484,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u37 Z1885 37),Z5347,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6798,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3570,Z7773,Z3570,Z3570⟩⟩,⟨⟨Z1035,Z4684,Z1035,Z1035⟩,⟨Z2135,(R Z5578 u23 23),Z2135,Z2135⟩,⟨(R u57 Z2951 57),Z6983,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4910 u78 78),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2211,(R Z5671 u36 36),Z2211,Z2211⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7010,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4154 u78 78),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u27 Z1402 27),(R (R Z5089 u22 22) u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2430,(R (R Z6073 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3219,(R Z7310 u98 98),Z3219,Z3219⟩⟩,⟨⟨(R Z615 u108 108),(R Z4344 u22 22),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1590 91),Z5201,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z6618,Z2639,Z2639⟩,⟨Z3378,(R Z7693 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R Z908 u22 22),Z4546,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1940 101),(R (R Z5426 u22 22) u23 23),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2840 120),(R (R Z6856 u44 44) u108 108),(R u120 Z2840 120),(R u120 Z2840 120)⟩,⟨Z3632,(R (R Z7798 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4947,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R Z5716 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,Z7027,Z3105,Z3105⟩⟩,⟨⟨Z455,(R Z4194 u22 22),Z455,Z455⟩,⟨(R u21 Z1467 21),(R (R Z5113 u23 23) u78 78),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u80 Z2470 80),(R Z6256 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3263,(R (R Z7363 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z670,(R Z4388 u23 23),Z670,Z670⟩,⟨(R Z1654 u88 88),(R Z5248 u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2682,(R (R Z6651 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3451,(R Z7737 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z933,Z4594,Z933,Z933⟩,⟨(R u101 Z1987 101),(R (R Z5470 u22 22) u36 36),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6906,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩,⟨Z3694,(R (R Z7818 u44 44) u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4072,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1356,Z5003,Z1356,Z1356⟩,⟨(R Z2354 u38 38),(R Z5780 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3158,(R (R Z7208 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R Z508 u78 78),Z4248,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1510,(R Z5135 u78 78),Z1510,Z1510⟩,⟨Z2560,Z6526,Z2560,Z2560⟩,⟨(R u120 Z3292 120),(R Z7512 u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u7 Z735 7),Z4436,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1814,Z5304,Z1814,Z1814⟩,⟨(R u37 Z2714 37),Z6760,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3524,(R Z7754 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z989,Z4652,Z989,Z989⟩,⟨(R u120 (R u72 Z2057 72) 120),(R Z5516 u23 23),(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u121 Z2939 121),Z6929,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4124 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u91 Z1385 91),(R (R Z5059 u23 23) u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,Z5998,Z2392,Z2392⟩,⟨Z3196,Z7264,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z557 91),Z4304,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1544,(R Z5167 u78 78),Z1544,Z1544⟩,⟨(R Z2591 u98 98),(R Z6562 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3317,Z7540,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4502,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1891 101),Z5360,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2791 120),(R Z6829 u98 98),(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3577,(R (R Z7777 u44 44) u108 108),Z3577,Z3577⟩⟩,⟨⟨(R Z1040 u88 88),Z4692,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2150,Z5591,Z2150,Z2150⟩,⟨(R u57 Z2955 57),(R Z6992 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4724,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5599,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2976 121),(R Z6997 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4134 u23 23) u78 78),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1391 91),(R Z5068 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,Z6022,Z2409,Z2409⟩,⟨Z3201,(R (R Z7273 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4320 u22 22),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1551 u78 78),(R Z5177 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2606,Z6580,Z2606,Z2606⟩,⟨Z3337,Z7545,Z3337,Z3337⟩⟩,⟨⟨Z830,(R Z4514 u36 36),Z830,Z830⟩,⟨(R u101 Z1896 101),(R Z5379 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R (R (R Z6841 u44 44) u98 98) u108 108),Z2797,Z2797⟩,⟨Z3593,Z7783,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u24 (R (R Z1223 u22 22) u23 23) 24) u56 56),(R Z4918 u78 78),(R (R u24 (R (R Z1223 u22 22) u23 23) 24) u56 56),(R (R u24 (R (R Z1223 u22 22) u23 23) 24) u56 56)⟩,⟨(R Z2221 u108 108),Z5692,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3052,Z7015,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4166 u78 78),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1423 91),(R (R Z5095 u22 22) u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,Z6085,Z2435,Z2435⟩,⟨Z3239,(R Z7343 u98 98),Z3239,Z3239⟩⟩,⟨⟨Z630,(R Z4360 u22 22),Z630,Z630⟩,⟨(R u91 Z1598 91),(R Z5214 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,(R (R Z6635 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3388,Z7701,Z3388,Z3388⟩⟩,⟨⟨Z914,(R Z4560 u36 36),Z914,Z914⟩,⟨(R u37 Z1960 37),(R Z5441 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2887 120),(R (R Z6865 u44 44) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3641,Z7804,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3931,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1331,Z4980,Z1331,Z1331⟩,⟨(R u101 Z2320 101),Z5737,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3123 57),Z7177,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z473,Z4210,Z473,Z473⟩,⟨(R Z1494 u85 85),(R Z5120 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2482 u108 108),(R Z6362 u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3270,Z7375,Z3270,Z3270⟩⟩,⟨⟨Z680,(R Z4400 u23 23),Z680,Z680⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5270 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2690 120),Z6690,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3463,(R Z7743 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u27 Z945 27),Z4612,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5488 u22 22),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2924 57),Z6911,(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3719,(R (R Z7823 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1371 27),Z5034,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2376,Z5840,Z2376,Z2376⟩,⟨Z3178,Z7242,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z518 27),Z4264,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1522 u22 22),(R Z5141 u78 78),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2567,(R Z6539 u98 98),Z2567,Z2567⟩,⟨(R u120 Z3298 120),(R Z7525 u98 98),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 Z753 80),Z4460,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5328 u23 23),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 Z2732 101),Z6771,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3550,(R Z7764 u98 98),Z3550,Z3550⟩⟩,⟨⟨(R u24 Z1008 24),Z4667,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u121 Z2102 121),(R (R Z5545 u23 23) u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),(R (R Z6952 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨Z2181,Z5630,Z2181,Z2181⟩,⟨(R u121 Z2980 121),Z7003,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4140 u78 78),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1395 27),(R Z5076 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2416,(R Z6062 u98 98),Z2416,Z2416⟩,⟨Z3205,(R (R Z7277 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4328 u22 22),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1560 27),(R Z5184 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2620,(R (R Z6602 u44 44) u108 108),Z2620,Z2620⟩,⟨Z3352,(R (R Z7549 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z859 65),Z4526,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1901 101),Z5402,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2829 u23 23) u56 56),(R Z6847 u98 98),(R (R Z2829 u23 23) u56 56),(R (R Z2829 u23 23) u56 56)⟩,⟨Z3613,Z7789,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4924,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),Z5700,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3076 u44 44),(R (R Z7019 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4178 u78 78),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1428 91),(R (R Z5103 u23 23) u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2449,Z6094,Z2449,Z2449⟩,⟨Z3247,Z7351,Z3247,Z3247⟩⟩,⟨⟨Z657,(R Z4368 u22 22),Z657,Z657⟩,⟨(R u24 Z1615 24),(R Z5228 u23 23),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2656,(R (R Z6640 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3432,(R (R Z7714 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨Z924,(R Z4572 u36 36),Z924,Z924⟩,⟨(R u37 Z1970 37),(R Z5457 u22 22),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2893 120),Z6869,(R u120 Z2893 120),(R u120 Z2893 120)⟩,⟨Z3663,Z7810,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1347,Z4988,Z1347,Z1347⟩,⟨Z2341,(R Z5767 u36 36),Z2341,Z2341⟩,⟨(R u121 Z3138 121),Z7182,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z481,Z4224,Z481,Z481⟩,⟨(R Z1499 u85 85),(R Z5125 u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2537,(R (R Z6375 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3277,(R (R Z7379 u44 44) u108 108),Z3277,Z3277⟩⟩,⟨⟨Z690,(R Z4414 u23 23),Z690,Z690⟩,⟨(R Z1737 u38 38),Z5292,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2697,Z6704,Z2697,Z2697⟩,⟨Z3495,(R Z7747 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u91 Z967 91),Z4622,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5493 u22 22),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),(R Z6922 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3746,(R (R Z7827 u44 44) u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4110,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1378 91),Z5040,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2380 u78 78),Z5851,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3186,(R Z7251 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u27 Z531 27),(R Z4276 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1530,(R Z5147 u78 78),Z1530,Z1530⟩,⟨Z2578,(R (R (R Z6543 u44 44) u98 98) u108 108),Z2578,Z2578⟩,⟨Z3303,Z7531,Z3303,Z3303⟩⟩,⟨⟨(R Z776 u71 71),Z4472,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5335 u23 23),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2753,Z6795,Z2753,Z2753⟩,⟨Z3566,Z7770,Z3566,Z3566⟩⟩,⟨⟨Z1025,Z4674,Z1025,Z1025⟩,⟨Z2117,(R Z5567 u23 23),Z2117,Z2117⟩,⟨(R u57 Z2948 57),Z6956,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z4907 u23 23) u78 78),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2195 u44 44),Z5656,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7007,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4148 u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u27 Z1399 27),(R Z5083 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2425,Z6066,Z2425,Z2425⟩,⟨Z3209,Z7282,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z603 80),(R Z4336 u22 22),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1584 91),(R Z5192 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,Z6607,Z2627,Z2627⟩,⟨Z3373,(R Z7688 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z899,Z4536,Z899,Z899⟩,⟨(R u101 Z1933 101),Z5417,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2837 120),Z6853,(R u120 Z2837 120),(R u120 Z2837 120)⟩,⟨Z3618,Z7795,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4934,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),(R Z5712 u36 36),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3101 u108 108),Z7023,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4186 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,(R (R Z5108 u23 23) u78 78),Z1447,Z1447⟩,⟨Z2463,Z6200,Z2463,Z2463⟩,⟨Z3259,(R Z7358 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R Z666 u78 78),(R Z4378 u23 23),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u80 Z1635 80),Z5242,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u120 Z2678 120),(R (R Z6646 u44 44) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3439,(R Z7733 u98 98),Z3439,Z3439⟩⟩,⟨⟨Z930,(R Z4584 u36 36),Z930,Z930⟩,⟨(R u37 (R u7 Z1974 7) 37),(R (R Z5466 u22 22) u36 36),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u120 Z2902 120),Z6877,(R u120 Z2902 120),(R u120 Z2902 120)⟩,⟨Z3689,Z7814,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R Z4064 u22 22),Z88,Z88⟩,⟨Z1353,Z4997,Z1353,Z1353⟩,⟨(R Z2350 u38 38),(R Z5774 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3149 121),(R Z7205 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z505,Z4242,Z505,Z505⟩,⟨Z1504,(R Z5131 u78 78),Z1504,Z1504⟩,⟨Z2554,Z6394,Z2554,Z2554⟩,⟨(R Z3288 u56 56),Z7383,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z695 u16 16),Z4424,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1789 u36 36),Z5297,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2708 37),Z6750,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3517,(R (R (R Z7751 u44 44) u98 98) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u91 Z980 91),Z4644,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u120 Z2054 120),(R Z5508 u22 22),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u121 Z2935 121),Z6926,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3757,(R (R Z7831 u44 44) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4118,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1382 91),Z5049,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2386,Z5954,Z2386,Z2386⟩,⟨Z3193,Z7257,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z550 91),Z4290,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1537,(R (R Z5156 u36 36) u78 78),Z1537,Z1537⟩,⟨(R Z2588 u98 98),(R Z6552 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u120 Z3308 120),Z7537,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4486,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5353 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6800,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3572,Z7774,Z3572,Z3572⟩⟩,⟨⟨(R Z1036 u88 88),Z4686,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2137,(R Z5579 u23 23),Z2137,Z2137⟩,⟨(R u57 Z2952 57),(R (R Z6985 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z4912 u78 78),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨Z2214,Z5680,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7011,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R u7 (R Z323 u5 5) 7) u8 8) u23 23),(R Z4156 u78 78),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u23 23),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u23 23)⟩,⟨(R u27 Z1403 27),(R (R Z5090 u22 22) u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2431,(R (R Z6074 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3232,Z7311,Z3232,Z3232⟩⟩,⟨⟨Z618,(R Z4346 u22 22),Z618,Z618⟩,⟨(R u91 Z1591 91),Z5202,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,Z6623,Z2641,Z2641⟩,⟨Z3380,(R Z7695 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R Z909 u22 22),Z4548,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1941 101),(R (R Z5428 u22 22) u23 23),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2841 120),Z6858,(R u120 Z2841 120),(R u120 Z2841 120)⟩,⟨Z3633,(R (R Z7799 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,Z4949,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z5732,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z7030,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z459,(R Z4198 u23 23),Z459,Z459⟩,⟨Z1470,(R Z5115 u78 78),Z1470,Z1470⟩,⟨(R u80 Z2471 80),Z6262,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3264,(R (R Z7370 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z676,(R Z4390 u23 23),Z676,Z676⟩,⟨Z1659,Z5251,Z1659,Z1659⟩,⟨(R u120 Z2684 120),Z6658,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3454,(R Z7739 u98 98),Z3454,Z3454⟩⟩,⟨⟨Z934,Z4596,Z934,Z934⟩,⟨(R u101 Z1995 101),(R (R Z5471 u22 22) u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R Z2910 u88 88) 120),(R Z6907 u98 98),(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩,⟨Z3696,(R (R Z7819 u44 44) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1357,(R Z5013 u36 36),Z1357,Z1357⟩,⟨Z2356,(R Z5782 u36 36),Z2356,Z2356⟩,⟨Z3160,Z7209,Z3160,Z3160⟩⟩,⟨⟨Z509,Z4250,Z509,Z509⟩,⟨Z1512,(R Z5136 u78 78),Z1512,Z1512⟩,⟨Z2562,(R Z6534 u98 98),Z2562,Z2562⟩,⟨Z3293,Z7516,Z3293,Z3293⟩⟩,⟨⟨(R u7 Z738 7),Z4442,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1815,Z5310,Z1815,Z1815⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6765,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3525,(R Z7755 u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u24 Z1000 24),Z4656,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u57 Z2067 57),(R Z5523 u23 23),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),Z6931,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4126 u78 78),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1387 91),(R Z5060 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,(R (R Z6002 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3197,(R (R Z7265 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z560,Z4308,Z560,Z560⟩,⟨(R Z1547 u78 78),(R Z5172 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2592 u98 98),(R Z6564 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3318,Z7541,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4504,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1892 101),Z5361,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2792 120),(R (R Z6832 u44 44) u108 108),(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3578,(R (R Z7778 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R Z1041 u88 88),Z4700,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2162,Z5592,Z2162,Z2162⟩,⟨(R u57 Z2956 57),(R Z6993 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1138,Z4726,Z1138,Z1138⟩,⟨(R Z2168 u98 98),Z5601,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2977 121),(R Z6999 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4135 u23 23) u78 78),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1392 91),(R Z5070 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,Z6026,Z2411,Z2411⟩,⟨Z3202,(R (R Z7274 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4322 u22 22),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1552 u78 78),(R Z5178 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2613,Z6586,Z2613,Z2613⟩,⟨Z3339,(R (R Z7546 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4516 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1897 101),(R Z5381 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2804,(R Z6842 u98 98),Z2804,Z2804⟩,⟨Z3595,Z7784,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u24 (R (R (R Z1224 u8 8) u22 22) u23 23) 24) u56 56),(R Z4919 u78 78),(R (R u24 (R (R (R Z1224 u8 8) u22 22) u23 23) 24) u56 56),(R (R u24 (R (R (R Z1224 u8 8) u22 22) u23 23) 24) u56 56)⟩,⟨Z2222,Z5693,Z2222,Z2222⟩,⟨(R Z3073 u44 44),(R (R Z7016 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4168 u78 78),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1424 91),(R (R Z5099 u22 22) u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2437,Z6086,Z2437,Z2437⟩,⟨Z3240,(R (R Z7346 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨(R Z640 u5 5),(R Z4362 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1603,(R Z5215 u22 22),Z1603,Z1603⟩,⟨Z2647,(R (R Z6637 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3390,(R (R Z7705 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z918,(R Z4564 u36 36),Z918,Z918⟩,⟨(R u37 Z1961 37),(R Z5443 u22 22),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2888 120),(R (R Z6866 u44 44) u108 108),(R u120 Z2888 120),(R u120 Z2888 120)⟩,⟨Z3642,Z7805,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4050 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1332,Z4983,Z1332,Z1332⟩,⟨(R u101 Z2322 101),Z5750,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R Z7178 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z475,Z4212,Z475,Z475⟩,⟨(R Z1495 u85 85),(R Z5121 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2490 57),(R Z6364 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3271,Z7376,Z3271,Z3271⟩⟩,⟨⟨Z681,(R Z4404 u23 23),Z681,Z681⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5276 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2691 120),Z6694,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3465,(R Z7744 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u27 Z951 27),Z4614,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5489 u22 22),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2926 57),Z6916,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3722,(R (R Z7824 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1372 27),Z5036,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2377 u78 78),Z5841,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3180,(R Z7248 u98 98),Z3180,Z3180⟩⟩,⟨⟨(R u27 Z520 27),Z4268,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1524 u22 22),(R Z5142 u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2568,(R Z6540 u98 98),Z2568,Z2568⟩,⟨(R u120 Z3299 120),(R Z7526 u98 98),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 Z754 80),Z4464,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5329 u23 23),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z6772 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3551,(R Z7765 u98 98),Z3551,Z3551⟩⟩,⟨⟨Z1013,Z4668,Z1013,Z1013⟩,⟨(R u121 Z2106 121),(R (R Z5546 u23 23) u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z6953,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4904 u78 78),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2185,Z5636,Z2185,Z2185⟩,⟨(R u121 Z2981 121),Z7004,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4142 u78 78),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1396 27),(R Z5077 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,(R Z6063 u98 98),Z2418,Z2418⟩,⟨Z3206,Z7279,Z3206,Z3206⟩⟩,⟨⟨Z593,(R (R Z4330 u22 22) u36 36),Z593,Z593⟩,⟨(R u27 Z1565 27),(R Z5185 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,(R (R Z6603 u44 44) u108 108),Z2621,Z2621⟩,⟨Z3353,(R (R Z7550 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z866 65),Z4528,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1902 101),Z5403,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2830 u23 23) u56 56),(R (R Z6849 u44 44) u108 108),(R (R Z2830 u23 23) u56 56),(R (R Z2830 u23 23) u56 56)⟩,⟨Z3614,Z7790,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4925,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2287 37),Z5705,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3077 u44 44),(R (R Z7020 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4180 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1429 91),(R (R (R Z5105 u23 23) u36 36) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6098,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3251,(R Z7353 u98 98),Z3251,Z3251⟩⟩,⟨⟨Z660,(R Z4372 u23 23),Z660,Z660⟩,⟨(R u24 Z1617 24),Z5235,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2662,(R (R Z6642 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3433,(R (R Z7715 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z927,(R Z4578 u36 36),Z927,Z927⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5461 u22 22),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u120 Z2896 120),Z6870,(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨Z3666,Z7811,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4058,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1350,Z4989,Z1350,Z1350⟩,⟨Z2342,(R Z5771 u36 36),Z2342,Z2342⟩,⟨(R u121 Z3142 121),Z7185,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z484,Z4226,Z484,Z484⟩,⟨Z1500,(R Z5127 u78 78),Z1500,Z1500⟩,⟨Z2541,(R (R Z6376 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3280,(R (R Z7380 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨Z691,(R Z4416 u23 23),Z691,Z691⟩,⟨Z1765,Z5293,Z1765,Z1765⟩,⟨Z2700,Z6706,Z2700,Z2700⟩,⟨Z3496,(R (R (R Z7748 u44 44) u98 98) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u91 Z970 91),Z4624,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u120 Z2045 120),(R Z5500 u22 22),(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨(R u121 Z2932 121),Z6923,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3747,(R (R Z7828 u44 44) u108 108),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,⟨(R u91 Z1379 91),Z5044,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2381 u78 78),Z5852,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3187,(R Z7253 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u91 Z541 91),Z4280,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1531,(R (R Z5150 u36 36) u78 78),Z1531,Z1531⟩,⟨Z2580,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2580,Z2580⟩,⟨(R u120 Z3304 120),(R (R Z7532 u44 44) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4476 u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1879 37),(R Z5337 u23 23),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6796 u98 98),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3568,Z7771,Z3568,Z3568⟩⟩,⟨⟨Z1029,Z4676,Z1029,Z1029⟩,⟨Z2122,(R Z5569 u23 23),Z2122,Z2122⟩,⟨(R u57 Z2949 57),Z6957,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),(R Z4908 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2207,(R Z5669 u36 36),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7008,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4150 u36 36) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1400 27),(R Z5085 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,Z6068,Z2427,Z2427⟩,⟨Z3210,Z7286,Z3210,Z3210⟩⟩,⟨⟨Z605,(R Z4338 u22 22),Z605,Z605⟩,⟨(R u91 Z1585 91),Z5195,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,Z6610,Z2630,Z2630⟩,⟨Z3375,(R (R (R Z7690 u44 44) u98 98) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z904 u22 22),Z4542,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1934 101),(R (R (R Z5421 u22 22) u23 23) u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2838 120),Z6854,(R u120 Z2838 120),(R u120 Z2838 120)⟩,⟨Z3619,Z7796,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4935,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R Z5714 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3102 u108 108),Z7025,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4188 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1455 21),(R (R Z5110 u23 23) u78 78),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2464,Z6202,Z2464,Z2464⟩,⟨Z3260,(R Z7359 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R Z668 u78 78),(R Z4380 u23 23),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u80 Z1644 80),Z5244,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 Z2679 120),(R (R Z6647 u44 44) u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3441,(R (R (R Z7734 u44 44) u98 98) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z931,(R Z4586 u36 36),Z931,Z931⟩,⟨(R u101 Z1985 101),(R (R Z5467 u22 22) u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6880,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩,⟨Z3690,Z7816,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4066 u23 23),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1354,Z4999,Z1354,Z1354⟩,⟨(R Z2351 u38 38),(R Z5776 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3150 121),Z7206,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z506 u78 78),Z4244,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1506,(R Z5132 u78 78),Z1506,Z1506⟩,⟨Z2557,(R (R Z6507 u44 44) u108 108),Z2557,Z2557⟩,⟨(R Z3290 u56 56),Z7384,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z697 u16 16),Z4428,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1799,Z5298,Z1799,Z1799⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6754 u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3519,(R (R (R Z7752 u44 44) u98 98) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u91 Z982 91),Z4648,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u72 Z2055 72),(R Z5509 u23 23),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2937 121),Z6927,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3758,(R (R Z7832 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4120,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1383 91),(R Z5057 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z5974,Z2388,Z2388⟩,⟨Z3194,(R (R Z7258 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z554 91),Z4292,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1539,(R Z5158 u78 78),Z1539,Z1539⟩,⟨Z2589,(R Z6554 u98 98),Z2589,Z2589⟩,⟨(R u120 Z3310 120),Z7538,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4488,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1889 101),Z5356,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2781 120),Z6801,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3574,Z7775,Z3574,Z3574⟩⟩,⟨⟨(R Z1037 u88 88),Z4688,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2138 u44 44),(R Z5588 u36 36),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2953 57),Z6986,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z4913 u78 78),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z5688,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7012,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u23 23),(R Z4160 u78 78),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u23 23),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u23 23)⟩,⟨(R u27 Z1404 27),(R (R Z5091 u22 22) u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2432,(R (R Z6075 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3233,Z7312,Z3233,Z3233⟩⟩,⟨⟨Z621,(R Z4348 u22 22),Z621,Z621⟩,⟨(R u91 Z1592 91),Z5203,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,(R (R Z6629 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3382,(R Z7696 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z910,Z4550,Z910,Z910⟩,⟨(R Z1957 u98 98),(R (R Z5430 u22 22) u23 23),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2850,Z6859,Z2850,Z2850⟩,⟨Z3635,(R (R Z7800 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3890,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1324,(R Z4967 u23 23),Z1324,Z1324⟩,⟨(R u101 Z2313 101),Z5733,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3112 57),Z7031,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z462,(R Z4200 u23 23),Z462,Z462⟩,⟨Z1476,(R Z5116 u78 78),Z1476,Z1476⟩,⟨(R u80 Z2476 80),Z6278,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3265,Z7371,Z3265,Z3265⟩⟩,⟨⟨Z677,(R Z4394 u23 23),Z677,Z677⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5253,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2685 120),Z6666,(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3456,(R Z7740 u98 98),Z3456,Z3456⟩⟩,⟨⟨Z935,Z4598,Z935,Z935⟩,⟨(R u101 Z1996 101),(R (R Z5472 u22 22) u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R Z2911 u88 88) 120),Z6908,(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩,⟨Z3708,(R (R Z7820 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4078,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1358,(R Z5014 u36 36),Z1358,Z1358⟩,⟨Z2358,(R Z5787 u36 36),Z2358,Z2358⟩,⟨Z3172,(R Z7238 u98 98),Z3172,Z3172⟩⟩,⟨⟨(R Z510 u78 78),Z4252,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1513,(R Z5137 u78 78),Z1513,Z1513⟩,⟨Z2563,(R Z6536 u98 98),Z2563,Z2563⟩,⟨Z3294,(R Z7522 u98 98),Z3294,Z3294⟩⟩,⟨⟨(R u7 Z739 7),Z4444,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1817,(R Z5320 u22 22),Z1817,Z1817⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6768,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3545,(R Z7756 u98 98),Z3545,Z3545⟩⟩,⟨⟨(R u24 Z1001 24),Z4662,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u57 Z2070 57),(R Z5526 u23 23),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2941 121),(R Z6949 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4128 u78 78),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1388 91),(R Z5061 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z6014,Z2401,Z2401⟩,⟨Z3198,Z7266,Z3198,Z3198⟩⟩,⟨⟨Z565,Z4312,Z565,Z565⟩,⟨Z1548,(R Z5173 u78 78),Z1548,Z1548⟩,⟨(R Z2593 u98 98),Z6570,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3321,Z7542,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z822 80),Z4506,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 Z1893 101),Z5366,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2793 120),Z6835,(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3579,(R (R Z7779 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u23 23),Z4704,(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u23 23),(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u23 23)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5593,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1139,Z4728,Z1139,Z1139⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5615 u36 36),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),Z7001,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z247,(R (R Z4136 u23 23) u78 78),Z247,Z247⟩,⟨(R u91 Z1393 91),(R Z5071 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,Z6046,Z2414,Z2414⟩,⟨Z3203,(R (R Z7275 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z589 u44 44),(R Z4324 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1554 27),(R Z5180 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,Z6590,Z2616,Z2616⟩,⟨Z3341,(R (R Z7547 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4520,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1898 101),Z5400,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R Z6843 u98 98),Z2806,Z2806⟩,⟨Z3596,Z7786,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u24 (R (R (R Z1225 u8 8) u22 22) u23 23) 24) u56 56),Z4921,(R (R u24 (R (R (R Z1225 u8 8) u22 22) u23 23) 24) u56 56),(R (R u24 (R (R (R Z1225 u8 8) u22 22) u23 23) 24) u56 56)⟩,⟨Z2276,Z5695,Z2276,Z2276⟩,⟨Z3074,(R (R Z7017 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u88 88),(R Z4170 u78 78),(R (R u72 (R Z402 u71 71) 72) u88 88),(R (R u72 (R Z402 u71 71) 72) u88 88)⟩,⟨(R u91 Z1425 91),(R (R Z5100 u22 22) u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z6087,Z2438,Z2438⟩,⟨Z3245,Z7347,Z3245,Z3245⟩⟩,⟨⟨(R Z643 u5 5),(R Z4364 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1606,(R Z5221 u22 22),Z1606,Z1606⟩,⟨Z2649,(R (R Z6638 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3415,(R (R Z7712 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z920,(R Z4568 u36 36),Z920,Z920⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z5452 u22 22),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u120 Z2890 120),(R (R Z6867 u44 44) u108 108),(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨Z3645,Z7807,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4052 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1344,Z4984,Z1344,Z1344⟩,⟨Z2325,Z5752,Z2325,Z2325⟩,⟨(R u121 Z3136 121),Z7180,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z478,(R Z4216 u36 36),Z478,Z478⟩,⟨Z1496,(R Z5122 u78 78),Z1496,Z1496⟩,⟨(R u121 Z2516 121),Z6370,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3274,(R (R Z7377 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z688,(R Z4410 u23 23),Z688,Z688⟩,⟨(R (R Z1734 u36 36) u38 38),Z5285,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u120 Z2692 120),Z6698,(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3489,(R Z7745 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u27 Z956 27),Z4616,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5491 u22 22),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),Z6918,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3724,(R (R Z7825 u44 44) u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4096,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1374 27),Z5037,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2378 u78 78),Z5844,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3181,(R Z7249 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u27 Z522 27),Z4272,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1527,(R Z5145 u78 78),Z1527,Z1527⟩,⟨Z2571,(R (R (R Z6541 u44 44) u98 98) u108 108),Z2571,Z2571⟩,⟨(R u120 Z3301 120),(R Z7529 u98 98),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u80 Z757 80),Z4468,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1867 u98 98),(R Z5333 u23 23),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2738 101),Z6775,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3563,(R Z7768 u98 98),Z3563,Z3563⟩⟩,⟨⟨Z1018,Z4670,Z1018,Z1018⟩,⟨(R u121 Z2109 121),(R (R Z5548 u23 23) u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,Z6954,Z2946,Z2946⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4905 u78 78),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2188,Z5644,Z2188,Z2188⟩,⟨(R u121 Z2982 121),Z7005,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4144 u78 78),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1397 27),(R Z5081 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2420,(R Z6064 u98 98),Z2420,Z2420⟩,⟨Z3207,Z7280,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4332 u22 22) u36 36),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1572 27),(R Z5190 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2623,(R (R Z6604 u44 44) u108 108),Z2623,Z2623⟩,⟨Z3359,Z7552,Z3359,Z3359⟩⟩,⟨⟨Z883,Z4530,Z883,Z883⟩,⟨(R u101 Z1903 101),Z5406,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2831 u23 23) u56 56),Z6851,(R (R Z2831 u23 23) u56 56),(R (R Z2831 u23 23) u56 56)⟩,⟨Z3615,Z7793,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4930,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),(R Z5710 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3099 u108 108),(R (R Z7021 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4182 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1430 91),(R (R Z5106 u23 23) u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6194 u98 98),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3252,(R Z7354 u98 98),Z3252,Z3252⟩⟩,⟨⟨Z663,(R Z4374 u23 23),Z663,Z663⟩,⟨(R u24 Z1621 24),Z5240,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u120 Z2674 120),(R (R Z6643 u44 44) u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3434,(R (R Z7716 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z928,(R Z4580 u36 36),Z928,Z928⟩,⟨(R u37 Z1972 37),(R Z5462 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2897 120),Z6873,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨Z3668,Z7812,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1351,Z4993,Z1351,Z1351⟩,⟨Z2345,(R Z5772 u36 36),Z2345,Z2345⟩,⟨(R u121 Z3143 121),Z7187,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z495,Z4228,Z495,Z495⟩,⟨Z1501,(R (R Z5128 u36 36) u78 78),Z1501,Z1501⟩,⟨Z2547,Z6377,Z2547,Z2547⟩,⟨Z3283,(R (R Z7381 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨(R Z692 u16 16),(R Z4418 u23 23),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1787 u36 36),Z5295,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),Z6710,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3512,(R (R (R Z7749 u44 44) u98 98) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u91 Z971 91),Z4632,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u120 (R u72 Z2047 72) 120),(R Z5506 u22 22),(R u120 (R u72 Z2047 72) 120),(R u120 (R u72 Z2047 72) 120)⟩,⟨(R u121 Z2933 121),Z6924,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3749,(R (R Z7829 u44 44) u108 108),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z155,Z4114,Z155,Z155⟩,⟨(R u91 Z1380 91),Z5045,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z5860,Z2382,Z2382⟩,⟨Z3188,(R Z7254 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z544 91),Z4284,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1533,(R (R Z5154 u36 36) u78 78),Z1533,Z1533⟩,⟨Z2582,(R Z6548 u98 98),Z2582,Z2582⟩,⟨(R u120 Z3305 120),Z7533,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 Z809 80),Z4480,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1880 37),Z5340,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6797,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3569,Z7772,Z3569,Z3569⟩⟩,⟨⟨Z1031,Z4682,Z1031,Z1031⟩,⟨Z2126,(R Z5572 u23 23),Z2126,Z2126⟩,⟨(R u57 Z2950 57),(R Z6982 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z4909 u78 78),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨Z2209,(R Z5670 u36 36),Z2209,Z2209⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7009 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R (R u7 (R Z321 u5 5) 7) u8 8) u23 23),(R (R Z4152 u36 36) u78 78),(R (R (R u7 (R Z321 u5 5) 7) u8 8) u23 23),(R (R (R u7 (R Z321 u5 5) 7) u8 8) u23 23)⟩,⟨(R u27 Z1401 27),(R Z5086 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2429,Z6070,Z2429,Z2429⟩,⟨Z3211,Z7289,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z608 80),(R Z4342 u22 22),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1586 91),Z5196,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z6614,Z2632,Z2632⟩,⟨Z3376,(R Z7691 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R Z906 u22 22),Z4544,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1939 101),(R (R Z5422 u22 22) u23 23),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2839 120),Z6855,(R u120 Z2839 120),(R u120 Z2839 120)⟩,⟨Z3620,(R (R Z7797 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4945,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R Z5715 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3103 u108 108),Z7026,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4192,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1461 21),(R (R Z5112 u23 23) u78 78),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u80 Z2465 80),(R Z6254 u98 98),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3262,Z7362,Z3262,Z3262⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4384 u23 23) u36 36),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u80 Z1648 80),Z5245,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u120 Z2680 120),(R (R Z6648 u44 44) u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3443,(R Z7735 u98 98),Z3443,Z3443⟩⟩,⟨⟨Z932,(R Z4588 u36 36),Z932,Z932⟩,⟨(R u101 Z1986 101),(R (R Z5468 u22 22) u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6901,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩,⟨Z3691,Z7817,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4068 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1355,Z5000,Z1355,Z1355⟩,⟨(R Z2353 u38 38),(R Z5778 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3155,Z7207,Z3155,Z3155⟩⟩,⟨⟨(R Z507 u78 78),Z4246,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1507,(R Z5133 u78 78),Z1507,Z1507⟩,⟨Z2558,Z6518,Z2558,Z2558⟩,⟨Z3291,Z7387,Z3291,Z3291⟩⟩,⟨⟨Z724,(R Z4432 u36 36),Z724,Z724⟩,⟨Z1813,Z5300,Z1813,Z1813⟩,⟨(R u37 Z2712 37),(R (R Z6757 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3521,(R (R (R Z7753 u44 44) u98 98) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z985,Z4650,Z985,Z985⟩,⟨(R u120 (R u72 Z2056 72) 120),(R Z5514 u23 23),(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u121 Z2938 121),Z6928,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3760,Z7839,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4122 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1384 91),(R (R Z5058 u22 22) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R Z5990 u98 98),Z2389,Z2389⟩,⟨Z3195,Z7259,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z555 91),Z4296,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1541,(R Z5166 u78 78),Z1541,Z1541⟩,⟨(R Z2590 u98 98),(R Z6556 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3313,(R (R Z7539 u44 44) u108 108),Z3313,Z3313⟩⟩,⟨⟨(R u80 Z813 80),Z4490,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 Z1890 101),Z5358,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2790 120),Z6805,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3575,(R (R Z7776 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z1038 u88 88),Z4690,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2140 u44 44),Z5589,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2954 57),Z6988,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4914 u78 78),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R Z2219 u108 108),Z5690,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7013,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4162 u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1421 91),(R (R (R Z5092 u22 22) u36 36) u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2433,(R (R Z6076 u44 44) u108 108),Z2433,Z2433⟩,⟨Z3234,(R (R Z7313 u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨Z624,(R Z4352 u22 22),Z624,Z624⟩,⟨(R u91 Z1596 91),Z5205,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2644,(R (R Z6631 u44 44) u108 108),Z2644,Z2644⟩,⟨Z3384,(R (R Z7698 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z911,Z4552,Z911,Z911⟩,⟨Z1958,(R Z5431 u22 22),Z1958,Z1958⟩,⟨Z2858,Z6862,Z2858,Z2858⟩,⟨Z3637,(R (R Z7801 u44 44) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3891,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1329,(R Z4977 u23 23),Z1329,Z1329⟩,⟨(R u101 Z2316 101),Z5735,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3117 57),Z7032,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z471,Z4204,Z471,Z471⟩,⟨Z1477,(R (R Z5117 u36 36) u78 78),Z1477,Z1477⟩,⟨(R u80 Z2477 80),Z6360,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3267,Z7373,Z3267,Z3267⟩⟩,⟨⟨Z678,(R Z4396 u23 23),Z678,Z678⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5255,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2686 120),Z6674,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3460,(R (R (R Z7741 u44 44) u98 98) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z936,Z4600,Z936,Z936⟩,⟨(R u101 Z1998 101),(R Z5481 u22 22),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2916 57),Z6909,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3713,(R (R Z7821 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1363 27),(R Z5020 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2367,(R Z5788 u36 36),Z2367,Z2367⟩,⟨Z3173,Z7239,Z3173,Z3173⟩⟩,⟨⟨(R Z511 u78 78),(R Z4256 u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1516,(R (R Z5138 u36 36) u78 78),Z1516,Z1516⟩,⟨Z2564,(R Z6537 u98 98),Z2564,Z2564⟩,⟨(R u120 Z3295 120),(R Z7523 u98 98),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4446,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1851,(R Z5321 u22 22),Z1851,Z1851⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6769 u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3546,(R Z7759 u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u24 Z1002 24),Z4664,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u121 Z2093 121),(R Z5527 u23 23),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z6950,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4130 u22 22) u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1389 91),(R Z5066 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,Z6016,Z2404,Z2404⟩,⟨Z3199,Z7269,Z3199,Z3199⟩⟩,⟨⟨Z579,(R (R Z4314 u22 22) u23 23),Z579,Z579⟩,⟨(R Z1549 u78 78),(R Z5175 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2594,Z6572,Z2594,Z2594⟩,⟨Z3322,Z7543,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4508,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1894 101),(R Z5376 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2794 120),(R Z6839 u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3589,(R (R Z7780 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u23 23),Z4708,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u23 23),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u23 23)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5595,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2974 121),(R Z6995 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26668 ok26668)
