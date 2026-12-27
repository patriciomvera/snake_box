import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s19283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651400097918) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 8560172033800502018062) (lf 1384489) (lf 1384489)) (lf 12839492372788973043740) (lf 2105473)) (node (node (lf 1171595) (lf 16644964472) (lf 1171595) (lf 1171595)) (node (lf 2023591) (lf 891797393312710682) (lf 2023591) (lf 2023591)) (lf 59930162520133) (lf 3162411)) (node (node (lf 88520954929301) (lf 891811142040076302) (lf 88520954929301) (lf 88520954929301)) (node (lf 11806492703664705568816) (lf 999920069864292400) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 68726792478821) (lf 3482023)) (node (node (lf 122608365609119) (lf 15973376110) (lf 122608365609119) (lf 122608365609119)) (node (lf 6107603027) (lf 1153049056546488424) (lf 6107603027) (lf 6107603027)) (lf 1040503) (lf 109961632899100))) (node (node (node (lf 1597575) (lf 1144037463741677664) (lf 1597575) (lf 1597575)) (node (lf 163834346553378) (lf 130851414065166) (lf 163834346553378) (lf 163834346553378)) (lf 1826911) (lf 141304358904001)) (node (node (lf 1812111379) (lf 9150611967044938924060) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 999883785980477466) (lf 16711688377) (lf 16711688377)) (lf 1892455) (lf 3473719)) (node (node (lf 50031738740763) (lf 882790197346467866) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459212463387459588) (lf 122058944790596) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 140203773485231) (lf 3539325)) (node (node (lf 53328528793625) (lf 693629112627183624) (lf 53328528793625) (lf 53328528793625)) (lf 134705007206597) (lf 9445854497302812360888) (lf 1144001176099864606))) (node (node (node (lf 1122437) (lf 98966247473176) (lf 1122437) (lf 1122437)) (node (lf 167130062790696) (lf 8117288049742616723476) (lf 167130062790696) (lf 167130062790696)) (lf 1144037465621446814) (lf 9482761497348356702400)) (node (node (lf 117108257235091) (lf 131956832010342) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581237) (lf 108862389141536) (lf 1581237) (lf 1581237)) (lf 1908841) (lf 3293515)) (node (node (lf 2214830101) (lf 135804450734128) (lf 2214830101) (lf 2214830101)) (node (lf 963880284776317062) (lf 140750776959046) (lf 963880284776317062) (lf 963880284776317062)) (lf 2007267) (lf 13087703092)) (node (node (lf 1008911880453079196) (lf 122054918258696) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1108007568553951382) (lf 17114816731) (lf 109964250480692))) (node (node (node (lf 13355835527) (lf 105564793733166) (lf 13355835527) (lf 13355835527)) (node (lf 1482901) (lf 8781541973183208931348) (lf 1482901) (lf 1482901)) (lf 141302345490593) (lf 3211535)) (node (node (lf 5838675991) (lf 806222407751811080) (lf 5838675991) (lf 5838675991)) (node (lf 4228243487) (lf 1044942872669356080) (lf 4228243487) (lf 4228243487)) (lf 136905372803273) (lf 3457381)) (node (node (lf 18144022454287) (lf 1112510067527876678) (lf 18144022454287) (lf 18144022454287)) (node (lf 1794253) (lf 127550597431376) (lf 1794253) (lf 1794253)) (lf 8389566565) (lf 16644137080)) (node (node (lf 15369412777) (lf 7305604285601620901902) (lf 15369412777) (lf 15369412777)) (lf 14967070931) (lf 1153060609606975708) (lf 1026927930309902400)))) (node (node (node (node (lf 155655) (lf 1117009268907638868) (lf 155655) (lf 155655)) (node (lf 10920940896786378440712) (lf 8117459183229922230286) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 121510733455517) (lf 70927023808609)) (node (node (lf 2195484) (lf 139654889193596) (lf 2195484) (lf 2195484)) (node (lf 3825639449) (lf 999883785980215322) (lf 3825639449) (lf 3825639449)) (lf 13134604257418583777378) (lf 3178801)) (node (node (lf 101715631349909) (lf 1153019920428040206) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526433) (lf 891820483728162884) (lf 12953526433) (lf 12953526433)) (lf 200119438647396) (lf 3539315)) (node (node (lf 122606218043535) (lf 127555362193512) (lf 122606218043535) (lf 122606218043535)) (lf 14295916691) (lf 2089207) (lf 1008913529384468508))) (node (node (node (lf 1335443) (lf 131956831969382) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 1071934784022609934) (lf 7449485359) (lf 7449485359)) (lf 52232909938719) (lf 141304224686305)) (node (node (lf 10403111059) (lf 1117024659453181980) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 127553684439066) (lf 1531963) (lf 1531963)) (lf 131407277777123) (lf 3506491)) (node (node (lf 102815008776339) (lf 882803943993278496) (lf 102815008776339) (lf 102815008776339)) (node (lf 125908377215173) (lf 140750642741316) (lf 125908377215173) (lf 125908377215173)) (lf 1144046262788374702) (lf 3441023)) (node (node (lf 53330676293657) (lf 882780298319101960) (lf 53330676293657) (lf 53330676293657)) (lf 1098999269653364932) (lf 2056315) (lf 131954482937896))) (node (node (node (lf 1613957) (lf 16107372568) (lf 1613957) (lf 1613957)) (node (lf 417827) (lf 9932505108) (lf 417827) (lf 417827)) (lf 70925010329693) (lf 3547567)) (node (node (lf 99516339658901) (lf 1080989269927690336) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482909) (lf 1153009474127659040) (lf 1482909) (lf 1482909)) (lf 66527500738601) (lf 3244369)) (node (node (lf 88521223397525) (lf 107764152664132) (lf 88521223397525) (lf 88521223397525)) (node (lf 110514274869385) (lf 14764703824) (lf 110514274869385) (lf 110514274869385)) (lf 2023651) (lf 13087801408)) (node (node (lf 319523) (lf 8191345235418162102280) (lf 319523) (lf 319523)) (lf 1794139) (lf 9372081034554964132026) (lf 1135014320561684532))) (node (node (node (lf 9740061028098481635332) (lf 138550143057966) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 93696104730989123072213014) (lf 81371108868116) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1153045214564941984) (lf 3408153)) (node (node (lf 10268893319) (lf 1112477078017802248) (lf 10268893319) (lf 10268893319)) (node (lf 12953575599) (lf 990900775847247920) (lf 12953575599) (lf 12953575599)) (lf 9150666052579048063144) (lf 3457383)) (node (node (lf 52228882915343) (lf 2023504) (lf 52228882915343) (lf 52228882915343)) (node (lf 1925315) (lf 130856648556636) (lf 1925315) (lf 1925315)) (lf 7852433461) (lf 17046790270)) (node (node (lf 1026919682362589316) (lf 882783596853985294) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 16846119067) (lf 115457138711704186634616894) (lf 1116999922857476160)))) (node (node (node (node (lf 1106053) (lf 1117010368419266646) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 999877188910710798) (lf 128104447402121) (lf 128104447402121)) (lf 139103322218653) (lf 70926889590849)) (node (node (lf 148437156880390) (lf 1080956280014962716) (lf 148437156880390) (lf 148437156880390)) (node (lf 8120705081) (lf 8191237158922709663770) (lf 8120705081) (lf 8120705081)) (lf 128108474425541) (lf 3391797)) (node (node (lf 828750302635278484) (lf 891811142442729492) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1153027620231119008) (lf 8560181070686570725444) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1648378493627318318) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 639585921125171208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734814781461) (lf 113643749955258445950943288) (lf 878300893987373086))) (node (node (node (lf 1089541) (lf 136355549569144) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 7231817312605183361044) (lf 131403384938639) (lf 131403384938639)) (lf 140202833862875) (lf 141303956250817)) (node (node (lf 46730922074131) (lf 1080990365681238056) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819325083) (lf 10737811488) (lf 12819325083) (lf 12819325083)) (lf 128108608413863) (lf 3522881)) (node (node (lf 8043618171440365453450) (lf 98417028988960) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412670170696942895236) (lf 13288210502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175186152) (lf 10470121500)) (node (node (lf 88521357631641) (lf 74774038839304) (lf 88521357631641) (lf 88521357631641)) (lf 9003002017000365523092) (lf 8389615675) (lf 878307492130979886))) (node (node (node (lf 1543626759) (lf 98966515908636) (lf 1543626759) (lf 1543626759)) (node (lf 1466515) (lf 882786896194338836) (lf 1466515) (lf 1466515)) (lf 70925010329633) (lf 3326217)) (node (node (lf 6641530511650192507012) (lf 1144046261780856928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1135012671697354908) (lf 140748226822176) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 132506789404873) (lf 3490133)) (node (node (lf 121506572230805) (lf 16577495108) (lf 121506572230805) (lf 121506572230805)) (node (lf 110514207752328) (lf 15972810832) (lf 110514207752328) (lf 110514207752328)) (lf 1859795) (lf 14362894422)) (node (node (lf 1384611) (lf 7231790287708884205582) (lf 1384611) (lf 1384611)) (lf 8255168603) (lf 68727329366109) (lf 131954483085370))) (node (node (node (lf 92919001325701) (lf 16107700288) (lf 92919001325701) (lf 92919001325701)) (node (lf 1515671) (lf 9932996628) (lf 1515671) (lf 1515671)) (lf 15504023779) (lf 3277083)) (node (node (lf 10671546503) (lf 98415418146824) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 122052099571760) (lf 12819325087) (lf 12819325087)) (lf 7449976939) (lf 3309933)) (node (node (lf 88521357615255) (lf 127555362160720) (lf 88521357615255) (lf 88521357615255)) (node (lf 1053962173263921290) (lf 130856782774366) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 16712114357) (lf 878307490654584856)) (node (node (lf 6912598055) (lf 990869989521489934) (lf 6912598055) (lf 6912598055)) (lf 68725718605853) (lf 141304358756543) (lf 116561655914580)))) (node (node (node (node (lf 1597573) (lf 1117015862219309152) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 120955809267726) (lf 128105521160329) (lf 128105521160329)) (lf 9298167940976811344028) (lf 141304359002337)) (node (node (lf 95667109314694) (lf 1080981568782778396) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416622745) (lf 8117459189826991996954) (lf 12416622745) (lf 12416622745)) (lf 16443580645) (lf 3522869)) (node (node (lf 1269787) (lf 16577101844) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 13153992772) (lf 1630403) (lf 1630403)) (lf 132507192058031) (lf 3375485)) (node (node (lf 1318945) (lf 7305577260705321746440) (lf 1318945) (lf 1318945)) (lf 12544308438262509764628) (lf 141303956283577) (lf 1116979578335592478))) (node (node (node (lf 172037) (lf 1144050654123114616) (lf 172037) (lf 172037)) (node (lf 1071961176664227982) (lf 693635713723482132) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 140202699579551) (lf 9482770506747171700928)) (node (node (lf 46732801187861) (lf 1135039060378615872) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581243) (lf 8191237162221244547104) (lf 1581243) (lf 1581243)) (lf 9076870068535266394310) (lf 3162439)) (node (node (lf 2214830107) (lf 108863664209968) (lf 2214830107) (lf 2214830107)) (node (lf 1468220762288046086) (lf 120959567364166) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 958547) (lf 13087604776)) (node (node (lf 123705863938201) (lf 108860778528776) (lf 123705863938201) (lf 123705863938201)) (lf 122609976631495) (lf 16980599019) (lf 131954482987054))) (node (node (node (lf 11208302727) (lf 16107421726) (lf 11208302727) (lf 11208302727)) (node (lf 11363716797751741530132) (lf 891794095449096212) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 70925010214945) (lf 3260685)) (node (node (lf 7822230220957683957892) (lf 1135043461646352504) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592287) (lf 9445732852826087604256) (lf 4362592287) (lf 4362592287)) (lf 132506789388489) (lf 3318163)) (node (node (lf 14832378013) (lf 108863664291910) (lf 14832378013) (lf 14832378013)) (node (lf 127556839309448) (lf 120953527566416) (lf 127556839309448) (lf 127556839309448)) (lf 8389599349) (lf 15436636262)) (node (node (lf 15369412771) (lf 8117234003248553295886) (lf 15369412771) (lf 15369412771)) (lf 14967087323) (lf 16980599005) (lf 954870336271843392))) (node (node (node (lf 900812293645844612) (lf 123159530176596) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564839) (lf 1044916484659019796) (lf 1564839) (lf 1564839)) (lf 15772442787) (lf 3490079)) (node (node (lf 18143619768341) (lf 1071955126732570632) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325151) (lf 15570108464) (lf 17114325151) (lf 17114325151)) (lf 909419) (lf 3244399)) (node (node (lf 88521357582479) (lf 16577708126) (lf 88521357582479) (lf 88521357582479)) (node (lf 2752593) (lf 17180917868) (lf 2752593) (lf 2752593)) (lf 16443547861) (lf 1116999920173121560)) (node (node (lf 15503515811) (lf 882783597659455502) (lf 15503515811) (lf 15503515811)) (lf 68725718556701) (lf 9445881521099734106302) (lf 126457260564582))))) (node (node (node (node (node (lf 155653) (lf 963886881576763476) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 9445615749340171108366) (lf 26940786663433) (lf 26940786663433)) (lf 12839492374438441811996) (lf 70927023841401)) (node (node (lf 1269899) (lf 16913399932) (lf 1269899) (lf 1269899)) (node (lf 2023575) (lf 84667764441114) (lf 2023575) (lf 2023575)) (lf 64328745951333) (lf 3195179)) (node (node (lf 84122774184073) (lf 98415820800014) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705568800) (lf 1044956066809086000) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 200118431989860) (lf 3359091)) (node (node (lf 87421577519247) (lf 1112516666074136668) (lf 87421577519247) (lf 87421577519247)) (lf 6107619411) (lf 974951) (lf 109964250284060))) (node (node (node (lf 1204363) (lf 131956697751652) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 140747018862606) (lf 1433647) (lf 1433647)) (lf 69825498701911) (lf 141304224751857)) (node (node (lf 10134659219) (lf 9298185919634883772444) (lf 10134659219) (lf 10134659219)) (node (lf 12416524441) (lf 1044919782925271066) (lf 12416524441) (lf 12416524441)) (lf 61029942616135) (lf 3359035)) (node (node (lf 10404224882845128286226) (lf 98416626106394) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1459221259480481796) (lf 127556503011396) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 140203773452463) (lf 3359103)) (node (node (lf 53330676293663) (lf 84671522357256) (lf 53330676293663) (lf 53330676293663)) (lf 121510330671253) (lf 1153058410315284664) (lf 878297596123529256))) (node (node (node (lf 13221568645) (lf 102264782405656) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 882786895388868628) (lf 1466419) (lf 1466419)) (lf 1144036915530088606) (lf 3252619)) (node (node (lf 99516339626131) (lf 136355549610104) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581213) (lf 10738073632) (lf 1581213) (lf 1581213)) (lf 66527500755045) (lf 3342667)) (node (node (lf 6241394717) (lf 127555362160688) (lf 6241394717) (lf 6241394717)) (node (lf 1035937878814244998) (lf 990900776921169990) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2007251) (lf 12483387450)) (node (node (lf 1008911880453079192) (lf 9127690248) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1108003719927611542) (lf 17114816699) (lf 954870335466537012))) (node (node (node (lf 13355901063) (lf 123156980039726) (lf 13355901063) (lf 13355901063)) (node (lf 2007221) (lf 9932767252) (lf 2007221) (lf 2007221)) (lf 141302345474209) (lf 3326223)) (node (node (lf 5838725143) (lf 806225706286743560) (lf 5838725143) (lf 5838725143)) (node (lf 8523341871) (lf 107759387836464) (lf 8523341871) (lf 8523341871)) (lf 136905372803241) (lf 3359079)) (node (node (lf 52229017165851) (lf 655411) (lf 52229017165851) (lf 52229017165851)) (node (lf 1925325) (lf 1153049056546455632) (lf 1925325) (lf 1925325)) (lf 8389566549) (lf 16644595832)) (node (node (lf 15369314437) (lf 693632415188598798) (lf 15369314437) (lf 15369314437)) (lf 16846151899) (lf 2089087) (lf 1035935129564659776)))) (node (node (node (node (lf 286727) (lf 1135023667417153620) (lf 286727) (lf 286727)) (node (lf 89464347826477860678582280) (lf 8191246159524894654478) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 123709890928845) (lf 70927023808577)) (node (node (lf 17985404932) (lf 900806797361922076) (lf 17985404932) (lf 17985404932)) (node (lf 8120639541) (lf 7305793443383040573466) (lf 8120639541) (lf 8120639541)) (lf 13134568226422340206660) (lf 3211569)) (node (node (lf 101715094446217) (lf 98416223191060) (lf 101715094446217) (lf 101715094446217)) (node (lf 17248559289) (lf 108864805060676) (lf 17248559289) (lf 17248559289)) (lf 1957999) (lf 3252619)) (node (node (lf 122608365592719) (lf 140749501890668) (lf 122608365592719) (lf 122608365592719)) (lf 14430134419) (lf 2023655) (lf 131954482839580))) (node (node (node (lf 1597587) (lf 1117019164512288870) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 1152999578523238414) (lf 26941189316623) (lf 26941189316623)) (lf 12913288357932669026390) (lf 141304224686273)) (node (node (lf 14161240211) (lf 1144046257217454108) (lf 14161240211) (lf 14161240211)) (node (lf 4228341787) (lf 10335649818) (lf 4228341787) (lf 4228341787)) (lf 128108608643271) (lf 3350935)) (node (node (lf 6862900449933387776138) (lf 891811143248035872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377247941) (lf 8560280149878373056580) (lf 125908377247941) (lf 125908377247941)) (lf 1144046262788341934) (lf 3539327)) (node (node (lf 10625612834976808796184) (lf 9127198728) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 990909030104334484) (lf 8523849851) (lf 1116999921246863400))) (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (node (lf 1482931) (lf 990873288056373268) (lf 1482931) (lf 1482931)) (lf 53332690051105) (lf 3383707)) (node (node (lf 117108525703317) (lf 9298185957018279116896) (lf 117108525703317) (lf 117108525703317)) (node (lf 2072757) (lf 120957017227296) (lf 2072757) (lf 2072757)) (lf 132506789404901) (lf 3260753)) (node (node (lf 10805813403) (lf 13153894451) (lf 10805813403) (lf 10805813403)) (node (lf 128106595147913) (lf 14898937936) (lf 128106595147913) (lf 128106595147913)) (lf 2023635) (lf 1638595)) (node (node (lf 811043) (lf 990866692060708872) (lf 811043) (lf 811043)) (lf 6376104027) (lf 2072701) (lf 1144021519816441908))) (node (node (node (lf 1188963496369373188) (lf 139649654702126) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515699) (lf 1071938082557263892) (lf 1515699) (lf 1515699)) (lf 140752589668512) (lf 3490073)) (node (node (lf 14429659287) (lf 98415417884680) (lf 14429659287) (lf 14429659287)) (node (lf 12953575583) (lf 999907975236206640) (lf 12953575583) (lf 12953575583)) (lf 8855486620552901755048) (lf 3178861)) (node (node (lf 86440483642843358226989070) (lf 120958292295760) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1925339) (lf 140752253354076) (lf 1925339) (lf 1925339)) (lf 16980582645) (lf 17047249022)) (node (node (lf 1368103) (lf 891790796242944014) (lf 1368103) (lf 1368103)) (lf 9224371956933029675162) (lf 141304358985967) (lf 1135014321366990912)))) (node (node (node (node (lf 1138821) (lf 1135024766928781398) (lf 1138821) (lf 1138821)) (node (lf 12416524425) (lf 78072573984782) (lf 12416524425) (lf 12416524425)) (lf 139103053717661) (lf 70926889394241)) (node (node (lf 148437157003279) (lf 9150341751067296202780) (lf 148437157003279) (lf 148437157003279)) (node (lf 3825541145) (lf 8560172040397571784730) (lf 3825541145) (lf 3825541145)) (lf 15638241507) (lf 3424565)) (node (node (lf 828746454143238280) (lf 98416223453204) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 891820485607211076) (lf 565315) (lf 565315)) (lf 1648386740300103726) (lf 3473785)) (node (node (lf 8191210140627843104910) (lf 5903624711100845686792) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 51132995510293) (lf 13872528070710259515448) (lf 878307491057238046))) (node (node (node (lf 73733) (lf 138554572824700) (lf 73733) (lf 73733)) (node (lf 131404458745999) (lf 693635711844433940) (lf 131404458745999) (lf 131404458745999)) (lf 140202833862871) (lf 141303956119745)) (node (node (lf 29139004497941) (lf 1117024660258488360) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845856923) (lf 990879885126139936) (lf 16845856923) (lf 16845856923)) (lf 131407143526599) (lf 3195205)) (node (node (lf 8043618172539877081226) (lf 1153019921635999776) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670172895966150788) (lf 990900775847329862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17181843694) (lf 13087506460)) (node (node (lf 106113677910169) (lf 7305793433487435923464) (lf 106113677910169) (lf 106113677910169)) (lf 1098999269653250196) (lf 8523833403) (lf 1026927929101942830))) (node (node (node (lf 4764852231) (lf 116558702215196) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 107762072190996) (lf 1482805) (lf 1482805)) (lf 70925010313297) (lf 3178765)) (node (node (lf 7822122132367603810436) (lf 1080990369707769956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564735) (lf 8191345248612301635616) (lf 1564735) (lf 1564735)) (lf 132506789404841) (lf 3195229)) (node (node (lf 14832345243) (lf 999906881429028932) (lf 14832345243) (lf 14832345243)) (node (lf 1044945627757707400) (lf 17180917840) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1859763) (lf 15033524320)) (node (node (lf 15369314467) (lf 7305577264003856629774) (lf 15369314467) (lf 15369314467)) (lf 6376087579) (lf 14020102025499227619436) (lf 1116999922454822970))) (node (node (node (lf 110512261243017) (lf 139650862661696) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564851) (lf 130851816718356) (lf 1564851) (lf 1564851)) (lf 15772459235) (lf 3326235)) (node (node (lf 14429708439) (lf 12013600776) (lf 14429708439) (lf 14429708439)) (node (lf 17114325179) (lf 7248412720) (lf 17114325179) (lf 17114325179)) (lf 8255283307) (lf 3342701)) (node (node (lf 88521357615247) (lf 135805256138832) (lf 88521357615247) (lf 88521357615247)) (node (lf 14832738501) (lf 140752387571806) (lf 14832738501) (lf 14832738501)) (lf 16980549861) (lf 109964250251288)) (node (node (lf 11745435815) (lf 999877188910448654) (lf 11745435815) (lf 11745435815)) (lf 68725987057749) (lf 140204578824415) (lf 117661167542358)))) (node (node (node (node (lf 1138823) (lf 1117015865977405536) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 122055320911886) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9298167940976811278492) (lf 141304359002305)) (node (node (lf 95668115988618) (lf 8412724189696705167388) (lf 95668115988618) (lf 95668115988618)) (node (lf 16711622837) (lf 891797395863027738) (lf 16711622837) (lf 16711622837)) (lf 15638241477) (lf 3359031)) (node (node (lf 32437673631771) (lf 135799619026964) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728707) (lf 990899676335702084) (lf 1728707) (lf 1728707)) (lf 140203907735727) (lf 3391869)) (node (node (lf 18144022470681) (lf 81372987424776) (lf 18144022470681) (lf 18144022470681)) (lf 121510330785989) (lf 136905641238713) (lf 1116999920575774750))) (node (node (node (lf 565253) (lf 1144050657881211000) (lf 565253) (lf 565253)) (node (lf 35737416622121) (lf 7231844334202947633172) (lf 35737416622121) (lf 35737416622121)) (lf 1144037465621479638) (lf 9482770506747171569856)) (node (node (lf 83417800140907063963435012) (lf 1144046259633373248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16980074677) (lf 882793495143153696) (lf 16980074677) (lf 16980074677)) (lf 9076870068535266394278) (lf 3227975)) (node (node (lf 1946378261) (lf 12013142064) (lf 1946378261) (lf 1946378261)) (node (lf 1468229558381068294) (lf 122059079008326) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 111830139851395718072385586) (lf 11678081070)) (node (node (lf 123708011454621) (lf 9127460872) (lf 123708011454621) (lf 123708011454621)) (lf 118211661586583) (lf 16980599003) (lf 1116999921649516590))) (node (node (node (lf 13355786375) (lf 16107503656) (lf 13355786375) (lf 13355786375)) (node (lf 1387172460461703188) (lf 108861583835156) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 12987084341976450695248) (lf 3293453)) (node (node (lf 7822230220957885309060) (lf 1144050660901109880) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523358271) (lf 13153894448) (lf 8523358271) (lf 8523358271)) (lf 132506789388457) (lf 3440993)) (node (node (lf 14832345237) (lf 135802974240838) (lf 14832345237) (lf 14832345237)) (node (lf 876635) (lf 1153042459476590672) (lf 876635) (lf 876635)) (lf 8121131109) (lf 1966219)) (node (node (lf 1482921) (lf 666610817424326670) (lf 1482921) (lf 1482921)) (lf 14832853203) (lf 17249050869) (lf 963877535526600768))) (node (node (node (lf 7379454317793297612932) (lf 16107962464) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564823) (lf 87971265249306) (lf 1564823) (lf 1564823)) (lf 8634112179769926238370) (lf 3211553)) (node (node (lf 18143619751945) (lf 806232303759261710) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 884784) (lf 1581121) (lf 1581121)) (lf 1007723) (lf 3285391)) (node (node (lf 122606352326807) (lf 884787) (lf 122606352326807) (lf 122606352326807)) (node (lf 22549364817) (lf 140753461313646) (lf 22549364817) (lf 22549364817)) (lf 16443416757) (lf 1135014318682636312)) (node (node (lf 15503581351) (lf 107761669537806) (lf 15503581351) (lf 15503581351)) (lf 12839492374438441861204) (lf 9445881521099733975230) (lf 16107765955))))) (node (node (node (node (node (lf 286725) (lf 1008922877850550356) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 891790796914212878) (lf 57727649128457) (lf 57727649128457)) (lf 123709890978005) (lf 70927023841377)) (node (node (lf 17985404932) (lf 17047617662) (lf 17985404932) (lf 17985404932)) (node (lf 9076653869361316282518) (lf 10335158298) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 59930430971973) (lf 3309867)) (node (node (lf 88520954929289) (lf 12013649934) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575585) (lf 120953527566384) (lf 12953575585) (lf 12953575585)) (lf 200119438647402) (lf 3391859)) (node (node (lf 105014032031887) (lf 135804450865244) (lf 105014032031887) (lf 105014032031887)) (lf 14430150867) (lf 974935) (lf 954870333855924252))) (node (node (node (lf 1335435) (lf 1135032463510175844) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 8560280120191559106574) (lf 4228259887) (lf 4228259887)) (lf 69825498701855) (lf 141304224751841)) (node (node (lf 10403094675) (lf 1080990364875931676) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 84669643751450) (lf 16711622825) (lf 16711622825)) (lf 108203214782563847118798886) (lf 3391803)) (node (node (lf 10404368998033204142098) (lf 135800021450778) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 117111747322053) (lf 13154222148) (lf 117111747322053) (lf 117111747322053)) (lf 1144046262788374758) (lf 3383707)) (node (node (lf 35736342732825) (lf 87970057289736) (lf 35736342732825) (lf 35736342732825)) (lf 134705007206549) (lf 1121531563521933496) (lf 878307491728326696))) (node (node (node (lf 1220741) (lf 105563317338136) (lf 1220741) (lf 1220741)) (node (lf 434227) (lf 891794094777827348) (lf 434227) (lf 434227)) (lf 1843297) (lf 3318163)) (node (node (lf 117108525670547) (lf 8412724220483030745172) (lf 117108525670547) (lf 117108525670547)) (node (lf 2072769) (lf 990879885126402080) (lf 2072769) (lf 2072769)) (lf 57731273498665) (lf 3178833)) (node (node (lf 6241361941) (lf 891820490371940420) (lf 6241361941) (lf 6241361941)) (node (lf 1035945575395639430) (lf 8560289158177139441734) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2007219) (lf 13087752250)) (node (node (lf 1008911880453062808) (lf 130851011411976) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1108007568553853078) (lf 16846250171) (lf 131954483036212))) (node (node (node (lf 13356032135) (lf 16107552814) (lf 13356032135) (lf 13356032135)) (node (lf 16443154581) (lf 990873288056635412) (lf 16443154581) (lf 16443154581)) (lf 140752589668572) (lf 3227925)) (node (node (lf 10268893331) (lf 1112470480947937288) (lf 10268893331) (lf 10268893331)) (node (lf 8523341855) (lf 108857020432432) (lf 8523341855) (lf 8523341855)) (lf 132506789159081) (lf 3408231)) (node (node (lf 52229017165839) (lf 1466448) (lf 52229017165839) (lf 52229017165839)) (node (lf 1679499) (lf 122060555403356) (lf 1679499) (lf 1679499)) (lf 8389566517) (lf 16912572540)) (node (node (lf 1876149) (lf 7231844330904412749838) (lf 1876149) (lf 1876149)) (lf 14967070875) (lf 70927023726687) (lf 131954483134528)))) (node (node (node (node (lf 286739) (lf 1144030866671910996) (lf 286739) (lf 286739)) (node (lf 11342766217) (lf 9530114062) (lf 11342766217) (lf 11342766217)) (lf 139103322218709) (lf 70927023611969)) (node (node (lf 1171471) (lf 8412471988117571960860) (lf 1171471) (lf 1171471)) (node (lf 4362543145) (lf 107762474844186) (lf 4362543145) (lf 4362543145)) (lf 13134604255219359170628) (lf 3309873)) (node (node (lf 101715631349897) (lf 882803943187972116) (lf 101715631349897) (lf 101715631349897)) (node (lf 17248559265) (lf 8117459212916736180292) (lf 17248559265) (lf 17248559265)) (lf 69826438291503) (lf 3375481)) (node (node (lf 7010483411371519295630) (lf 639585919246123016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 8043744303020015894674) (lf 2023639) (lf 1116999920441557020))) (node (node (node (lf 1597603) (lf 1135033563021803622) (lf 1597603) (lf 1597603)) (node (lf 61026184060943) (lf 5903651739295679725588) (lf 61026184060943) (lf 61026184060943)) (lf 12913153249393756520478) (lf 141304224555201)) (node (node (lf 7748434236364146507923) (lf 131954818482216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8254873627) (lf 8560280126788628873242) (lf 8254873627) (lf 8254873627)) (lf 131407277777095) (lf 3375425)) (node (node (lf 8043492070650799079562) (lf 135800424103968) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7822338331541218279556) (lf 8560289157077627813956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1144045712696983726) (lf 10201686040)) (node (node (lf 10625756950164884652056) (lf 990866690986606600) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1098999269653364884) (lf 8389615723) (lf 1135014319756378152))) (node (node (node (lf 1006706695) (lf 139648178307096) (lf 1006706695) (lf 1006706695)) (node (lf 1532083) (lf 81371108605972) (lf 1532083) (lf 1532083)) (lf 70925010329681) (lf 3211529)) (node (node (lf 99516071190661) (lf 1117024664016584800) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980025501) (lf 122056528871456) (lf 16980025501) (lf 16980025501)) (lf 136904835916005) (lf 3293521)) (node (node (lf 121506840682651) (lf 13154803780) (lf 121506840682651) (lf 121506840682651)) (node (lf 128106595131529) (lf 15570108496) (lf 128106595131529) (lf 128106595131529)) (lf 2056419) (lf 14228217940)) (node (node (lf 1368227) (lf 1071931485487726600) (lf 1368227) (lf 1368227)) (lf 6241869851) (lf 70926889607277) (lf 878307492936286266))) (node (node (node (lf 1188972292462395396) (lf 16107601972) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564857) (lf 120956211920916) (lf 1564857) (lf 1564857)) (lf 140752589652128) (lf 3162395)) (node (node (lf 10671546515) (lf 135798813229064) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 655408) (lf 17114341567) (lf 17114341567)) (lf 9150666052578913616040) (lf 3195245)) (node (node (lf 86441664369572614550798358) (lf 135804450734160) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1794187) (lf 127558247841886) (lf 1794187) (lf 1794187)) (lf 16712114405) (lf 878287699444989976)) (node (node (lf 3154452519) (lf 78070694674446) (lf 3154452519) (lf 3154452519)) (lf 1810525) (lf 141304358887647) (lf 1144019867797536832)))) (node (node (node (node (lf 1204357) (lf 1026943873429831776) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 1071934784022380558) (lf 15637881001) (lf 15637881001)) (lf 9298167940976811344076) (lf 70926620958785)) (node (node (lf 1215997190170861574) (lf 1080969474154692636) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8120639529) (lf 9445615755937240875034) (lf 8120639529) (lf 8120639529)) (lf 15369789637) (lf 3473717)) (node (node (lf 828750302635278472) (lf 135799618797588) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 581699) (lf 8781541999571487998020) (lf 581699) (lf 581699)) (lf 132507192090799) (lf 3187075)) (node (node (lf 8191210140627843072142) (lf 666607514862911496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12544308438262509879364) (lf 13872496543863466164280) (lf 954870333990141982))) (node (node (node (lf 1409359877) (lf 139654084452478) (lf 1409359877) (lf 1409359877)) (node (lf 104465350049934) (lf 84672327663636) (lf 104465350049934) (lf 104465350049934)) (lf 123710025162911) (lf 141303419248833)) (node (node (lf 46731190542357) (lf 1080987068756918336) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610971) (lf 107762877497376) (lf 138001528610971) (lf 138001528610971)) (lf 131407143526567) (lf 3227973)) (node (node (lf 1286173) (lf 107764152565808) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1044943972181082182) (lf 1630279) (lf 1630279)) (lf 17181843688) (lf 10604339230)) (node (node (lf 123705863954585) (lf 107761266884616) (lf 123705863954585) (lf 123705863954585)) (lf 1761367) (lf 8255135803) (lf 1035935128356700206))) (node (node (node (lf 9597689991) (lf 16107405340) (lf 9597689991) (lf 9597689991)) (node (lf 1387139475112869908) (lf 8117450179329202356244) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 53332555735073) (lf 3195149)) (node (node (lf 7822230220957885309074) (lf 1117024664285020260) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362592315) (lf 8560280130087163756576) (lf 4362592315) (lf 4362592315)) (lf 136904835915977) (lf 3277149)) (node (node (lf 10805813397) (lf 1112516664463523908) (lf 10805813397) (lf 10805813397)) (node (lf 1044945627757707400) (lf 999920069864292432) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1728691) (lf 15033983072)) (node (node (lf 1482915) (lf 666610815545278478) (lf 1482915) (lf 1482915)) (lf 6107586587) (lf 14020102025499227619420) (lf 1135014320964337722))) (node (node (node (lf 756688309476966532) (lf 15034024032) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466535) (lf 8560280123490093989908) (lf 1466535) (lf 1466535)) (lf 15772475619) (lf 3490077)) (node (node (lf 7895918115861830975622) (lf 1044933528968298504) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 14764703792) (lf 12819226783) (lf 12819226783)) (lf 893035) (lf 3162479)) (node (node (lf 105014166282395) (lf 16576774224) (lf 105014166282395) (lf 105014166282395)) (node (lf 22549364817) (lf 140753058660456) (lf 22549364817) (lf 22549364817)) (lf 16980549845) (lf 954870333587488792)) (node (node (lf 15503532199) (lf 1044913185855242254) (lf 15503532199) (lf 15503532199)) (lf 53332555767837) (lf 140203773386943) (lf 123158725681248)))) (node (node (node (node (lf 1204359) (lf 1135030264486920288) (lf 1204359) (lf 1204359)) (node (lf 163834346455074) (lf 127552879132686) (lf 163834346455074) (lf 163834346455074)) (lf 9298154428528259072156) (lf 141304358969585)) (node (node (lf 783713206178758790) (lf 8486529180390187106332) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526441) (lf 10335420442) (lf 12953526441) (lf 12953526441)) (lf 16443547845) (lf 3408183)) (node (node (lf 50029859676187) (lf 98416625844250) (lf 50029859676187) (lf 50029859676187)) (node (lf 1859779) (lf 107759387934788) (lf 1859779) (lf 1859779)) (lf 140203773485287) (lf 3416479)) (node (node (lf 35736342749213) (lf 666607518889443336) (lf 35736342749213) (lf 35736342749213)) (lf 121510330785941) (lf 141303956185273) (lf 1134993976845107230))) (node (node (node (lf 4630683653) (lf 1144052856904466556) (lf 4630683653) (lf 4630683653)) (node (lf 167129056133160) (lf 720657309608706068) (lf 167129056133160) (lf 167129056133160)) (lf 1008928926708973726) (lf 9482770506746634698944)) (node (node (lf 83418980732527781374738436) (lf 131956429357152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532061) (lf 9445615759235775758368) (lf 1532061) (lf 1532061)) (lf 9076843046387410583718) (lf 3162443)) (node (node (lf 51129237069845) (lf 16576544816) (lf 51129237069845) (lf 51129237069845)) (node (lf 127008023060679) (lf 13288439878) (lf 127008023060679) (lf 127008023060679)) (lf 2023669) (lf 13087653934)) (node (node (lf 123708011454617) (lf 999873890375827464) (lf 123708011454617) (lf 123708011454617)) (lf 122609976533143) (lf 16980598971) (lf 1135014320159031342))) (node (node (node (lf 10134610055) (lf 98967723868206) (lf 10134610055) (lf 10134610055)) (node (lf 1515701) (lf 8117459186528457113620) (lf 1515701) (lf 1515701)) (lf 141302345490653) (lf 3326221)) (node (node (lf 1237015) (lf 1144052859924365436) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 990899676335603760) (lf 4228341791) (lf 4228341791)) (lf 136904835899593) (lf 3514795)) (node (node (lf 990879889489084564) (lf 13289021510) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 181426532859970) (lf 122053039210576) (lf 181426532859970) (lf 181426532859970)) (lf 8121131093) (lf 1966147)) (node (node (lf 1384581) (lf 693632411162066958) (lf 1384581) (lf 1384581)) (lf 16846135515) (lf 17249050845) (lf 1008911878976176192))) (node (node (node (lf 900812294652502150) (lf 16107995236) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 2023615) (lf 8117288053041151606810) (lf 2023615) (lf 2023615)) (lf 1876069) (lf 3277089)) (node (node (lf 31337759285257) (lf 98415820537870) (lf 31337759285257) (lf 31337759285257)) (node (lf 70922862469153) (lf 15972810800) (lf 70922862469153) (lf 70922862469153)) (lf 16040943843) (lf 3309935)) (node (node (lf 105014166282383) (lf 1466476) (lf 105014166282383) (lf 105014166282383)) (node (lf 22549364817) (lf 9445732885811436437596) (lf 22549364817) (lf 22549364817)) (lf 9298276040562678857908) (lf 878288799225069596)) (node (node (lf 15503515783) (lf 8117450176030667472910) (lf 15503515783) (lf 15503515783)) (lf 12839366271999406669852) (lf 9445881518900173848766) (lf 136352865214584))))) (node (node (node (node (node (lf 548869) (lf 131955624009812) (lf 548869) (lf 548869)) (node (lf 10920940896786848227366) (lf 108861181181966) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 139103053766869) (lf 70927023841345)) (node (node (lf 2195460) (lf 139654620758136) (lf 2195460) (lf 2195460)) (node (lf 4362543157) (lf 990876586591256602) (lf 4362543157) (lf 4362543157)) (lf 64328745918533) (lf 3326251)) (node (node (lf 88520954912905) (lf 1044933529370951694) (lf 88520954912905) (lf 88520954912905)) (node (lf 141300197744801) (lf 122053039210544) (lf 141300197744801) (lf 141300197744801)) (lf 1639378441399517284) (lf 3424627)) (node (node (lf 122606218076303) (lf 1153042462899437660) (lf 122606218076303) (lf 122606218076303)) (lf 14698586323) (lf 2040055) (lf 963877533110681628))) (node (node (node (lf 1597579) (lf 1144039662764933220) (lf 1597579) (lf 1597579)) (node (lf 3288719375) (lf 990869990595592206) (lf 3288719375) (lf 3288719375)) (lf 69825364451415) (lf 141304224751809)) (node (node (lf 14161191059) (lf 9150620974244193681436) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 120956614574106) (lf 16711622809) (lf 16711622809)) (lf 108203214755541699262988326) (lf 3440955)) (node (node (lf 10404369013426366930962) (lf 135800021680154) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 125907840344261) (lf 130855037943876) (lf 125907840344261) (lf 125907840344261)) (lf 1080995317913796782) (lf 3408255)) (node (node (lf 53330676293661) (lf 8781370829800298774536) (lf 53330676293661) (lf 53330676293661)) (lf 134704470204565) (lf 1153058410315186360) (lf 109964250382376))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (node (lf 483379) (lf 81369229557780) (lf 483379) (lf 483379)) (lf 53332690051153) (lf 3514795)) (node (node (lf 117110136283283) (lf 9298185950421209350228) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980123805) (lf 999887084515360800) (lf 16980123805) (lf 16980123805)) (lf 66527500754985) (lf 3211601)) (node (node (lf 10478164982626875818004) (lf 1112497972765573188) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128106595147973) (lf 999907976175927366) (lf 128106595147973) (lf 128106595147973)) (lf 2056439) (lf 12886040640)) (node (node (lf 1335331) (lf 140746616209416) (lf 1335331) (lf 1335331)) (lf 9076798001593970114710) (lf 16846119099) (lf 1116999922052169780))) (node (node (node (lf 1122313) (lf 136351119769646) (lf 1122313) (lf 1122313)) (node (lf 16443154581) (lf 1044916484390387732) (lf 16443154581) (lf 16443154581)) (lf 123709958095008) (lf 3375385)) (node (node (lf 10671562903) (lf 806232303356608520) (lf 10671562903) (lf 10671562903)) (node (lf 12953575611) (lf 13288128560) (lf 12953575611) (lf 12953575611)) (lf 136904835670185) (lf 3424615)) (node (node (lf 52228882915351) (lf 974928) (lf 52228882915351) (lf 52228882915351)) (node (lf 1794243) (lf 14764834908) (lf 1794243) (lf 1794243)) (lf 7852564533) (lf 16913031292)) (node (node (lf 15369412741) (lf 87970459942926) (lf 15369412741) (lf 15369412741)) (lf 14698569883) (lf 115457138711704186634747966) (lf 1116998270033264704)))) (node (node (node (node (lf 548899) (lf 131955758227542) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 990869989521752078) (lf 15637749927) (lf 15637749927)) (lf 123709890928797) (lf 70926889590881)) (node (node (lf 148436083138566) (lf 8486258964412544385052) (lf 148436083138566) (lf 148436083138566)) (node (lf 4362543129) (lf 8117450182627737239578) (lf 4362543129) (lf 4362543129)) (lf 13134604257418583777348) (lf 3375413)) (node (node (lf 720660063086346376) (lf 1112496870032703508) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 141300197695649) (lf 8191246189211708604484) (lf 141300197695649) (lf 141300197695649)) (lf 1648386740300103782) (lf 3408249)) (node (node (lf 8191075032088930599054) (lf 78074452492296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1744981) (lf 13872528070710259515496) (lf 1135014318951071772))) (node (node (node (lf 7158066364012550996100) (lf 1144040762276560998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468943) (lf 693635709696950292) (lf 7449468943) (lf 7449468943)) (lf 12913288357932669026334) (lf 141303956250849)) (node (node (lf 1220629) (lf 1080989266169593896) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 882793492458635296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 131407277777063) (lf 3408193)) (node (node (lf 8043618172539944263818) (lf 1044933530578911264) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8412634141899923931268) (lf 999906876664299588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 141303419363561) (lf 13087473688)) (node (node (lf 10625756967207516225564) (lf 999873890375565320) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1098995421161226388) (lf 8389615707) (lf 878300895061114926))) (node (node (node (lf 4764803079) (lf 95667980976156) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 7305793440084505690132) (lf 1466531) (lf 1466531)) (lf 53332689952801) (lf 3227913)) (node (node (lf 117110136316053) (lf 1135039062526099552) (lf 117110136316053) (lf 117110136316053)) (node (lf 2072733) (lf 10738303008) (lf 2072733) (lf 2072733)) (lf 128108608659625) (lf 3342673)) (node (node (lf 10537361557) (lf 13154312260) (lf 10537361557) (lf 10537361557)) (node (lf 127556839325892) (lf 884816) (lf 127556839325892) (lf 127556839325892)) (lf 2056403) (lf 14228676692)) (node (node (lf 1859747) (lf 1152996279988355080) (lf 1859747) (lf 1859747)) (lf 6376087635) (lf 70926889492573) (lf 109964250529850))) (node (node (node (lf 92919001325703) (lf 16107651130) (lf 92919001325703) (lf 92919001325703)) (node (lf 1515687) (lf 127553281785876) (lf 1515687) (lf 1515687)) (lf 6913040483) (lf 3195163)) (node (node (lf 14429642899) (lf 882803942382665736) (lf 14429642899) (lf 14429642899)) (node (lf 12819325103) (lf 120952453726256) (lf 12819325103) (lf 12819325103)) (lf 1925227) (lf 3244397)) (node (node (lf 86441664369572614550765582) (lf 135804584968272) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1925259) (lf 14899052638) (lf 1925259) (lf 1925259)) (lf 16712114389) (lf 878300893584719896)) (node (node (lf 6912548903) (lf 9529851918) (lf 6912548903) (lf 6912548903)) (lf 68725987057755) (lf 141304358887615) (lf 1144021520621748288)))) (node (node (node (node (lf 1335429) (lf 131956429316192) (lf 1335429) (lf 1335429)) (node (lf 15637749897) (lf 1152999578523009038) (lf 15637749897) (lf 15637749897)) (lf 8265136760400524181660) (lf 141304359002353)) (node (node (lf 86871016292486) (lf 8412670146501176623132) (lf 86871016292486) (lf 86871016292486)) (node (lf 8120639513) (lf 891797393983979546) (lf 8120639513) (lf 8120639513)) (lf 134705812644037) (lf 3506485)) (node (node (lf 828750302635262088) (lf 12013699092) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1614019) (lf 9445624786226239815748) (lf 1614019) (lf 1614019)) (lf 140203907735783) (lf 3219847)) (node (node (lf 8191210140077751713934) (lf 7231790284410349322248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12544200348022960848916) (lf 141303956283625) (lf 131954482855966))) (node (node (node (lf 4630585349) (lf 1135043458626453624) (lf 4630585349) (lf 4630585349)) (node (lf 130854635823270) (lf 8117261028144852451348) (lf 130854635823270) (lf 130854635823270)) (lf 140202833862815) (lf 9482770506747171700960)) (node (node (lf 46732801155093) (lf 1117024661869101120) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 8117450185926272122912) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407143297191) (lf 3342661)) (node (node (lf 18143888236565) (lf 135802839924784) (lf 18143888236565) (lf 18143888236565)) (node (lf 1468229559387742274) (lf 108858899562566) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 958563) (lf 13087522846)) (node (node (lf 123708011454623) (lf 9445615746041636225032) (lf 123708011454623) (lf 123708011454623)) (lf 52232641470535) (lf 17114833147) (lf 131953073414190))) (node (node (node (lf 10134560903) (lf 95668115193886) (lf 10134560903) (lf 10134560903)) (node (lf 1387172460663054386) (lf 8781532965983954173972) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 70925010313249) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 1117024664419237990) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592303) (lf 9445723845626832846880) (lf 4362592303) (lf 4362592303)) (lf 136905372803301) (lf 3162463)) (node (node (lf 121506840682645) (lf 1071964475467087940) (lf 121506840682645) (lf 121506840682645)) (node (lf 127556839325832) (lf 1044956066809086032) (lf 127556839325832) (lf 127556839325832)) (lf 9224480056518695862450) (lf 15302418532)) (node (node (lf 1876131) (lf 81373390077966) (lf 1876131) (lf 1876131)) (lf 8255135771) (lf 17249050875) (lf 109964250579008))) (node (node (node (lf 900803497552822404) (lf 1966280) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466519) (lf 990873289130475540) (lf 1466519) (lf 1466519)) (lf 15504007331) (lf 3359007)) (node (node (lf 1253401) (lf 135798813720584) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 14898937904) (lf 17114325167) (lf 17114325167)) (lf 8255299691) (lf 3211631)) (node (node (lf 122606352326811) (lf 140749501890640) (lf 122606352326811) (lf 122606352326811)) (node (lf 22549364817) (lf 15972810860) (lf 22549364817) (lf 22549364817)) (lf 16980549813) (lf 131954482806808)) (node (node (lf 11745419427) (lf 7305793436785970806798) (lf 11745419427) (lf 11745419427)) (lf 68725987057693) (lf 9445881521099734106334) (lf 125357748936804)))) (node (node (node (node (lf 1335431) (lf 1144037459983581280) (lf 1335431) (lf 1335431)) (node (lf 163834346553390) (lf 9530343438) (lf 163834346553390) (lf 163834346553390)) (lf 9298167940976408625308) (lf 141304358904033)) (node (node (lf 1204243) (lf 1080989265364287516) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 990876586591518746) (lf 12953526425) (lf 12953526425)) (lf 1099005867797004484) (lf 3424567)) (node (node (lf 50031738724379) (lf 882803943590625306) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 120959433146436) (lf 1613893) (lf 1613893)) (lf 131407411994799) (lf 3473789)) (node (node (lf 35736342749209) (lf 8781316786604770230280) (lf 35736342749209) (lf 35736342749209)) (lf 117112149942421) (lf 1153058410315284712) (lf 1135014319085289502))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (node (lf 167130062790702) (lf 87970862596116) (lf 167130062790702) (lf 167130062790702)) (lf 1144037465621479582) (lf 9482770504547611443392)) (node (node (lf 99516071190675) (lf 131956697792612) (lf 99516071190675) (lf 99516071190675)) (node (lf 2072763) (lf 891800692518862880) (lf 2072763) (lf 2072763)) (lf 9076870067985174806694) (lf 3195211)) (node (node (lf 6241361947) (lf 1466416) (lf 6241361947) (lf 6241361947)) (node (lf 1035945575462789314) (lf 130855172161606) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2056437) (lf 12080734260)) (node (node (lf 8265006124671624773784) (lf 120955406614536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1108007568553951430) (lf 17114816747) (lf 878307492533633076))) (node (node (node (lf 11208351879) (lf 102266258800686) (lf 11208351879) (lf 11208351879)) (node (lf 12416622741) (lf 891794097328144404) (lf 12416622741) (lf 12416622741)) (lf 123710025212065) (lf 3162383)) (node (node (lf 2080579607) (lf 1466487) (lf 2080579607) (lf 2080579607)) (node (lf 8523341883) (lf 999906875724562480) (lf 8523341883) (lf 8523341883)) (lf 136904835899561) (lf 3391845)) (node (node (lf 1302559) (lf 16577511494) (lf 1302559) (lf 1302559)) (node (lf 1679555) (lf 1153043558988234832) (lf 1679555) (lf 1679555)) (lf 8121131061) (lf 1966275)) (node (node (lf 1876137) (lf 7231817309306648477710) (lf 1876137) (lf 1876137)) (lf 14832853147) (lf 16980549853) (lf 1008913531800387648))) (node (node (node (lf 900812294652502148) (lf 16108011622) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1368215) (lf 882790193923751962) (lf 1368215) (lf 1368215)) (lf 59930430972003) (lf 3457321)) (node (node (lf 10330428900450345598996) (lf 882803942785318926) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806208975238511067168) (lf 17180917808) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16846282987) (lf 3342703)) (node (node (lf 122606352326799) (lf 974956) (lf 122606352326799) (lf 122606352326799)) (node (lf 5839167571) (lf 1044956067077619804) (lf 5839167571) (lf 5839167571)) (lf 991351) (lf 878300893853155356)) (node (node (lf 8486285992611741450374) (lf 8191237152325639897102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12839492374438441861148) (lf 9408965512754617893054) (lf 138551888470140))))))
set_option maxRecDepth 524288 in
private def p19283 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdbe2c385a28603161c3f342d38e16193a163c587054213842d3401b8b0e169a009c0130eca0b4c163801a85a7307c00d819907660c041b7801b0332186c16989f28767306c1b7c0130eca307c00d81990c5a0c06180873485a70db421f8c1d0875006e009801b0ec906a6282819f8cc2032638b86ec8037006c0cc80c90d4a067c1b78199010602041b6818f087603cc0c682f105a6108435287530e8e1da43a181a7035216042d987310e5a17a4088872b0d622e0a1b7c60105220eca0cfc0130eca03240cc819f0d4a006c1b7862515fe18a42948c210e7518963008bfb0523161c5d3419f810602045e840c9803603243a38aff00260db414889dd08861da4305858d033e1d84612876485231e843ce860b0f32161c612819e8193006c1b68c230e8e067c30080130332020c4f9873517ea1d9422e82d902ba189405780cb01921d843a6873f0522157460c401b8026066400d8bf30eca18640cc8c0108d930961538ba6984302046104c23887e27ca610c9ef045e2bf260ec08301020bac079818c982f138c60b401b80361d1a602c2ed0c420c42009cc050586004a4f9c199010602040c789f28027004c2e58c1b86da0d94398841b1839301600981990ea61d1c309801b180a06a40d386a50e5a1cc40738c1b0221004e0098c1f810602044f781611509004e0098734983b020c607c13902862a1a157c24702360aba391c247055d004e00987230e8e18d43ad47238332004c18087468d4b020c040827104da0632180c0830102303a009c19906022bfc303801317e61da2009c0130e690c0630080130332020c040873517e6063c21087690b0216ac35282db0bd21cb4391828f0e4a1ab418046a58ed216ac2c08083033202040c7842101ce063413682d305e204443a18c1b0bd2091c39887270e3a1a9409c82ae9837020c04080e7031a0b4c0c784210ed22e0c2c085ab0bd21ab4012c7250e45004e00982fb0332020c0af82d9004a18040cf8bf502ba02bc06480cb0e7e1d341438569183309645cf830095131c743574025802606642364013804a004c60c8a8908ba2bfc0cf86070c221d6c3b487610b120a9c5e685a309c6135c2b881e8951330644f9c73513bb020c04089dd151205844f949dd810602040b1816513b930660cc808301022fcc0c7845d15fe181c3b44c178b0e0a942d04c1587a605a40924c13814204925c1c0830102039c064818d0e7e0bac5c187468d671c5c3594c1197b20c8a607c2eb062209c40c64c0d824a302e33686528d6f1adc04247e789ce1f9a604c0f3180f0e141e146b78642197435586b697a30bd411a827f0319009e36b87150d89006e0cc8083004e0094009801b010230140c7843905f206345e8875303521cb2602c73503461d4a0cfc735033e1cb2349c7110d25300e05b82588d471c943514c0188222fd63988bf50e692ffe09f8a3097fb134c5fc4bfb8e8e1d84305876897f307d425e46698cd209623f6c58709be16823eec5730bc1095e2bf828b04ad1a6617b852687670ecc3ee87ec8c93192434c4259848a09625fbc5890b6e17da5fac19d0e8d132e2c584cb17dd082e14a857f041519fe380867e97e7020c0408437031d2b5612685c3056d207e05c83f5023628da3f6c7ed0c2a207a3eec6090c161f72105c20b0b2a19fc380871284af165412b81938d221c3a0c7c18f04f6064a0d6c1ad0caa1c5c33d46b18c921ac2556caad02722b52374c7010dd12fc62c3856d17de09bc2d047038b0e15c414d85a08cd319a407f464b8c961c0c29d46698d2219a25f7c47109792e7e35786918e3a1a42520c5c30bf51a6e325869b04d11b8e39286e28ccf03fc1348b9f0ccd28b60a18a2c8cd704fc09c8a408c8f191c33541e3849a078a5f6c24d0b12170c2ab4ae395c6173c56e41e38b86078a5f5c2c103d12fa627a850497cf16dc2fc40e581ca044a0ffc1cd03fd2f961ef812c97c71634075838507812f862c3856d17a52f762c38bdc9797161c5e54bdf8b1607e423b84ba822f14fc2a783ac821f045c138810e97bb0a942b785a491b322dc46c860711b52f6e0ab83a3082d2f6637786b58e161ad241cc2a10b4d0d0e18c83429033161c3f3c2a50b4d0ece41c88190c1a1f9a1d5c3ab0a860eca5ebc53f0a9e0ea25eac0eb02292f4e15285a497a3039c072843d06da00ba5e7c0cf075d2f3615385a697970a9c2d24bc9810202625e3c56d0b3d2f160438bc3847a2f0632a87170d152efe0408097013201e403b80f305ea0a8c5c546818e2a1a025dec4850a052eee32c86d58df61b525dcc1610d0b014c04746458c8a1a125dbc10701a12ed619186438c861ad25d9c3e10aad2e465c8821c8d071c5c3414bb180a62ebe1168090975b02445c8cb910d052eae027806c975313e4114821c974f15ac2d14ba58e3a1c12321c6430cae021a35cc7150d712e8e27a8502974309a43478b9f8e4a1a6a5cec6810e2a194a5cdc05301212e6610b8078972f00ec0434b8d85f216dc5c64b958ca6197e38a865e97270414142466d8e2a19b25c8c7170cc12e3e37886d90cb52e362c484370c3217ea5c5c58b03ea0a120f1c2f3056d074e0e981e3005d235e2c48523097f07ec25f48b391ae13144594b8983ea12ea5c3c24504ad2e1607583c097070a1c18044a588de12920eec1d103ba00ba2c7c57f0b1d) (ReplayFast.packedGroup 6 0x2eaa65fc64d010932f63268c2a8d6f05141c986b69977194c32f86e89947010c6514cb980160cea38ac65b0ca6191432f8714973b2e745d44cb787260c8265ac6e90cc232ce32a808899632e5404545ff85e6170c2ff46e9844e2e6a134c6e904d132be04b805d050932b61c283c099570f4c3278673024932a61e583fc972704345c94ca78d720cea652c21700e9328e1a4805b00ed32862f6843a827b028409e8124972303b4078802e812b2e4404a4c9f840208f264ec5cf0a11326e256833e9933016c0174c978b9e141264acbe30681304617d8c109927089c64986610121324e34184f5044e0d74007821c9923323410e4c8f98ce01d2646c6870c9d322e0268bae8927073c2494c898e0a1b92643c14918e532160e6802e99070e7c2ab4c81828a00e40454c7f86b60ffa5dfc149177d31f624a849d0aad1ac61f28c188a771ac429d4c7b8bda18f263cc04300b60d2403c4c7787961a8263ac4a3067531ce052812c98e300cc0424c6186e6011c1d183328e0f0f4c3834c51809a023a612c10102120a12249c493095211ea606c04d01212f3e030809c977f02940694bb587b60f7424a85568f43021c00080908ec305a460a8009011d048609086a08e4b13c411685128e3b12b41a1471b80c2290238bc061012d1c56048800b04391c461b98bfc8e1701545df470980762ed2383c03918191c061898c5084af157c12b46dd807e1e8235fc5830ec119ae09d866a8bd315ec5e744a58b061292253c583094d0c86189832086470c4c19145938afe164a2c8c57f0b2116562bf85948b0316042f445e78b02179a19bc315066d0cee18a833a84b7091412d4255848a095219cc31506711aae38886be8d3f1c4434f46878d561a1a339c6ab0ce5198e355866286bb1c5c1ae46d18dba1b4233ac6dd0ce91b8638086e08e0b1c7438246f58e3a1c6a36fc71d0dbd19de39286768d771c2c35d46a18e2a1a8236bc7150de91b0638a86d68a771c2429d46bf8e0e14ea1aec6bf06b91af6360835c8d431af41ae42698d4209a234fc69f04d12ff6021832e8c63161c61242c78c620b1a5fcc58b17f12fc62c58bfc8e6b0e2c39a4be78b122f9a3f6c2a50fd91cfe18b873e899b13345f84bef8b162fba5f2c08317c92f362c38bcc978f161c5e348398b0e20e25e9c58717a504be041812e8257020c0954131810604c2099c08302650d1618c8344867f0c6419f409d810202722fbc5890bed0ade12682b68bff16242ff45f98b1217e2096c08302590e3618d838c8b4b161c2d245a18b0e16822cfc5870b3d0cb618b832c8bfb16242fe40ad84a202b225ec58b097912fe2c584be8973162c25c4b898b162e2225dc58b09750d0618c834088f70c7423d4333862e0cca198c31706610cbe18b832e812f020404b4b858b1a2e121dfc58d077d0f1e2c683c6878316341e043c58b1a0f125f0c31718c11e7618b879c89bf137c5f04c0d82760284606808a98df097c0684c6180920dcc1d0849d06651bf61ee8c608db31b6437e4c6d8922125c2ab4c6b862e0d5c1974c6989ea1d1a3f3c3d908be1f9a5ecc10717b1319e02b805905092f665ec80d298cb13c42894c6387b2117c21e4bd9803a01d2328cbd90a0501fe355865080fb01f4008807e974b013c60f469d84d214ec5d2869c842b085414240998102017c118809898c30f6c2ab421984320a12337c7170cdd317e1ce855698a702041f2818718a5193632686558e2e19525d5c033175530b60418c2c98bb1f7c3f786090fd1314e629812c8b8317042fd4bc1806608140438bc10481316e02a803f00e9316622b83fe98af0e142ab4c558426042c03a4bab840a2eaa382c7050a75314e00e80968cf31b7433c4c51807612145da46ed8dda1c5c3634c4d86e63132608c0f703852ef65de84851821313618b8c4d0829313e1d0839b188d31361d0839b1891302661985ed0876163460446658e161992625c1f3046d1a961ec86a49893311c1b84c078b1a301a623c4ff09fa155a622c17f1831026e040809a988707a412f82849833118460c4c418bea10fa61fc5ed0a512f6e1b98bda987b0c742ab4c3b82160a1261cc10700ed1bee02a8bc88cbb1aac32e467d8df619f261bc68b047d1b4e38b86d28dcf1b9c3888728986b0f841e1c58d078530ce1ec85ed08ba10fa618c083014a2f92617c08100aa025a616c0a507ca04b2615c033010d30a62c685890885309e1b08c238b1a162421d4c21842601ea2cdc59b0aad307e019806c983b04e43cc80a1181919c637d86709837115455a4c198bda10fa600c04300f5175e2eb85db0aad2fee02d834906852fd611a852c97e72b340434bd1971e0222183c307061e0a125d3c35f06ca2e0e128824f005d2b365c7850495672d9422a8acc951300cc1028bc4948312b41a3834293e712341818a890dbd2776320851b0c751a3636c868c8fcf05fc21e46b780761ada3d0c219021601ea3cec04706e60e8c196479980720504042476980f201dc15181108ecb05e40be82848ec307bc252474d88aa0df23a3c03901161d0e5c785028de31b64378473f80920cc239ac0ef07811cc62c482f3148117ee2c485fa8e5b05640aa83ac8e5704fc55946c384e209b40cb46a588be106a327c6c306b918b613082d08c4b1acc363461b8076169e04385a386ee0ece32e86ab0d9d)) (q (ReplayFast.packedGroup 6 0x159c12c4591852a16422d2c2df0b4938262b282589c0f138c40c4e058abe2e1a313c62705420a42701c0830102276c09d89e29c0305646fb4d438abe350a6ffc56b0b3d37f62d887229bf70bdc2fe4b9f8b561602181cb87173e0c0a339c13f0ce537e62d582db0d1e1a4432480250d5e1c842c08303089617526e9c5d70c75302e1e68dd3181602226fbc5dd083533f667e86c69b6f16cc2c045a58b6610942c045718ae20a6c2d24a3f9b6e04e409d8a3e9b6f28d40a08a7a8eab0c6418d8db68ea71d543a9802e9beb007404b40f180f203c410c4df38ade2f2a6f8c1fb047137be2f88181087d37b61808bcd00e937ae0a180889a97352c1bc4de9847a0a3411f4de780ee139403a4ddb809a08146ed4de58bbe155a6f1c061005d37865e581c49a533744694823c9ac713e46b1462b8c560712610c0411841321e0528c8707ce2f9466883a901a52f7e00f8bdf0685377e02d83429bbb013403fc37900fe01b26edc37900fe307a6ecc37900fe2e925e1cbc3011105c605481710259375e0a78d109bab028c08180d69ba704fc0924dd1844e02426e7c5a319013736223837a9b97010c1984dc983de129e23784a69b2b1b246ca4dc789ea0dec6e2c6ed0a05370e1a68bfc9b8311bc24284f3191212926a2cd450949070e04b81c300ba017c1834dbf868203ac3b44dbd81560e325ddc575075914e60a18399977602221cbc3990a720e5a07fc28901fd350e145859299b300cc6a1406380c633626a1c04d1a8601aa00bc029002e035a365c6cb06ed36ee2d180848d3b11bc34e458f8272163a6dcc061068136de07583c29b6b00446704db386e60cca6d8c04501ae36be01481e89b5b338403a4dab86e6010c1994ccb8a8a14f46654c5182d231426d4c5df093d369e0ad80d49b4b10342ba85e09b4710dc17c85fc8d3f0d0c1e142978afe0a5c06f869e9b4331f4338c0490665049e05080390ce2049a6cdc24d0496366a6cfc04d009e24026cec1590bba10626cdc159061a177416847618cda197c3b04d998caa365e36383789b2b12141914d9389660d12338c6710cb2022a6aec36b0b16162429647278b5635742ea86f58dea1c9a687c55f1a1d229626388a49b231a8c38c46438076190c1904d8f86d636362c585890a49362e03183429b1301140684d87814603426c2c4d50b49360e02280d501a6092c34348bf915a22fc26488c29b0313c43504d7f830e30ba6bec13f079a04926bdc14519022eee5dd83fc9af3016c1a0441f87960d7220cc41906c2107a6bbc2f5046d35d609c808881e303c407380769ae7191410f4acd959a022a6b8c14d17c935be02983388e17010c1a4870a827b0f3409e4d6d82e630ba6b5c10b18dd140627a822087ff14041ff4d69809e0ce2312c6250641163e01d8084841307bc26282088ab7156c2c74d678a3207ec25d45bb87ca04ba0fbc02f170607dc14245b98b7216ec1b842e385c6179a6b2c23302fa026a6b1c229043d1c761a5805b0e39358618b837306e1137e26f8bdd06612f4e31f863d0ad62f4a384c3130e1118662db86190bc116562af85949abf01845e44d5d8b56179a55dcab70b9e2aea5f3c61705ee146c5f34d5b8c0e356616d83029aaf14fc2a18433078209ec2fd4d558a2e17f26a9c2d9060503fe05b80fe8d931ad43644d5186f21b3c0484d4f8b6e17ea6a6c3d906e1352e3678b9a9a9331d469a83789a8f105c20f83c90b961a8437585049a8b07240f8821c85e30bc463942ad806a0ab2641c3a719051b2636483789a8701fc1bb411f8d06195427a835d0112021c08f8005044135060a4817718e534fe0bf80969a7b012424d83329a770e6c2ab4d399a720dda367c6630d9d34e6362865f18a101fe03f86ce9a6f17b42204cbf809e00cc65f4d358d761b22699c6ed06f134c606d8c469a5f00cc696c3790766021a655c0a1195534ae01c80869a53197c3444d2788e20d0a610c10b18413496113865f0d022ebc691c00b1a25348618c8c489a3f12c41424bbd86262ef268ec01d00f534460c38c2c8d0f028c142467389ea193c33986871a21346e0c480969a2334440924d1989ea1a8262fc3a518bd345e27a835c9a2b0d5c3ce4093845a024a689c4f504391c2e02d83430e160d02688c00d0439343e14585909a1709fc11b40bd9a1602f2686c41b082e15d42dc85569a1700240354d098142339a178c2f1026132de01e8cb69a0f126c0f44d0586921e72681c2850216316a680c0f3078933fe27885028433084410c4cfd8caa1e6267dc3d30d4133e61c6855699ef08c4119828499eb002c5d44cf3831233c60c5828499df0e2c1e14ca9889632a2676c223179133ae0a880a5026133a605383b9071907660ec802e99cf058c1e98124997f050465f82ac99cb017402f828499c701241b083e907ce31f41994ce1803e07a266fc443087a33762f6846c99b7040c1424cd980ca0a1266bc0a1017933560b2808e996332c40474cd38692011c1d180d301b2039c14c8114855b03ec03542ab85560ab434e4cc58ae23312652c04119493346068857b01a5333e0bf8c2e999b0264665c765185d0cde2518336982b028409d8c149993057c5f24cc789f230ac32e864e998b0a6c1b740db814e0e3206ac0db002a0352661c4fb043d1936615864d183d33060b9809c997b05cc6434bab997a) (q (ReplayFast.packedGroup 6 0x39740148cc881f319b46848a9d02a62d342978854816339545618b4f0c860e3c384847d0e022d3401d80870cae0b4c32d868d0de225944b4831f016226ec04c8d1b01f22cc40308df50e2e357c1ac8285044610d471b823f17d22d4c17d85cb0b3a277207cce93009e107a058ce55169e190c1c7870908fa1c045a6896512d202c435b8a6304c2085c02a8db11baa042c67840b19caa2b0c5a78701169a015401d80870cae1ad432d868d12ca25a45a480b114c60c845a98ced1c6d02c65a483d915861c045a687090902121c321803b010e196433e86530cda196c3468141072202c45a981370a5e30cc22e8e65194102c61c88481090e258c4b38ac31c6e0bf41118241013607b40af818703562a7407c829301620aac0914137969210844b1896716a6116c61986db02be061c3558a9d07ae04da688c055173133364af895d064701547248ccc8643011401d832308fa30cc0c4818b042a39b400f832082a30544688412f829a04ba759c30d029606fa5eac0a317a90cee243804f0d720d6c6b4837f06753ac60a683df1cad3abe0a28acd8b9e2b326a1cd430cb53ab618e81cf005d3aae12e828489ef13dc1e886a0913f132444f4ce78272339a6cac03b1b29134e26985309d5336646954ea780c20d0c752cd5f03f635da2cdc45f07b2310224cc4ad0926117c1ec83bd077210fc2f9851b0aae12642cd4ea38552172c1684ea182fe027274fc4f10a213a7612f80d49d1b0c4c1e58e8d1b993a6e0ed80d480fb08645c9807c8b370a1410a859b09d135c60b98d7084c707a413182cb08320ebc18d8389005d07de04083191abe1c5c0be876503ee07ec74cc73506893926020810d1c9139fe020805518b6041c10682131cfe1d9438b4b85870a2e140684e978446344a74ac0fb14c53a4e02782ad14c537060c3843c86770c4c35c86a11b820cea748c00b0a013a3e17685fc80db01ac03680f7040236c2190c32119e1107e022806d00d6080407b8db104be33c400f8e6c86eb111c1ba841f0d8d3a3668b86c69d17115457a488789ea38721acc341068a12b41ac4381910e0e025eac0a503210a6639a80d901a60a645ea4e89839e11ea6adc59d09d132261c18c888a7717cc2e4451383d200a406c438189e208a46b186a10a0a08fc6f485130b620e0429d8d5a9d0f1c1437286be8643056c130832106460e3c23e8da701b20a8c6d74e8594c632dc5a44cf199ee02740ff8cf09d070b240f444af895e0dd2685c27b1a15142637885088d031bac00286811a253a060e38d129cff01dc652834e9cfb092c12781e89cf700f46ca4e79894633aa73bc03f0206028c0694e75842608341424e73874a155a738c14f026139be5d18ba908fa071c736c26103d139ae23e8ba2994f1b140008ca69a871b6467541938326350a328c4f10ca1399e2338e67159d39a63788ba29ccf21ec68fc44f15651b761a586dd1a3e0d0a732c43510f5398e0e381e898ab010402a818918a933ae27c8cea9b4f09846d34c5598aa0a126fac18b04662f3a609c1871bea04ca09bc1371825398611485129cbf08cc0c5809c9cbb0bf422881ae895f36043624215841e0852054c0a9026507fe25781fe9b8b02940a78d88825f0f7c0974d0d9a1a0dc26bbc7171aee357a675c2290a2129f66e28e168daf1b5c3754a2d87be33aa335c08100aa01045c141e78cd6079c0a0814514f9079e3358a2d146d07660f381d89a37017468d4e5b8b1216340bf844286a70c641a9874a9cb3162c2c680610689395e0b9812e98b7041c62d4e55807634b256cc44708a62b62729c58b068939461a780789953050c6544aa1879a0f2c5504e4f84a209340984b7d889e11645be4e4d830e025a725c14d02e637d45f24e49842601d271ac0a5029e011471a4e4780aa30e267eccfd06f932be3b28cae9c8b163407982849c8705643524e418276048a71fc10318b538f62f288848d9300ec3644e059c3a1b12643c149190d37e63028df899a7334c3ce4c0b827e302a093c13b024d343e1458d0e9bdf11846f74d6b807e35aa35bc3130d6d095e12282569bab00fc6ea4dc9851638126dbc2df1b6d36762628dc89b0b15bc6c2488988c636722cac28b0b291ac60bb86b08d7f131435f46518ca20c8a075c0eb180d124e27e84928e6b163439a47ed8ada1fb2443c247049213e41104873910e21cc3088888973301045cc4e3b81ce065271cc3df029a106a71bc2fd047d1b263648322885b0f2c2164027804e10ba717c0451c5d38d613080d8977f00fc0838bbe8d331a64292447188e2133c5c44e3387b238c622f84169c5f09846428c251b1138b624d873e817703ec05d4c3182a230c2715c34917f938a61ef8153083904ae0a582b102ea04aa713c17707ca38960a5812c9c470f2c6bd4c39807e30e2710c2a706dd1d363a683b3876637aa5ecc03f17b13146362865f0d8e1a0c1138d231ba12e565ca8c50817f02fc0174e1f809a33521e7c3cf0e33192c38c85d4987b0c6c61e4d09826e342266bc13719ad31262b7859e880b0c5c1cd84051891387618a8c769c37149c29582f909fe350621b85fa98d7011c63546cb87ca35021fec3fd0daa1b2a70cc04306920cb270bc44f06ed38561c283be9a1f38140c98d0e9c2702940954c85863201946424e1181d60442707c52106e138362d885d49c17) (ReplayFast.packedGroup 6 0x2246ba81351c9e247a08ac26b04ee092c12883790d8e19540448d2b1856021c09a88e30062045204ac0810e2901c6482893f044e09d413982350496217443280710346180404a88630c5e18a443388690ab20a2c6e486910e1e164a04ac18d049a217c125885d04d61154227809510c20b14602886910d6317c37a8db6812b063434586550129068e038818d0d16195413a8273046a09ac1888861012a068a0c6c6890cbe1a2c32a87a111f502560d3808880e324fc13a8273046a219413b823f047a080404a81a30c3e38dc22a8071130e31cc0c6461f8a6a09d41398235049e092c49888fb126613d430a816710ce00c426b81e8834724fc0d182fd1262065447d41a3927e262c484819598a20dea04ac93f04ea09cc11a824b10ba21946f4823f10ae142c126885f05aa08f439d86010a5e025410281a3032a218c30f862f0c5221ac43388690b56179c6e486930e51068e47d88e71a96010464c892a832b1804285893f049a217c11f82d5049621741398277034e1154038884f032a0b3c2f6886910d615943934095927e24bc4c4890709ea059c628800500020dec0d1809490af14c429984c10c02343c43386230c3a18bc434886b10c615946fc8b8680e308fc0d1885680df01c4037802e997331441bc4ca5844e352a638c24f0496341a35ac1390d6a31c264cc24f04a20c6464c4c1387ca304a38ac0550e2931ce0a98c5898bf15947064115822a034262cc3df1c9d310e5c78cfe981b0e8c630837302b60f646748d61083a11cc2ec4ba5814a0acc73845f18bae190431e859d0be20a125bec35706592d7e1a38a389187230c5a5447588ea12ea5adc3ad0e7d2d065ad844b16bd28e624d888a9187112c5a448c18f3a318424d8356915b061c04e488b80920dcc197487587ca37023b2c1630e0d1be665f8a628d7713c428886f70df21a0c35d8cb91a251d860028d128e2b0c5c0218b828d6b195435a470982762a72287c4270a1d1bb669680011a911b6e3768cfe8d6b1b1c70b46ab9c7e340a343c139028228e2050c0a11c8117662ec8de48cfb11545be445788ae2d52328c14314c918c646188c1098e22b2158c175056204ba13fc27f04de0442313c13f0ec1189622c8b4085c318c431381c485270a4c0268c0d011e07b4170415787b2055c71841ab89f206aa170c0df05c2199a289c14901a1142615d80d889ef0d2c1a044998a960ea2243c1650d09097e12f8e62890333141b7856d03d1053e0a78c72835700ec0d5445b85220dbc2b7841c8853011473e801f00ba310a20fc2a91d21106602f81fe87ff097c34343fb9d2a2b0a1ebc71702f203e21c8c99b0d96268a1c0c65d18550d665ba89c70e3a2d0219dc5090cb50c8636a8400855b162429542ab87960fea131c5cf1691080e2c385890c7d07de0e280e7038106c65a4839314c506ae11781678e2a021a09bc03b0123021c32d86530c8a197c04841278c4a0de2048cd230121048e23e8e8103d1042e3218109871e222207ec1430b9e3162058c2611b89013e0278e5515d901b60528a2d1c6a3ab41598c5e809f39545a7810b0162395401d831f024625a44b3896512c626ec61587090c861c0432d8657090e12045a6864505a61ad40368a631d0a0e44027806106b204245a587351ae22a7438383d302be059c0938bcf0446344c00581c900d603f4155410980c205fc6fa81ab1d41013e4dd8c2b0cae1ad47428a6305a6194c35c86430e12258c4b3850b00760c7c1898b3106a22e94027820300d60cec05a8109169633ec6b486a1153a10a40b9814d1115042661586570d6a3a143f383b5026d01b64dd8c2b0cb619143808b4d0c860e3c384847d12ca25a418f8081008a01b418c806106b2042439a802f038e3a5c5e4410980c237d41de8ea119ee085412f81091b6101b6615865705a6190c1c7870908fa00ec598804f04c201b20d5c231093104de01d80870ca61ae46b48b308247042c0588e5513762d44615865b0de233fc24084870ca6191436c868d12ce066418983810c85042e72a8b4f0162395401d810b12ca25a4191865116a1042e72a80b112ca25a418f847d090a2d3473f8a630d6e2d2461780551c9201046528217010206c40da8765039a098a07cc0551c92010466783191cb219ac0fb40b18076395456180870cae0b4c32d86450e12190c23e838f01622d4407c89bb0216298c1308cf500d9042e043865705a6196c3228cf5055903e672a80b116a22d3c3848701169a190c01d80870cb6191437882170216298c35b80f8821701047378b4e81f32b0c01d80870cb61a3437884f10a0a03e424084870ca6258c4b383130722042c5a584f70e31042e5a48b530b960e3c4b1896708ba10640a98a9d0e320f5c2d8812681f308a471b40b19caa2d3c384847d0e022d3401d80870cb61a344b28969063e02c407c8099021614bc43b835100c212b438b8d5f06b208cc72280f3042a356a085cb4b15860c7c2358b531c6e114411188751abe0d4207cce5501622d2c5618b4f0e022d34384803b010e196436a86530e3a2cc407c814308960f2c1ff8e1c81f339545a780410e022d3410b80b10c860e3c384847d169203e4531826102b6144a07ccac300821c045a6821700aa2d2c384847d0076021c32c867d0ca619b418f8081015e05046848a9d02a603e42358b5304c6)))) (q (q (ReplayFast.packedGroup 6 0x197c32e8baf0002021a3a1c5a301111cb62238dce8e17016c1a5807a8ddf050463446df808611c2364c5b1055d049609286608d77028c73a439d814e0e7234fc3b906890e76022815b04c20e7406c44b78e4e0642032c065096e0d0a344c4a304521aea327cd43010d19361a68a388827103c2048413189910161d084048b27164c043462f848a0b642aacba10439154e0ce8d5287030a842d0424d85da170210ec565170d08462b78e2080fb0f8c21d4077870a1a7a02cc26101ad015e03b805900ae01f203bc07700f208445c9419f881a0ea208ec4f10c9d01fe1ab8876807b08b4694403792ca0874100811d0a6614c426984db09ca085c01e80370d2623cc03f8dd9122101fe4be84f500e2055412685cb00d314141c086f2806f25f403885450aaa092c128807f006e067c51c873f00920cbc5d3804b075a13d439680d1049a03dc2e585050dde0b4c0198068833f24d44ab88ff045a0134694407f91f223ac470822d0aa61a2201bc03700fe012c1a18d9e807b047410e8531042e18bc0cf803d1a5918be057821d023a14c426d84e50a8a155451c8b5a843b087475489648aa734944be451388de1b9436f848c843b259408e80710a6614c46cd891700e2055410e427384960944139424d849a092c18682d0843b1c2c022862e82431dac3058762823b048408e8904826f1d84043411d823a089c4be809189ea02440028001175a087208ec11d0d9224ea08ec97d024204dc49d88fd128601c46ca89350aa624e41bc8d2d0d8e1b1401c86830cbe242c3428513023a24722a9c04300b60d2464c8ba717fa020c23e891d09ea1d0c04742759266021a090c121113a0484364893b024304dc4be804f04ea015404a81211ada30bc6678bc9123e057c4a982230e0e047c486868b193e316a13ac0810aa61514451827508fa127c18b80491706012c32688f1116734cc5d1464d840a193213ac26b04ea086c0278e7d0092067a451c8f51a5e25c2450c04f012a252244ec04f012a24d209bc13712ca34bc47946c99a5e23aa0cfc8ef1a5e252209bc97d0082085c73e84d91a22010410b8e7d08fa1c2c38e88a1026e227411386c911fd04de09b8903129200ec0484137833e240409b8944833f395447f8b9b033e2e8a450c93b0d9224d244ec2271205153e21c82f901e617ec2a783c691372904008834719360d8c27f832d065e0e14636489786360c5c1af841b0761224e17685fa8a97152c1d6488f911e29540a08ab6911f050c0a28a3a87e722cc1f946518ca228f2446caad027e2aa2188c1bd0c6a0c421f9c8a3112e0fcc44d42af85ba0aba3c1c42505ca2e7a3c0c7810f0600ba263c4c711262282263c4c7111a130c44744c7898e132444e48c595b22b2a459c8b307ea0fdc46348b3918a0fe446548af86c210fa42bc0970469213e42b884e8c6f161c2c48636914b22a44528890914f17242ab4893914e13144494805915e22cc46a433d87f20fdc40240cd867a0f0a05fc0cd017d317e1bc8d351add08de28d823698b313fc1b84c5197aa334a627c00f1a25310e021834d09360cc2072c0c101c930261c98d7a847307cc11c4bb798860222367c3790d9e1a121aac319062e0d52469c0e7116310dc0c848af91a622bc26188b091a7132426388d2974b05ec0c08e7496e714a429281fb09791b6e36d837a8e53311c3944b6b8466027247dc1f311f52d9666a86cf1c2d055e1b981568833010c1a4805b00f5083e107841883ff083c0ff4ad98332347a516c45515b10bc605282f08e170124638459b812a1c2a21ac1810b35102e079843481df03bc6774405881610124c5c1551c5d02f601a80bc8b7f16fc1b846898d1208f24c4c57907591b7602d86dc930f0c546c0493380023742498c34900b6085c24d8c01192a372a497c05b173124ae34c8234925313c428245418aa215041d649099b1632b221ac4351959241e66280d091bb1adc53848d994fe2b7c0b489e8917339a432d45f98a360bdc2fc487390e6236445c860b11b922e630188b891bb184446e48fb85ea3912473c2770aaa0f0223ac51f03f611d21f4c3e91749238e0528cd28a131424714486b8a5a149c2f685348123089c048447180b60d0c238807882af0e8c0ab4869830e10fa433c011065921962308c7a90c7313c39440fd9bd6196c32c86f10daa325c1ad80fc90c3015404e447783f211dc25e45078112196c32c86f10daa31fc283450982b602942848a2c90bf09640a386750d2d18ce150856d0c660dba42ec6111a1d12662c1846f1d0d040e1d580a51ad6020c24c885d17ae0104633885f019e040c1428e75039a07a401785791879217e05883aa893314f424c485d8aaa15141d440e981ce03a404b485790ae2dac2238b5290af11242268b48909f2dcc5a5845316c91cee1ec8c088e530c5c1b98d4c8e4f2f2417a80968e2b0104670807a810b04fc042438b871603bc05646f58ade0dba090c0711291047627a8005000e0484280408f823e198427a8087011200140008007011e046c08e8c8d0a01047e32a8087000e047a349c0610685049633781248a2700fc1258251020e144a317c5450aaa092c12883a901b1187e1bc86c71a5a1a0c2c9c005175109ce01f8bb68347020412782510632378a0c6c14d18b104562238e2280e336640388115009e025433583671252) (ReplayFast.packedGroup 6 0x20842c4831d0636185440b8395806e176212bc4c10ec6184412b87c8859b1ccc16780b703fe078429a88c285230a9405b82cc84370c7418b856d09ae127a05bc2a503c20a4410d80b71c0e186210dc1e10e660a440ff831d062e00b400c8e830ada136424f40b78e66086c3f682a503c21ccc1488cc5016e184c0f983ed0f8a205c4118567043a103c1df8697100e203c368837f07290b3639981e10ec61844166876690771854418482190762084305881a90771854306883a8523161c0f9831d06361764135829092070c5c18c84e1069d1f8e30887668437086c40c448d8fc20c74016801906321efc0f48dc917e21a543f186e1098611bc24641f383e60a960ff8748843700b400c84d709c63a0a0f9c75f0e660c5c0f0890d05922b2c57182fd15760554589802d0032008459285cf14aa240c6348bc908fa07a415284e3182e07cc665821a95972b2c0f04b13862e0c6458985cf16190efe18d8319077d243639982cf0ecd202e01080971792146c6d1478f86021ffa06bc56f075102de18e8317016e15b424f84d7106502de18b802d003200ac66287c903d20a9437a880b0f1e1dec06b80b68f1f2f342718832816f02dc529478d83c20d9c1af831700320c6c015878f083a18443c68211198a15bc28c48978aea0eba42fc3670ade225a3c4c90d0bb11d560f080190056034406c81bd04221d520ffc75f03fe13740f0836700560b0c5c541ff83fe13760168b9f09ae00642718bea83ff066418b8b25173e078416082c305720b1429981ff036e06f43b187330ece1d143a0872f0e6e173c145811b10bd07fe01582c306ce0ae409882c505820c1401b835f062e006401084dd08361e242c4851b027603440ff8c24973f14d43af47898f1e1e34307878897170b0415c82c50262006401587630ece1ccc3018a3f0ed6034414f8c048ffb10dc39844b9863a0c6425c451981a20eba1a9c3170032008418c8e5106a5137626e85191042180c40e45198c12183c41e44dd906e20ec302881a876315d41d844bf863a0c6428c84be89b3136446184dd0ff5136626c84d70ff92e265c4883d0c1a20725c4c6130c0e2082554caa9106e185440e419f8aea067a5c3c83b0c0e20da5adc1e1155218443038da310752b660f087eb0fd2180c30787ef1b461f7a565c6110ec52ade03a8350955b183c3ef4aa98c22184c40d47a58ef218443b844b98a2e12e2219c31d06321f8c5fc87a4877f10cc1df4aa7898a1ea251bc589131316dc61e49498fd2130c3f0421d850e0872475c70303d11eee30187628f631d9c3b186110e911eb63dd87b08f571eac3d6482b905620b23d5c7a50c221eaa415c82b0c221f8a3fec7d70ffa18443ff48c3906620c430887e48eab205c419860f1061186641a8607106516ee0b28cb089ef32ec5cb447386ce1d54221443d8b1609f4140858917e90d0e2bd83ae85e70c5c18c83510e9507865a98e5503c10bbe3a58319062e0d3a15ac02d00320084015875284a300640108dec83c30c5c59441b981020f8c62c414d95b2230a086c05b09ed0416021836107c22ff44c4832c80ef041c0828043003a053422f81b9036a06f42308aa700f204341b0836303c20cc41c48541075a02b42dd82f305de110c03b821712922e220f0c043003a01e4553836103c20944056838b0a86110c30c82f305a1094613e82510b7602ac15a8c7c829b09440118107020a010c18b834317fa0cb455383a107120f646b080ad184611cc0a688ea86870074083804306c20dcc51b8181188210f4077834300f211c41988541042e2e2251bcc2704a2007408280431cea01e2086c251003a041c082810d0086117c03c8b8b146e2a9c1b084431bbe03ba553c04317fa0cb42bc8389075928de08282510086007403c85891ce928d60a581770b7504ee09d8bff14a927f60fd8bef0a4906c60d88b188a5317d429449578796324a01ec03d045a00045e249499aae14d42944945868e326a4a1c0b7123921a614e8c048f771ef430887ba8daf0f944344669869a0d2425e42e985d60ba404d4505851202cc2b2866881ff038407f4207851a11bc2b38b870d1e1a5437186e10cfe1afc244820709e2319436b850492770f6420d42599b3202220c9c19304b1051e6fe81470cea1aa249cc709146d24d63848146918f1c24463416d823605b2499cce5013924761448e0892230fe451b490b817202d43b7485f8166159442f46a189b20d3a0fdc52503f614a229bc4f50cb6194c3228c4f0d41123e23b84bd063a00ba048c2270121122e2458537091d240e56e8cb513f924066308bdb17c22ed247fcc61073a31f247ec3dd0b72107247cc8cd119e184445a48f588c637da479c3731c320e6c1d08e2b00b60d24021836d07ba0cfc64c8d270aad23c628b863a892f2f1c6248db289230dcc021834d1b860cb4248849707361bf42ec841a8e133aa438448ef873623ae37e8d0c867f16342c5833e91c313d45f948d580922f8424d84931b66232e37e839b188e358209dc13b028a2a9a463ca6d027e28d239dc0b904b1142602383730746142220ac3d908ba1cec20a47238aea0ea233cc1f10a1a12920b6c2dd0e4605b433c86a8840f07b411d820691470adc168489d87b2380243bc3e502590ff622383cb07f908be278822f02ce00140008bad1a251d8667f86eb0de6)) (q (ReplayFast.packedGroup 6 0xac09d8211198a036209dc135003200ac48340dd905603742c1813503c22aa438787d905f6230c0578611063a0c6c1f683a517da1f4c12382d50222033c3bc828f034a051c08d879b16b6102c28d88110f5a03840f88666822302bc09a801900561f1c06882871c121a3c35186c90f3603fe17c81b511a503762c181e10e1e2aa417d88c30c220c5c18d83a917ae15ec6ab85f90f8e20443d68245050e382416b81f10d1e1a6c071879b01730be46a040b3816603fc08881e10c2204ec06e80b90f8d037609a81e115521c3c3ec82fb1186184418e831706360c6412282871c121a3c0ff87a501d620441d785850a7e17e43d682d704ae1eac5f882a3105603740f8869a83ff07843088aa90e1e0c5c18d81a5075e355c40880e10a09044609a81e115521c3c17d88c30c2202dc1b3835f0632107440483f914ba292c27b880b13b103fe0598cc5026a07fc09d811101fe0946128835481ff078430987f50f821fc44008bcd050e38241df87730d2e1fcc0d2864701fd0446059813503fe04ec08883f9100e13843f84111826a07fc53640b38166331456540b9826a0d9c1af831706360d0a059c13503c2184417d836706be0c7418b831b063202e420d841d03fe230c38787c70fb2091414380b30f4a03ac40883af0b0a14fc2fc87ad05ae095c3d58bf1054620ac0f8855501bb03740718111036a1e6a12bc2d70b0a0a1c12281ed0476087434786910d361abc06e80e305fe1e6c0cc82f9116102e60f0802d003202e409d819b03e60a9c70384808173184418b87c701720eac40441f392161f0c05987748337201c05c87c482770c5c1d540b783c20c5c05b8135027607cc0cd825704d607fc5928291107a173c52a83ab07e90a4609d81e103e609ac152861904360c5c59280b7026a095c0ff819b06ce00ac30382db0f92209414382910ef606940598a3b1c161a44357856705fe04b40b9809113a10a4609d826b005a0064153878f090109ae166813b0b0e02dc09a836706be0c7418d845b04d6176212bc19b027602dc09a80190056092e06c821101a107ce0f9813b016e04d41b3835f0ad616dc51b85e104d6116a0f9c13b016e04d41b3835f003200ac0cd824b0422107406c81f2849702dc09a813b0336006401580d103e607fe1b3835f062e0c6c20e856f075d07ce05b83170f11078e4198613102d066e662813b8ec6066c09d81e304ae10441258577146d078e0cd87e303c1066e09d802b016e04d41b381e3026207cc0ff81e1063a0c5c18c87e90f9a15fc123829111861fac59284b90ab217342e7860f10561f7c0cd879315b20be42a784370a16146c3ed85fb0f5a14fc0f8849f0fc2252423784a516222cb437283b70e090a460ff87e9027607cc3e58a370ae615dc3f083b10992130c2194257827602dc09a8317003200ac16580d90aea253451b413b805602dc09a836703c604c40ff81e1062e095c3f487ef0c061fac14882bb0b2a04ea15dc1ff04ae0a443df87e903c21fbc30187eb082e02dc09a80190056103406c85de852307840ff82570fd21fbc30182cb0fd5095e0f081f30e1e095c3058835006e0a4418e8317063617646d4858b12aa209c261882e85230b2c2ca841084af078438781ff082e02dc0f18831006e0a44165831706361c8c12b4291816e04d418e831700320c6c01582cb081a17643e380d9101202e448741e3816e04d40ff81e1003200ac0f18417091a1c3c2de82bb1b4a036420888090f8e02e41ca8290891b07840ff81e3082e02dc09a801900561fa43f287ef0c061fac2de82bb1b4a1efc06c855f0bbe1f742464417904231720f1c1ff03c20c7418d8bed0e62078c20b8aa90fd22ab43f54417816e04d41b3835f062e006401582bb0aea036420b813b1c4e223a0f1c0b7026a1f640f1419b8f9a04d41b3835f062e0c6c08d82af151e1aa4168841d0cea24d40cd85e90ee107ce0f081f303fe1ec2132c31d063609945f647d986ce00ac09887fd02591c3e5c386110c1620f21a1c343083907ce26081f305960ec605b813503fe078400c802b076203642ba8595081a1c3c30a8821102e1cee2c485b7006e30f2387c3170fbe18244a6895113121fba2cac0b7026a006401580d90aea0c5c18d83a8876302dc0ff8317063610443df828b0abe177c2ca870f0d221cec1d887d88bbf07840ff80b70f96177c3f786090fbe10343ec80b907291f2e01b87e48bbf162418e831b0bb110460f083170636182c44b84110bbd1e2644780b7026a0d9c01585670262389c39845df816e0c5c09d80b7026a0d9c01582bf0261159e18b813a8823104405b44d78f2202e43ca441186ce0d7c09a8417063a0c5c18d802b0bbe0e541fa8589171a2fb42ec812d006e247c3cb811b0fa10fd640680b90f950e5618e831706360e520f9c0b7026a07fc0f0831d062e006418d802b0fd207cc166840d10120b2c3e380d901720e564878788859b0c5c18d8723016e0a442de82cb04af04d400c802b01b2095a148c0b7026a006401585e10aee036415f8257862e04d41b3802b026204ea0f9c13506ce0d7c18b80190056208440d85890b6e20ec01b8c3d0aea15dc20b80d910121f1c1fa80b914a902de0f0831d06361ccc0f982a5016e0a441668257082220842c484d710360e5441d44d783c21ccc0f982a5016e0a4416682570822) (q (ReplayFast.packedGroup 6 0x44600c81f903fa00ba06bc0190b8216fc2fd40b7917e2fbc31840b5981e1cac53d40b391e21902016c30d0c8100ae1bc8ca71a5900860a185ba80331d7c06b801900421d2a00cc131003100863af831706320d3c1a8806709ca130401087630e9e00ac39c855d005a044411d820a805b02cc3af8037146e15dc5f385e3062e0c641a784d109ca130435080210b961ebc3da87b3040e1e8a015c021005604840f0402b81660064314875e804302d43a44019803200dc3af4019805a00ac00c80210ea604ec0b681e101660d9c18e831b0bae28dc611876b016e25e20b6c0b50e9202cc306875f0e761daa09dc0b50e9202cc2ed856b03c218543b1413181660c5c18d819e816f02dc09840b5858a02ce05a875f0166006401082f300f204ec2708762816b02cc00c802105e601e43af831706321a841a784c109a205b405a86010ece15642c887130cfe0a5417980670eae08243ac40b78842108c05b875082db02cc39c40eb8abe03aa09dc0b306a504c6212873681e7161c2c48638816702cc3af40eb8516064a05bc31b063203cc1e340b385de04c43b380b7016618843b540b782621d9c059852f0c0203ac17384db09820c7418c8bf10b5602dc11c87590eae1cf433c850d0dce0b8a075c131053a136c27184c1063a0c645f88037016a180431a86210ed603ac4168837104a1f5440e855b0e1a1b8c01286791b6e16943de84230f3e23ec40940eb8982138c26d8131053a02d431a86210ed618042d5831d06322fc401b802d0032008401587590ec61d5c3a2875305be156c38686e3004a19e42c080eb0e7a108c39b88fb0ea102de0108bc90e4e312c297804f016d04c627184c103b61d243b3874110ba1d8a088c31d063207b40f7873d11ae1d6207fc2f7046d03d60ac88f481e3117444e40eb8c0a1e0a070c231041d02ce2e580b281bb062c62a40cf80723aba05dc05f085100d601a80ba816b1d9c059c1e101ba02cc0168019004200ac3b1860f0ea502ce05980b50ebe033c14f846b180a0c441758472819f1d2c3af80b3016a0c5c00c80210632033c4348ab681bb03743af40df82d229ea05cc6d10d2d02d605980e106ce0d7c15080eb017206ec20e80cf01e202d2067c0cf0ed502d618281bb005602e40de8367036e04b4150858700420efc07a828503d62b543a28cc5005600640698367025a037c3c8876f0efe1f0c08d80b51221037e123802b0032034c1b3812d022207cc09883f90eea1e54401828901be247416e80fe826324e408d87368223091c3c2877d0eda1e1c16e828901be250c07fc585174103ae18280e1054203ac078c54506dd03ae0708019005603ac16182c104960b0c070885f00560ae41b3813101e202dc016801900420ad407f82c70f0103fe1fb8939058e03fc0f981b309ae046c3e740ff9caa2992078c36706be056420d40eb81c20d9c1af82b905860b0420d875510be044407580f100560d9c09888170f8a1f4407f878a81e3161c00c8021036603c42738074822302dc1c0856d0f16066c411833d14ea121453b40ff900e207c3cb40eb862e0c641a887fa816702cc3a440e181661d240f087630c1e033c0168019004200ac3a981e10c1e03ac09a819906ce00ac0db81bd025a1cdc3b5872f01fe03843a240ff81be0bb43af82470b620b74157816d0d4e108414b8e8f1aaa146c3ac81f10e7903ae15a81bb0e6503861768ad4819f033c3b387bb03c1033e66281e101ba0384067802d003218cc3fd830103d103864198605102d037626e80cf81661f9448187d68167078405985e30c0e1c3c30c89030ffd02ce059876681730c5c00c831b005608442b786f5019e0a6c28c40b383c2184c56580b901662e240f185f90a7e305c07f40b3817202cc56580eb01ba044448184bf10020efc2fc853f0b52170c7108c170f4e1fc43fb87730fe61f3c3fc828d03de158c070858506fe091c16a869c822303740f0831d063218644038823077e235c2b187fb101e20a4180858506fe2a9c2378cc50f8a091410e868f0d2a192c37085cd091103760f082fb063a0c6c18c87ed0ada1334710821b0c32201c3d4877710520efc5f68563051a160c0f7880f0fa2038412382d50d361a3c60187c509b21c0a05cc0b31596078406e811101d604ec05c86191206200205cc36906320efc3fe8da3017216a40ce816f099a086c293419d84a2240c26a8e1a82df142c3fd87a70fe21fdc3f987cf0a2e158c1bf824709321fe209dc301100202e429f8c170ff504460f08613027503fe08880fe81bb2b2c0f0861301ba04ee0f18e07027603fe07f821b102904ee0f081e3022313843fa40ff88fa00b400c88ea81d70c5c18d856f019e1e341d440dd81ba2b2c0f086190f721e5c1df880f0b0a038c3fd83010f52331414681ed0c5e1f1206ecacb01af240c3a540cf862e0c6c20780d68167078430882fb003200ac09a80b3015e04ec4618aa90e1e033c068877919a2034c13281a50fa60b54075879b05f210dc6aa80dc81d70c5c18d811b028e0fb41d440cf826a078409d8aa90e1e1f6417d88c3015e184418c80ff0f3606740da82d9019e03ac3e38111102209141438e090fa61614071868f0d22170c398869b0cee1abc2fc842102de0bfc11587ac836b06740578135003200ac06c880904ca0fe43e982d50236051a09dc1350032) (ReplayFast.packedGroup 6 0x53c69589951862023a0a7c06d19720782015c02b00da014c011814f037626aa0a7c023138900ae1bc81e100da00ac01183350d8e1b1432a865f17361a140af8195029e124c11388ed127e0bcc047414f8446089c49f814f011f023c4d041958d8e19540f0806d004609ac0118c81032a26520f0c3790d8a197c03680230dd226c20a7c14f07d238d41b083871aba02e663e8c6a816b04fc044406d9b3201b404480871a56001405a80b9066a008c015821b118207844d6813f09ea268c14486cb135d078618a837903d61b1a05cc02b0046050c09c89a30a1226fa05ac023133501b6036897d0056008c19a8089132223dc4d8861f139a34ac4ce88c1139604fc4d18cbd05e60d84249849518d501b619a821b0f32008c0158089028604e44d1899d0a12272a015cd2f1caa26d4011c237005601b4011402b8056395456d406d8936085c0f6402380562be405a802318be0ed41bc86c70d9e365412c8135011a08dc036810700560c5413080b101aa07841d180b883c3057c53f88d9027e318c56e40b5846e01b4083802b00460c5419a826102aa02c406a8259016a0e8c1bc86c7017303245f48d17023e0fc454340b5815e019c0f08d95058d01b60158237066a086c03680b906f21b1432f82590d0a121c5dc814302be0a3c09a80b5185a2c0205cc335043601b40158013046e02e40a1813904820a3e2848a84848324fc02080b512820bfc4f840b9846e098419a821b00da0c7c057824107da0e8c0ad80b8848300ac19a821b1d161d0a036c24100a600ac72a8ae10d9e09640368b6502be058409a801d15be21dc53f42418056008c0f08d9513d20154036c02b0046365449b8013127e08dc0208259028604e456e806d14fd0786570804f13e9064e13081551b1100ae12084c1004613d418a8d2d06f200ac0f0861f00021b1c362858301921a0c35c8ba317d2091c6a281930671090611b82590482066414780228483096416e8023046e02441718335043601c409a8023062a090418084f506e631841d1847d1a8e11146e34301808228944c1888d01020bfe02a82fd814a3ab417942e38046395419a821b027201c4120804112aa2cac5008a9301020154036424189ea0c541bc88b31a5a00ac0f086c70d9a1b142378483098a0014000858301921a0c34686b9048214045f4824706720bf42da83830e310b7611b80230e9a0964147c0af062a0de40dc86c6846f3aa45248259051e008c11b864d05c6051416e82e781222862171c2e3051e0b9c11bc023046e024475483790d8e1b1432a86b9010e000417f41b98caa06e404342ff94de275c48c891718ea0c8c53942378046024412c833504360504038828f05fe008c020831514de275c48c86ed046e29ca17fc3350436050c0a08a6c85cf0b744eb42e39972008a147ce5504b734b401c8a528047008c30f8afa80472bec6528b7704b6008c147412d93b6246c191402397c225f4020833504b204d4754812d18c20e8c1ce850904c212546d38e7701b20f0c0838023043604e449382e6825b380c5f0897d13b6246c191821b0d0e0b8c09640b990a202e442941ed84c236d40f6428f866a096417f828f16ce25f40a1813f0436041c05889e3124e0c8a17fc97d0282051410d8a27130a0c8a147c97d14ee276c48d8143051d0bce1f48c831c690a3e191821a84b72c94147825a85df0d3c72342ed820e02c2175c39d1c6a0fa473942e787461bf46988d60835302041b98049035104b61ef81531ac213f462388cb01560e34680812c841f0e8c10788fe85c702041ec818702a630a45f280ab0e51092604183df03e9091e124824684970f4412542df97c201246d98e891a750aae22382aa85bb0d346884015802a36ba166c4f91cc10446088848e858f0d3c52189a91c8e27a215dc2f916d504960928684856b0dcc15a42b988ca21ea15ac3df01e90a4e32f8292855f1c246dd42ad96d2111c5b842a7888e373c524405780aa015a152c6550d06164a02bc72700ad0a8e2bd83ac853f373450c429b855214020d4c1b505360d5a0cac05309ea324c0ca86e907de06a214ec1110cd10a6e5f084930936232c1994297988e07d214ac56108fe1c62148c45504350a3e6528afa851b041c74d8bd885173a746c142899c0a3732135ccb9135909961f184ff03e908de11b837884b7013c50f4247848e088212bcd8f184509461148d12849713ec1ae4245802a347211dcd8d176607d210dc21b158108e60fe83ea84372ac410d8ace846f07c4363421b9a5a00e410d422b879214da10dc31506f234b412c86c7037300140f54019803206e2107c01911f9082e00c8b9080df006403740bf803202fa0ecc01903b1082600c866a840f006470741ff80322e0a0fec0190b7107e600c8d4c83a700640e941f580320dc20eec01903b900be00c802e83e704fc53d41f18192020468b8ba317d20f2423e85cb1b66101462641ed869a2e620f5c68301922fa408f8d171a2614041f88147844a051a0f1ca2d15ad078668b8d96837708b46a841b580322f841b98081065e0cb424a8413080a23ba0d9c5dd082906962c582ac833f3374221419d8bda27f20cdccf31265064e2d7856108de32220c5c1491c2505be0fa84cf17dd05b62bc8c5682770f3460e413188ce21ea090ca9d14c6283460a8b4a817315a412d80b9072d))))) (q (q (q (ReplayFast.packedGroup 6 0x9c439f83170eba066414f82ad06f6169c36381b9807219540dc8088855b111c4df429f985600cc32a85a7055a1b1c01e829e8607008c69789b883df023c03f81ef088a0a3a16bc75d1a2d0a3e1bd86c70caa34ac0448199051e021a0f7c07f03de07b2147c007037107be0f7844710f507be69789be83b7118c0ac830d005a22246f981c480ff01fc5a740eb828a04fc53482ed1549023e6cd830d08c6080c1a1407f811e01fc0758b4d137608140cc885b03b6077c436887d09062f04544828705ae0c0a0d4c6410c7a15c42f588a281b31cd45c280d881d703ac061c34900b6030c6e58e2b06ca0d0439a8be303ba1062075c08f00fe2cc45a6896904f61a241418b50805b118c2ee802c80ff023c0f6807f03de03ac0d483a306bd03ae3ad804903522f841b98db301d612540eb885b04fa2d34102836e84fb39640308bc9034600bc37e873503ea11d41a241ef80fe0d3c0f740c383be31e203fc08f018601fa075c1df0ce1030e04781ed03de03ac1d18e1504fa28345988ac314c6014c061427d914202041cd83a307420dcc5a6896916622b0c5318d2b0282196c32986d90cda1ae46848a9d07be09f4147829716a10a3e27884a30a1e261a13ec96911320cdc13e8b5081d707bc04780431b6611f456186ef14c62f846d38bcb11020794075886c83df07b40d4c46703de21ea090c3cb0286112c1cc408f82420d1c0f68355011e0dcc1b8828f1856194c32f865b0db21a341a9408f9856194c1a383710352023c1ae41a98cbe06a46458a0e86e330ac32d86d9068e1a4c38d84a116a201846768e9e86ab0d544dd436f81222632147ca41062e219a0d4c4f10eba31da090c1ed06aa0a3c4dd836f16620dcc61586530cda196c378831516a6118c09084f1125233ec2e58e39153904864b28969093631845a881a902410dbe1aa89bb1856194c59881ed110e2d221b4c091141d0a3e1aa81ed15860da44608467051e21ea1b4c9bb0df22cc21b3ce9513750d7e087884907f626ea1aec09114290d561a68d1104f50d4e4b18967141a01445a8412196a60ad4090427b812228320f7c28f158507b657b8b4b04f60d4c5a581ed1caa2cba0f6c353169607b40f7802306aa2db4380895306ba03e607480f886bb02444ff4355968a1c04587435396962dbc19f80230b362cea134c1d3083107b65b781ed03de2db43808b2083db07b40f7826886a3168c6154269867e01fc6af822313822a245b641ed9696008c0f68b3b0692024c1b982690e2107b604881ec869f010c02d8349194634146df41ed8086008c0388a1b12f22cec1a481b508ce07b445e41ef83de2bda19fcb4b1972286a18bc347095a24244a241ef969607bc13dcd2f1381023e256894500ca0cfc473889b011d09c61a3871b1b723964473849b0e7e0e141e0827104f605e4685893283df2dbc0f7831706a2286a01ec03d04020d3a1a8c71d0696085c5b8834f845a1d8423e84eb09423a7c37b86ff0caa198c3d043178e3a0c5a144c091141507be0f78b4a84d308d470c41ef80462cea049c46705110146278822d0ec200f45d787251762024c6f4851103de367402882e504d10d0e2ee8be100920dcc18680f51112118c1ee83db0dfa190463e81cf0ae22f740f4411d8cc6047219dc03b0676021a17fc4f517d2089c3408bf28327041c0c942c78c02233c17f82c70c0620e4466433d88d60bfe30088d11d1e2fdc17f42c78c020b1c17fc2ff11f10c8e11482a5186d0c760b0846910f50c6e1a5892e86332a841e98a9e862f0d2c753417d8bfa37ec0be88608483090418b86150c1a236a18bc2411176182445b4311909e119412041499152052444a42ff8bfa17dc136853f0b410bae051819285c708cc294429d80860a72151cc7305d502de26080b6820b0f64082428f884205320b6c58d02d90a0e1048322850313fc1474059808a016206ec20901b909f60408412846b0ca436f420b850209f411a81a4818f005406382a283c7086c55f41d1802a15f47568cf881d3015404b872701020104138828301d2082c0e88c8e82c700546c4411595ca045457440e1895a018407083450e6a0774274859d0b2e0a141dd855682c3078c17182ff08ae2b1a06fc0df13fe2ae40b08a9081bf037c4f2816313bd0c0602d828b00ca2e4c03d42af919a0abc46741e383c62d0456442ff88a2112456242e388b228b42268ad285bb2204442860311050b1e46888cf0c0e22d2157c60311a10a4e43888810c1622120bac88311021844438406382ea018a147c3e30a7506160c28b6a85171634729428983da21ea135c0451cfa07a401481cd01a235ac66d42658bda118431f424191a2233430588b48477224444f88a8802f005c6ea8c3a80c73914031834083c719f40f1404d809a2d9211bc1810bea11020f6cab3088e23120f5c039055d008602680330042111c35b837719b21b141498ddc804f009c1bb41e1896e025a004c00919610456575811514890406022826102aa04046c341498c1622aa081c041020e2efc0a48c8702ea040a06fc16501bd06ee48a89130aad062e0b9818a832b0604620414f84ca08ea061c039028216ea05fc083014a00ba047c92b0a4d01b60e78045010202ec75681e9017e030c063828a805709e45f78698804734bc1bc81e1005601b401186c70d8a195432f868502be) (ReplayFast.packedGroup 6 0x16c61c82a715e903862238dcd1b9e1b1c08f8a2e81b3036456d8af50796111c6048a4881b3009456d8107007e365406c8131160503666ca83130796111c25780d195f21c7457e40bf82aa0712018cab1135603ec524402d9a5e26aa012c02315cd0086011831b15cd001e5768001804a049c59281ed004a0084093800703e200b4000875b01c2018438b80bf03c2039c07682591a5a04d451f8031005e075406840bf83da0094093800703e200b406c8021000203846af871700c2008c06f807101ca35dc0e68d2d006200cc01c80bf132d03960c180e519ed036655e80d9136d039612e886d0a16054c3ae875b07da1774185888305a221c410e856502521a3c32481dd0dc61c8442d85d50b5613cc1e888850d7a148c378887f0d7e140a070c023043626cc06cc44f06a10006000844f01222792016c1f1000e049c010802501c200b459485dd08c60c3431e85e302b203642ff82d104c209643848a571462047c37b82cc81b3008c2ee84630c6e366c06c8d2f136500b60ac83df02e6395c6b882a9005a26dc27a8023162e30ac5e7865b044635ca016c463111200b47598df30b3a0392070c1f1000e049c010802503da038408989b7152a280c5ca8c2a8227056423185dd061a07040fb863d05f2065a070c0e10122280a070c2b107be05640b8818d0eb6008c23188890bba0c3401681db0c6e07142ce80e50226262c58540d98bba118c186863d02b202042f785eb056e06a4168849303ca0382003c1f103da049c010802504fa063c08c802306f61b1c34180c90caa01041f685a70112001c09a8a3f04c20364143810d09ea091c08f8dc717d22484549856108fe0892143c21b1aea2a2a125cab51aea2a3208cc18f0231089612583cf1a2d046608c837b0d8e1a0c064865507da169c00280071b8e2fa412581370a0215842ea82251b2237f206fce59128d000606f800102d7054c1ef816a84fb07c40118127004a09f41eb8b0a84fb049c0128275812227ea105c041041609a673a830080030dec362865f0d8e19542d38d2b000228ec66a89d0831f113c55a40df831e037c42c4255814a3ab415141f1804a04b658c81279caa04b2084c03b0212049a01ec03d16f505ae0b58c30825b04b45a7416b85e238ec0584131842e1c2a096c04f04f5038e3808b4c804300940718b2501c62d9c010812d01c6399a081c001175d008609680e30206013c0f68a1f138625fc4bd8020820707b4096804f01c6009450f83790d8e1b143598cb714e2189c0818aaa825b2d3c071c02502622c7c0f683cb01c604b2098c131009e04b465c8a18826304b474681ec825b009458c8b49009e28340f68313079613d41138c910016255a08ec11d1761038e6e682d70d8d030e22383cb1b9a169c36380071a2d01fe1a68e2d071e085c24d80231686111c1e58d7b14be041c1308714804b0094061807f018b008c59e408f80b603140658268804b009404780c3069e2de4479837301e9023e0128b5f011e01fc061802503da25f4071887b025a0dec362865f159e270c70f8a1e825b01243ad812d00c235dc7528e99190904b672c804917c21d6c1b984051b6612540eb827c81c7113c567408f804a2d7c0618025011e2de2012c07f0126009403f80c312fa07b45b38447016b373c1bd86c70b360d2401382a5015f1b1432f86c70caa09d4514402786f61b1432f86c70caa016c1a08735032609d4096402580fe07b406181f106f61b1c3698025068e2d9c3ae837509820c7c024849b10fa0cc4245838f0dc20aac38f85ad0ac2174a012c1f100fe030c0f68025015e024c1bd86c50d82009a057c9cb16fe376c5134027804e0c344388199079602d40aa8855015e0984436828704aa1a4435785531ab210ba05acdcf133a276c6ed8a78804f2e044e78ddb145500960f8813100fe07b40f8837b0d8e1954061804905ca0f2c1bd86c50d821b3436c868d0d8e1a0c32a819900c2023414f8345094233ac6af8223047e37a4012842b004e038c16c8d530d5a19dc05a816a804b0b6c0128d58853f0f2c0308081076a1cd4216842b005e057c0e38bcf1752088c14f42e59856272a14fc2e5047e37a46a980258d5a00942f385b3198507c603f80c303da07be2238b66837314f42a541a58046111c59c40db869e024a061c07f004606e406d81ed0186086c2278e170b4e1b1c0008003007219bc5b28ce7034a024c4e9850913c1069610d8e170d8e19bc22785a70006339c01c80070e9a008c0388043010201540f781a51c2e1b1c32a844f0b4e1a0c01c802309ea29f42c9847d18c229820d2c6830caa010c09b81f1044606920f7c96114ba0bf454c40c38186036a0dcc1ed00fe036c0f781990372008c222844712ba257c59c89011d52296a0f7c19903de06e61bd85a70d8e001c0dc41ef8b36111c17381ef0533024451141ef9262023a06dc07f03de008c0f680930532036c235887b089e2b4214cc21b089e169c01980391182266206dc07f03de024c3ad81ed1a5e09c443d827106f61b1c32a8089026a19bc2d380390062000c03880db19ce268c14c829f11c630c214fc2a5133d0a661ef83730bba142420e88e50809036e5f0837300e223a44c98c61074611f424a82990db61bf406d8d21134d09c622789a483df01fc0f78d2f138d07be0f7807f03da0c0c24d8b5f068e)) (q (ReplayFast.packedGroup 6 0x166c032820b026209b42fa801b052502d600480bf01b201dc4be80f9020602d45b3410388a62d9a07cc0d9017e031206ccb4f017f01dc05f80d9127e03e41b98e191c560d2402d8ca318f208d410683410b1a2f8c21a8b9281f303e406c802481f32bb406cc077017e0dcc09285cb01b2016c1a48ca31c320d047218be281b304942e5800900ee02fc02186010c9a125c06c8ccf026a0b7206cc009024a172c07c8077017e010c300864d092e0dcc0ac86a501b2040c0ac860100460b740ba88550e6206dc4378859025e046a092c00900ee02fc02186010c9a125c0928ccf026a052c441412580ee02fc1b981250259046e08d811c825b04b407cc00900ee02fc02186010c9a125c1b980f90b96056435280d9020609ec02a813510e60c140de81b700ea21841068856824b31e40ef8e2a81f3002403b80bf024a180466781350c9a010c24b888301f210341628601199e04d40ac814902b20afc1468eb10e12298a0a5c2c5052504d62c4828302f9040e300841b11f2093415740d98b961804222860f0c26181420d88b7049a236a05fc009017e040c004860100ee220c06c805b069231e461c814a81b302fc01280d88207173c57a40d995da02fe03b80430012180405f81350206172c2e7812701b2166c17340d98012180409a80d90252333c23282c7055e16241414129804604a2081c0090c0201dc081805b069231e461c814b1105040e0048601017e0364081812d804604b20a5c34900b6052c70c8dcb06ca12740e983410bc21cd41c585bd1469052e2ba81170bc104d61a6810c825b0bfc50340bf8012098c00480770c02220c096834d1bfe049402a8ccf08ca0b141678311017e0aec0be412d80ee220c021812501020154723807903be077419883891775049e5e68cc510322f1c6d6412585fe2832086c217093638b42768cc504221c5206cc45301b1040e66782b881f30b1412040d181da32041c7865b1b961bc423e8c9c817f180417082c51a9e090203bc0bf15f602fc56d80bf009e01dc4f780231b2a2b9c0d580d0817f02fc5928e5500ed02fe03b8023017e002404880f90c02251c4fb8ccf05062c3c0be8e3d162902fe027807702060c6c05f41038e02013c09240f9929a03e44fd40ed828a173c64080cf0cb20d6c1904077825a2bb2028c26102c500f61e58d190dd62fa2004c03d15f600f400480ed000e2bfc66789ef004a24fc02d828b00a2040c03b4051999e27bc0288077845e2bf2028c0250a16292456d8e7b01a100f600480ed000e00f4093897d018a2de41a4805b06820ef45fd84a1020a0a2c66781031bde37c40288bdf00ee276c0868a2880ef010c5bb822d0f6e00bc73a80770489049e0038ccf0122288c00380ed001200f40488ccf0212049c5fd84a113ae0434510412780b60a2c66789050205043601c864e8213008c6678a0680a312c410c8b93083100f60768051007a2c945bc810916cd0146004803d11ba2c9201ec0ed000e333c0288023024e2ca401180670e0204d41ac834b007a288a028c009061a001c23080ed199e096c05f8b970cb6194c34686d90cbe04d41a5810d0e3a377c1de83b9096212ac0a5824311be241402889808297080c2f841358e0204960488a1c817f008c0488a068013001c00480bf02ae2bd40768007017e002457f810708c20c340aa81bf030205ec0af8203127e1b2c6678125004627ac0018a80801303b400380bf00122de4667829882630c2418282848013055c0aa8273020e11841868203037e05ec0c08023001204c40928b428263008c083846102aa0c340df818102f6080c0ab8273024a333c094c09114110026083846102aa0c340df818102f6057c10182730d96333c004812580b60d2420c86dd068210e45e940098046281c011811d000704fc6058003001102fe0768007017e2de405f8023020e00fc0928126817f118405f41279caa2c5a092cb290e0204c45ba411d93c2024454d411994c60e4c58c40ed81da2bb207dc30d08c203ea029cccf13da1b2c54183cd00a5040e2308349020601940838b93020a0652029c053020e05540df815f024a000c658411380860d24238871082071c742f6805b08c20d2420c834100ca2f4c1de8306817f0c3405f40ed96a6001c6678a0d01da01345a840fb82ee052c0e040ed81da001c18688650bba2d22076c0070bda1184076871d061a09944328bd30b96176c5e58419169e2d3458c8485067503b63588ccf01da284c59b8aa5027e32d2076c091199e283205fc107017d039e5198a6b14b2275453483cd062a047206dcb5906d22bba06cc0231671024e0118b3e809b08b427c82a502ce1984081403180462c3c58680138e5a293a003c00700022bea003c0d903da001c00080db004a004c558804d1abe1c5c17a809301ca043c018884881cb056c628404d935601344f7401381da039407d801306f61b1c0738655009e018472c87991352290c35a804504aa29fa073c6c70caa1e6461589a9132a163c0b589a281cb03b407d80e701ca27c44d681651a7103ee30d8aae81b7000400380d901f6036c01240fb804a0c6c56d80f39b2a2be2076c44f1561036606c8007000200b2073c04f15b5039656d84470c3503660f6800700022bfc49f80d901ca22241c7864315b5039618685dd01e60564231849103b5036606c80250692) (q (ReplayFast.packedGroup 6 0xc148821b07660dea004c01b0012001200dc02d000a24c400d402d800a0d2402d8341077a2fec0218ca318f211c43b484d31b9603043ad81dc800b001472a8d2f1369001605780231a5e26e405f803b033200dc12c8d9907da00b403f8087000a0de43638683019234ac27a811f01a100de05f8d2f006e26fc6af822300a202fc01d807f1a5e114c06189c7011208ac622403b80a201c4029803b17c2018a068c1370442051c5f440bf80fe0dec36386830caa357c1118136815f00b403f8091017d014602880ae818734bc09f81450721013621f844107c2013205fcd2f131d014e6978052807734bc01d40af9a5e2712026c3e30099023e5d18be90ac2094467581c90a26129a03fcd2f138501f60c78b2080ef088c5e1403b807626fa028c61f005900de01b805080cb0dcc10740639cb201841b9808103f2357c394851f0d3d015e0ac8e3280a709c44e04051855a2722026cc071b41006e29880070c02006a01dc455134900de22389c0804f17140134031984a070a013c5c703e9006e29a831c8027180429780068007004c001864d00130134004800300ca0092004c0270006019403e8009000601945984009804e333c00180650026002410b849b0036036c018852f01f6039c03b8c808063004c00182170936009c66780db069a006c0718030804f013400182170026126c00d834d1c5a0e3c03280270012004c001803700ca013410b849b0036008c028803b1412373c4e9405180a202445b74051809a004c001806500a201fa026c0130006002401b806501b62bb402980e31419006e0aa801a806f0d34021803700aa015a018c9d51426283c0688a16804f008c08a4003801214c400180090a6a004c01b804d004e023c02d834906822fec28b80310e6a018c0c980af15ea038457b40af960a29343968b06811f00240098535009a009c0128002809b0c3401b837302b2177444480f508c603c41b583dd009a015414180bf179101361cd846306e638e407640278006002429a8013006e01342cd834917f6145c0188063011e2dbc0f781eb004d023e17380c3067d018e1a4805b06821cd40218063015d01360018023199a000c026807d818a0244084404d80060134011807d16862d1c52f81ef1b9d01f60018023051201460d2828e809b002429a830d020e055413082ed00a23594141804d0a8e228a028c009002614d40018023020e055413080d5071e064c05380ef00520bac1768043006e047402884610bda08dc650807d06d610f473a8c7d03d10146011805116862d1c09f83fc80a304a409f82588007014400980030b362cc2001caed001214c402880090a6a004c001837301ea23cc029400380a2002429a830d0026010c01b800308c21ac42f680d90063023c01840d9940a2cdc5998a9705fe04fc11385cb01122f0c31d865b040215c4378864502462e8a001cb4b00260144004803701b228340488b5900062a9206cc0431662016c1a4834100c61cd4057c12b0601014e5028091166d0146576805100a601540048535061a03640ac85dd1112118c5e481c51be62772029c0090a6a03ac07c80af15e22a0c00980f115de1184186805281e30dcc078405395e60c5409f83cd00a6291c01c8d190ca6022a057c0090a6203ac0048535002603641b980f1015d03e607580090a6a004c07d82b515e2036429840eb95da002429880eb0842002429a830d002600dc06c837302b2177444480f508c60e6c1b583dd01db10f463e888b05be070405986c31b0903ae004853500260ad42988aed01b3036466780eb12de0a0a075c0d9185e057c02a8bc9044635b4667831506320a0c4ba896d0ce62492071c09101d632d206cc27b169d02be5ae80911421000e0b4800280af02bc03c84db066206e402b40bf8b0e2772032c71d017d018e109834900b60d0439a828b00ca020c03181d31c560d84712408f80b60d240838c0105160d040328461174a0ef460c88af060e0db47158e19011e06fa018c34900b60d041de81051bde00c201dc1a5143500860208e7500e9004e06c803b0026008201dc03b00262b6a01dc01301da038c01d8af309ea2ef2076c01315f1038e6ca8afa81b32bb4009c0d907ae004c071802301be0a0c30f8b1481c7004c58c40d9802609d45924013809e3954009403180b60a2c02082688027004c0188009021614ca05fc31b00a314c4004403180260024018871d021614d2018ca0d09ee2cc200dc10700a1004e00d80d9017e004c01183d71619004e06c83d7017e0364667801b001200c4057802300262c3a018c01b01b202fc66782ef0061036605f89fb017e024459240bf9caa006a05ac3070c750136314862a8037006c0268b1b017e00243008535015e294405a8b1c817f01344fc8b1b00362c742e782fe816b0464076404d8012006c3008535009a02bc3008ccf08ca213c1d581b110f102be02a803f020e379a026c0db169e006c01d85cf11c1006e58c804f0012006c0268b9700ef194c32f865b0db21a341a98b4e809b14bc5a9401b81c62d3a004c0bf15f602fc4be8077001203e42cd834901b2006c6828a1f009a168c6958a70809b016c2268b6f06820ef40268b77086a082a00dc07701f202fc2cd8a1f001202fc03b80f901b225f405a810306f6166c00d804d015d006e3008349021a016c1a083bd0516) (ReplayFast.packedGroup 6 0x1b5a055c15d03ce2292007c003014e02ac0ae81e7001d03a627e836b0a3a0a74077843a814b0034001802d005611b40008257012a00d402a8e5f1cea010c04080a501d2073c74484b51d5607a2074c043001a020404a8001005602941998361000600b42368257006a015472f8e7501a6310c5b985f301d2150c1e18053022a0a740938804822b150c00a8267015903a662180430b3e178440283f308ee3a0a052c49d092a0c9c0a740918c020674003402b80860cb41b1833101a600340008c43006a02540018055005614d405280d501220274435852d078a0aec2f5819102a231f2048c001001a000c01a80d500aa02540168cf71842041c04880d99172022206ac003024a04345d18b8f1bd502960068c4300860cc424a832d06c200040018055010205bc08884cb1ace145c03d809f01de09e413f809d01ee02945ea815f0876111405b80bd8286056a05bcc0b14f500ae02a80bd092a025402180811b1a2dcc0158e7500f618c405b88d7022209fc04e80a717aa17cc63e40d38b360032048c145025d00060488000817b010c26f856d179601ea047cd1b001900de193801918f900d6074800c806308cc37d402d9b5611f4083800d012a02040898ba30de619740318d2b01b5003e452810b0e8e0452006c091006d002e04c817f08c23594018400581a60ffc06a4001806e008c06c8107009e039c000800b001a0024002864d014208a4152868b0dee08f473c8201005a01c2006c37309e2000c22f803b00662fcc2e581591275002e083804f01ce012401180d9010200940058009028637ac32d86570de21a3436c86450cca33fc23e800d00aa08a4128823d038e080401780c71b960d341a480a11cf201c2006c009009e039c0248023007608a4128823d001a071c10081e904a6098401a80da80170094027802309e20664001803b006630ac5f9865b0ba2173c378868d0c8a33fc11482510646358c6f48a8903960b544f94001820e013c073802301b203c40058009001e0094002864d0a62000430085e508a20cf2002c049007630ac32d86570de20b4c3328cff08fa31846d980db000a0e3c0a080bc801f002c00480f1020e013c07380fd0242003c003838f0076310c298400b81b203c4083804f0046000c01d8c2b0cb6194c37886d90c8a1ae41148251059a2a2429b800b084e0ce4047400f8046036407880330796331c043800f173902460838091004505ae0a181f2819f13d4067416993fa00ac06b40ed800603b20b3c15518dd059611c81f48107199466b406f814a020c02382f304c202c424a81cf00de07a20b1c36309fe13f4641833282b706b40444157828204ba0a9ce7d03a1049e020812682a30f9c6de414b8742232a00bc24f002d01b62a4806c829301240da40c78712031a074c27701d1051e0fe85e0826f31245e38670800b00141b34135800a06ea097c0050ca104b60028e94825700144b84129800a2492092c00512e9048e002896c823f001454e411d800a256208dc00512ed04660028964822b00145334113800a25a2086c0051259042e0028b608213001459b4107800a2d3a082c00515dd040e002893c81f700145ac40f9800a25aa07ac00516ad03ce0028b5481e300145a540ed800a26f2075c0051611039e0028b1881c7001453240e1800a245206fc0051479036e0028a6281b300145a840d1800a2a8a064c005158903160028b528187001455240bf800a248a059c005153d02be0028a96814300145a64093800a2d8a046c00512e501fe0028b3480fb00145994071800a2cc2032c00515c9016e002895a807700144dd4037800a2832012c0051691008e0028aec80132b0c002ce55000a00245924005800a00ec18d80370046013c0128a06807700dc380804f004a287201bc0050076002402d861f006e1c74593405b804a019402d80090046037c002805501020234049807114a6168c0028041000600246f5824b04aa2c7a038c05b0012008c06f800500aa000c038807f08b22c7c03e8a53164e2ca40a88c331cbe092c0c4865b1cea1bc40ad82611cd609aa049c0050012016c00187990caa1b1c70b8b2116462c9c1be8009129e252c3cc86530cda196c3788141088a01fc22c8b1f165217b461986d702be2a340508c1d0b6a0f54634829517d1023630f803a804b02440028025063603cc01d405b800a000c02d407f8012306a032c00913f5016e0048ab48077002456d403780460024585401b816614d2004c0050012166c00280090006006c1a780370e9a286201bc0050006006c4f34009800a000c10d874d00462ce402d808100460014001821b00e2257c0048cfd00c6296a004c023000a000c10d8009006e00ec312406382b6019202dc0230036281a029c187033e21d200dc00500a6000c1a7805b00361d345b3405b800a000c00d8ace80a7006c062403b86e606ca00dc08d000a000c00d803b069e014c3a682e680a700ec0028003069e2bd43a6801a80a322bc026403b804632e4573401b800a000c0488ab08013006c004402d86e634147158419092a00b2004c0930046002201bc44f167500b61a48d791c2209bc25d8bfa8013006c59e801b00122b9c002800304361b6c5db81a70645002600d800908fa31841bc86c70caa1a0c2c980050006086c3cc8a448037001408980098046002459c8009000a)))) (q (q (ReplayFast.packedGroup 6 0x30bc04b809b0076012c11180388023012400840278016057400fc00d18260af4629401d8102003200cc1010261005601382b6801700340058000802334f45be400b806e34fc00e800b0022389c01440119a7e0174030817f183230d4021400b999e00dc00a800b00760d8472d8c450d9634fc02e80111aca126c05d8215006600fa008c00b199e00ec1b08e5b188a0d8c69f805d00be0184008801d0a6a0b8c00f8285184a059a005cccf1a7e00440308037002a00640058e5b010207d427e8031188a00ec3658033007e126c0b1403f817e25f407c811b027e00fa018c03b06ae0cb4641801f927e04745d5812a80170f8400c80151a7e018400f8011199e002c49f810301720f841b580308017333c01b803b07c20dac00c80151a7e018400f8011009a002c09180f900fa2eac01880f4809b0f841b586cb017e02bc0948bab00620342005cccf007600cc69f804b010a195c169800b040a307a005c3e106d6006400a8d3f003e0044667800b024a25f4018810a8017333c01d8033010a196c37883e106d6006400a8d3f003e00440058113023200c66368333065e320c018847a8087118469b400b802a34fc0308ccf025631ac046847d193a002c049403f89ea2b3201cc0331856196c32b868d05a608fc608806a806f013c07387e71a7e01740308373180e015a01ac025027e047a018c4b309520d5a014c8c7018a041c01285cf005100b606285cf020d00a65e88be88043019c087401b85ee035a00bc03b001a020400780170002013c10480e700360084089802c804300940cc81570042196436a865b0c8a003c00d838f020e32a400781b9022e15040068055030a013c0738043041203c41f2818700a622b41c2816d04460eb42bd80288037003c1c781130062009406d811f19020f3409d8039003500c6006804f01ce0824040800f10c6036c0788765023d00b60a5837309fa0922014c4f5043e344c15481c7015239d40f44017801a0054014844500760034007838f07460004012814d020e050c6f580fd1bae196c32c80c5023e191436a85ed079a10042e5800d1bae047c02a800f0746000472f8113020e00941d3839f010200fc0ff8017013e03040518c0b1cea057c20c80508053000401d800d00aa020401f81ff001e0e3c02780e707460e7c1d3802d1cbe375c0188261006a03ec0598d750272196c3788645006e00646418ead0d7600a201bc00f0746003402a8081007e07fc1958325184200dc03d80cb04d500de00681050402083403b819a806b003c006804f01ce0e9c02a8081007e07fc1cf838f074600c46238e5f028637ac29c865b0cb20f241e686450daa07d406184030656172c00b80a31cea031a018c12302520f3429c402d8076003c1c7800d009e039c1d18025024203c2015ce5900b500a60ff84f50a062fa423e85cb018e005a010c08b1bd600e4071401b9af6195c0d08082802f3ab40178557038e0a6c140400f801a003c00ac04f01cd003e0078c430141003e0018009001a00040188113002e010c007847d06620d240008c43006a00b400680951cea0054083802b0086003404a80351cea050c198834906660d8c1b08001188600b40018055010203f4044865b0de2191400d8e830052073c0e6828504ba0b0c16782bd0266061c0038467078a14d40a880210c3a1664453402182a617ac31d401b9cea003400180550102008401781e901de15c416582c100a6131c11d8467003500ae001815d1cea050c044865b0ca61bc4322866d0042003402a8081005e07a404f825d19ee02740af8d7d023d00860e381cd08ee0a14263825d054213d45f48ea30441005e0168024802b09840f481cd002d003e016800d012a000c00780c9024603ec5d186f30cba02246ba815700de02ca007c107001e000c0b580d8801f000400780d5001a310c29a802b01a600d401680950086000c02a8081030a338c73a802108ce0f140a8804d002a187430b85eb07e60b240a9401599c605440268e75188600dc00a857105960b0431d404d893a0c9c14b403782a2338c021802f1d5a073414280370c46166462385570566172201bcead0616374a010cd7f0019003e01580d3001a00046218035005a0254021800300aa02040078601000e397c2f680211b1a02445b9852503f639d419985511d5a0334036836100a602b2010c001001e003430080070bda00ac0698c43006a00b4021800306c60dac27e8333093a0134222802100ea375c00680550002397c0168095000601cc02c809f01de029c66f803702be302c0944073801a000c02a80f700e6026404b86ab02be02f40864075801a1804003800300aa01d4039827f1c9a12f40554075801a180400385ed00aa01d431c85cb1c9a000c0f38507020d01d6006800305f601d404f80ef19be014c0af81e7016e06bc659867a80eb0154021808103a601d2010c00d006a310c000800f0c02001c02183630666127402a8e5f012a161c5e58020809b0d8c02a8e5f012a020412b86d701d2013473a852b046203740108bcb0155003e01580d3001a0004621802d00060204236800f000e0584464849d064e2f1c0a3816911f20abc27f8892801f0034001802d005611b40698001188600d404a804300aa020472f82571cea0294277836309fe0ccc09b8da101d2003c01781d9039a005c05588ad0a42) (ReplayFast.packedGroup 5 0x408c8113012e013404a400580820074032801100ba00141b98023008e003c19983a1000e14d42988463056a015c025804301fe00e428a805b0812101c00680b500ce3782006c02b005204a2003c03b000a01441b9800f06660e841cd800b00ca011c001801100ba001c300800100da012c021801b02be00e401880ad012200bc292847909de311c030800d02521c2418a8caa801f00ec02883730652003a01dc373065e077c01d4065803a019451c4067811a0c3c039404d80ce0d5a01dc04d007501961a6803a80a30d2401d4041808200ea008c0510075003e007801080c72a240114061800604d202ac0030259014e5d58022809b014403c4047801603b2022c0371b2500f600180e28067000c06f402d8006036a015c00301c1006601b8344802b10c421b806b0099000e0158071009e039c00180930001000e01580710006017c111802315120282001c003000b005c0044003809e039c000802b001a011c001808b0066055401e805500a630940028325003202c400a4019805600340018047011600b4000803d00a601546128155000a0e7c0198325074e311c005809b013e0064316403d80be000a019c0470006022c000800b0056003403d805f0e6a01540304003800600ec019802b00fe01940848205010e2f04470865b0cae0bec2e5864505a605541308c1f083e0b42016c02d002e019c0228d15005600f4022c02d033200dc04280590056003402780e7008e022c04180e4805b00b401581e300060d5c3ce803d809e03aa016c01d008e022c015800d00c500ae0158009002e019c19a802d009e2304073402d8002008c0158009002e00cc043865b0c8a013c0738bab008a041c08c8113004a028407e849b018a058c009852f011e30fc04e822300ee085412f8d12805700ac001803b00160004011801317560282015c02b00160c54083802501e200b401e4069800601a401d402b866a007400188c0803b013c0734015803a0052006c02b0019006e00e801a813f00740b24063803a018a04ec2e30019026e0c5800c813300740a54097803a235204ac1490019024e38d800c81230074088408d85d20032045c1a300190226660800c810b1c9c0064083803a3032040c01d1d5901ee6dc800c80ef33dc006404f809e003203ace59001901ce657800c80df2f3c006406d9c960032035c01d040d018600e898a80bf357c006405d803a07fa02dc01d1ac1016638b800c80af0264006405584660032029c2310019014602a800c805f0074017404d81360032025c0970019010e5e4800c807f05cc006403982f2003201bc061001900c62a684ff16e500a6006870702be)) (q (ReplayFast.packedGroup 3 0x2c079815f007e1c1c059400d8012003400880470096057c01f802d0e0e047a006c00d0142014c038400d806e002461586530cda00b40508063044601bc044815f027a047a003c005004a041c2e780cf01fa00cc27a8068800b0014003800d009e039c1b9800300420fb400782cf05860af4164884b108a210c42085650b62087432487210baa18043038613109221344238533002a11aa007c007001200b40028007000600840068141107d003602a8008800f0074000800d006e001a006c007009201740068be106e6002c03a800f0e6a0204017809903ae0cca007c0750032011428f86fd00b5003602f8007800a) (q (ReplayFast.packedGroup 1 0x1400081990006005c010805508ce05344234001800e0024005800d0002004c062400d800a002400680f5001e016403e80530022012a007c005007a) (ReplayFast.packedGroup 0 0xa000400b8003033201540108007004e007c01a883e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19283 : (runProg 6 (evenMask 217) (s19283,get4 s19283 0) p19283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h39 h44 h56 h72 h82 h85 h86 h94 h103 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u18 := (R u82 Z883 82)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u94 (R u86 (R u82 Z1132 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1139 82) 86) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s19283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4588 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,Z7133,Z989,Z989⟩,(R Z2354 u38 38),Z3264⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1391 91),(R Z7334 u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2547,Z3517⟩,⟨⟨Z592,Z6134,Z592,Z592⟩,⟨(R Z1628 u30 30),(R Z7673 u88 88),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2758,Z3830⟩,⟨⟨Z760,(R (R Z6646 u44 44) u108 108),Z760,Z760⟩,⟨(R u57 Z2070 57),(R Z7850 u118 118),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z7156 u44 44) u108 108),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,Z2382,Z3299⟩,⟨⟨(R u1 Z411 1),Z5180,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1427 91),(R Z7372 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2594,Z3577⟩,⟨⟨Z634,Z6255,Z634,Z634⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7749 u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2847,Z3879⟩,⟨⟨Z784,(R Z6767 u88 88),Z784,Z784⟩,Z2160,Z3100,Z4250⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4738 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z7196,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,(R Z2433 u103 103),Z3316⟩,⟨⟨Z489,(R (R Z5779 u36 36) u56 56),Z489,Z489⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z7454 u44 44) u108 108),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,Z2647,Z3668⟩,⟨⟨(R u6 Z682 6),(R Z6472 u88 88),(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R Z1813 u103 103),(R (R Z7781 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2932 121),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z6864 u44 44) u108 108),(R Z827 u72 72),(R Z827 u72 72)⟩,(R Z2219 u108 108),(R u121 Z3143 121),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4815 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u82 Z1350 82) 94),Z7263,(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,Z2471,Z3384⟩,⟨⟨(R u27 Z522 27),Z5958,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1570 27),(R Z7648 u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2690,Z3780⟩,⟨⟨Z726,Z6580,Z726,Z726⟩,⟨(R u101 Z1891 101),(R (R Z7812 u104 104) u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2951 57),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u82 Z924 82),Z7059,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u101 Z2313 101),(R Z3205 u118 118),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4612,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1013 u18 18),Z7139,(R Z1013 u18 18),(R Z1013 u18 18)⟩,Z2362,Z3270⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R Z4903 u8 8) u72 72),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1397 27),(R Z7338 u88 88),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2563 u18 18),Z3545⟩,⟨⟨Z603,Z6166,Z603,Z603⟩,⟨(R u94 Z1644 94),(R Z7733 u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3841⟩,⟨⟨Z768,(R Z6690 u118 118),Z768,Z768⟩,(R u121 Z2100 121),(R u121 (R u91 Z3038 91) 121),Z4164⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4696 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1152 21),(R Z7170 u118 118),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2395,Z3304⟩,⟨⟨(R u65 Z443 65),(R Z5187 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,(R (R Z7379 u44 44) u108 108),Z1447,Z1447⟩,Z2621,Z3595⟩,⟨⟨Z656,Z6310,Z656,Z656⟩,⟨Z1752,(R (R Z7753 u44 44) u108 108),Z1752,Z1752⟩,(R Z2856 u103 103),Z3883⟩,⟨⟨Z796,(R Z6819 u88 88),Z796,Z796⟩,(R Z2164 u108 108),Z3105,(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7231 u44 44) u88 88) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2438,Z3339⟩,⟨⟨Z497,(R Z5839 u56 56),Z497,Z497⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z7467 u104 104),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,Z2662,Z3691⟩,⟨⟨Z698,(R Z6538 u104 104),Z698,Z698⟩,⟨Z1848,(R (R (R Z7797 u44 44) u104 104) u108 108),Z1848,Z1848⟩,(R u121 Z2936 121),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6869,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z2276,Z3155,Z4464⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4824 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1377 27),(R (R Z7269 u104 104) u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2485 u104 104),Z3433⟩,⟨⟨(R u91 Z546 91),Z5972,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1584 91),(R Z7654 u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2695,Z3789⟩,⟨⟨Z739,(R (R (R Z6604 u44 44) u104 104) u108 108),Z739,Z739⟩,⟨(R u101 Z1899 101),(R (R Z7821 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2956 57),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u82 Z933 82),(R Z7108 u88 88),(R u82 Z933 82),(R u82 Z933 82)⟩,(R u101 Z2322 101),Z3234,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4640,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R Z7147 u104 104),Z1025,Z1025⟩,Z2371,Z3277⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z5084 u56 56),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1401 27),Z7357,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2570,Z3564⟩,⟨⟨(R Z614 u108 108),Z6198,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1657 u88 88),Z7737,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R Z2829 u39 39) u56 56),Z3861⟩,⟨⟨Z773,(R Z6745 u118 118),Z773,Z773⟩,Z2126,Z3074,Z4204⟩⟩,⟨⟨⟨Z35,(R Z4712 u56 56),Z35,Z35⟩,⟨Z1193,Z7178,Z1193,Z1193⟩,Z2411,Z3308⟩,⟨⟨Z463,(R Z5408 u56 56),Z463,Z463⟩,⟨(R u94 Z1476 94),(R (R (R Z7427 u44 44) u88 88) u108 108),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2630,Z3619⟩,⟨⟨Z669,(R Z6338 u118 118),Z669,Z669⟩,⟨Z1762,(R (R (R Z7769 u44 44) u104 104) u108 108),Z1762,Z1762⟩,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z804,(R (R Z6826 u88 88) u118 118),Z804,Z804⟩,Z2168,(R u57 Z3112 57),Z4380⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4755 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7249 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2445,Z3359⟩,⟨⟨Z506,(R Z5849 u56 56),Z506,Z506⟩,⟨(R u94 Z1549 94),(R (R Z7473 u44 44) u108 108),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2679,Z3713⟩,⟨⟨Z704,(R (R Z6544 u44 44) u108 108),Z704,Z704⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z7801 u44 44) u104 104) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u121 Z2942 121),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u86 (R u82 Z910 82) 86),Z7043,(R u86 (R u82 Z910 82) 86),(R u86 (R u82 Z910 82) 86)⟩,(R u37 Z2290 37),Z3175,(R Z4500 u56 56)⟩⟩,⟨⟨⟨Z181,(R (R (R Z4855 u8 8) u56 56) u72 72),Z181,Z181⟩,⟨(R u91 Z1381 91),(R (R (R Z7275 u44 44) u108 108) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2516 121),Z3446⟩,⟨⟨(R u91 Z555 91),(R Z5998 u104 104),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1591 91),(R (R Z7662 u88 88) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2703 37),Z3816⟩,⟨⟨Z751,(R Z6614 u104 104),Z751,Z751⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z7825 u44 44) u108 108),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u121 Z2976 121),Z4080⟩,⟨⟨(R u27 Z954 27),(R Z7112 u88 88),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2339,Z3247,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4662,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,(R (R Z7152 u44 44) u108 108),Z1035,Z1035⟩,Z2378,Z3293⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5168 u56 56),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1423 91),Z7364,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u82 Z2582 82),Z3570⟩,⟨⟨Z618,(R (R Z6208 u44 44) u108 108),Z618,Z618⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2839,Z3873⟩,⟨⟨Z777,Z6755,Z777,Z777⟩,(R Z2143 u44 44),Z3091,Z4242⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4726,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1199 u88 88),(R Z7185 u118 118),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2427,Z3312⟩,⟨⟨Z478,(R Z5748 u56 56),Z478,Z478⟩,⟨(R u94 (R u86 Z1528 86) 94),Z7448,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,Z2641,Z3642⟩,⟨⟨(R u6 Z673 6),(R Z6458 u88 88),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z7776 u44 44) u108 108),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u57 Z2917 57),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z816,(R (R Z6849 u44 44) u108 108),Z816,Z816⟩,Z2207,(R u121 Z3136 121),(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1330 u30 30),(R Z7257 u104 104),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2455,Z3376⟩,⟨⟨Z510,(R Z5869 u56 56),Z510,Z510⟩,⟨(R u27 Z1559 27),Z7482,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2685,Z3756⟩,⟨⟨(R u94 Z713 94),(R Z6570 u104 104),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7805 u104 104) u118 118),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u57 Z2947 57),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u82 Z918 82),Z7047,(R u82 Z918 82),(R u82 Z918 82)⟩,(R u101 Z2304 101),(R u94 Z3194 94),Z4520⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4869 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1387 91),(R Z7287 u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2532 121),Z3465⟩,⟨⟨Z566,Z6022,Z566,Z566⟩,⟨(R u91 Z1598 91),(R (R (R Z7669 u44 44) u88 88) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3821⟩,⟨⟨Z755,(R (R Z6636 u44 44) u108 108),Z755,Z755⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R Z7831 u44 44) u108 108) u118 118),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,(R u121 Z2980 121),Z4112⟩,⟨⟨(R u91 Z977 91),(R Z7129 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2348,Z3259,(R Z4572 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4592,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z995,Z7136,Z995,Z995⟩,(R Z2355 u38 38),Z3265⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1392 91),(R (R Z7335 u88 88) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2552,Z3519⟩,⟨⟨Z593,(R Z6138 u104 104),Z593,Z593⟩,⟨(R Z1629 u30 30),(R Z7674 u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3833⟩,⟨⟨Z761,Z6660,Z761,Z761⟩,(R u57 Z2076 57),(R u57 (R u27 Z3014 27) 57),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4680 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z7157 u44 44) u108 108),Z1148,Z1148⟩,Z2388,Z3301⟩,⟨⟨(R u65 Z434 65),Z5181,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1428 91),(R Z7373 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2600,Z3589⟩,⟨⟨(R Z639 u5 5),(R Z6262 u104 104),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7750 u44 44) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2850,Z3880⟩,⟨⟨Z787,(R (R Z6772 u44 44) u108 108),Z787,Z787⟩,Z2161,(R Z3101 u108 108),Z4260⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4739 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,(R Z7228 u88 88),Z1254,Z1254⟩,(R Z2434 u103 103),Z3322⟩,⟨⟨Z491,(R (R Z5783 u36 36) u56 56),Z491,Z491⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,Z2649,Z3670⟩,⟨⟨(R u6 Z686 6),(R Z6478 u88 88),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R Z1814 u103 103),(R Z7784 u118 118),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2933 121),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R (R Z6866 u44 44) u108 108) u118 118),(R Z828 u72 72),(R Z828 u72 72)⟩,(R Z2220 u108 108),(R u121 Z3144 121),Z4436⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4819 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,Z2477,Z3390⟩,⟨⟨(R u27 Z531 27),Z5962,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1571 27),(R (R Z7649 u88 88) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2691,Z3784⟩,⟨⟨Z728,(R (R (R Z6601 u44 44) u104 104) u108 108),Z728,Z728⟩,⟨(R u101 Z1892 101),(R Z7814 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2952 57),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u82 Z925 82),(R Z7065 u118 118),(R u82 Z925 82),(R u82 Z925 82)⟩,(R u101 Z2316 101),Z3211,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1014,Z7140,Z1014,Z1014⟩,Z2366,Z3271⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R Z5063 u36 36),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u27 Z1398 27),Z7353,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2564 u18 18),Z3546⟩,⟨⟨Z605,(R Z6186 u88 88),Z605,Z605⟩,⟨(R u94 Z1645 94),(R (R Z7734 u44 44) u108 108),(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2806,Z3854⟩,⟨⟨Z770,(R Z6706 u118 118),Z770,Z770⟩,(R u121 Z2106 121),(R u121 (R u91 Z3040 91) 121),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4700,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,(R Z7171 u118 118),Z1154,Z1154⟩,(R Z2403 u39 39),Z3305⟩,⟨⟨(R u65 Z450 65),(R Z5189 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1461 21),(R (R (R Z7380 u44 44) u108 108) u118 118),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2623,Z3613⟩,⟨⟨Z665,Z6314,Z665,Z665⟩,⟨Z1755,Z7755,Z1755,Z1755⟩,(R Z2857 u103 103),Z3886⟩,⟨⟨(R Z798 u8 8),(R (R (R Z6822 u44 44) u88 88) u108 108),(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z2165 u108 108),(R u57 Z3106 57),Z4304⟩⟩,⟨⟨⟨Z88,(R (R Z4749 u8 8) u72 72),Z88,Z88⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7232 u88 88),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2439,Z3341⟩,⟨⟨Z498,Z5841,Z498,Z498⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z7468 u44 44) u108 108),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,Z2674,Z3692⟩,⟨⟨(R u94 Z700 94),(R (R Z6541 u44 44) u108 108),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1854,(R (R (R Z7798 u44 44) u104 104) u108 108),Z1854,Z1854⟩,(R u121 Z2937 121),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z6871 u118 118),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 Z2278 37),Z3158,Z4468⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4825 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1378 91),(R Z7270 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2486 u104 104) u108 108),Z3437⟩,⟨⟨(R u91 Z548 91),(R Z5982 u88 88),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1585 91),(R Z7655 u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2696,Z3810⟩,⟨⟨Z745,(R Z6606 u104 104),Z745,Z745⟩,⟨(R u101 Z1901 101),(R (R Z7822 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2973 121),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z936,(R Z7109 u88 88),Z936,Z936⟩,Z2325,Z3239,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1029 82),(R (R Z7149 u104 104) u118 118),(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2374,Z3280⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z5085,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1402 27),Z7358,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u82 Z2571 82),Z3566⟩,⟨⟨(R Z615 u108 108),(R Z6202 u104 104),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7738 u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2830 u39 39) u56 56),Z3862⟩,⟨⟨Z774,Z6749,Z774,Z774⟩,Z2135,(R Z3075 u44 44),Z4212⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4716 u56 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1194,(R Z7180 u104 104),Z1194,Z1194⟩,Z2414,Z3309⟩,⟨⟨Z471,(R Z5412 u56 56),Z471,Z471⟩,⟨(R u94 Z1483 94),(R Z7428 u88 88),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2632,Z3633⟩,⟨⟨Z670,Z6346,Z670,Z670⟩,⟨Z1763,(R Z7770 u104 104),Z1763,Z1763⟩,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z809,Z6839,Z809,Z809⟩,(R Z2169 u108 108),(R u57 Z3118 57),Z4400⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4759 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,(R (R Z7250 u44 44) u108 108),Z1307,Z1307⟩,Z2449,Z3372⟩,⟨⟨Z507,(R Z5853 u56 56),Z507,Z507⟩,⟨Z1553,Z7474,Z1553,Z1553⟩,Z2680,Z3743⟩,⟨⟨(R u94 Z707 94),Z6550,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1867 u104 104),(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u121 Z2943 121),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u82 Z913 82),Z7044,(R u82 Z913 82),(R u82 Z913 82)⟩,(R u37 Z2291 37),(R Z3180 u30 30),Z4504⟩⟩,⟨⟨⟨Z187,(R (R Z4858 u8 8) u72 72),Z187,Z187⟩,⟨(R u91 Z1383 91),(R (R Z7276 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2519 121),Z3449⟩,⟨⟨(R u91 Z557 91),(R (R Z6002 u44 44) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1592 91),(R (R (R Z7664 u88 88) u104 104) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2708 37),Z3817⟩,⟨⟨Z752,(R Z6616 u104 104),Z752,Z752⟩,⟨(R u101 Z1936 101),(R (R Z7826 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2977 121),(R Z4084 u36 36)⟩,⟨⟨(R u91 Z967 91),(R Z7113 u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2341,Z3251,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4664,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),(R (R Z7153 u44 44) u108 108),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2379,Z3294⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5172,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1424 91),(R Z7367 u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u82 Z2583 82),Z3572⟩,⟨⟨Z621,(R Z6224 u118 118),Z621,Z621⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7742 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2841,Z3874⟩,⟨⟨Z778,(R (R Z6757 u44 44) u108 108),Z778,Z778⟩,Z2148,Z3093,Z4244⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4728,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1206,Z7192,Z1206,Z1206⟩,(R Z2429 u103 103),Z3313⟩,⟨⟨Z480,(R Z5749 u56 56),Z480,Z480⟩,⟨(R u94 Z1533 94),(R Z7450 u118 118),(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2642,Z3645⟩,⟨⟨(R u6 Z676 6),(R (R Z6462 u88 88) u104 104),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z7777 u44 44) u108 108),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u57 Z2929 57),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z819,(R (R (R Z6856 u44 44) u104 104) u108 108),Z819,Z819⟩,Z2211,(R u121 Z3137 121),Z4412⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1332 u18 18) u30 30),(R (R Z7258 u44 44) u108 108),(R (R Z1332 u18 18) u30 30),(R (R Z1332 u18 18) u30 30)⟩,(R Z2456 u44 44),Z3378⟩,⟨⟨Z511,(R Z5870 u56 56),Z511,Z511⟩,⟨(R u27 Z1560 27),(R (R (R Z7645 u44 44) u88 88) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2686,Z3760⟩,⟨⟨(R u94 Z716 94),(R Z6572 u104 104),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u37 Z1885 37),(R Z7807 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2948 57),(R (R (R Z4034 u8 8) u56 56) u72 72)⟩,⟨⟨(R u86 (R u82 Z920 82) 86),(R Z7050 u118 118),(R u86 (R u82 Z920 82) 86),(R u86 (R u82 Z920 82) 86)⟩,(R u101 Z2307 101),(R u94 Z3197 94),Z4524⟩⟩,⟨⟨⟨Z191,(R (R (R Z4885 u8 8) u56 56) u72 72),Z191,Z191⟩,⟨(R u91 Z1388 91),(R (R Z7300 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2537,Z3470⟩,⟨⟨Z576,Z6110,Z576,Z576⟩,⟨Z1606,(R (R (R (R Z7670 u44 44) u88 88) u108 108) u118 118),Z1606,Z1606⟩,(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨⟨Z757,(R (R (R Z6641 u44 44) u108 108) u118 118),Z757,Z757⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z7832 u44 44) u108 108),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,(R u121 Z2982 121),Z4116⟩,⟨⟨(R u91 Z980 91),(R (R Z7130 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2350 u38 38),Z3260,(R (R Z4576 u36 36) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1008,(R Z7137 u104 104),Z1008,Z1008⟩,Z2356,Z3267⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R Z4900 u8 8) u56 56) u72 72),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1393 91),(R (R (R Z7336 u44 44) u88 88) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2553,Z3524⟩,⟨⟨Z596,(R (R Z6142 u44 44) u108 108),Z596,Z596⟩,⟨(R u94 Z1635 94),(R (R Z7675 u88 88) u118 118),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3835⟩,⟨⟨Z764,(R Z6664 u118 118),Z764,Z764⟩,(R u121 Z2093 121),(R u57 (R u27 Z3015 27) 57),Z4156⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1150 21),Z7159,(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2392,Z3302⟩,⟨⟨(R u65 Z437 65),(R Z5183 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1429 91),(R (R Z7374 u104 104) u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2616,Z3591⟩,⟨⟨(R Z640 u5 5),(R Z6264 u104 104),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1749,(R (R (R Z7751 u44 44) u108 108) u118 118),Z1749,Z1749⟩,(R Z2853 u103 103),Z3881⟩,⟨⟨Z789,(R (R Z6786 u44 44) u108 108),Z789,Z789⟩,Z2162,(R Z3102 u108 108),Z4272⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4740 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7229 u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2435,Z3326⟩,⟨⟨Z492,Z5796,Z492,Z492⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z7462 u104 104),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,Z2651,Z3689⟩,⟨⟨(R u6 Z689 6),Z6534,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R Z1817 u103 103),Z7787,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2934 121),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z6867 u44 44) u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,(R Z2221 u108 108),(R u121 Z3149 121),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1352 94),(R Z7266 u104 104),(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R (R Z2482 u104 104) u108 108),Z3415⟩,⟨⟨(R u91 Z541 91),Z5964,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1572 27),(R (R Z7652 u88 88) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2692,Z3786⟩,⟨⟨Z733,(R (R (R Z6602 u44 44) u104 104) u108 108),Z733,Z733⟩,⟨(R u101 Z1893 101),(R (R Z7818 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2953 57),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u86 (R u82 Z927 82) 86),Z7072,(R u86 (R u82 Z927 82) 86),(R u86 (R u82 Z927 82) 86)⟩,(R u101 Z2317 101),Z3219,(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1018 82),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z2367,Z3274⟩,⟨⟨Z300,Z5082,Z300,Z300⟩,⟨(R u27 Z1399 27),(R (R Z7355 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2565 u18 18),Z3550⟩,⟨⟨Z608,Z6194,Z608,Z608⟩,⟨(R u94 Z1648 94),Z7735,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2824,Z3858⟩,⟨⟨Z771,(R Z6740 u104 104),Z771,Z771⟩,Z2112,(R u121 (R u91 Z3041 91) 121),Z4180⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4704,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,Z7173,Z1158,Z1158⟩,(R Z2404 u39 39),Z3306⟩,⟨⟨Z455,(R (R Z5378 u36 36) u56 56),Z455,Z455⟩,⟨(R u21 Z1467 21),Z7384,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2626,Z3614⟩,⟨⟨Z666,(R Z6320 u104 104),Z666,Z666⟩,⟨Z1760,Z7759,Z1760,Z1760⟩,(R Z2858 u103 103),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),(R Z6823 u88 88),(R Z799 u8 8),(R Z799 u8 8)⟩,(R Z2166 u108 108),(R u57 Z3110 57),Z4308⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4750 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7235 u88 88) u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2443,Z3352⟩,⟨⟨Z499,(R Z5847 u56 56),Z499,Z499⟩,⟨(R u94 Z1545 94),(R (R Z7469 u44 44) u108 108),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2675,Z3694⟩,⟨⟨Z701,(R (R Z6542 u44 44) u108 108),Z701,Z701⟩,⟨Z1860,(R (R (R Z7799 u44 44) u104 104) u108 108),Z1860,Z1860⟩,(R u121 Z2939 121),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z6881 u118 118),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u37 Z2285 37),Z3160,Z4472⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4834 u8 8) u56 56) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1379 91),(R (R Z7272 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2487 u104 104) u108 108),Z3441⟩,⟨⟨(R u91 Z550 91),(R Z5984 u88 88),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1586 91),(R (R (R (R Z7660 u44 44) u88 88) u104 104) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2699,Z3811⟩,⟨⟨Z747,(R Z6608 u104 104),Z747,Z747⟩,⟨(R u101 Z1902 101),(R (R Z7823 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2974 121),Z4052⟩,⟨⟨(R u27 Z941 27),(R (R Z7110 u88 88) u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2329,Z3245,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1030 82),(R Z7150 u104 104),(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z2376,Z3283⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z5144 u56 56),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u27 Z1403 27),Z7361,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u82 Z2577 82),Z3568⟩,⟨⟨(R Z616 u108 108),(R Z6204 u104 104),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7739,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2836,Z3866⟩,⟨⟨Z775,(R Z6752 u88 88),Z775,Z775⟩,(R Z2138 u44 44),(R Z3076 u44 44),Z4220⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4720 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z7181 u44 44) u108 108),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2415,Z3310⟩,⟨⟨Z472,(R Z5734 u56 56),Z472,Z472⟩,⟨Z1489,(R (R Z7446 u44 44) u108 108),Z1489,Z1489⟩,Z2633,Z3635⟩,⟨⟨Z671,(R Z6454 u88 88),Z671,Z671⟩,⟨Z1765,(R Z7772 u104 104),Z1765,Z1765⟩,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z810,(R (R Z6841 u44 44) u108 108),Z810,Z810⟩,Z2170,(R u57 Z3124 57),Z4404⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1328 u18 18) u30 30),Z7251,(R (R Z1328 u18 18) u30 30),(R (R Z1328 u18 18) u30 30)⟩,Z2450,Z3373⟩,⟨⟨Z508,(R Z5857 u56 56),Z508,Z508⟩,⟨(R u27 Z1554 27),Z7475,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2681,Z3746⟩,⟨⟨(R u94 Z709 94),Z6556,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1868 u108 108),(R Z7803 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u121 Z2944 121),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u86 (R u82 Z914 82) 86),(R Z7045 u104 104),(R u86 (R u82 Z914 82) 86),(R u86 (R u82 Z914 82) 86)⟩,(R u37 Z2294 37),(R Z3181 u30 30),Z4508⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1384 91),Z7279,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2525 121),Z3456⟩,⟨⟨Z560,Z6014,Z560,Z560⟩,⟨(R u91 Z1596 91),(R (R (R Z7667 u44 44) u88 88) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3818⟩,⟨⟨Z753,(R (R Z6620 u104 104) u118 118),Z753,Z753⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R Z7829 u44 44) u108 108),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,(R u121 Z2978 121),Z4088⟩,⟨⟨(R u91 Z971 91),(R Z7114 u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2342,Z3257,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z7154 u44 44) u108 108),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,Z2380,Z3295⟩,⟨⟨(R Z352 u103 103),Z5178,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1425 91),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u82 Z2587 82),Z3574⟩,⟨⟨Z622,(R Z6246 u88 88),Z622,Z622⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7745 u104 104) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2843,Z3875⟩,⟨⟨Z780,(R Z6761 u118 118),Z780,Z780⟩,Z2150,Z3096,Z4246⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z7194 u104 104),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,(R Z2430 u103 103),Z3314⟩,⟨⟨Z481,(R (R Z5770 u36 36) u56 56),Z481,Z481⟩,⟨(R u94 (R u86 Z1534 86) 94),Z7452,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,Z2644,Z3661⟩,⟨⟨Z678,(R (R Z6464 u88 88) u104 104),Z678,Z678⟩,⟨Z1799,(R (R (R Z7779 u44 44) u108 108) u118 118),Z1799,Z1799⟩,(R u121 Z2930 121),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z822,(R Z6858 u104 104),Z822,Z822⟩,Z2214,(R u121 Z3138 121),Z4416⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4813 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 (R u82 Z1344 82) 94),Z7259,(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,Z2464,Z3380⟩,⟨⟨Z512,(R Z5871 u56 56),Z512,Z512⟩,⟨(R u27 Z1565 27),(R Z7646 u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2687,Z3763⟩,⟨⟨(R Z719 u70 70),(R (R Z6574 u44 44) u108 108),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z7809 u104 104) u118 118),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R u57 Z2949 57),(R (R (R Z4035 u8 8) u56 56) u72 72)⟩,⟨⟨(R u86 (R u82 Z921 82) 86),(R Z7056 u88 88),(R u86 (R u82 Z921 82) 86),(R u86 (R u82 Z921 82) 86)⟩,(R u101 Z2310 101),(R u94 Z3200 94),Z4526⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4890 u8 8) u56 56) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1389 91),Z7301,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2541,Z3472⟩,⟨⟨Z579,(R Z6122 u88 88),Z579,Z579⟩,⟨Z1626,(R (R (R Z7671 u44 44) u88 88) u108 108),Z1626,Z1626⟩,(R u101 Z2738 101),Z3824⟩,⟨⟨Z758,(R (R (R Z6642 u44 44) u108 108) u118 118),Z758,Z758⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7836,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2998,Z4124⟩,⟨⟨(R u91 Z982 91),Z7131,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2351 u38 38),Z3262,(R Z4580 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4608 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1011 u18 18),(R (R Z7138 u44 44) u108 108),(R Z1011 u18 18),(R Z1011 u18 18)⟩,Z2361,Z3268⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R Z4902 u8 8) u72 72),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1395 27),(R Z7337 u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2558,Z3525⟩,⟨⟨Z602,Z6154,Z602,Z602⟩,⟨Z1642,(R (R Z7679 u88 88) u118 118),Z1642,Z1642⟩,(R (R Z2778 u22 22) u38 38),Z3837⟩,⟨⟨Z765,Z6670,Z765,Z765⟩,(R u121 Z2096 121),(R u121 (R u91 Z3029 91) 121),Z4160⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1151 21),(R Z7160 u118 118),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2394,Z3303⟩,⟨⟨(R u65 Z441 65),Z5184,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1430 91),(R (R Z7377 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2618,Z3593⟩,⟨⟨(R Z643 u5 5),(R Z6284 u118 118),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1750,(R (R Z7752 u44 44) u108 108),Z1750,Z1750⟩,(R Z2855 u103 103),Z3882⟩,⟨⟨Z793,Z6791,Z793,Z793⟩,Z2163,(R Z3103 u108 108),(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4744 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7230 u88 88) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2437,Z3337⟩,⟨⟨Z495,Z5805,Z495,Z495⟩,⟨(R u94 Z1542 94),(R Z7463 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2656,Z3690⟩,⟨⟨(R Z694 u30 30),Z6536,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1847,(R Z7788 u118 118),Z1847,Z1847⟩,(R u121 Z2935 121),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z830,(R (R Z6868 u44 44) u108 108),Z830,Z830⟩,Z2222,(R u121 Z3150 121),Z4460⟩⟩,⟨⟨⟨Z141,(R (R Z4823 u8 8) u72 72),Z141,Z141⟩,⟨(R u82 Z1353 82),(R Z7268 u104 104),(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R (R Z2483 u104 104) u108 108),Z3432⟩,⟨⟨(R u91 Z544 91),Z5970,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1580 91),(R (R (R Z7653 u44 44) u88 88) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2693,Z3787⟩,⟨⟨Z737,(R (R (R Z6603 u44 44) u104 104) u108 108),Z737,Z737⟩,⟨(R u101 Z1898 101),(R (R (R Z7820 u44 44) u108 108) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2955 57),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u82 Z929 82),(R (R Z7075 u44 44) u108 108),(R u82 Z929 82),(R u82 Z929 82)⟩,(R u101 Z2320 101),Z3233,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4636 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1019 82),(R Z7146 u104 104),(R u82 Z1019 82),(R u82 Z1019 82)⟩,Z2368,Z3276⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z5083,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1400 27),Z7356,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2567 u18 18),Z3563⟩,⟨⟨(R Z613 u108 108),Z6196,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1651,Z7736,Z1651,Z1651⟩,(R (R Z2827 u39 39) u56 56),Z3859⟩,⟨⟨Z772,(R (R Z6741 u44 44) u108 108),Z772,Z772⟩,Z2117,(R Z3073 u44 44),Z4184⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1164 21),(R Z7176 u88 88),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R Z2406 u39 39),Z3307⟩,⟨⟨Z459,(R Z5404 u56 56),Z459,Z459⟩,⟨(R Z1470 u30 30),(R Z7424 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2627,Z3615⟩,⟨⟨Z668,Z6334,Z668,Z668⟩,⟨Z1761,(R Z7760 u118 118),Z1761,Z1761⟩,Z2890,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),(R Z6824 u88 88),(R Z801 u8 8),(R Z801 u8 8)⟩,(R Z2167 u108 108),(R u57 Z3111 57),Z4372⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4754 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7248,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2444,Z3353⟩,⟨⟨Z501,(R Z5848 u56 56),Z501,Z501⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R (R Z7471 u44 44) u108 108) u118 118),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2677,Z3696⟩,⟨⟨(R u94 Z703 94),(R (R Z6543 u44 44) u108 108),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R (R Z7800 u44 44) u104 104) u108 108) u118 118),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u121 Z2940 121),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z6882 u118 118),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u37 Z2287 37),Z3172,(R Z4476 u36 36)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4845 u8 8) u56 56) u72 72),Z175,Z175⟩,⟨(R u91 Z1380 91),(R (R Z7274 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u57 Z2490 57),Z3443⟩,⟨⟨(R u91 Z554 91),Z5990,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1590 91),(R (R Z7661 u88 88) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2700,Z3813⟩,⟨⟨Z749,(R Z6612 u104 104),Z749,Z749⟩,⟨(R u101 Z1903 101),(R (R (R Z7824 u44 44) u108 108) u118 118),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2975 121),Z4072⟩,⟨⟨(R u27 Z945 27),(R (R (R Z7111 u44 44) u88 88) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2332,Z3246,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4660 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1031 82),(R Z7151 u104 104),(R u82 Z1031 82),(R u82 Z1031 82)⟩,Z2377,Z3292⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5159,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1404 27),(R Z7362 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2581,Z3569⟩,⟨⟨(R Z617 u108 108),(R (R Z6206 u44 44) u108 108),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7740,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2837,Z3868⟩,⟨⟨Z776,Z6754,Z776,Z776⟩,(R Z2139 u44 44),Z3089,(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z7182,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2418,Z3311⟩,⟨⟨Z475,(R Z5747 u56 56),Z475,Z475⟩,⟨(R Z1499 u85 85),Z7447,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2639,Z3641⟩,⟨⟨Z672,(R Z6456 u88 88),Z672,Z672⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z7773 u104 104) u118 118),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,(R u57 Z2916 57),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z813,Z6847,Z813,Z813⟩,Z2181,(R u121 Z3132 121),(R Z4406 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4770 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1329 u18 18) u30 30),Z7255,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,Z2451,Z3375⟩,⟨⟨Z509,(R Z5863 u56 56),Z509,Z509⟩,⟨(R u27 Z1558 27),Z7478,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2684,Z3750⟩,⟨⟨Z710,Z6562,Z710,Z710⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7804 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u121 Z2945 121),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u86 (R u82 Z916 82) 86),(R (R Z7046 u44 44) u108 108),(R u86 (R u82 Z916 82) 86),(R u86 (R u82 Z916 82) 86)⟩,(R u37 Z2296 37),(R u94 Z3188 94),(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1385 91),(R Z7280 u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2529 121),Z3460⟩,⟨⟨Z565,(R Z6020 u118 118),Z565,Z565⟩,⟨(R u91 Z1597 91),(R (R (R Z7668 u44 44) u88 88) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 Z2714 37),Z3820⟩,⟨⟨Z754,(R Z6626 u104 104),Z754,Z754⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R Z7830 u44 44) u108 108) u118 118),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R u121 Z2979 121),(R Z4108 u56 56)⟩,⟨⟨(R u91 Z973 91),Z7128,(R u91 Z973 91),(R u91 Z973 91)⟩,Z2345,Z3258,(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R (R Z7155 u44 44) u108 108) u118 118),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,Z2381,Z3298⟩,⟨⟨Z406,(R Z5179 u56 56),Z406,Z406⟩,⟨(R u91 Z1426 91),(R Z7371 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2588 u118 118),Z3575⟩,⟨⟨Z628,Z6254,Z628,Z628⟩,⟨Z1712,(R (R Z7748 u44 44) u108 108),Z1712,Z1712⟩,Z2845,Z3877⟩,⟨⟨Z783,Z6762,Z783,Z783⟩,Z2152,(R Z3099 u108 108),Z4248⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4733 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z7195 u44 44) u108 108),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,(R Z2432 u103 103),Z3315⟩,⟨⟨Z488,(R (R Z5775 u36 36) u56 56),Z488,Z488⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z7453 u104 104),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,Z2646,Z3663⟩,⟨⟨(R u6 Z680 6),(R (R (R Z6466 u44 44) u88 88) u108 108),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R Z1812 u103 103),(R (R Z7780 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u121 Z2931 121),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z826,(R (R Z6863 u44 44) u108 108),Z826,Z826⟩,(R Z2217 u108 108),(R u121 Z3142 121),Z4428⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4814 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1347 82),(R Z7262 u118 118),(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2465,Z3382⟩,⟨⟨(R u27 Z518 27),(R (R Z5927 u44 44) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1566 27),(R Z7647 u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2688,Z3776⟩,⟨⟨Z724,(R (R Z6576 u44 44) u108 108),Z724,Z724⟩,⟨(R u101 Z1890 101),(R Z7811 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2950 57),(R (R (R Z4036 u8 8) u56 56) u72 72)⟩,⟨⟨(R u86 (R u82 Z922 82) 86),Z7058,(R u86 (R u82 Z922 82) 86),(R u86 (R u82 Z922 82) 86)⟩,(R u101 Z2311 101),(R u94 Z3203 94),Z4528⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1390 91),(R Z7333 u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2542,Z3512⟩,⟨⟨(R Z588 u44 44),Z6130,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1627 u30 30),(R (R (R Z7672 u44 44) u88 88) u108 108),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u101 Z2740 101),Z3825⟩,⟨⟨Z759,(R (R (R Z6643 u44 44) u108 108) u118 118),Z759,Z759⟩,⟨(R u57 Z2067 57),(R Z7837 u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3003 27) 57),Z4140⟩,⟨⟨Z985,Z7132,Z985,Z985⟩,(R Z2353 u38 38),Z3263,(R Z4584 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19283 ok19283)
