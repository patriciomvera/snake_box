import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s38139 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3293443) (lf 122055320911886) (lf 155655)) (node (lf 1368103) (lf 1116999921246863400) (lf 1368103) (lf 1368103)) (node (lf 116561655931074) (lf 9150449838557864919070) (lf 116561655931074) (lf 116561655931074)) (node (lf 66528037642343) (lf 16577822828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171595) (lf 3440955) (lf 127553281785876) (lf 1171595)) (node (lf 7449600047) (lf 1144021520219095098) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1144016568390123578) (lf 16040845519) (lf 16040845519)) (node (lf 140203773255855) (lf 7305757404690416893960) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893331) (lf 3408231) (lf 7674728330355460833316) (lf 10268893331)) (node (lf 2023591) (lf 126456924340326) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 84671791554586) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 882790198755754010) (lf 2023655) (lf 2023655))) (node (node (lf 2080595983) (lf 1134990677303123992) (lf 8560280149878373056580) (lf 2080595983)) (node (lf 103916399665325) (lf 9297915703657241051164) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 806234503185203220) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 1153049057351958632) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204363) (lf 3326223) (lf 9445777878926756741134) (lf 1204363)) (node (lf 10920940896786378440740) (lf 94567329038380) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 114912455614661) (lf 1035920280117870632) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129196200) (lf 891789701160681480) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1171597) (lf 3162439) (lf 7231862351899992031258) (lf 1171597)) (node (lf 12953428137) (lf 1144019867797536832) (lf 12953428137) (lf 12953428137)) (node (lf 5839151123) (lf 126457259802724) (lf 5839151123) (lf 5839151123)) (node (lf 70926084153425) (lf 8781541966586139164680) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 84122774184073) (lf 3457393) (lf 130852890460196) (lf 84122774184073)) (node (lf 12416622745) (lf 6198808653873847435288) (lf 12416622745) (lf 12416622745)) (node (lf 53332555817045) (lf 1466508) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 1044925282899525668) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592719) (lf 963877533110681628) (lf 8707854103567829532742) (lf 122608365592719)) (node (lf 7084401006900703232156) (lf 7084360458003596869660) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123709958095056) (lf 846775146571595802) (lf 123709958095056) (lf 123709958095056)) (node (lf 140203773386943) (lf 6051225688587089690638) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13221798021) (lf 3211553) (lf 7231862348601457147924) (lf 13221798021)) (node (lf 15637749897) (lf 1035935128356700206) (lf 15637749897) (lf 15637749897)) (node (lf 876623) (lf 837764096207568940) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 8559928836122088685576) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3342673) (lf 8191237158922709663770) (lf 14161191059)) (node (lf 33538661720085) (lf 116561319690324) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509764628) (lf 9372063005305799114848) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056439) (lf 8781641045777941495816) (lf 2056439) (lf 2056439))) (node (node (lf 6862900449933387776138) (lf 3187075) (lf 9445615774628938547260) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 9297933715856727310360) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218653) (lf 666610813599121422) (lf 139103322218653) (lf 139103322218653)) (node (lf 9372081034554964132026) (lf 999906878811783236) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6510092313) (lf 878296495940796446) (lf 8707908152260916215888) (lf 6510092313)) (node (lf 12953575599) (lf 9150449837458353291292) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 12013830180) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023611969) (lf 8560027918612425900046) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 7305658333200028598407) (lf 3457325) (lf 8191237155624174780436) (lf 7305658333200028598407)) (node (lf 1351139265865949220) (lf 864793392365174842) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 5436465223) (lf 900825490670485556) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7305604282303086018568) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3195229) (lf 8560280126788628873242) (lf 117110136283283)) (node (lf 466983) (lf 123152819290179) (lf 466983) (lf 466983)) (node (lf 12618104422856248672278) (lf 1112479277041090568) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 990869992743075854) (lf 8389566517) (lf 8389566517))) (node (node (lf 86322065875085) (lf 878287699444989976) (lf 8707755023276515573828) (lf 86322065875085)) (node (lf 35738221977629) (lf 1035911484695953432) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 9529876494) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768189) (lf 14899314782) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 29140078370853) (lf 1134993976845107230) (lf 140753461313646) (lf 29140078370853)) (node (lf 17248559295) (lf 85769423978524) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777123) (lf 1112519962998456388) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969569) (lf 8191237152325639897102) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 140747018862606) (lf 548883)) (node (lf 6912598055) (lf 810742500255236140) (lf 6912598055) (lf 6912598055)) (node (lf 116561454579844) (lf 900814494748737576) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454227497) (lf 1044956066809086003) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95118293049477) (lf 3375425) (lf 8191345242015231868948) (lf 95118293049477)) (node (lf 16040452263) (lf 1008911878976176192) (lf 16040452263) (lf 16040452263)) (node (lf 1513271053890756686) (lf 1008911877164236864) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1144045712696787118) (lf 8707709954294892953608) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10671546515) (lf 3539303) (lf 8707745998485074772004) (lf 10671546515)) (node (lf 4362543157) (lf 136348770959472) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608357357961242) (lf 135800693030948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 990876589812842522) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6375596047) (lf 878294296783290396) (lf 8560289157077627813956) (lf 6375596047)) (node (lf 139100906021037) (lf 7084324429206577840156) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329681) (lf 9932529684) (lf 70925010329681) (lf 70925010329681)) (node (lf 2089087) (lf 6051198666989325418510) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3277077) (lf 6051225691885624573972) (lf 1597587)) (node (lf 10920940896786378424328) (lf 1135001673426501676) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595147913) (lf 9150620980841263448104) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255283307) (lf 1044912088491556872) (lf 8255283307) (lf 8255283307))) (node (node (lf 1155209) (lf 3342663) (lf 8117306067439661121562) (lf 1155209)) (node (lf 105564794618024) (lf 123158725681248) (lf 105564794618024) (lf 105564794618024)) (node (lf 14430134419) (lf 1117019164847833190) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 8191291192222633558024) (lf 974965) (lf 974965))) (node (node (lf 101165338640532) (lf 3424627) (lf 8781641061171104284708) (lf 101165338640532)) (node (lf 12416524441) (lf 6862891440528599253016) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 120955675271260) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523833435) (lf 882808890453426236) (lf 8523833435) (lf 8523833435))) (node (node (lf 999903581552459918) (lf 85771235917852) (lf 8781695123058330501190) (lf 999903581552459918)) (node (lf 9298023808193998979228) (lf 9150395794262824747036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589652176) (lf 10335739930) (lf 140752589652176) (lf 140752589652176)) (node (lf 9445881518900173848766) (lf 84671925010446) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 8707601874500905631764) (lf 2617319431)) (node (lf 7181033517) (lf 1135014320159031342) (lf 7181033517) (lf 7181033517)) (node (lf 1486246157188972610) (lf 1117002670294368300) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68727060930605) (lf 6051198663690790535176) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 3490133) (lf 9445615755937240875034) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 1008923977362178134) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206597) (lf 1117019159479058534) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 8781650052977196253192) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 3539325) (lf 120958896275516) (lf 8043618172539877081226)) (node (lf 1548349) (lf 9371756720948718764056) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 806229005224329230) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889492573) (lf 1153029266142658628) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1297089473536049176) (lf 878304192522305566) (lf 129757136912476) (lf 1297089473536049176)) (node (lf 12819325087) (lf 109961632579612) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 1071946879254511652) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889525345) (lf 7231970431693979353102) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 145137145552902) (lf 3424565) (lf 9445615752638705991700) (lf 145137145552902)) (node (lf 12684992653) (lf 963877535123947578) (lf 12684992653) (lf 12684992653)) (node (lf 6375989319) (lf 9371810779537410097204) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 8559982879317617229832) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136316053) (lf 3162463) (lf 8707863086577828479002) (lf 117110136316053)) (node (lf 1515699) (lf 1135030264486920288) (lf 1515699) (lf 1515699)) (node (lf 122609976533143) (lf 891811141637423112) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 693635715870965780) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572230797) (lf 878300893584719896) (lf 8117504248913009967172) (lf 121506572230797)) (node (lf 68723839311901) (lf 7895918118056491204636) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 990869989521514510) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719085) (lf 17181016192) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773132750418941878306) (lf 878296496611885096) (lf 8707908158857985982556) (lf 10773132750418941878306)) (node (lf 1153027620231151800) (lf 1134992876326748188) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608413863) (lf 16577593424) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751809) (lf 9445615749340171108366) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 8781641049076476379150) (lf 1138821)) (node (lf 11745419399) (lf 864785695783780396) (lf 11745419399) (lf 11745419399)) (node (lf 12027736546106338197510) (lf 109962437885992) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 1062977063395098728) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1216014782356905990) (lf 3522881) (lf 8707863083279293595668) (lf 1216014782356905990)) (node (lf 131403384938639) (lf 1035935129564659776) (lf 131403384938639) (lf 131403384938639)) (node (lf 184725470445649) (lf 1116998268758130752) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202605) (lf 8117450172732132589576) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7895918115861830975622) (lf 3244397) (lf 114360215797796) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 139647305891952) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 107764153155652) (lf 14832853147) (lf 14832853147)) (node (lf 141303956283625) (lf 1071941383105658906) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52231030431759) (lf 878300893853155356) (lf 8781695121958818873412) (lf 52231030431759)) (node (lf 139101174472885) (lf 774704904525938716) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321745) (lf 990873288056397844) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711704186634747966) (lf 7674512145478718750734) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 84672327663636) (lf 10000343173)) (node (lf 15637749927) (lf 878300895061114926) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035209) (lf 900818893063749676) (lf 128107132035209) (lf 128107132035209)) (node (lf 909419) (lf 5460875831733246869512) (lf 909419) (lf 909419))) (node (node (lf 114358739894408) (lf 3260747) (lf 9445471640749164757018) (lf 114358739894408)) (node (lf 417811) (lf 13423370352) (lf 417811) (lf 417811)) (node (lf 46734814781461) (lf 1135023662652227668) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 122054918258696) (lf 811091) (lf 811091))) (node (node (lf 32437673631771) (lf 3252619) (lf 8781713118765142343716) (lf 32437673631771)) (node (lf 4228358203) (lf 702645112269930520) (lf 4228358203) (lf 4228358203)) (node (lf 12839366271999406669852) (lf 127555362455656) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599019) (lf 999902480765272124) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362330141) (lf 1116978478823964700) (lf 122059750096976) (lf 4362330141)) (node (lf 8523358271) (lf 8264979100320919928860) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 1062947928685772826) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841393) (lf 8707556835206096961550) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764852231) (lf 3424553) (lf 103364025614356) (lf 4764852231)) (node (lf 1342130966965370924) (lf 954870335466537012) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695883) (lf 9150593961442522431532) (lf 1695883) (lf 1695883)) (node (lf 13429788193594314407980) (lf 8191020976244990836744) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 46731190542357) (lf 3424599) (lf 114359544709146) (lf 46731190542357)) (node (lf 103915996881045) (lf 1117010368419266646) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 9372081032898448162936) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 9445777875628221857800) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241361947) (lf 3441023) (lf 130854501072956) (lf 6241361947)) (node (lf 68723839311931) (lf 7822284261949826400280) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701911) (lf 1112479277443743758) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 1044943974597197894) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 319523) (lf 954870333990141982) (lf 129757271130206) (lf 319523)) (node (lf 17114325151) (lf 963856089681149980) (lf 17114325151) (lf 17114325151)) (node (lf 107598678058756990325784612) (lf 990895284127760444) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926621089857) (lf 8560136005003482988558) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10268778631) (lf 3359031) (lf 9445624759837960749076) (lf 10268778631)) (node (lf 130304812884133) (lf 107214866776122) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 1116991671688364084) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 6936714436824497684488) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957885309074) (lf 3342687) (lf 8781695098869074690074) (lf 7822230220957885309074)) (node (lf 2023609) (lf 9329049700) (lf 2023609) (lf 2023609)) (node (lf 1108007568553853078) (lf 990890333439754248) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 990873291277959188) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719730837) (lf 954870333587488792) (lf 8781587035567761784900) (lf 121508719730837)) (node (lf 68723570745373) (lf 9371657643955939688476) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612375) (lf 999877188910473230) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224653501) (lf 1071977666989375580) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413531813) (lf 878307491728326696) (lf 9445795936206219739228) (lf 99517413531813)) (node (lf 1614019) (lf 9372080982320913285148) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266394278) (lf 14764925020) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564759124410560) (lf 8707754993589701623822) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 8781650056275731136526) (lf 1138823)) (node (lf 22542605918217) (lf 1008913530458210348) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093634) (lf 8265096200508301541416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835670185) (lf 693631317556019208) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11745353871) (lf 3227973) (lf 8781695095570539806740) (lf 11745353871)) (node (lf 12953444525) (lf 1116998270033264704) (lf 12953444525) (lf 12953444525)) (node (lf 1728595) (lf 9372062987713613070400) (lf 1728595) (lf 1728595)) (node (lf 70926084202577) (lf 8781532959386884407304) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 3825410069) (lf 3285391) (lf 120957285662756) (lf 3825410069)) (node (lf 8120639529) (lf 1144050654123114616) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 135802974732358) (lf 14698569883) (lf 14698569883)) (node (lf 9445854497302812360888) (lf 936838891842437156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014032031887) (lf 878307490923020316) (lf 114362497499206) (lf 105014032031887)) (node (lf 103915996946589) (lf 900815593455075356) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025212113) (lf 1112518860265586708) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358887647) (lf 8559955861018387841038) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074117765) (lf 3293467) (lf 8707556838504631844884) (lf 11074117765)) (node (lf 101716168319113) (lf 109964250431534) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044945627757707400) (lf 9150395803058917769260) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846266603) (lf 7231763262812585050120) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812127763) (lf 3211601) (lf 8707709964190497603610) (lf 1812127763)) (node (lf 1466515) (lf 963886881576763476) (lf 1466515) (lf 1466515)) (node (lf 64327135043605) (lf 1117015860944175200) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056437) (lf 140746616209416) (lf 2056437) (lf 2056437))) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 8117450201319434911804) (lf 10404368998033204142098)) (node (lf 138001528627387) (lf 6641602569237720039448) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218715) (lf 135805524869228) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 891820487754694724) (lf 17114816731) (lf 17114816731))) (node (node (lf 6510092319) (lf 1144000076588236828) (lf 140751448047696) (lf 6510092319)) (node (lf 4228243487) (lf 7822284264148849655836) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520133) (lf 1153006175593095194) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808609) (lf 7305649321597894688782) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208351879) (lf 3195179) (lf 7305793440084505690132) (lf 11208351879)) (node (lf 4094009381) (lf 107214464221236) (lf 4094009381) (lf 4094009381)) (node (lf 1794187) (lf 9371954891426951331886) (lf 1794187) (lf 1794187)) (node (lf 15906717868) (lf 9445399573259522048008) (lf 15906717868) (lf 15906717868))) (node (node (lf 10182981046451145187346) (lf 3391835) (lf 127553684439066) (lf 10182981046451145187346)) (node (lf 9002857885867424759956) (lf 123154631262304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 639585921863368712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 846754804666957838) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093878293) (lf 3309953) (lf 8707863105269526151228) (lf 4093878293)) (node (lf 33539064438813) (lf 1008889886931681304) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451359) (lf 1112492471583473678) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852675792889672121417788) (lf 990906276626792528) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1017911383462019235) (lf 107212987727902) (lf 130857453863016) (lf 1017911383462019235)) (node (lf 8657575997) (lf 1008892085954936860) (lf 8657575997) (lf 8657575997)) (node (lf 61029808365639) (lf 13154803780) (lf 61029808365639) (lf 61029808365639)) (node (lf 116061638510497148122693696) (lf 7305793436785970806798) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 13490135177) (lf 3506487) (lf 8781587009179482718228) (lf 13490135177)) (node (lf 1433647) (lf 1116999922454822970) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 9150449853951027707962) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485287) (lf 8117306057544056471560) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2080579607) (lf 3375461) (lf 7231970443788607258660) (lf 2080579607)) (node (lf 1564839) (lf 138547794247780) (lf 1564839) (lf 1564839)) (node (lf 6241869907) (lf 1071931486091722760) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 1071938084570775572) (lf 974951) (lf 974951))) (node (node (lf 990895282651873428) (lf 83572212760600) (lf 129755526299716) (lf 990895282651873428)) (node (lf 106115557187765) (lf 8264898035527627112476) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 1062927585371848718) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 1071978766501003358) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 774711505958748292) (lf 1008913530189774888) (lf 9445804944504986124382) (lf 774711505958748292)) (node (lf 1613893) (lf 7084360459103108497438) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 15570108467) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 8117504219226196017166) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 127552879132686) (lf 286727)) (node (lf 3154452519) (lf 1135014319756378152) (lf 3154452519) (lf 3154452519)) (node (lf 954873085387358340) (lf 1008893185466564638) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129454243881) (lf 15972810803) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1269899) (lf 3178813) (lf 129752305074196) (lf 1269899)) (node (lf 7449468943) (lf 109964250579008) (lf 7449468943) (lf 7449468943)) (node (lf 14966972559) (lf 1008916280579457088) (lf 14966972559) (lf 14966972559)) (node (lf 1144045712696983758) (lf 103363220307976) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671562903) (lf 3424615) (lf 107763145932836) (lf 10671562903)) (node (lf 2023575) (lf 1117019164512288870) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 90169349136420) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 891797398010511386) (lf 2023639) (lf 2023639))) (node (node (lf 6375596059) (lf 1135014318682636312) (lf 8707854102468317904964) (lf 6375596059)) (node (lf 103916399665309) (lf 6420241642551826022428) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051153) (lf 846775146168942612) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513899808129212) (lf 1071986463082397804) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3391763) (lf 8781713106670514438158) (lf 1335435)) (node (lf 10920940888539839889416) (lf 107213927350316) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128106595147973) (lf 92366493745192) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355079848104) (lf 9396355080) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 14026924173) (lf 3211591) (lf 7305649328194964455450) (lf 14026924173)) (node (lf 1417385) (lf 1144021520621748288) (lf 1417385) (lf 1417385)) (node (lf 14430150867) (lf 13422690404) (lf 14430150867) (lf 14430150867)) (node (lf 13577380161132323242088) (lf 9445624753240890982408) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 101715094446217) (lf 3482023) (lf 140748495257636) (lf 101715094446217)) (node (lf 16711622837) (lf 6346382606463792283672) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605909) (lf 1146999) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523849851) (lf 1062939681409040420) (lf 8523849851) (lf 8523849851))) (node (node (lf 855771350710796430) (lf 1008892087766876188) (lf 9445723866517553774662) (lf 855771350710796430)) (node (lf 9298023808194401697964) (lf 8264952078723155656732) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140752589668572) (lf 882803943590625306) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106334) (lf 6936669404126758780942) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3277089) (lf 90169885884436) (lf 1105927)) (node (lf 128105521160329) (lf 107214061568046) (lf 128105521160329) (lf 128105521160329)) (node (lf 745539) (lf 9150422824656682041388) (lf 745539) (lf 745539)) (node (lf 68727060930667) (lf 8707502788712033533960) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403111059) (lf 3375445) (lf 8560172040397571784730) (lf 10403111059)) (node (lf 64325524299797) (lf 1117009268907638868) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785989) (lf 126451354222692) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 9445723832432693313544) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 3219847) (lf 108864268189756) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 6862999526919656341528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 806225706689396750) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 1044942875085570116) (lf 2072701) (lf 2072701))) (node (node (lf 1297071879068287000) (lf 783713205909569566) (lf 9445795929609149972560) (lf 1297071879068287000)) (node (lf 12953575583) (lf 9298023790048298139676) (lf 12953575583) (lf 12953575583)) (node (lf 64328477483077) (lf 990890335318802468) (lf 64328477483077) (lf 64328477483077)) (node (lf 70926889590897) (lf 8707601871202370748430) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1122313) (lf 3440943) (lf 8560172037099036901396) (lf 1122313)) (node (lf 12684992677) (lf 878307492936286266) (lf 12684992677) (lf 12684992677)) (node (lf 6376005711) (lf 7822284277342989189172) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 84671522357256) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339658901) (lf 3277149) (lf 8707854079378573721626) (lf 99516339658901)) (node (lf 417831) (lf 123158389456992) (lf 417831) (lf 417831)) (node (lf 12618104419007622332438) (lf 846775145363636232) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564565) (lf 1044913188271620110) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914386186389) (lf 711652313336627224) (lf 8781541999571487998020) (lf 103914386186389)) (node (lf 68723839311925) (lf 1143997876692451352) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 12013649934) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139105067180253) (lf 15570403432) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 55528357437477) (lf 1135014319085289502) (lf 8560289170271767347292) (lf 55528357437477)) (node (lf 12953559225) (lf 1116978477548732444) (lf 12953559225) (lf 12953559225)) (node (lf 128108608643271) (lf 1062958370958917683) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969537) (lf 8560172033800502018062) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 8191345238716696985614) (lf 548899)) (node (lf 15503532199) (lf 878300894926897196) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 8264925063722461151272) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1044956067815817308) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 774704907278172292) (lf 3408193) (lf 8707854076080038838292) (lf 774704907278172292)) (node (lf 12819226767) (lf 1008913531800387648) (lf 12819226767) (lf 12819226767)) (node (lf 184724396580942) (lf 9150593972437638709312) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144045712428351662) (lf 8781496930589865377800) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14429642899) (lf 3309929) (lf 8781532974780047196196) (lf 14429642899)) (node (lf 3825639465) (lf 136352529055856) (lf 3825639465) (lf 3825639465)) (node (lf 14967087323) (lf 103363488743475) (lf 14967087323) (lf 14967087323)) (node (lf 13872528070710259515448) (lf 999883789067599898) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6375858207) (lf 774704907143184412) (lf 8707863109667572662340) (lf 6375858207)) (node (lf 139100906021021) (lf 900814493943431196) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510338129) (lf 12013699092) (lf 6510338129) (lf 6510338129)) (node (lf 70927023726687) (lf 6936642382528994508814) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3293461) (lf 6936669407425293664276) (lf 1597603)) (node (lf 11342766245) (lf 1135014320024813612) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035269) (lf 1116985074618597416) (lf 128107132035269) (lf 128107132035269)) (node (lf 893035) (lf 1062926487001071624) (lf 893035) (lf 893035))) (node (node (lf 14026907785) (lf 3162443) (lf 8191093043734633545754) (lf 14026907785)) (node (lf 434227) (lf 13422911588) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 136352864600176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007733) (lf 8781587002582412951560) (lf 1007733) (lf 1007733))) (node (node (lf 101165338640520) (lf 3473779) (lf 9445723847825856102436) (lf 101165338640520)) (node (lf 16711622825) (lf 7084252369413516525592) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 135804451127388) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 891816089708183612) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552427150) (lf 107212853510172) (lf 8781713137456840015942) (lf 999903581552427150)) (node (lf 4362592315) (lf 9297969746852769595420) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 990876586591281178) (lf 6913040483) (lf 6913040483)) (node (lf 9408965512754617893054) (lf 8117261024846317568014) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 8781388850795878055956) (lf 4764803079)) (node (lf 7181131821) (lf 878304193998700596) (lf 7181131821) (lf 7181131821)) (node (lf 1695939) (lf 8265096202707324796972) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 6936642379230459625480) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46730922074131) (lf 3539285) (lf 108861986488346) (lf 46730922074131)) (node (lf 103916265447589) (lf 117657073123414) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 1135043453861691504) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 9445732839631948070920) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 3359103) (lf 122058407919676) (lf 1286173)) (node (lf 35738222026805) (lf 7084387477402337886232) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135028616763703452) (lf 693632415926796302) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889492541) (lf 13288702022) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1297089473536032792) (lf 864777999202385950) (lf 130856648556636) (lf 1297089473536032792)) (node (lf 17114325179) (lf 8265096193911231774748) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 12616958003) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889525313) (lf 7305757407988951777294) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 145138219294726) (lf 3473717) (lf 108861583835156) (lf 145138219294726)) (node (lf 15906349229) (lf 1008908580441292858) (lf 15906349229) (lf 15906349229)) (node (lf 7449731143) (lf 109963243290676) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 8707556831907562078216) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 3211615) (lf 8781650062872800903194) (lf 117110136348821)) (node (lf 1564857) (lf 1144037463741677664) (lf 1564857) (lf 1564857)) (node (lf 1108007568553951430) (lf 1112503466297262088) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 846758103201841172) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730843) (lf 878304192119652376) (lf 8191291225207982391364) (lf 121508719730843)) (node (lf 33538661785629) (lf 8264852999531353325596) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025162911) (lf 990890333842407438) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719069) (lf 999920072951316572) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773348923201055662114) (lf 878297596123529256) (lf 8781695135152958406748) (lf 10773348923201055662114)) (node (lf 1597507) (lf 1144000075715706908) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1062963873282097232) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224555201) (lf 108861181181966) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 9445723835731228196878) (lf 1204357)) (node (lf 15503581351) (lf 878307491996762156) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504384708614) (lf 1035937876733116456) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915977) (lf 1112518865902731368) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1216014783430647814) (lf 3547567) (lf 8781650059574266019860) (lf 1216014783430647814)) (node (lf 131404458745999) (lf 105562445316160) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206735) (lf 1135012667536048192) (lf 15101206735) (lf 15101206735)) (node (lf 62129856946257) (lf 8191237149027105013768) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 3260781) (lf 8117504231320823922724) (lf 1253401)) (node (lf 4362543129) (lf 139651063988336) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 135802840514628) (lf 14967070931) (lf 14967070931)) (node (lf 136905641238713) (lf 846766899294863396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572064459407374) (lf 837755301926486044) (lf 8781713136357328388164) (lf 86441664369572064459407374)) (node (lf 106115557073053) (lf 9150359765465805717532) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838173) (lf 990890334245060628) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634616894) (lf 81373390077966) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3162395) (lf 8117261028144852451348) (lf 11074084997)) (node (lf 12416524453) (lf 837765197531136046) (lf 12416524453) (lf 12416524453)) (node (lf 1044949476249747652) (lf 8264952087519248678956) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007723) (lf 5682236760618164142088) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 3293515) (lf 7231970438291049119770) (lf 1204243)) (node (lf 1482931) (lf 136352865214584) (lf 1482931) (lf 1482931)) (node (lf 64327672045637) (lf 1008923971792142422) (lf 64327672045637) (lf 64327672045637)) (node (lf 679987) (lf 127552476479496) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 3375481) (lf 9445795905419894161444) (lf 50031738740763)) (node (lf 4094124059) (lf 9150287705672744402968) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441861148) (lf 135805256433768) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 1044938477039059004) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509813789) (lf 1116999920441557020) (lf 127557308317776) (lf 6509813789)) (node (lf 4228341807) (lf 9150422815860589019164) (lf 4228341807) (lf 4228341807)) (node (lf 15772442787) (lf 1112518860668239898) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841377) (lf 8781343811501069385742) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764917767) (lf 3457321) (lf 8560136008302017871892) (lf 4764917767)) (node (lf 1342130966965354530) (lf 1008913530995081268) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794243) (lf 9298167914032467279916) (lf 1794243) (lf 1794243)) (node (lf 13429788191944845590572) (lf 8559955857719852957704) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46732801155093) (lf 3473751) (lf 8191291202118238208026) (lf 46732801155093)) (node (lf 134702322458773) (lf 1135024763170685014) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 98415687041032) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 8781713103371979554824) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 3473791) (lf 140750105870396) (lf 33537051025429)) (node (lf 33539064504365) (lf 8265006119719660945432) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001951) (lf 846754799298174990) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419804) (lf 1062958373106712646) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 811043) (lf 963877533244899358) (lf 130856782774366) (lf 811043)) (node (lf 1581121) (lf 9371909845535072895004) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 999902483382517820) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 8707709957593427836942) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13490004103) (lf 3408183) (lf 114359142055956) (lf 13490004103)) (node (lf 130303739076749) (lf 102263910432826) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 1144013269855240244) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567834702) (lf 7231862342004387381256) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822230218758660702340) (lf 3440993) (lf 9445777885523826507802) (lf 7822230218758660702340)) (node (lf 1564851) (lf 13087146084) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 999897532694511624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443416757) (lf 999880490532716564) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730829) (lf 1008913529116033048) (lf 120959433146436) (lf 121508719730829)) (node (lf 95507501207548606221221916) (lf 6641584557038233780252) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 122610245099679) (lf 999877190588547086) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224522429) (lf 1153042460282191964) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 99517413499013) (lf 109964250382376) (lf 8707908159957497610334) (lf 99517413499013)) (node (lf 1630403) (lf 6862963501421172195358) (lf 1630403) (lf 1630403)) (node (lf 9076843046387410583718) (lf 16577691740) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157564759124213952) (lf 8781541969884674048014) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 9445732842930482954254) (lf 1204359)) (node (lf 31338833158153) (lf 94567328940076) (lf 31338833158153) (lf 31338833158153)) (node (lf 7896134315035445444742) (lf 9298113868637915480104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136355080093896) (lf 738667313829806088) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 13892837519) (lf 3260741) (lf 8781713109969049321492) (lf 13892837519)) (node (lf 1433773) (lf 1116999922857476160) (lf 1433773) (lf 1433773)) (node (lf 5839167571) (lf 9372081002112122585152) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186217) (lf 9445615746041636225032) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 31337759285257) (lf 3309935) (lf 122056797306916) (lf 31337759285257)) (node (lf 8120639513) (lf 1144050657881211000) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 114358605185075) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 11007000612) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 109961632899100) (lf 120959567364166) (lf 122606218076303)) (node (lf 139100905971885) (lf 8264925057125391384604) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490653) (lf 1112519959777230868) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887615) (lf 8707529813608332689422) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221601413) (lf 3326235) (lf 8781343814799604269076) (lf 13221601413)) (node (lf 128105521160357) (lf 1008913530592428078) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249747592) (lf 7084387488397454164012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943843) (lf 78074452492296) (lf 16040943843) (lf 16040943843))) (node (node (lf 82814444134824463330082835) (lf 3244369) (lf 7674728324857902694426) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 1008922877850550356) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 1135030259722092640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007267) (lf 8191345235418162102280) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426501156891) (lf 3473785) (lf 8560172059089269456956) (lf 10404369013426501156891)) (node (lf 138001394393243) (lf 6862963498122637312024) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 130851279847475) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816699) (lf 936856484028481604) (lf 17114816699) (lf 17114816699))) (node (node (lf 4362313753) (lf 1144021518205829148) (lf 8191345275000580702288) (lf 4362313753)) (node (lf 8523341871) (lf 8265006121918684200988) (lf 8523341871) (lf 8523341871)) (node (lf 55531981545509) (lf 882803944261713956) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023808577) (lf 90169483231246) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 7674728321559367811092) (lf 13355835527)) (node (lf 7315234853) (lf 1116999922052169780) (lf 7315234853) (lf 7315234853)) (node (lf 1925259) (lf 7084387492795500675124) (lf 1925259) (lf 1925259)) (node (lf 138554371817644) (lf 6051225685288554807304) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10182981059645553156114) (lf 3440987) (lf 129752707727386) (lf 10182981059645553156114)) (node (lf 9002839869819446395028) (lf 123158389358688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 806225706286743560) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131061) (lf 882783601685987342) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241361941) (lf 9328951363) (lf 8707908141265799938108) (lf 6241361941)) (node (lf 68723570860077) (lf 9150593950447406153752) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 882803942785318926) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792886373586534460) (lf 999913475881549904) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1351717) (lf 86870747643934) (lf 140753058660456) (lf 1351717)) (node (lf 8657575993) (lf 9150593952646429409308) (lf 8657575993) (lf 8657575993)) (node (lf 61029808136231) (lf 16577495108) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002361) (lf 7674728318260832927758) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13490266249) (lf 3522871) (lf 9445669795834234535956) (lf 13490266249)) (node (lf 3154436111) (lf 1135009370007896122) (lf 3154436111) (lf 3154436111)) (node (lf 14966972615) (lf 109963645845562) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 8191093033839028895752) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5838675991) (lf 3391845) (lf 7305757420083579682852) (lf 5838675991)) (node (lf 1564823) (lf 138551552344164) (lf 1564823) (lf 1564823)) (node (lf 8255152219) (lf 81373256114196) (lf 8255152219) (lf 8255152219)) (node (lf 974935) (lf 1153002877863591956) (lf 974935) (lf 974935))) (node (node (lf 990895282651873420) (lf 107212585173016) (lf 130855037943876) (lf 990895282651873420)) (node (lf 106115557187757) (lf 756690506016423964) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 1071955127135223822) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104127525053) (lf 1153043559793819742) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 810740302977712260) (lf 92368305684520) (lf 8781713156148537688168) (lf 810740302977712260)) (node (lf 1459221260487139394) (lf 900822190659158046) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129454243941) (lf 15570231400) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195139) (lf 8191291195521168441358) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548871) (lf 3326211) (lf 129751902421006) (lf 548871)) (node (lf 6912548903) (lf 1144021519011135528) (lf 6912548903) (lf 6912548903)) (node (lf 109964384813188) (lf 9371954882630858309662) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500754985) (lf 17181892736) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10537246853) (lf 3195197) (lf 130851816718356) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 954870336271843392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 109964048498752) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712696983726) (lf 8117414143935113560072) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893319) (lf 3457383) (lf 8117450188125295378468) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 1135033563021803622) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6107586587) (lf 98417297686564) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 936833394284298266) (lf 2039929) (lf 2039929))) (node (node (lf 2080563215) (lf 711654512359882780) (lf 8781641078763290329156) (lf 2080563215)) (node (lf 139100906021045) (lf 6641602571436743295004) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 882803943187972116) (lf 70925010329693) (lf 70925010329693)) (node (lf 9335178535360133824700) (lf 1153051256375214188) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3522835) (lf 9445795893325266255886) (lf 1597579)) (node (lf 89464347826474012186542088) (lf 1116987274916986924) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 110514274869385) (lf 1116985074618499112) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 990868892963012616) (lf 1925227) (lf 1925227))) (node (node (lf 1171593) (lf 3227975) (lf 7674584209669826576410) (lf 1171593)) (node (lf 1581229) (lf 116561655914580) (lf 1581229) (lf 1581229)) (node (lf 14698586323) (lf 136352864600164) (lf 14698586323) (lf 14698586323)) (node (lf 13577380161132323209296) (lf 114358336749576) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 828746454143238280) (lf 3359091) (lf 8191345250811324891172) (lf 828746454143238280)) (node (lf 12953526425) (lf 6420169582758764707864) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605853) (lf 2023564) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 1071946880663797796) (lf 8389615707) (lf 8389615707))) (node (node (lf 999886538786652302) (lf 1008892084880957468) (lf 8707863110767084290118) (lf 999886538786652302)) (node (lf 9298023808194401697948) (lf 810733701544968220) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564942032) (lf 10335182874) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106302) (lf 7231817309306648477710) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1006706695) (lf 3326241) (lf 8117306064141126238228) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 1116999921649516590) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876611) (lf 9371810775139363586092) (lf 876611) (lf 876611)) (node (lf 68727060930661) (lf 8781289765007005958152) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161240211) (lf 3391829) (lf 8707745992987516633114) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1135023667417153620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785941) (lf 1117019159478976612) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056419) (lf 8560289124092278980616) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539944263818) (lf 3391869) (lf 114361826410556) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 7084360455804573614104) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520916) (lf 666610818162524174) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889607277) (lf 1062957273595084868) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1297089471254331416) (lf 878300893987373086) (lf 122060555403356) (lf 1297089471254331416)) (node (lf 17114341567) (lf 9371810766343270563868) (lf 17114341567) (lf 17114341567)) (node (lf 57731139018789) (lf 1112518861339328548) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889590881) (lf 8781388847497343172622) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 22541666164743) (lf 3375413) (lf 8707745989688981749780) (lf 22541666164743)) (node (lf 11611185293) (lf 109964250529850) (lf 11611185293) (lf 11611185293)) (node (lf 7449747535) (lf 8265006135112823734324) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929839) (lf 8117261021547782684680) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108525703317) (lf 3293533) (lf 8781641055673546145818) (lf 117108525703317)) (node (lf 516119) (lf 1117015862219309152) (lf 516119) (lf 516119)) (node (lf 12618104422856248573974) (lf 1112492471180820488) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852564533) (lf 1062927586781134862) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572230805) (lf 774702708119928856) (lf 9445624786226239815748) (lf 121506572230805)) (node (lf 35738221912093) (lf 6346391615862070296604) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025195735) (lf 9530433550) (lf 123710025195735) (lf 123710025195735)) (node (lf 139105067180221) (lf 15838838892) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528894308389) (lf 1144001176099864606) (lf 8707863122861712195676) (lf 55528894308389)) (node (lf 17248559293) (lf 1134992876326649884) (lf 17248559293) (lf 17248559293)) (node (lf 131407277777095) (lf 1112518863621029958) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358772929) (lf 8707745986390446866446) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1161964990027153414) (lf 3178761) (lf 8560280120191559106574) (lf 1161964990027153414)) (node (lf 11745419427) (lf 837764098019508268) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504854511682) (lf 7084360464600666636328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 1062971569863491678) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3440961) (lf 8781641052375011262484) (lf 1171471)) (node (lf 16040583343) (lf 105562445217856) (lf 16040583343) (lf 16040583343)) (node (lf 184725470322766) (lf 9298167925027583557696) (lf 184725470322766) (lf 184725470322766)) (node (lf 9372022478413690945710) (lf 7674728314962298044424) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546503) (lf 3178861) (lf 108862657576996) (lf 10671546503)) (node (lf 3825639449) (lf 138547794247792) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 103363489226812) (lf 14832853203) (lf 14832853203)) (node (lf 13872496543863466164280) (lf 1044919785341386778) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52228882915343) (lf 878296495806578716) (lf 8781650085962545086532) (lf 52228882915343)) (node (lf 106115557138605) (lf 7822194192156302082076) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838175) (lf 9933086740) (lf 8657838175) (lf 8657838175)) (node (lf 70927023726655) (lf 7231790287708884205582) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 7231817312605183361044) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1144008872681259052) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 6862999537914772619308) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960547) (lf 1071933686255829000) (lf 7449960547) (lf 7449960547))) (node (node (lf 1712269) (lf 3195211) (lf 8707601877799440515098) (lf 1712269)) (node (lf 483379) (lf 13423370340) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 139651399532656) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 9445669789237164769288) (lf 1007715) (lf 1007715))) (node (node (lf 101165338624136) (lf 3506547) (lf 8707863092075386617892) (lf 101165338624136)) (node (lf 16711622809) (lf 8264843990133075312664) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556701) (lf 122055186694195) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 12617613372) (lf 8255135803) (lf 8255135803))) (node (node (lf 8191210140077751713934) (lf 85771236016156) (lf 9445795924111591833670) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 7084387479601361141788) (lf 4362592303) (lf 4362592303)) (node (lf 6913024035) (lf 990890334647713818) (lf 6913024035) (lf 6913024035)) (node (lf 2105473) (lf 8191048001141289992206) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543626759) (lf 3375401) (lf 9445471637450629873684) (lf 1543626759)) (node (lf 3959808035) (lf 878307492533633076) (lf 3959808035) (lf 3959808035)) (node (lf 1794255) (lf 9298113870836938735660) (lf 1794255) (lf 1794255)) (node (lf 13429788193594314408036) (lf 81372987424776) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 46732801122323) (lf 3359063) (lf 8707755000186771390490) (lf 46732801122323)) (node (lf 103916265447573) (lf 117660831219798) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 1144050653250650224) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859763) (lf 8707908112678497615880) (lf 1859763) (lf 1859763))) (node (node (lf 1946378261) (lf 3383707) (lf 127555966140476) (lf 1946378261)) (node (lf 35738222026797) (lf 7896044216647034552344) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232471708) (lf 1112473779885522958) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889361469) (lf 990900779068653638) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1335331) (lf 878307491057238046) (lf 140752253354076) (lf 1335331)) (node (lf 12819226783) (lf 954848889621086236) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280644) (lf 12617932860) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926889394241) (lf 103363622961166) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188972293469052934) (lf 3506485) (lf 8707754996888236507156) (lf 1188972293469052934)) (node (lf 15906218125) (lf 1008913531397734458) (lf 15906218125) (lf 15906218125)) (node (lf 5302181903) (lf 1008905280094470196) (lf 5302181903) (lf 5302181903)) (node (lf 61030076833839) (lf 8781343808202534502408) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 6641530511650192507012) (lf 3277151) (lf 9445732849527552720922) (lf 6641530511650192507012)) (node (lf 1515687) (lf 126453166162020) (lf 1515687) (lf 1515687)) (node (lf 1108007568553951382) (lf 12013600776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 882786900220870676) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386137229) (lf 878307490654584856) (lf 8560226106682844512324) (lf 103914386137229)) (node (lf 68723570810925) (lf 711654509742637084) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025097375) (lf 990869991333789710) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224719037) (lf 1044956069225103452) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348927599370608674) (lf 878300894658461736) (lf 9445777921807710224476) (lf 10773348927599370608674)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 14764703795) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956119745) (lf 8191246159524894654478) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 8560289127390813863950) (lf 1335429)) (node (lf 8486285992611741450374) (lf 109964250415148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 109962437984296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915945) (lf 639588122027474952) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1216014783430770703) (lf 3178821) (lf 9445732846229017837588) (lf 1216014783430770703)) (node (lf 1071961176664227982) (lf 105560633008192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206729) (lf 1144019866925006912) (lf 15101206729) (lf 15101206729)) (node (lf 70926084202601) (lf 8560172030501967134728) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1677910025) (lf 3309933) (lf 8191291207615796346916) (lf 1677910025)) (node (lf 8120705081) (lf 1135043454868357240) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 108861046964275) (lf 16846151899) (lf 16846151899)) (node (lf 141303956185273) (lf 882795696313892900) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87421577519247) (lf 878304192388087836) (lf 9445795923012080205892) (lf 87421577519247)) (node (lf 139101174472877) (lf 9297933718055750565916) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838161) (lf 999897533499818004) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985967) (lf 8117234003248553295886) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13221568645) (lf 3195163) (lf 8191048004439824875540) (lf 13221568645)) (node (lf 11342749833) (lf 878304193596047406) (lf 11342749833) (lf 11342749833)) (node (lf 936859236700815496) (lf 810742497637990444) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 6051171642093026263048) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812111379) (lf 3342667) (lf 103364428267546) (lf 1812111379)) (node (lf 1532083) (lf 138551888470140) (lf 1532083) (lf 1532083)) (node (lf 51132995510293) (lf 123152819322976) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 129751499767816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707987) (lf 3408249) (lf 9445804912619148918820) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 711652311524687896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 129751768203315) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980598971) (lf 1062952875548573756) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362330137) (lf 1134992877333479452) (lf 129756331606096) (lf 4362330137)) (node (lf 4228341791) (lf 9297996768450533867548) (lf 4228341791) (lf 4228341791)) (node (lf 1053968771877191842) (lf 1071955127940530202) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 70927023841345) (lf 9445426598155821203470) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355786375) (lf 3522857) (lf 8707709960891962720276) (lf 13355786375)) (node (lf 1342130966965370914) (lf 98965375451188) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925315) (lf 1116987273641852972) (lf 1925315) (lf 1925315)) (node (lf 139104127639725) (lf 8707529810309797806088) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 3490135) (lf 120956614574106) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 1135024766928781398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 135799082385416) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389599349) (lf 9445795890026731372552) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069845) (lf 3506559) (lf 8560280145480326545468) (lf 51129237069845)) (node (lf 33539064504349) (lf 864774698855563288) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701855) (lf 846775145766289422) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419772) (lf 1071965572361470022) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11208532131) (lf 1008913529518686238) (lf 140752387571806) (lf 11208532131)) (node (lf 4362592317) (lf 1008892085149630492) (lf 4362592317) (lf 4362592317)) (node (lf 57731273482311) (lf 936856486645727300) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926084087873) (lf 8781496933888400261134) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10268778629) (lf 3424567) (lf 8117504222524730900500) (lf 10268778629)) (node (lf 130304812884109) (lf 107214866874426) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448519) (lf 8265006138411358617658) (lf 14027448519) (lf 14027448519)) (node (lf 110620845065368920025317422) (lf 7305649318299359805448) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 8781713113267584204826) (lf 7822230220957683957892)) (node (lf 1466535) (lf 136348770959460) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 1062947927477813256) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 1044916486806503444) (lf 991351) (lf 991351))) (node (node (lf 846763051944411276) (lf 83572212662296) (lf 122058944790596) (lf 846763051944411276)) (node (lf 95509714830349899919622172) (lf 900812294920142876) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699612319) (lf 1044913186862333966) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527069) (lf 1044957168736731230) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6641602578041397330052) (lf 954870334661230632) (lf 8781695136252470034526) (lf 6641602578041397330052)) (node (lf 1728707) (lf 9371720695450234617886) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 14899634270) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564758855778496) (lf 9445624756539425865742) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 8707908115977032499214) (lf 1335431)) (node (lf 57727112224777) (lf 107213927252012) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 1008898683024703528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093864) (lf 846753704886894600) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 7600842271574514024582) (lf 3293509) (lf 9445795896623801139220) (lf 7600842271574514024582)) (node (lf 1433769) (lf 1135012668542779456) (lf 1433769) (lf 1433769)) (node (lf 6107603027) (lf 123158725001312) (lf 6107603027) (lf 6107603027)) (node (lf 62129722695761) (lf 7674737322161552801800) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410057) (lf 3375473) (lf 127554355527716) (lf 3825410057)) (node (lf 12953526453) (lf 1144052853146370172) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 114358605504592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 990882087370981412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365592731) (lf 109964250284060) (lf 129755660517446) (lf 122608365592731)) (node (lf 139100905971869) (lf 9297942725255005323292) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490641) (lf 1153002877057654804) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358756543) (lf 8781316789903305113614) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 9445426601454356086804) (lf 11074183301)) (node (lf 128104447385737) (lf 95666840567854) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249731208) (lf 900822191598682156) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16846282987) (lf 8117206978352254140424) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 3260753) (lf 107762474844186) (lf 10134659219)) (node (lf 33538930286629) (lf 116557561495636) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262509879316) (lf 1144037459111051360) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007251) (lf 8560280116893024223240) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426366930962) (lf 3506553) (lf 8707746011679214305340) (lf 10404369013426366930962)) (node (lf 138001528610971) (lf 774702705502683160) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218709) (lf 130851279921262) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 13154484292) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509797401) (lf 878294296917508126) (lf 8781641085360360095824) (lf 6509797401)) (node (lf 8523341855) (lf 864776897073512476) (lf 8523341855) (lf 8523341855)) (node (lf 64328745951333) (lf 936847139790258212) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023743073) (lf 8117306060842591354894) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 107762072190996) (lf 13355901063)) (node (lf 7315365933) (lf 1135014320561684532) (lf 7315365933) (lf 7315365933)) (node (lf 1053962173398139018) (lf 8264979113515059462196) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 138554371817644) (lf 6936669400828223897608) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10182981059645553180693) (lf 3490139) (lf 130852219371546) (lf 10182981059645553180693)) (node (lf 9002857884217955877012) (lf 1035951072684589152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 806229004821676040) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 891790800940744718) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241624093) (lf 702645114081869848) (lf 108864805060676) (lf 6241624093)) (node (lf 68723570860061) (lf 9371954879332323426328) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 891811142040076302) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768237) (lf 1071971069919608912) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 29139809902627) (lf 107212987826206) (lf 130857722298476) (lf 29139809902627)) (node (lf 11806492703664705601592) (lf 9298167905236374257692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108203214782563847118798886) (lf 990899682174271556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002337) (lf 107761669537806) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 7379454317793297612932) (lf 3359035) (lf 120956211920916) (lf 7379454317793297612932)) (node (lf 7449468967) (lf 1135014320964337722) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1008908578629353530) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 8781388844198808289288) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838659603) (lf 3457381) (lf 103365099356196) (lf 5838659603)) (node (lf 2023615) (lf 139647305891940) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 81373256671252) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 738675010679635994) (lf 2040055) (lf 2040055))) (node (node (lf 990895282651824268) (lf 1116999920173121560) (lf 140750642741316) (lf 990895282651824268)) (node (lf 106115557187741) (lf 756690506821730332) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 806229005626982420) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131228) (lf 1062977064804384872) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 810742502000967812) (lf 107213658816552) (lf 9445795942803289505896) (lf 810742502000967812)) (node (lf 178126521409602) (lf 9371783745845017919518) (lf 178126521409602) (lf 178126521409602)) (node (lf 66527500755045) (lf 16577790056) (lf 66527500755045) (lf 66527500755045)) (node (lf 3219847) (lf 8781587005880947834894) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 130851414065166) (lf 286739)) (node (lf 6912532515) (lf 878297596391964716) (lf 6912532515) (lf 6912532515)) (node (lf 954873085387358340) (lf 9372080983420424912926) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642341) (lf 999920075568562268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11611119757) (lf 3350935) (lf 140747421515796) (lf 11611119757)) (node (lf 11745419407) (lf 963877535526600768) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 1117002671636545600) (lf 1712209) (lf 1712209)) (node (lf 1076488969238724782) (lf 8560136001704948105224) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429659287) (lf 3506535) (lf 8191237164420267802660) (lf 14429659287)) (node (lf 1515577) (lf 1144040762276560998) (lf 1515577) (lf 1515577)) (node (lf 8255135771) (lf 90169349693476) (lf 8255135771) (lf 8255135771)) (node (lf 13872528070710259515496) (lf 10335911962) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 4228112399) (lf 878288799225069596) (lf 9445723865418042146884) (lf 4228112399)) (node (lf 103916399599773) (lf 6862963500321660567580) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338141) (lf 1112496870032703508) (lf 6510338141) (lf 6510338141)) (node (lf 9445872510601273245884) (lf 5682263785514463297550) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3195157) (lf 9445804900524521013262) (lf 1335443)) (node (lf 10920940896786378440712) (lf 1116999921515298860) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107132035271) (lf 1035920280788975656) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 999876092217769992) (lf 7449976939) (lf 7449976939))) (node (node (lf 1712271) (lf 3293511) (lf 90170288537626) (lf 1712271)) (node (lf 1581225) (lf 117661167542358) (lf 1581225) (lf 1581225)) (node (lf 14698602707) (lf 126457259884646) (lf 14698602707) (lf 14698602707)) (node (lf 13577380161132188991568) (lf 8117504215927661133832) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 84122707067016) (lf 3391859) (lf 8707854084876131860516) (lf 84122707067016)) (node (lf 16711688377) (lf 6641530511643681980440) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 120955675050035) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 1153011673956614180) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459926) (lf 1008913529384468508) (lf 8707908146763358076998) (lf 999903581552459926)) (node (lf 9298010295745849426076) (lf 810733702350274588) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589668560) (lf 12013748250) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445881521099733975230) (lf 7674539167076483022862) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 8191093040436098662420) (lf 1543577607)) (node (lf 3959808045) (lf 1135002772938129454) (lf 3959808045) (lf 3959808045)) (node (lf 876635) (lf 109962706321452) (lf 876635) (lf 876635)) (node (lf 62129722662957) (lf 5682263782215928414216) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 8781532969282489057306) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1144030866671910996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 136347495825508) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 8707863076682223829000) (lf 2056403) (lf 2056403))) (node (node (lf 8043618171440365453450) (lf 3416479) (lf 8707800054874742849596) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 810731503327019032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008927827197329564) (lf 693632411363393550) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889558125) (lf 1071964472849842244) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1297089473536049180) (lf 837756401438113822) (lf 127558113624156) (lf 1297089473536049180)) (node (lf 12819325103) (lf 1008916278163537948) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918533) (lf 1071946878650048548) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889590849) (lf 9445471634152094990350) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1188972293469052934) (lf 3391797) (lf 8781532965983954173972) (lf 1188972293469052934)) (node (lf 15906218149) (lf 954870335869190202) (lf 15906218149) (lf 15906218149)) (node (lf 5436465167) (lf 9150449850652492824628) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574823) (lf 8191047997842755108872) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190661) (lf 3342685) (lf 9445723842328297963546) (lf 99516071190661)) (node (lf 93696104730989123072213014) (lf 1117015865977405536) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122609976631495) (lf 882803942382665736) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 1071934786035892238) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386186381) (lf 878296495538143256) (lf 114362363281476) (lf 103914386186381)) (node (lf 68723839311917) (lf 6862900449926877265948) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025195679) (lf 16577052686) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067049149) (lf 15973056622) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 55528894341157) (lf 1144021518340046878) (lf 8781650099156684619868) (lf 55528894341157)) (node (lf 17248559289) (lf 1116978477548830748) (lf 17248559289) (lf 17248559289)) (node (lf 131407277777063) (lf 13960110160) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751841) (lf 8781532962685419290638) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 8707854072781503954958) (lf 1106053)) (node (lf 15503515811) (lf 878304193461829676) (lf 15503515811) (lf 15503515811)) (node (lf 12027664488512300269574) (lf 900825489865179176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 1062977062656868403) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1215997190170861574) (lf 3473729) (lf 9445723839029763080212) (lf 1215997190170861574)) (node (lf 16040452239) (lf 107215269429312) (lf 16040452239) (lf 16040452239)) (node (lf 1513271053890756686) (lf 9371954901322555981888) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 107761266884616) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429708439) (lf 3195245) (lf 9445624768634053771300) (lf 14429708439)) (node (lf 8120639541) (lf 138551552344176) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 135802303643708) (lf 16846135515) (lf 16846135515)) (node (lf 13872528070710259417144) (lf 1062934183850901530) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 52228882882575) (lf 878297595318222876) (lf 8707908145663846449220) (lf 52228882882575)) (node (lf 106115557138589) (lf 8264916049926136627228) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313297) (lf 16577101844) (lf 70925010313297) (lf 70925010313297)) (node (lf 69826438225983) (lf 7305577264003856629774) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 7674539170375017906196) (lf 9463472261)) (node (lf 128104447402149) (lf 1144021519279570988) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 7084360466799689891884) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255299691) (lf 1152998479548645384) (lf 8255299691) (lf 8255299691))) (node (node (lf 1712265) (lf 3244363) (lf 8781388854094412939290) (lf 1712265)) (node (lf 417827) (lf 126457260564582) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 1008922871475208276) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007699) (lf 120955406614536) (lf 1007699) (lf 1007699))) (node (node (lf 1269787) (lf 3539315) (lf 8781650068370359042084) (lf 1269787)) (node (lf 1531963) (lf 702645111464624152) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 127552744914995) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114833147) (lf 990895281510514748) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612377) (lf 107212853608476) (lf 120960238452816) (lf 2080612377)) (node (lf 4362592287) (lf 900822190524940316) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 999897533902471194) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841401) (lf 8559982882616152113166) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2617368583) (lf 3408169) (lf 7231970434992514236436) (lf 2617368583)) (node (lf 1342130966160048162) (lf 109964250480692) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925327) (lf 1008900882047959084) (lf 1925327) (lf 1925327)) (node (lf 13429734148749317144620) (lf 8117233999950018412552) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 29139004497941) (lf 3408215) (lf 9445624763136495632410) (lf 29139004497941)) (node (lf 101716973625493) (lf 117660831318102) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1144052852273938544) (lf 134704470204565) (lf 134704470204565)) (node (lf 1728691) (lf 8781695088973470040072) (lf 1728691) (lf 1728691))) (node (node (lf 4093878299) (lf 3408255) (lf 129754989428796) (lf 4093878299)) (node (lf 35738222026781) (lf 837753101091291160) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 806234502782550030) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 999907978323411014) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 303139) (lf 109964250300446) (lf 127558247841886) (lf 303139)) (node (lf 17114325167) (lf 8265105201110486532124) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 12617441340) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926621089889) (lf 8117414147233648443406) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 145138219417609) (lf 3522869) (lf 8781541973183208931348) (lf 145138219417609)) (node (lf 103915460010125) (lf 102263910334522) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 9150593965840568942644) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324271) (lf 9445426594857286320136) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 8707908122574102265882) (lf 7822122132367603810436)) (node (lf 1515671) (lf 126456924258404) (lf 1515671) (lf 1515671)) (node (lf 1108003719927611542) (lf 16577003528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 9933258772) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572181645) (lf 109964250251288) (lf 8707800059272789360708) (lf 121506572181645)) (node (lf 68723570810909) (lf 711654510547943452) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862815) (lf 1112510063769780238) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224653533) (lf 1062970467734618204) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413499043) (lf 878304193193394216) (lf 8781713149551467921500) (lf 99517413499043)) (node (lf 581699) (lf 9372062967922403770396) (lf 581699) (lf 581699)) (node (lf 9076870068535266394310) (lf 14765416540) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124410592) (lf 8560181040999756775438) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 8707863079980758712334) (lf 1597573)) (node (lf 1384489) (lf 1008900883859898412) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 1117002670025932840) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 666609719791747080) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593105864873598982) (lf 3195205) (lf 8707908119275567382548) (lf 9961593105864873598982)) (node (lf 11745468585) (lf 107215269527616) (lf 11745468585) (lf 11745468585)) (node (lf 123159329751240) (lf 9298276011418640646208) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856913489) (lf 8707745983091911983112) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677893641) (lf 3342701) (lf 9445669804630327558180) (lf 1677893641)) (node (lf 3825541145) (lf 1135043458626453624) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 108861047365702) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284712) (lf 891802895568650276) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606218076311) (lf 864776899690758172) (lf 9445804930211334963268) (lf 122606218076311)) (node (lf 139101174472861) (lf 6641611578635998052380) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450695248) (lf 1062947928283119636) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304358985951) (lf 8191020979543525720078) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10000375941) (lf 3277083) (lf 8559982885914686996500) (lf 10000375941)) (node (lf 15637749925) (lf 878307492130979886) (lf 15637749925) (lf 15637749925)) (node (lf 8560226109437932765320) (lf 810742498443296812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726115) (lf 6936615357632695353352) (lf 15906726115) (lf 15906726115))) (node (node (lf 5570207763) (lf 3178833) (lf 8560136011600552755226) (lf 5570207763)) (node (lf 1466531) (lf 139651400097918) (lf 1466531) (lf 1466531)) (node (lf 64327672045589) (lf 1135030259721994336) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023669) (lf 130851011411976) (lf 2023669) (lf 2023669))) (node (node (lf 10404224882845128286226) (lf 3424633) (lf 107764756545596) (lf 10404224882845128286226)) (node (lf 105016045559963) (lf 756688307798474776) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890978005) (lf 129751768293484) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 1071960074803331132) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509813785) (lf 1135014318951071772) (lf 130855843250256) (lf 6509813785)) (node (lf 8523341883) (lf 900825489059872796) (lf 8523341883) (lf 8523341883)) (node (lf 57731139264581) (lf 1153006175592538138) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023808625) (lf 7231862345302922264590) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10134610055) (lf 3162411) (lf 8781496937186935144468) (lf 10134610055)) (node (lf 1417261) (lf 107214464122932) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 1008901981559586862) (lf 1925339) (lf 1925339)) (node (lf 16913375466) (lf 8781316786604770230280) (lf 16913375466) (lf 16913375466))) (node (node (lf 10182836931263069331474) (lf 3539287) (lf 122056126218266) (lf 10182836931263069331474)) (node (lf 9002857885867424759972) (lf 1144031966183538774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 806222407751811080) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131109) (lf 738668413609869326) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569883) (lf 3539327) (lf 8781641074365243818044) (lf 51131384569883)) (node (lf 68723570860085) (lf 109961364242456) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 846754803257671694) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792889672658288700) (lf 13959790672) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15235063971) (lf 86870747545630) (lf 129757942218856) (lf 15235063971)) (node (lf 4362575929) (lf 8486511165991677591580) (lf 4362575929) (lf 4362575929)) (node (lf 61029942616135) (lf 1112503470323793988) (lf 61029942616135) (lf 61029942616135)) (node (lf 116061638510497148659695712) (lf 9445579720543152078862) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 11342651529) (lf 3473719) (lf 8191291198819703324692) (lf 11342651529)) (node (lf 1062952877763625100) (lf 1116994971498381370) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966989007) (lf 864793390553235514) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332567638062) (lf 90169080578056) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 9445795899922336022554) (lf 7822230220957885309060)) (node (lf 1466519) (lf 136352529055844) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 1071931485487259656) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 1062930885316018196) (lf 1040503) (lf 1040503))) (node (node (lf 990878240020267148) (lf 107212585074712) (lf 127556503011396) (lf 990878240020267148)) (node (lf 95509714830349899516968988) (lf 7822176177757792567324) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 1112516660839645198) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527037) (lf 1062971567246245982) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 810742502202319010) (lf 963877533915988008) (lf 8781713150650979549278) (lf 810742502202319010)) (node (lf 1859779) (lf 6862999530218191224862) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 16577708126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157563659344150720) (lf 114358739402766) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 8781695092272004923406) (lf 1597575)) (node (lf 57728185999369) (lf 1035935128222482476) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466157489704943750) (lf 9298167911833444024360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541313192) (lf 882782501905924104) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9597722761) (lf 3342661) (lf 9445804903823055896596) (lf 9597722761)) (node (lf 1581231) (lf 1135014321366990912) (lf 1581231) (lf 1581231)) (node (lf 6107619411) (lf 1117015866312949856) (lf 6107619411) (lf 6107619411)) (node (lf 70926084186193) (lf 108860778528776) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10330428896601853558792) (lf 3441009) (lf 129753378816036) (lf 10330428896601853558792)) (node (lf 12416622761) (lf 1144052856904466556) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 1146931) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 999889286625738788) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218043535) (lf 954870333855924252) (lf 130855172161606) (lf 122606218043535)) (node (lf 139100905906333) (lf 6862999529118679597084) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345474257) (lf 1153002877058211860) (lf 141302345474257) (lf 141302345474257)) (node (lf 140204578824415) (lf 9445399576558056931342) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13221666949) (lf 3178785) (lf 6936714443421567451156) (lf 13221666949)) (node (lf 15637881001) (lf 107214061469742) (lf 15637881001) (lf 15637881001)) (node (lf 745551) (lf 8264979109117012951084) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 8190993954647226564616) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10403094675) (lf 3293521) (lf 8117450182627737239578) (lf 10403094675)) (node (lf 33538930286613) (lf 116561319592020) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308434414017740820) (lf 9298276029010826690656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 8707854069482969071624) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 3539321) (lf 8781532987974186729532) (lf 102815008792731)) (node (lf 855787295844221082) (lf 774702706307989528) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928797) (lf 140754065391744) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 990899679557025860) (lf 16846119099) (lf 16846119099))) (node (node (lf 6510092317) (lf 774706006654812190) (lf 8781650092559614853200) (lf 6510092317)) (node (lf 12953575611) (lf 864776897878818844) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971973) (lf 11006271524) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023743041) (lf 8191093037137563779086) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 8117450179329202356244) (lf 13356032135)) (node (lf 59927477723173) (lf 1144021519816441908) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 9150422829054728552500) (lf 1695823) (lf 1695823)) (node (lf 16913375404) (lf 7231817306008113594376) (lf 16913375404) (lf 16913375404))) (node (node (lf 99516071190675) (lf 3178845) (lf 8191345245313766752282) (lf 99516071190675)) (node (lf 516153) (lf 123154631360608) (lf 516153) (lf 516153)) (node (lf 52232641372183) (lf 806234502379896840) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 9530605582) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569877) (lf 702645109250031640) (lf 8117459212916736180292) (lf 51131384569877)) (node (lf 35738221977645) (lf 83570400722968) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 1112497969141694478) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768221) (lf 14765097052) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 55528088969251) (lf 1116999920575774750) (lf 140753327095916) (lf 55528088969251)) (node (lf 12953575613) (lf 9371954881531346681884) (lf 12953575613) (lf 12953575613)) (node (lf 108203214755541699262988326) (lf 999906881429028932) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002305) (lf 8117450176030667472910) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1155211) (lf 3391803) (lf 122055723565076) (lf 1155211)) (node (lf 4228243471) (lf 1144016569262653498) (lf 4228243471) (lf 4228243471)) (node (lf 13893165199) (lf 1135009369001066554) (lf 13893165199) (lf 13893165199)) (node (lf 140203773452463) (lf 7231970428395444469768) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838725143) (lf 3359079) (lf 7305793448880598712356) (lf 5838725143)) (node (lf 1368215) (lf 139651063988324) (lf 1368215) (lf 1368215)) (node (lf 6376087635) (lf 135799619289108) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 846761401736724506) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 1134990678310223896) (lf 8191345268403510935620) (lf 1302559)) (node (lf 139101174472891) (lf 9150341751067296202780) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371950412022486253726) (lf 1112473780288176148) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131196) (lf 1071984264059142248) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 810742502202318980) (lf 107213658914856) (lf 9445804952201567518828) (lf 810742502202318980)) (node (lf 178127595151426) (lf 8265006123018195828766) (lf 178127595151426) (lf 178127595151426)) (node (lf 57731273498665) (lf 15839158380) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227907) (lf 120955809267726) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p38139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ce42a2533d8992130c996533b8206332299cc4c909864cc295fc703257d4cde05a813c91e724dc479533592822252468c93911a10d0615a8340906720cc4a0883ea667072c4608845910e2112998d32d08b94cbe93a8740a65b18f431d86d0a6570b3c1825329816a035a993c50b260a4a6c2be532580521172991c11301dd4c863d0857ca63f1aec3628784a63b1e64344531b8dd21e1298cc73506814c5e1fb86d0910b250c442437586ea215c4a08882a62b16142995313a4ae2432988c43f25894c3e3ca8688a61b2464421530b92862382277c70309dd4c2648992510a654c16285879926094c1e28593058b3615f2981c15d0a65218e1f88862a603020c05f927aa5ff02fc28b8142a5fb1c0c37f857ea5f71c0c37f8578a5f3179434352f781de0e3c0794837923220da97ac5911ebd4bce3b0876d0da14bc62e09102a5df0ae415b802c922b23bc48a8650a5db16448e252eb800204e2974c5e508461072973c7990fdd4b9646088e7091610fc29852e38042004c04542438486048c03e52e1807e132c20152df840a480296ec59109214b6e4778914880f010420352d9865204aa96bc44f08ae15ea944c10b09d91e9e37f83cb25110cfe37f87a685af0ad41c082d905ae0cfc01e81ef017e00b2951c7230dee1ec4335879096330acc071832105b12c560418b0d856a4a8a584ca7b0f8e29da550cb1916122a743d78aa096131eec3e38b1c95332c3454c8b150f962c2296ac069102f205c4a0880c916b22d422452d3912e22e2951c3c9067d1c6e37e871a89b71bf426d48119262204238fc6fd0e3d252e951894aa5a3250c487523b8dfa48ea967c32d24750cd61568334a59b020c04092cb85de0bac0d149e587560ec44e3886f13c94b26444894d929a252a963c503031a04e2962c0b502714b0e40c88979286225a960c91107fd136e30c84daa57f043c25184eea57b2294498881a929323a44a088b691232244449894890d324e443452bb81a60b1a43ec94d10f94ade95b8a2ca573020c1c29278a56f28443dd8a24a56b082c2f952b385f60492958c1a9058d493637e924ca5271bd41879292a4d3079c6c04adf8d8e1e02544c3cf0d0d20c64188adf16121f4c5494831906249a43e78a88a4d31f443e98ade919b1bd436c921b0e1a4a8c466522d84420b9c916884c907b0b9c934883ca55f057c7844ad385b60e340fc4a218f862882437c3cb15a52026404886e858f0aac16352ad8dfe1cbc3d148c5928e2312955c9970fa226b2954c08300fe4a9a94ed29d023d4a9e0a6815b1e114a961598391063a1bc416c52a3929a24ca586cb0d0f8e1f0c5494b0d961a1f4454e529986321bd494c48539246214a950c083010215bc0d24ad381060ad439d8346835b03ec07c8ad3035a278294fc88d126f24e449b529d900e24f216ec2b305b9241604182b512094a6e397877ea533089c386929790a6248c49d529585660c7416c52938e1a0b140d4c867126906960d282fb03514a464a18840835b0f440d6528f8de21e02946c809112124161df833e835b020c040810f0359234e46989231209249637e86ed06461c62405c80b124a1ad2945c88b10cf251c43352898e761e9a438c80b10e20b9a428c93910a123fe4a688fea46f48dc90d524d8dd21c62490c92312412b96397924d0ef920c654c87d515c9201e4038830835b15dc0d65215856a4852943c2b50dfe1cec3684a099412078c0f08a549413286c0f28a08a50b0acc16b42db85660b6a58ccb1516321ed454c52158e764852941c1e304414a0647f894d109949fe4a688cca4fb1cbc3d2421583aa0852414c919105149ee28881428f0f0ad41a086c106090b5615982d48f071e1c35c8782a4f30ad439a8344981b0c541878c0ca4ef1c0c08384a309d92d1e5aa8b4706c22cc293ac2b5067d49ce3778784a4e31c0410785b10be104b635c86c709a9049e09682ef024d49be6478cbd0fa23302122c32902560bfc1224ccb9922332c3da8ccca4db1f941e287a692170f9c1f083049007200c485491192222266498889889cb1bec272526b864e1c7a431c03b08090a1614282e710c649a649c8874883b0fcc20e52678dfa136e195871e89a7134c35e84daa4cb1ae436384d0a4c70ca4930c1070255497e195871ca4bb03a426b525b865a1c7a92cc10f0aee0f4427686c70f4d495e4a0885690b30fb42df83fe8ffb1ff442c824ea4ab16fc3275253863a0fa2928c91911c5493e1f685c907fd49361358780a4970874035485d90062172924c3ed07fe07b4923c89d109323bc4245245a442093a921c94310b149060499221a442216291fc51708b948f6025806aa4771ba438d523989c248de35a88cf246b251c49348a192822282919c8471286203a918c2c5245f0b9c432922d929a21c2915c117038948a60288092a4330f443979218a44f250440b5225928220ca911c8352443250c40c521f8b82193a90ec5270dbe1d5a47ac8f711e9486e24d84e0a4331bfc2b787dd0f4d485e240868aa42b0f2c1a3521387961cec1a15211890a0272664c325025519fe37f867f1857084c2fb4c29985633243048c28985717ec2ff8c2aa41f17ec655520d841617c2905c5fb0b56173a904c08702f9481e08384ec846308fc1188304a40b017420f520386120d2c1ee52018b561772383c6f50e0d) (ReplayFast.packedGroup 6 0x4a12a07c41104f2174c34353a38c62073c9d1540d8a1e1b4431c845ca81718c443a54098c6221e2a03c3f108b9501610b806aa7df11c49f7540386461c6aa00c0c109554ffe01381f8a6f74dec16c40f788224af491440f181ee004c07853fd843a4f2c9fdd38900d54fe628c86d0a7ef240447485cea6db195c3b1c7750ec6143c9b686d0a7eb0f1c47b53f38c6a4fc61338658a7df063404853ed896a03629f5c7690da14fa63b78656884b109401a53e7896a0ff29f2c04108114f8e3fb87f50e5e1eaa9f0c3cb0e761eaa9efc5cf11fa22c29eec7db0f014f6e239828326094f662278658a7af128c27653d5906e11229e9c6350cb14f4627e813ca79f13dc29853cd89d204429e5c5c507fd4f260f183fea78f07340fc53c58dde1e029e1c8a110194f062e481cf0ca64c4c12753bf8f3215e29dec0b502aa04e21a1c73f06854eee9138090a77320dc40e8090a76f20640485245a48a025a9d3c5dd0b8e4e9a9dac1cf049d4ece2f28418a7631704308523f890248fa9d7c4ad08114eb631581cf100a22d29d5d38907fd4ea6127885f11694c3e0eb930ea74f23ec48053a58c1201aa9d1c283049d4e861458340a73f13dc45a539d88fe016c13c809ca7370754016539989fa04ea9cbc4c70da14e5601f8408a72712d41fd538da44a13f49c68138a72320944a8538fa44a13f409e938d801221d299bc4fd266d4e2e2eb8410a6bb104433a88a79236229a993c0bf02854c8601f84cb08114be623e92f8a6330114048530f8bc216d2982c04501254ba623f805b01394b7e05f80eea52715f492ec73b07960d0290dc0010121483e2f2841ca407016c459520189024c9a4acc1030255251e360935c928b118424649438db64a4a4a0c63d261d090e01882429273120498e493189024c82497c6f925bd24b6379925c92571be490045df8df2177a2eec6f90bb90ff61f683fc87f70fb41fd43ff87da0ffa270c6fb09c124a637d921a8e171bd4385470f8dea1c3a384c6f50e111c3637a870c89c71bec27147938dee1e4a3c8c6f70f2110561f78414881b0fbc206441387de104a208c3ef0821249e2fe920e858b0aac16242c985560b22207c3ef081d248e1d5920291ef0ad498c48b388fa4ba2449c481260902ee44980ba90ab224c42a4887927222ca412c93910492016443880490bf221c42f484b910e212a41dc887107520b6443882c9043221c4104879928621e2006c9430019211e4a188468a1323dc28448d591ee2352464c8f7119123f649188fc90c3248c43048fb928e249a456c94711591fee4a387fa91df251c4a248e9928e23ea43fc94710fd237647789588fff24c43ff48a59262229243ac94110e91fe64a087f891b7250447446b5925e1ad246cc92d0d6922ce49486b4916324ac35a450991ba1422457c8db0a1122b646c8508889322c422448ab915e112243cc8ad089121de459844890eb22ac22442e790f20b9a439c87705cd209643a82e6904721cc17340bb904a02ea3fdc823017500363fd800c900b20140064801900200323ffc7ff00191fe63fc800ca707020c04081a4a4ab0fb492a522988da48a201ac03508094b3e37e92cea5470eec95152b58e024ad2944c4a9251149f637f927c880f0fc4203526d8dfe49b293dc08324f5303618c8c0ca4b31bfc92c525b8dfa496a935c6fd24d5497e37e925e828b020c0a24141810605020a3c083028d05260418148883f0fcc20f441987e61062908c08124210276040809ca40b0fcc90247a38dfe1e8a1a3c2b5068d0d1615a83448f571bfc3d547a58dfe1e920a1c083028512ae1fa84aa811701fc045471d8dfa1c7238cc6fd0e311c5e37e87168f531bfc3d440c78572031a16cc2b305b117ce38085f298571c0461545f78e0217da2f7c7010bdd4836380920c8be31c042f845f58e0217d220dc3f3083516d61fb85b488030fc4200440987e21022202c3f10809076615b81d8a40f1c0c90344eb8e0613aa279c70309e513b638184ec89e31c0c27852e187e24e0a4f2c3f125c124661d789e491db24644765389912e203a9c3c5e30da14e1611b81f8a70701042648408a6eb11f422e450f8a1e4dd29c0c2870429246e477891aa6ff0fc421d8404a6fb12141478686a6f700f40fc53798ba6187a916c31724594a069408220a46b24443274815910e20520ffc7510a6507de17386b5246a21ca00ac1ff002a07da9bbc19506094dd628686d0a68f4cb4341531b90ba20e243dc2e7112621ea948c7f326361fd241ac9431069210e9a3884291c34a4447053738e221fda9b8c4350c3d100e1f88402a6df3bfc0a88f2ea6db0fd422e536b87e201042025141a2721d248a052ff81064bfa909c2b524254da65458aa30f722a6a471c8e31232226a9b3c4b51f254d962858546a6c73dac0ab8f0aa6c31ce419f53358ea2194242bd33510ad0d0e15a83c906854d7e0a7815d1e114c26220843f0ea24c229aec6c50c7a17cc346535b8b2614ca9acc2b506854d5e3a5875120254d56368932d07ee1172481c93912054d4e09e800704a54c269848650924f249c35a5351806e05849a7c0bf01e94d3608183cd03454d2e00e81f8a693053c0ac902ea68f246440953458f3e1b429a1c53126834c2c45c490f921e250c45c533f901e209e4a18826a58310ac24b5255a4aa16fc960533987e2)) (q (ReplayFast.packedGroup 6 0x5694651860b19555696304860d1949305e60a8c170c0e3042ad1c469202d568623c8496ab3f189c2328874ab3b05fc2bd559ba9f222e444b93e6ab3313f4299559789ee118c43c5595882e1a32ac9c051082150e60a69438ab23494429a558f8f161582ac6c051081d4ef627e93bcab1720ec473558987fa238c29855878c56094aac2c04b081d560e96983fc9163214c45855818f521e8c17586b90e35497e30c925eaaff084c2f8526d8e5e15a493647338a2e0512106c02d25de083418247318e621ccc22e557d813206aaabdc3bb0f2155e6007801d03f955de2148055241d55d639787dd0ef955ce36d870caae30efc9ac556f871e0fa2ab6c7230f214a7e36c87bb253e1c2aab5c85924aa226422088bb091955a6233848d2acf540404955658c6a196aab1c72f067d4c5627b9314aac3063428194d10121557e285848108b95576020937eaab7119434b848ca42f1e6490b55598096555e9c586972aab53a44a2555384ca022aaa8c78b1979553e2c7954d8d321222a62c6252989247e158800c91a31a8c48f890311a2177435884e0aa97113c96b857907a21e92aa4c2310c39551e0e88209049d551600681cf2a87074c0e89534aa83204499154b1809613dca58553f90a621aaa49d493264d54d611095350b9d54f6a178142aa77115c32c55398a22151aa9bc279245154d6474884eaa67115c2a35521aa423a0aa98c709253f4a7c1ee552f8b364efaa90d521086954b601b816f0115549e31c8637272f133c9cb551d807609b4a8e552188763cb48a191452a4e5482a95c5172a5305849935523807608dca918408aa4f4c84025846107de00ec8a4859129f222e445b88bb26162284408841100d201ac2e98113042e1024256952321fa073c00680b32a4e504407683230c39549e0a581610a6213f485a552384ca0054075808aaa435484a91552582fe0d040a45523809611848289149284653d4a7c5521809611848289423101a204445088bb081e122c4a284dd0b02162c2ca914b22a6142c9df91510d2654548a7551fa9ea122aa8ec08b0812150c32f551b865e54662888146aa2f1e642d492d6aa2b09b4a8653bf89024efa9ddd3bb1019544ea5d95118dfa1872a87c6cb0c7d54363b7865eaa1718e431b84c909861b42a84c1cf0019541e2c895058302540e23394fd0915540641088c0a9ff21d445b54fd916e489c98c491784b6245a9dbc0b5276d53ee0c08090a9f3164424549178d3a18ac2e0864f03d6212e4258916a9ef1a74a15894529eb205446054f3801a53c63fd8822a9df18ac34e804b08c2251445c88b711764b4445088110c9e537ea6f8410a9db1dbc2a254eb91ee05220f5c1cf03d553a645288baa9cf4d0429a54e5890615eaa71c4fd10f1538646b84e0a9bf17fc91e54dd8b361522a54c3f32951215e42b924ea9b711ec20e54d9864204a2a6bc5170355535644b83fca9a718d434454d1904222d2961c46d26324b0c1ff54cf83364bfaa66c44d01364c9aa5fc21d297d532e1ff889d113e212440a81eb000601aaa64c43b10c5531e1a0873d08b953163a1865ca9871cd49ac54c1822603caa5fc5c1285648cc0f55247a48e07aaa5ec3b3050950262359408a977504c32c54b9841a0762a5bc5c907f552d63158874a96701442368090a6470ff49918068a96313ec27c840f00d203eca585323895a4c8aa58c3fd07fe103c20884b30b5648e2a57c62b10f100d62178034a95b18d43cc8682a95710ec4f254a988fa4cc2a53c62b049d52960a3942d0285528e25a93e711c64f3aa50c7490b2614d2a4fc30f0e1152761419228a937226c44f8829102a0366a4b80d8a93315242a386ef0e621b42a4bc00100d1525625683fca8bf02d4a2f5389808a508c9c493e6a9270f240a3549189461352421c843038951061419244907b06242c39440832720f40c9548f80964e2c9e19422a91b4944224548ba79e50d4a44c82111cd521e9d192212451521627386d0a8730114a11880f101a20d49139438a907060498c53b787de01440c0800d276d520610785b103b151fe27a887489e3043c278547d88de21d2a3dc32105b151e641688e6a8ef0f1c1a05475898a504aa39c09d28e3067c0d08304a79f161c9e7546f82fe15faa36c16528d702fc0a3546988ba051c39e8340a8cf142c2a254658182518e27384aaa8c3044c0e2545f8306140c09c44138822104c23484e0a8bb18c4127405780ae0164182538b88d64e2a9bbc19926ed516e2828507097a516646488d8a8af099c00a5455893616ac25e85cf11fa231aa29c205250224baa28c49b09c212f446288cea89f21ec46b84e1125213e4298544d89fa060409c8833906607129dcc4fd03024ee409c544b90e221341135449a65a48faa23c57f0af61e642d45445823a21ec46b5443a4420252a0ec3f328395106a1a943f838a50f6986881ca5bf059496f412182420c12a1dc05f060950d62389434a87306049888090a86f02d406c543583120242a19c775099a152aa18c635247f020c91f542f8a96051ca16c3c911ed50ae10e923ca85303bc07a8103284f0c840955425808a01a2a11c11700d1508620892bd0121483e23e920ea83f09cc01c808aa83b18d49ba541b8ede48eaa0cc6ed2805505e238818d0129505607686f301dd504e31c86370da1504607680ef0de6) (q (ReplayFast.packedGroup 6 0x1002633c8a1244e0144ac6809109ba5672632d5471255318e02293fc98bf012c2084c5d821e13b2628c4210805310e06284aa987f167424b4c398dde1352619c27904a930063b8865e97f3142c2cd94ec97a352f41294bc181fe24a2260c5270dbe13025dfc30f0e152d6e02e943a857f05a4a9c41018f1619ca03ac7750dde01d48bc8ba91ec901d63ba80751d6a02a47b2407580ea1dd41a191b480eb2efc080807523be1ba43a180c907b2056408b859503964c3442088bd0922226c4098827110a1a841ff942300de000402495e101ae0afc1108855127e55cc64f8bbd16b52efe08091df0eea1de45df9147022e16546438fd301423cd25dfc0ad1e692ef603c81269773142c23d8578976302a421a4ba397622eec1a58ba2975300ec20441018eea0404841816f1ec92e960c090da96e7012c0344b25809221c2404c22109274a5c3864343815a3d9215ec0a91ca9040603a91df0de21dd4377876b0ef2147c5b981130a8e142c2888b252642040415e9159217216340c188091e6a00dc04582a506862ffc0e481a5261a028c45e915b22890d0e05480ad1d122ef48a242bd8de21ba435c82bd0686124c5d28ba918ca0a94ab88c3306b231725d4c7d118d92e9635c836106aa0dac5d28c7526b2320c17d82eb174f01e40954ba5854a55c461f449398de0d841b58c8b054a31421a1c6f10dd21ae42498343174a319c3ea8c70974b0a94ab88c3906b2317a1a1c36106aa0dac1a182a52ae2310a1a1cc79068606cc60044938de21ae43e987b90f9e124c1aa8ba5192a1e9c63b4ba5864a55c41e28c808927124c19283c518e5124e634956307a206cc5fc42bd8de21ba440482bd17521f3c5d342bd8dde1ba415e84930faa1f4c5f344938dd22e9435c86d309262f04152957117260d4c5d94493861e1f3c16484930c162efc1538b7c857b0af45d2cbe30f9e2f8215ec2bd0da61af40f285c503ce2ee49038ba497732e4c1518b7e974b1f4c3e7870d126a23145e888cb17720a945c648cb893612f2404c6f10dde1ba436986bd17b62f545e58ba3061e481c5e7849b097a232c4628809126a0b242e29572820344f48c590c502020f642c6818317762dac5cbc3c306492cce45e848a964b41541ec850b0a22424481c858d029e060c5dd8b6b0786069c17783e880eb477c37887750dde1de437486d30a8201d45928b3316e703c48414b45abae2d140688c629667018c0548b73166602a4aeb83d91e692dce152829f054e005479a815916e60b0488f4b73974a2ea45b98b970406182c94c4b258dde1bc403a91df0eea1de43748b24a2b7118c2454c63819e318a5a2cb4516552d461f99374964b15045924b3382b23cd2597c2c1164d2c960788b512106456c599914f164e0c3c59783d905822cac14f82a7164a2c8430582032ae64a5c110515b822e3ad25a8c0f1210616040ac8f351d12045c5a88495228a02847e98c87808a119c630d51f00d12ef60d880a11fa62ede022846717234b5498c4b5182b23a2408b8f3516a22d140d880ad014245147e98c6108ce085c61d4b51854e2e425a2cb4501aa2d42080c14f1e8a4d4486240758dd21de43b587750de2477c2a085390e861bbc03a8bbd0226160408084950b4e10d421e847b176e321c8ad84170c39456e8da847b0e86456c34c861d0bca47728adc491117e230446e88450fb207243c4946e990f0f648a74c8580b611fc20d4c0f88fa4eca080c1010dd21de43ba91df181e31861ec8b90981f1de43b586d30e861ba437787750de2477c2a08075020a0c9408081270192321464395cf18c2303c18c81e50c370b24249c867126a55ca192c32507d1091608384ee820b0bec175812a82031d0c37487790ed61bbc3ba86f123be150403a812702261aec10b92d924c60bfc0818105020203d401b803d048a0a7430d85d31c56124c2fb8f5324224814058859922b5124e20d849308f6169a902c04b08224f0c037515b88da568a5ded321024d2ede30b92d924c648125c8c623182e456a03ac07517222edc0a7815901523bdc9a78f0e976f02a479a4b9180f201d403b81130b02453c1ec81cb108222145ba8bb7174a2ef41528b9103c2578a5dbd5e12bc60a945db48e98e1a23a449a55e38116005479155e183c607941bb5325a64a051a959c32525660fa2aefc1a90591577601e80f32bb7009c0fd55d988da5632aebcb2b1742034c5dc55d588ce122aae9c18d2631477e3ba876b23bd574636c870aa9b714f4377877ca77715bc1e887a89f834eec7db8fc10b7e3f0a9ddd3bb0b8a172480e53bb9fca17047f14c5b82e6022a5c4c4ef29b613b21b2c36506d60d6462d4b87970e30bc5c2834b171130be5c3834f06aa30ba61dc045277601aa5fdc18d06662fea5c3cb87185a0d8461d53738ed64dcaae7cc87190a182c60753aba75601a2ae6c105020200b2ae5c4670125572623395c7808a4b5404955c5916e1232ae1c5c90b823d0aae0c837117956fe45c848cab7b01140288e209e433c842e48f7cab77011404755b988ce0252adbc05108da025aadac467091956ce969848cab07560c24655b197462ec41ab8bdc967b2d0459f86451679527e36d949eab5f115c22695ad8e021bfc34155ab808a01aaad4c05d0839569e0229568ab4b00f407654178c261c72963d4171957488c9634c17982e) (ReplayFast.packedGroup 6 0x96c78d404d80fe020c783831306660e0c02683cf1ed2506422c883110de4ae45504831941a298453b8b090f761f4c3788a7f14d61504572445980fe020c783831306660134b028978879f01fc0418f0706260ccc1a4804d01023b7cb138313069201fc0418f070666020476f8181079e0a6c5198b1513850f3e03f80831e0e0c4c19980811dbe116c228827905063d9c344886f0f324e0c4e3431393b601341c1807f1e5a0e644b2838f14220c4cb0583ab01063c1c0408edf030207044df8a17034a4a842a78a2d08b225fa1c1c04d00fe020c78380811dbe276c1c1898b12ba0f3c796838d0702265c4c98313075606040e089851346069495088310a9e26e44bfd6212c450f3e1a4833313262c54afe4383809a01fc0418f0707064ae41e783911e5a0ccc4bcc2a514190f3e1e7838300fe020c783814f009a01fc796839b142e06fc50849638a9e588a1e7c383009a276c03f83cf12c63cb41cd8965037628424b1c38300fe020c78389db002200840a981571dde583c7af44598f5a506495b43cf870601fc0418f0713b600440108391254a3cb407781570a7a3d7a1c1c38300fe020c78383cf1ed2053c796845900fe020c78380811dbe276c0a881811ebe58a49c189cb0376258a22cc07f01063c1c7b4814f1e5a01344ed96050fda0e345148965144a283418d86d50e4e0544385875711de24d21e7c04d00fe020c78387ad28322a64b0283cf071a3cb41998a7314ee1f0c53d43cf94522884512438380fe020c78384590a9205447af41ad88e6510c9d1404d80fe58b4b158eef01063c1c0268f69283206b4952839d029a26c20d6c04d283201fc7b496011eca58b4b158eef01063c1c54c838f029a26b2026c07f2c563bbc0418f07029a58bcb16807f2c023d941f287ad0c560d240418f072c563bbc05a80811dbe347c69189db135a0e0c0d68979152629cc18983ab048e0f744468889009a25349638f612c462c443cc8f6708e653b20d6d62d00fe58047b2962f135a0e0c1f287ad0692020c783962b1dde02d40408edf1a3e348c4ed8649153a25fc53d83130756091c1ee8a47111a22244a692c71ec2588c58e8799079e06b414a8201104926b64d68649136958beb16807f07ca1eb41a480831e0e58ac77780b501023b7c4ed92b9073a1dcc7af81551326265c4ae83ab048e0c4c1ee8889129a4b1cb1189b90fba07044d15601ac5a095cb00941900fe3da4b16962b1dde095c0418f0708b6196c952839d0ef626c40aa8f5eac5b095c03f845b1e5a0974b16562b88b6095c03f962b2c5b19647b2562b84ba096c78d82d11e5958a622c877329b9589e0c08a0d162a26fab12c2ff0529588e3958792ac43255c94683dcac3f062486b4831854a1eb4a0c808300fe20c454c839b136215040bd48318f5a5064418561d884e483ab0dc6ed2c290136026804f104958661e183e8ac2f0c8c16c561586461c72b09c1770a3e1d5ab08c3230dda4a12640c46d1901583e29e80eeac1b0e6c2a5560b87320e0c5065609822e035a955c23503f126c695589b0a52b1bcc0759294ac0b0de4482560188b61dc432d49db80fe020476f96052c02276c07180e908b2020c03f8f571e0e119c0a781511e5a3d7c16885470a963c6c2c087430ef61dcc7b28f690d3e096c315848b2c0f243c3285605ac02276c071807f010202c403c899aac07253442656018642580408180af025558064ed80e301d2116403f80812c023b7c0c08985029e05447968f5f05a2152c78d877b07363d9412d89beac03020c03f8f06abff0f1c93a55fd83022612afbc181030640024f0c0af024d276e03f80831e0e3bbcafb832108b604a4081814d030226140ba839d073227844df89db0cb619247b255fb84d657e63bd865aabef01fc0408edeabeb0fcc1fa8244abe71f6c91d543ba876157a478c82111e157c60b995e0abdf05a404555ed8ef21b42592c047164957ae2a4854708ba1de43b384c5262d57a691395c4aba711c4ae955e180725782af3c6d1265a0fdcaaf55e58b22123aaf1c199017e51a2af0c26f0115575e0ad922aab9f53d424853fd80964ff44a255a386420b52a76d4ed01255636028938aa71f0ccc318938e86e702d44138835110a035c09b81b506e555c69a08532a9ff53fc2445547809a0614048551f8dda2c629a5c00f269553b640f891b0ced537e00e9271083951be02a841ca87723c44108090a81f119c022848d27fb53d403553c389fa060409d523d89ba19cc2e984189073012c91e93c3271511162218009088a04f4199883927bf2174129413d8666055c09e52eb8302071c420883f106a489c04a808f087e4baa9d9c31f05a94dd616881f4a6b3058ca67534f845a07540fa41018c620402992c58325b3118c24752d585065722931c46508c64632902c43d08ea10e21dac2ad076a21ea2efc5ab0bbd456e0c48c3aa2b3061c98c5147917222dc45d889711422044a6f83fea27b1194349848ea173020c28d833b2649319e2368c66a0ab109c24b8569181d3f4e232848c9d13189c31793de993f56cc42c4c8384e64f4a640c051244e2284a07809298f318ac12e8333089221dc41b885d027a001cac34c75a49e227442e92db0b92073c12d862b2492561c32982bb065e1d0c1d34c7389fa054409c41ff82ba161c27b81fe98e3243c3274c6f8842)))) (q (q (ReplayFast.packedGroup 6 0x503a43ec46729fa53e20f4d23303d121be92383fe90d3162c2454849831211c42c384f72875209623394f88ee300dc045475789ee51f23aac69d12891a2e1c493f48d0b1a2c2278684835328440d4949e8e4f02fc0a0468187e6017c9cd467d8cfa1a0422e47178dba1c9c32287548d534d7c9b744598aa62f02228c6f301d251ea1e7c2090cd224aa1e3c3670c961d52126c6d70c160c64384402186365742008c45b00fe008c0088451049a008450d83c715ea11644fd82a7053a2a345788659147a1f4412386a914de0f3c43781fd15fa1a2495c866b15f219248ff46a984b63e1222cc02108b20134504445988b200840088023042e07e412683ce88b3008422d865915e20f1c57a8319049a1f443e1860d0f9e1edc5468af915b22bf49369219078a1cbcab18acb13ae536c2a780ff119a2af21e3c021049a116c0118011283207f45788659078e2be44e586e924762a3419589fb14120f3c3df87d515fa2b64437872f2aea1dfc2a083a0879f01fc79343c788b6008432c8af1143609342288649078e0f3c4fd82a7053a18545468a3d15da1a1c3e5866923fd0f3e1e385f90042286c5788649049a506452a86e106da116c32c8023002207f41858a09058a44cc43587cb10a62a34110829f040628f21e3c02114362bc4324845b0cb2008c008824d283207f4933926b13f62a3450487cb226500861528a8d078e2be41e78a6f13860a94546829b147a0eb415189fb06222bc4126802108b22bd430687d107ba1aa4446864110a2291a22cc021078e2be41528a8d054627ec1888af1053628f4126807f0046004437494190e2e07ec2fc82770c821aa43df845915f91aa61d6808107ba3f5c447828312421a8a010c3c715f20a94546829b147a0eb457882a313f6093422d801108a200841cd839f14aa26a43548af5259e11644ba80ed15fa1a2406787bf0cd6427a354c3110c1a1b6c3e8953088b3093422d84510dd248ec38b82eb24fa1a1c3098aaa878f0a94546829b147a0eb415189fb06222bc4126845b00fe1d0c3e58657078e0f744468889111621a449b894d11de29cc9518af515fa50644378a5508b21b8413b82c7019226d21e3c45b0e86195c1528a8d054627ec1888af1053628f4126834906a20d8c5378a5510de506457e8af52546580c523424d80fe1eb43b8824d14de21bc57e83c7079e2be415182a5053627ec5468a3d15e21fc4188820307624a8c4a8895710a24a34516834904ee285c0ed85f904410f1e1268a6f078e24145468a1b130a28f4041927915f20d9c58a891910de2bf43d686a914aa0c241ee8af11112253495146a9849a29bc04183c7068a1ae493a82eb1436008c008875703f24a121e3ca1b049a29bc4378afd0f5a02041a483e5151a0ec435492b915f21d5c4fd831107ba22244a6956d0cc220941e38af1052a199c1098aec904b1aa41f28a1b05521d5e1268a6f25722be44378afd0ee2116c03f8451053a2bc43448a3d0c921c7e3358f828d530934537886f15fa0f9454683b106921eb452a830907ba22344448869129a1aa414e8af1147a4a8c3358af92af60e2c3b986ab13524aa416346a9951a21bc57e83b10f5a295418483dd111a21a404189fb14120b143708af90e6a0d1c1e382a8849b093454682a5049a2a344dc829f14790936126804d0eae1c7c4ba8a550612286c1a683ab0f5a06d44eb96210d511c7e0118011049a01340fe8a5514361eb438f89d7104a28244fd829d048e28f2412c08300fe02044d847578eae2b62400c6eb24bd1d5e0268a55049a286c3d681b90382275c4ba871f86120d341d5808301024e0c966854f135a25640818a3d00c601dc09481a313f603241e8892304061c7c57e46a9a5424e0c4b18afc849b2bc43b8807f138628944468851049a09dc0ed845905460a6c4fd8a3d0622080c523822115ea17e4b0d424d8ee2262c4e18a25111221f41d5888d10d224dc4288a6b15f21c9c19a888b11de0ab43d682a3053627ec51e8311040609345398af50fc22b6490e8abd0dd61aa42fc961514aa1b843ab46a990a221a412b895b0442089c3ab86a90dc2209459281ed017221244004757810601fc3ab851f0a5626a41cc8a55058e03240bb4a738daa18343844a6b8f5a1f6c57a8315148e0e6c52a949f0c1a0a8c4fd4a4780fe09dc0ed82a3053627ec51e860d1453080c1104a2587561eb4516498b87561eb457e898b12ae4a3451289a9069e28b2512c3ab0f5a289456c8a2915f20d445164a338dc20b1a516c2a307ba0c444fd4a29873e15045144a2587a61dc403f85810fe60e7c13b804d08b1262e4c5829b14791dc6041845b0cae1dc493c8a6f0ede28945468a29810601fc0bd89a9069e4dba512c45b054a1962510c8910ea9285e0419275068a0bac35c871c94231b6c1624a0d863a276e378928493971fa4193923a93870d2c0268a5492b34b344ac49bf8a8216a24dcc247143526d6537834914aa020c03f8af9074a1b8439396128e3f2234444886910a2253416382272c461b6c2fc87ad0e3e2bd24d8ced703023bf24d6c08301024d324d1c6db177d265e2a0878293271bc43bf498b8cd61efc395957a930b020caff497f8e461e4a4bcc3c7068d25961e3868892bb506493381fa90631ba45724459804600440fe82a303f50f3e041838924f10e0e4a687908627) (ReplayFast.packedGroup 6 0x5a9626e857ead3f52bcb4f56a3921e1222b50c4651d915a7e45c8a1aad3b140ca57566f809659bc03555a591965694497566fab0a10445b980fb2cdd38be4498e2ead2b045c16081592d2a4922994c14f022e0b04994491187fe2444329569b82fe29dab4cc4a3240e03b2b4bc581057d5a5600380d6ad27045c839569187da2284a588874ad1f189c2358874ad1b189c2358878ad1712cc2579238a937045c9f384b502b6526ab18c2d102da00e407880f50226009c03782172c615a261e287a8ad0f00f450b5685ab66493a284c50911b15a0ea5788b8ad0313dca575281925e081408e9280acff18ac12e963aacfb09e434255e78ebe1dacaf3567b8096045c9d54c659252234c632556b8d3a55aaac8d3e7096a056cac8889aacf31174b3bc73d068959d60a78333288559ce05f81a6ace305bc2a3566f9252234c4975261993e03d4077832124c159b60eb85b48317062c2b0566b8666053c5d654dd8a165372b34c5e5083d599e24d9459a8b2232ab32c6270ca1598e0b7854aacbf00e4137965eacc34e740e3565f82da0b44b2ec0f5004e07f2b2dc0cb0ff151ae0b0946aa7ef16ac9fb85dcacb323ec480892eacaf508c77755a59192241aa60c0b32981215e42b96408247048cad25655873207eab29c4fd2b3d21be2e4886ea60318ac98056518f32166c3fa41a986c606a2b27c5c92469593694b8708ac970cbc12a5649899a1b42b23c8b9112e493c78d472982c6051a029c411081a19cc029959f0e52155c91b56458b2a3da2ad2c2cf2b49590e0b88546ac8318ac12d93b4a46b189c91a563f89fa055c63c5629821e069a976c58b25d908e601982392c514e760bf939cac7b009c0fa4a178102059453b80bf01ea06540cc8a16ab2711fcac953ed82a2045c05a93ecac771d2c3285639993e00b2962c14d258958de27e9636ac1b18ac0f5884b0ca54d460e588e10a6926e69a881610a2254b4b0689b8ac6f0544298429385260684908563589fa5794b19d59f116d58c61378a98ac5f57949c688b6ac5b05a4b15c5110a95179e0ac81ca842b179c10a5629859e07d22afc1830a06157ab13c50327aa26d2b11c14f18f1588619a887f10454f3e0ad93ceac2b02fc0b080eeac2702fc0b195a4a79f12d49e7560f82d214440a2537f8a2e4dfa9afc63526bd4ede28893b6a8db1444a36560b8b2658161ec81c6a7ff004c9ff560385660adc0fe560184660b3c00a55ff9856109c2f855fd82fa4dfc0bd55e38336484400d8148ab271c04381805b083d55f627e84f71ccd55ce6f784b51b1555be1358b32a79b1dec9e695faaac31c0420f545d839e517275cceb70d323ae2aa7c65708ae1512a98c4650d2e1222a88c46b2b09451e0259146a63b120c1478635263953f657e8868a9db118ca62c50310e951f627b863128f9528e08b94230002035aa2fc04b27150b2e11982caa89b13f427b90d2a887140c0c1813aa8770acc15a83a6a86f0ae415a8146a85f042408195a4a82f120c0cd829b01394fe605f8163007a0b4407a53d18a364fe29e6c4570a914b662c592d8a7874b4c24853c188ae19729dcc8b926494ede0408a7702ca578a9cdc85f11814e3e21e841ca707005c01581f485970b2c00a537f817e05229bdc7012a214dd634c93fca6df0c74b0c535f8bca4df29a7c5c515d94d3648582a8a66f2bf44a2533187fe4b4c50d532b85a2005255ec44115794c8e0ab938ea0ab11d482a531788e25582988c46d276d4a7e18a929ea61f05449dc530184b64f028adc15128990f1e36e83c6835b0a0c0d64c2f88e2456a080c46f02010d961b28c2ea59b1184a7c52c788ca553a578c26715e106a618781a8827b13f409e4a7382a24f0a222c7c314e5002e0058444a5730c74ab752b7879a55f2955c05d279902ee15880ba8ff70ac43fd49438556250a954c5b30c7d0f3e2fd83cea54300cc9a7529588da564a944c3b72c4549f63759416a4db0c3cab9525f82aa4cda497c5ff125d48d691a83fea48f0e3c94a4a0d8722283290ec7e7259d427e01d84029faf18ec9874c9f8e064a22227c44f0cb531c615682af177f18c41294b338ef6197a58ecafd09192c569bd801496230fcc22e4b09810614445a84afda5a60ffa578c241006600549f981f903aa075c32f876f15fa00745784afd885217dc57cd4190c392bc6578807c95eb040c0d54af1a59e188a576c3ff25a6556a572c5230c992b6627b855e8c7f1cf431f4acb8cd6158255ec4f70b0619943379325129325242b04aab807a4c8a550c2b1055a4f42544ca890d052a7601992aa953300f49ba4a938d3a327a546c46707da0ac41578045091a20144604a7f8076022a53dc2b10556582253bc165260129be2cf849694d7118462f4a5582b6528a523c32d0e3528f60a69310945b11ec22e4a2581be00b250dc4630b06122a434c46310d1285e340932a94230114a1a4a09a832188a4fdc4f70a65275e0b2932293870fd498b49b982de02fc288942f2a5126d60a6945e9363531429949ad84e61972416c591096a045c0ad92e5102a20b406c49a9829a50da4c5c04b28452616638894492eb3204406453787e2130c29b933092c71194349848c92b710ac9b549598d0e1a141e8863d0ade0cfa48bc21d122d255e01f937e923303ac00a490588561012447c53108c64944599488b843a)) (q (ReplayFast.packedGroup 6 0x508cbb08f6eaf2302943fd54e58a2e066ca724111aa9a02940888e232f22556477a5791809611aca479423102222eca7c89632e5a3db47be8f812f1f1dbcbc6c2670cbd044668d954d02223bbc025942310225d8e45d97628223012c11b846b08161984133865f002a4dec15981111dda508c40888bb29f25cb479f876f1e915e2e40588f90ba15e1634986971d995576205955cacaf1d0c29a411180820fc411b80a504ce4f94a2b865f0cb207e49a593ff0de64a9409386372826075415485f70946026430e8111064608323fdce2308d6595c777880f1022566c44b88bb1ebe0ff43fd848b095a3da42c0876f2a9d5d9602588b7117622844088a6b00d6174c10b861caa9b3c6c68d954d1ead5d86a7a8962aa9b5534b2b88111176258cb96846b29f25d8cbb0956f18023dcabb1c9631ec95d8612b8f650cbe5d843b79764aec309648a9554dacae203c9218811117620344508a6b2a9a2512b2bc04b2cad5536334945c9e0b0a7404e4d1d830626d428197609a37029471147fb8b2a55323c7c0b506661ffc42d976e89430964bc2418b89421fec467882309c21e3c2c384f7031522ae8a28f59019211ac1f797630c623c144068895115613f419988b510be5dba455cd1d1a3607de1fe84af07fe16ec2e581cf0c62012c23583ef00d201ac08e811504325e2c42d88ab2ede13ec0fb578b87fa12bc318804b08d60fbc45287ff29621fec9d4828110453c163189763228a3d6423583ef24ae51f443a93232ede3d6c27a8f05065e066cafe94ceaf13066c9bf5787817e1ca2bc2c3332edd5e0e27e815126b520e610e8838800f001c12a578186320882b4ac7510a6920a6927889b1052172412f9694aeff51f446f89faaefb099c7b2539187ae4e42bbdc5c12d955de699188b6aeef1654247577584b63c52bb9ca0b03ca2872bb8c1590582035abb7c1cf177d5db616081ec921f243cb65576b8a460fea106c08105160832bb4c25d2df1366698d81369b2f36646cb8304ab6756cc92757678b223db2bb2c2591e5d5d8e12c9144aec320d44758560aebf3bbc9f38f5eaebb02a478d575ba7963d8abacc46508c63de2babc14f1e655d560a78f2caea7040ca084adf8d7a2b7a9e6c17127995b060f2911cabdb1decb6047678ece57b2618c2d118615d4640c881b244e225c40888b707fe4e942464c31807a30c209dc1370276001c2238252ae9f0114a11574da9ae051ab2ec23304560c1290dc181243631ca618c3fd095a5972604cc0903ca30c2843c595210d5d1e230848a842308341088304a7330bb4ba3520583024e62588d205162210e2ba5d49d1d6d5b6623b85992db15d26154974785d60a52ba2c26b0cbe1ddca5d53158e9a4c52ba1d6110c455d06a368a772e7f0f24b9f4fa783063e9ab9fd56f1abf0d0447b86390cad35766ae8d5f0da130061358c00ae7b115c2a5573b88ca4062b9cc5f70c395cde2388b90a6cb16649b25735830231cab99c8f70cbd5cc6214841aa7874f0c1ff572f836606f45c8572d8d323f4aac7c4730a060634ac7572b831252ca196c32d025159f62e9967c88b34a54aec94b32452082449588d308b15ca61e28688ae4f0f240d5571b8ebe1fca144c2892e355abe15c96aeae4b058c99357238e021bf4310572185660adc0fa571f82fe52cab8ec53f09a55c6e1468304ae2b0ff42569714ae3312b4a335717a45219a494a4c6588da014494a95d9293a551ca1a8c64ae2b00f413182d102e25972b89c1812df107ae10e81eaae2348ec38d86eb0a9550b653b946d285a58aa4ebc0bf13ad5c3e07d9450ae1b11dc2cc970b884e125a458c8b104415aee08b96ba8bdb016c11585ed27015c2698c9707836e5752b5dc06f2d76528ab82c26302d64ffc93d5703822a01a2b80c5d326e15bfe131801505525bf61f29418adf71c54a38421580b20852b7cc3332b0e001c09b56f78fce5062b7ac3e505515bce2f286850fc61872b78c69f09215bbe28e845c8597098c165480986322022b76ce8912365bae45f8962add3172448856658e925992b73c26305515b9644d882901b92d6e5ad84e9083d5b8e313868f0c992e460228b90adc31bfc34256df8b9216fc88e5633ac66258ab6ec2a90c3a09e42e98e88adb70f4c1bb56d98a16319ab32c6912cc95b5e131932aadab22e496896ccada71bf437f87f4812f05fc04b56d18a4a19329ccc33327315b3e340830480bf11f42f2805f2b521e6c11856cd8c4e1a4c32856cb8c4e1a4c32756c9a7a20522b63c8f724ba1fcaa6ac4ad29a9017e23e85e5241e1884ad4805f0e2a0c143cdc28d0f361a12b62c05b08354d6e3a4935aad871bdc37c8672ad8314440b58548ac270b44b09562b82ca58aaa33c59928cd54c69699530a46b1a4c91a55b38d261194ad949fb8b0e27eaaf1c5172bc55afe0b294cead7b475c2e2911ead77085c15d8014a8b713f4a2d48c7918e04744298220ace702f4b3956b9877e0dfc47b56b78a46516a0fbc33103ed596eb2d8068a98b11a4a6256b5a6ee4ba2b59c3f703ae00b2b57c2b301e518be317850110e92f863058be09d131194b57462d8c5a3a22b58c897249d495634e92548923165424856a98006529aac5c46f29894ef6b54958b27795abe3138674ac9f1a4cb2756ad912a493ab55d3e711c65aa627e84b502aa14c2b53c4ef0afd) (q (ReplayFast.packedGroup 6 0x22ec40888b9104e4b44ac985f90ca21d0c39288b1029605640a68f2d04c650ec463c8cb1e0d22c6a118049022e01bca518a7b1161176e1a581c284fb5b3496d88bf1289014e0508052849f594c45b418b8e9a0f643ec405380a6346a088c63703f207542fb937081fb49c40fc40538142247c7ab8111081602940298957007e012c064846b08164c842048405095a131c26785db01fa54841358c01031622dc45d88a1102229ac03585d31a42085ca89418ba9f25cb47b940fd88d6231c23581cf04b203f4a7c8f5e81fb18c4025846b07de22e445b88bb2486003445088db10222efc1278c7114d65444034833304fa1be407e8f5f023a062a463cf1d1a1234142c894f902ba504c45c86572616595a2edc5f904ce08dc9f88d3126f6504a029c91f1eae014c088846b07de176c4638d0b117222dc98592d1114229aca2f86f90bb23df46978f6d2ece594c78689d71e66058ca67947d1ee9275e349862702ba1d44b6a85330c9a14d412f84f909f61b8cbc545db9eae04444eb8c3d09be176a685d4f912c63dba61ec46b1ebe3d940fb8f2c93af247c99081108bb7032468f8f651a46176c78d491f80a63cf22edc963116e2284a8888b908d60fbca57849f14d6176c45d881124861a4c02581cf04b65904bb793fd00d21fe4140821b022a04d4a7848c788160294a5544ab89ba12aa455d3e5098e02ee26794ba80a7028405d8631022211ac7ab95591156014c320826b1666231c02583ef29f2247c45c88b71176073c44b800d114220441588a6b0df25a42463c26b0c62012c23583ef1e3a231c1ff94fd112a227c44c8f6b114221d440a88bb0906544427a806b2e5a122c26e82171ee61604b7a80990af5231eaac8f6d04d6197c60087431ee6165434c972d26ea22e445f88b72eca078c92188dd11421c14a2e8a6b0ce21f5a029c6311156014c318846b07de231ca7c88b9116e22ec96888791022225c4508a6b0df218c423583fd0a4630f4b66825b1a0652c2463cf1d2b663dba029c6311156275c28f80c907fa0ffc6858f650dc65564318846b07de096c34989630b72341c68193fd117222fc45b88bb10f2246c408849d00a62dcc25e85db118d342e1fe83ff0dc6147c31880c908d60fbc91a8f231a6a34dc0e7939b0b763c3ca2d94092752228c45c8a6b0cd21232455d5591156342c26f956f1ed9342eaac8d0b1a1922ae0ed955908d6247c34988ab27f9343626f8f6c9a175c544ebc8992ec522ae10b96d689bf08dcb6b40bb814202ea0fbc25d2da902ee08889d71e6a22ac318846b01763cbc6858d0d2f3a53e205dc0c91abe1904aac863108d602eca7c891f117222dc45d82592486225c4509323102231c453586f903ed02ee064846b07de3c746948d2704b2137c78480bb1ed6120c0cd851726fe0cbc92e976f0afa21742c088bf0915137e12c8631283502ee0e78631009611ac1f794fd10d2172c2dd88b9116e225c43c800d114218bc1fe849d2a221ad426f80ba915722ac78c4f3593ae04447ab955903b618c4064846b1abe19047af891f80960fbca7c88b9116e22ec44b88a110220ff41ff8a6b16e601ac25986f9023a5a44aa1891e9abf18c42358d5f1e6a3cbc6858d0d2f3a258a6afc63108d60fbc6af94f9117222dc45d92d1112e21e440883fd0a465d8461e4d5facf23dba61ecd351a6e5a424ebcf2d02223d5cbbe89d728b2357c1fc80c90816029404093d509063c6c7838259066630f29eac51f1e0e18c4025846b07de053c19993d51e3e073c12c9442a8b3147c06494591e6a3c4c12d9234a8b3147c31880c908d60fbcb3c8f231a6a34dc12c939b1e1e506e199976f10b6217444c887707fa5e641ff539ba8da5afc197939b1eed275eaac83f9081602944eb843528363d8a698d721046e34c24ebc0c90a3e012c4eb94591ec90836241803d2c0207e49a593ff03aa0834a39545987de258cb3c88b91a16343477f88972d1a0ff4a2c83fe93af00f46af8f6512c622e445d88971022275ab3cc25d2469506e11b865f0c465804a0d4c3d8a1610d450a967918795df6088979f2efa3cb412b82771abe0324bd182570a3e012c06483ef0a9e3c1c19997a11e355e8e28f8631009611ac1f78f07029e0ccc9ea8f1f2f43073ca21d76f10b6226445287ff07fa0ffca8880b90dc651426afca7728da0f246af53d58a064f54a21579f84ae147c08880c9246a3d5aa2cc5c70b72516a91ac63108d60fbc349923512c6171c2dc88b9117e22dc9689243112e5a3448d88a12d9a31c41fe96c32a221c9424e945882230284088579d917222dc45d889710225a42b6ac6930b221d44b6a8488af37012c4a294f528455e662e585bb28b55e5e4b188b9112e493c73b539baede4e6c4345791895a0afabb0c25d2d991e3e0e7878eadcb09a463a554dadca0ff2465c511046e4ffc00a816b1196051c1438379055133f695282a891630c2c45841119eae044467e8d1aaa631644a9893e699fb55647b141118222346a465c2cb26ee5c123fdc50109c1014e45086930c4e11ac1f78052822317e4088954d03b602940258cfd0a3e1fec7b2869312c64ff445c88b71176225c450881107fa0ffc535951128462dcc37185db118e232a67ec04b08d60fbcbc8976119f633f477b8ef12f2b258c45c88b71176225c45088112f2752c4a575761ab36) (ReplayFast.packedGroup 6 0x489c40888b7284620946f7816f1b15032e1f6804508ce206440d9751112e20441fe83ff00d256ac25c80cb0236551261ac2b30582097c2e48c349d13108c2004e1ba82e05d26afc65f0e8614ca698c77b287534a60508d209a4f0a3c24286350d0d2cc60b48b309a17145c0a44c3d97860d5c5d64c3382d62cc25b0c037025603b2599c0b5261d2cc62889436952b05cc3bd82752875285e0438b3893af03bc19080f48d0309ac11b865f073a0052308d4bb0eea197a2afc2631665155e11b82670cbe005431187752c2d083610680531e95083668d855f0d02016c1f98f570aae19840408611007e4bbc4eb92f5227a22dc45d8811142e2a541068f631ebe13f454c924b1e352a5697a913d11724c2c7af8f2d09fa1d44baa8532942f00fc78392f5227a22e4921805b07e6189c04080bf03364dfc01692e9065e073461949d78aae3d5c340855f2642184231fc2a905da0be41f4461180b611fc3208661014a30f431f92f5087a44f420e85d31172225c4eb86111e7e21647b649d79e02216478646118b222a522afc6810aae3d5c30893210b423d844eb93210abe343402d847f1a4e107a2afc9d71a1a44f445b88db08ca13742af8f0693af4c843308d0d007e016c23f83f30d26020405f802d24e2107c4eb8a171662058c5ec4b319a1a44f445c92d1261611945988f1f1ed63cc412f96d496632cc45b08f2c99a708740374b6183fe097cbbd8f6c96633c740ff8f12942f0fcc02d803f010202fc01692ef08fe564c32096b327ca131c26786d109da146c087845d25520522308d5930d26189c05286111c3e334c7138e2907da16fc96c88b9116e225cac5924f07f6386470d84ad2d0e565c71246118d26119433080a512c622e445f88971006016c23f843d142e107401e85d316623c547a195c3043a1842598c64115263c841ff49d7829600fc0529261098e49dc276810f13ae06bc6014a1780b611fc1f98081087a5b14a6f96388d033d5c2ab86810846279450b8b311a512a560a8869308ca189c5b096351a1605fc0da92e9053e2a52694c05b25ea11fc20e8d278ba61a4c2328627227a22fc48d8e8904f24ba40bf8f071ebe2d860a8962e942f155c7ab8681084627945b0842313ca1a4c2d08c9c8d033d5c2ab86810c82198461e863f1e7a1194349862725ea44f445f891b2d8622e444b88b701920fb41fe8a1707fd18fe9ac819b26fe18fc97486c5274130f679e96bf0d261194064862707da123445c88bf116e225c48d83fd07fe5b0c50bc5b90b8e347c783945b2b3d1a062ab8f5712c6285c2d086811e792a66002959e8d032d844608845117e246c45c889701920ff4ad984ad1e362a6478383f30102016c01e92ef046e11fcac98693017e1a0461e92e918060a7c145829b19123274b6e9601036a184c1828b59020e107a61ec0bf007a05fc9bb82cf01ea03cc0a59460942f258c79e88b9112e016cac983f3019202041fe95b3095a3c6c01e92ef142e3c1c54cc8b9112e0ffc2e385b907fa0fb423286930c4e22fc48d96c3116e53b4acf8d2d28b5231e27484e70bc617a4463420d84c60832421c84300dd083602d847f16be2a64938841f16be564c1f984e904192d7e02d847f2b2608ac1198b5e8e5302fc19d8728977f0574b4a4b5fa8e23c125aac29b25d12d3601f8b3588461012598c05b08fe108c20e85e30bd25b1427483f3010200fc9779593017e066ca0b802d1e0a08340ec463f88fe0fcc040851703364dfc31f845c94f71fdc3f987150f3a0c12463c90b0b364dcc36887972e35155e0298f4b014a155c71147258b4e55422abceef1eae1a4c39280a5022e155c0938a7b25ea231c0ad814d13ae066c7844a7b814a049c53d869308ca198423f808107e2142c22e81171ec62d7c246819b117222ec78388271022053403780d9043a12b49f28f1a94f7016c08b847f2b261a4c21196c5083a13a42f48a7b118e05344eb819b1e0d29ee2ca8d211ed22efc4858b308aaf3d5c3498117014a1c940938d0d118e275c89e88bb102222fc48d88b708fe020453d85572846501c00284f52b3d275e974829f166a06c45aa455780b611fc32086610aae107c08784ed0d8e543a2abcd0d227a22ec408811700de2304422817f03920c4445b9423000a567c45f891b0ba6105c2d78f610d26189c23286732d86045c320866113ae155c156863f169929ee02d847f0d265b1420e85d31879231e23286930c4e44f445f891b2d86230442288bb102222e441392d1022e29ec0e281cb02fe0ebc974829b2846036403794a3167e012402383110dce231c1af9230987b3a2413c92e9021e30f42764d0d8b163d82685c693227a22fc4608845123607149ce8e8896c316442c58f6a96bf016c23f92e91e0a0a1c59b8d0516c217fc5af4d09a7ae152a682c5af0be130f62518400977f06841188b2496632d540dc8b34964b0c1438a86228e4b1c9479e49d78b16045c34984650c4e3a2433983bb0ab21e2c59281c5039222240ac83dc8e4b3d5c3928465123f2a4c7b147259a363d5c0298f4b0e4a3cf2465c15b1e7d231e0f281e12d9522c60ac8b308e4b3bbc3498465091a22e444b83ff0b72171c1fe88b72b660fb431384b110ea5d7c78d88bb1022045c03782171172209cac9872504ae0054b5d82b302b205344638f2c8e4b189c45f891b2d86))))) (q (q (q (ReplayFast.packedGroup 6 0x1184630406d80da07ae91981ea9ba71b2c35d84d49ba310acad04c51899600fc6284dcd884e5682061c42b13c9017602e80c30836043c93d4dc38b7e189c1f692d1112e21e4bb596e29b6b119c5494db1a83203b2453d2bd2bb115763c4855c8d1f5634453868f0bae189c23586749b5f59540fc4dadadbe5af2668cccf1996325e6678cd09927325c6658ccf1925325e3db87bf0f62325a668c7cb19a1333e3e887bb199d324e3db87af1925333e3e38cce9b4f0ec494f4da19e4216fc2e28f229b2f056c41e4d958a2205942a3467b8cf6084c68247298a361ca26c9c16904da29fa6c1c3d9039536069e085489afb128c20d4d7b89021a1a6b5d5fd0e6528b628b808307e628b26b1d22104a9357641a92272435356ea8594069aab1664b214d4f801e10126a4d223026d350e0cd857c9a6301fc84f8d29a67a2fda685c59d2b4133d62cc850b0ef605c42a44cf382ce5782107c20f0b6217ca678c181296533b6375949083531f1c0d44225858a54fc1124ce9861a034c1644bad8df216acb2c46cf8d9e1afc2684b8797d62f9c3dc8bd886cb2e1c1b28bad173e0d345d04bad86be0d4c5d64cc199d233b464587bf198133b63de87d5193133a63e887cf0f6e323a673c03d05a207f2671cf2f1dd6055477f45858b0a47342c191b88b0b16142c491ae99bf47548d8858f2389337644a889f1132489c40a88bb19b70244b83942499af02847964c3585064fcc8a84c2d8a164efc95f889297ef0fc4aaf44a99eda056c77a410b8ede5592063c4a90216031a5f9c0392aa52f0e375871a90bf20ec42f935296df02146ea4b6daaaa29aa5a9c3c5077e1d02598c05b08fe107209cc83502712cae910945c9303099c45ec237002920dea80949c8c8718d4aaf42f5887e579215cc5912b3612d421f9588856f01041389602824b1184acd411b823606dc0d78bba82372d4c0d98b2a811300ec1399602810b34a40428d631a4202a408d92270c860bd4233808919e201145fb931881130bd46908643106e046c03f84670d921afc17482b705ee0ae445e816102ce04943c28981008601440228ce919b633d467183f3005a00ec01c808919ce30d466f4981a44e0ad415c8091286a05fc0a484f50a2e33cc6e98e0d1b2a18ac3a88117130221d245ec2f51b4d20de0658dad19ba20dc6d1882d185920de6d68db10d921afc15a82b314fe09a415287851b421d440ae8bb517560d2c5e1411b8c86348417a880d116e20dc08d88251b5a33c40b080452846364a41bc0a91a411b360e7976c8c87348417a8b311b4d0bd617a8d210302119c6ff86cd029a02d45b6859109fa4c3c6398005106e489445e844911be190caf24b6da87202a467846cd9bfe02a43664b67a616119c2c8815109fa579443c86438c8614ca366c6cd1b262d2c66d46cd8302119c01b8b6719e216440a884fd0d9a20fc46f81c50a62044c25696ae96cf37bc5a5c46703024c6491388b710324c2c022859102a213f498795e50a660024321887885eb0bcc17b812f03460bd41748d2116962d9c6cb9439015233d25b3c2e905ee0acc15c803702de03b45b2c0a902552d2e0c08b4b02e657c4134952d14fe2d940a68d8518ea36025b2cb6516da191c5b74b4b81522d2a5b0c1cf26212d2e2338b4b03020ba417b82b505660ae45f98ce32632206441a8cd716ce05345b08d8299af052c0b78137016a360a5f9c14f04ba2d9c0438bf2970b22dc89e4b4b86663732594c1711a612a5624380b08d9b489c912921a8237369c065c2f305ee0ad415c814129ae50da042cd211a5209b4054811b170a0ba417b82b505661b340648117105a04940659439029a35ac54a8d5506662ca45a18b3b010a0b041af8d4f16960a9cb9040cb84da02a45c281170c82032c5988d4925aa4f4c6da40cb905a045c6b58467008a032c5c88bf7a86a05fc70346cd8d9a335c0458bf719da364c5988d7c99db54b40b08dac97ef1b3466b808b05e60adc17b82b5056604bc0d18bf72a5a05b46b58dd108ce06041998c3b17e6085c12c81f51b852fde36682b7056a0acc6a18d9308ce0604a418a95187620646c18217112e0ccc0fa83ff17e649a45fb4cd785e60bdc15a80370072350c6c98d81152a360c12c8b31034635f40c08cec8d9b0ad415c86cd011600dc6a1887d2a0e05fc0a08c2c8d9b164403f814b19ae30b427e9589095a541c6a1803702da5abc6aa81132a761b3445c88bb106a2044a4b813c8d9b164436686c90d7e1b3c966848b1aba1194a0e8d7a99af0ad415c81611a8621f40bf81890292145c6ca4c2d8b2235246be8825190e00dc45c8113112e5254b574b8599ae119c5c28cf12b36209466d88b9116e00dc41a92270116486c0b08cdc970b0ad41598a952a5a338c66d8159185a2e1466f4c2d856e0acc01c81fc970b0b0412c8b85185a05a41998cdc99db0ccc5f9411b815209b408d8d5b19ce119c0228ced263221f440d8ddd102254b4a118d8499db0ad415c817f030206246d18d0b1bbd046e136811b08ce11949e98d7a823702a46768d6305ea0bdc054803b00fe0fc49778061008609b453f811b2632520ca1a809302fe3cc440888bb104a381c0b48daf0a160a0ca0e8db49c0f0ad415c8dad1a16381a798c03b00fe0fc4977804304da29fca118d8b02c2369a08dc03b00fe0fc497780431036) (ReplayFast.packedGroup 6 0x252e383894b2511249e4938c7e975f2ebc0ae914e97bb2f74294852b19612f76657852d196d2ebe8a7814f21c52e660eb86d082af45140af8157205d2e5e60c852d183d2e569b1914a8b0b161466f4b8b931e080c4c44b8797ba1f0c3d78bea944b07540fc478182a23e8a026cc21009901c66508ce2809b0134038435984062022169c2032f020c6436c849280e34abc5ca832100e21bb416995a301c60d64a368b19144a0a9415386230f024472512ca250c4609040954b698ab62f0258cc2a52a590d66038845105a6568c073840301c6037c37686f1255e2e5415382a50c46197c88e8781198a1c9c66480a106b236847a14359988e0d649a9478196ea2f240f18b8a85a701c416994d880e30c8409582a5255e0c8416c8b9500e251b458c9285015211445b48a250f012da61908b69046a188a5b4c71b13961fb42a64a25aeae3c323c0c29f175e2e641238b8a80e30c8416c8b19250a4abc5ca8071172e0c941e28a25284e02a4a0c8ca9170e099c05785a90c46197ca9d93d90f0215f4363920716d23dd25c3c783172a2c64192832105b202a46549419144a0f149578bf1170e02bc2d44bf1a832188c8ed4be997d245048a74be98e9a1d2c8c14bdd97d22fb43db8bf0970f2e1c5ee87c90f622f7a5eecbed0f9e2f72662d589216e05448aa4a2586423314942407186424a140388235025501c695780712e4637f21f0c0a5025501c61f08321250a0acc48581d505b22c645ca942700e20a9414f8a25131a2654123898e87c30c841f082d901be2c645ca812b014a02a4aaa558982ba053c87052af8bf2586c957555598521aa2957c2a706422e9c60b4cc98786331e61481a299530f0c39386a8994f4f9421c4927924e32a43038ca6998b08d4a134c2180f233225e9cc2117a5329612e8f289943328477481571de132860a992ae98ff3294650860119450d661b8835918fd30a6ba681409843182c30389fe97a72804585860915ed2e5619083bf17a62e5494246058c0a30a46638c2119893056296852b1575304e60a85ff194d30466098c110c063282608cc11182717ec3048c1297a70c841df83410d721b04aaa83210566597458ac2a516292f3e1df834096d32da45e98bcf0ab62f7a5e9c5550aa62f4a5b4cb6b16d215445b84d7b9f9a450c6bd8e82972b1ae41a04b8d971e2e542938b8caaab07543c34a2581ce2892aa8cc67101955164a28acba9d25762475c18909ee119c2c88819117223ac04a8acb2bc9550e0ad948aaa831674960490f921e258aa89c27903364ba2424c0451091543e9138875012213d4ace54f1904228429cec1892e6d4e2e028938b0d2e4e72a73c46d2bb23cc426e8457277d132e2659670a9cb2a24ab140f780a211b407b54df8c6a05a4288826d25c6529432d4b6788ce060498780910012206491388b716cd535e23388951132489c45088bb296657642a9848a863f118454941f183e20c7aa63c53d09a5531636b86070e111cde39b87a2a7bf18ac9ef54ab87da51f2a51c4650d2e5792a4cc4f72d05201615782b11009525e2d494e4a9271644a7394f8a6c357dcb0f8fa882131e9c1e881a503564d840848146a92315041cb8782a8e71964a0994698ed2197aa32c5c90b824602a30c83524865be298dc3332cea073c98d9586a88318c4a20468f85061a3a978c3f307e210e2661d2f122ed13c62b584f08a3b1b2c362851c984f00ac0ec86cb0d8a16ccb774c258d961aec2684c23820615bc0d34c218c063092302cc210c0a308c2fe8c268c0b182c3028cc29843183430086071841185630a92b4a8b7199c3c886a528b324844a9477182da1dc2a21d275068202fc28d923290bf217c473543b8a2e54a4a35819d19e6531aa0dc4671aba2092a04d57110494f5ea5995012e8d4a4e28b937f2e4a4a4a9eac6350902501a9e4c8972a814f0601f840480bb29dca36816500ba5c9a5c2d59f17094e8602892d8a73b53a4ada539b921e44f2630c04b18c14e069968bf6a6eb319c9b9c45719014dc612d93a2a50716645fdc477092d1dc613a877091232fec8a947178f960d441ee88910e2d06a630581e50351333e1019282863f0c7c4ed47598eb21aac3ad4ccb845e332c6678c94a6a7453c12d8f12a67b0bb417f812aa5b321a4a8094349af7118402592d9103622ec6bd94b3091622a440a81b700d135ee0258461081e137453585d3103622ec91494b3128a122c13c817f0cd216042a9915122964b5c6bd52d99e5a229453585d311322044243840b00c64b6421a91372b560ffc10b85ff0c3e453296cc4870096102c031942320a24b648a4887d2a0e05fc0c490b52a52145c8a552d9aa422792649d4352a024b62419c183106508be3c48c92845708ac9c04215845e0852977c3ef29894afe10995fea56f1a74ad352a987de502294fc0bf292533a63738ce8a4ef144ca32444586321112934c103256d37ae0428deaa46b05c4af55233810651a21b9c15906e5486e22b9498a3ab4e941ff4459a44e228422c4f35817e058428b817f02853cc60288799090203de344868304f2174c07b49b588e2489c43a8005286920ce4da858b029a045c4194f2187de5a3a77fc42f10c5357645c8d5d116d381e01d8b349bbf164408b8c609bbb1234a7a94249bab204444c93c92b55336e0228cda916722cc0078b3498c3)) (q (ReplayFast.packedGroup 6 0x1ddc9f284c71732339aac4ccb919761f1c64443cb87960d1a287c7731869106638187010831113623a970a803b1004264844d08ae143c2f185b5003a1072aaac5eb2cd9536628784c3265a501aa61c0a91ddd521e17782eb035551660b480a303490b1e06a82c6a86705b4af054278a16166c6168544a81f4dcc32d464f8c56096c32753dfa94a49e2673c27119cd4eb637784d0a71f1d743b489c2a6e71d943bb89c2a6df1bc416c536388ce228462f8045244e024cb4883fd07fe19b4b3751db806e05846e54c5d82ce09a453f45738ae631728a8c2090ce224aa8a6c0e32b4543f61e181aaa16b119c04895011049373e25a83ed0a62237c43a86250cb126c698589b110f1372e136808a981358446044d7b8a2e050a66ec04b00d6180c5354cd7822e2e0242dc0b510b5223e2c184f7111d3156141825b290d30d661a8c49a28a098474180a91e5930de240889526e648ba61ac0ad1e5921860528e8280fb0154214807c84c321848a4859118aa453413090fd043a335c7e695d529ea56aa130cf2d014221848a48f2d186e453ca0f814b0b22098489b93e5095a4b944108fcd08ce011461a8092986f312462a914d10c2452413091371e5a01fc1f8869d25ba22ec4088cd71f9a01145a592d91116508c85a914b21fa414423d943a90c3098489b8f2d007630dc12b952d2bde414485a943910c130de62a914d1e5a018c66e952d186e41440938b3f822e2cfa66ecf2d19ba09b48a74cdd9e5a218462a914d0d3a098489b8467008a123445d88112642508c8284c5598923cb41308e07226d31267968063014235ea61bc6a10d3a1a5c8a9914f0216454257cd50b27d10986796826110c302847e6426180c602340228d7b1e5a098443090fd04ca2cac1ff8c3715f2572cae49227022e22dc82888252a5a452261bcf2d10c243f401c8265008a119c0358811117630ec0c08825216a57bc8a44af984f2099410b8609055200548a6828322a21794b798af8965701142338cdc90c301142338cdd1e5a0114927914f04da4f4c8a883b98506572c8ed8b2a84c33cb4022846700c6121c6e78dcb1702503c2468317117222dc44b922707fa0ffc04880930dc603e41dc820310f621cc411893f10a6218443392bb04c2076c2e493cb03c6453c386826d18aa584461b4261842e0fe487e822104ca17e42df860b002a10f4130961b18914d4e05f8161006e4f2299ad4b32a021d52957c31107b94a9e3f187a4a4930e4c1f44139aba6063428180b502722062917c8951132319c45d85812e8d4886060803d02e20b4426280f4a40f115ca199474a3b701146ea881b2b95456e210936aa22718ac12e9334a16f1a74445453b8a7e14ec2a19338a05f18d4afd4537899214da7acc43d190937f615583af245e291a6f3c3bf0fd60dfc1f44719864e1c626eec3270fda2f0a6d0c3e92c320efc0a24a478dc20d8c16246af8dd6291a355c6ab0d5e12f26c0c38f26dd25562ad83bd16d225fc46a895499c71bb4b0b4cdf827e2c32668c6ed06460b6a667c8fd10d5332607d811e998b0e2ca614cb78e6e4ab432d4cb584b25dba658d41f27ca542c2a189ac995f12b45d44ca984ea05cc3bd8d80994303bc07982d102f5326e23384651dcd314e29e84d0989b18c423588b49897045c05a915a988f08746174c298c4e11cc45a4c1f84ba306e0e785c90c56493cb749249113a0d5c9ef4beba44e520a504c0851a4202b46f3485b84b6073c9d68a090ffe206442d80910266561a5f2c22f19a2326a5eec05b08fe4e3a5e6c0851bcd2e5e02282832ad12e362c38ad896f34884ae54b77808a119c323848d2ad22e04a0788b704060c5c9138ccf012221345b2c3b901f221c2504d243039e52bc09ac00d026a561a465c04527551b0e3a089c28a9b145cbc3452b82a23bf412d8f0e89ab5cf4afc433f878a0cfa1f0c8cb1dd903a67808f3f02aa3bb2026c0e9009908b636184d481cf00cc11640df82a2056c816404d809a0c845b2404d971a3084a6c804d01be1534654838f06f20e44190807701ce2de41f2941914120f8460b8f7c87c301dc1ef8c1707c23e04650874917c9039e19094d901ce01341688077171a30842018ca9071a0e3c1c88b771e2a3d14ae18a090a552dde654804d29b20b445cb8da094132fac504452b8a56078c5bb4b97864201dc6108b970c452e362a68ca923922e340578b8d179a153402683e501523dcc2d48f590b2a1a7c65a4b8d979a0134a6c82d118421534654838d02260f945c6825b188d2f3661094d901ce100c02682d10a9a32a48b991c90b9244621f0c3e11851174649d893511fa23142e886b109752e5eb7e804c971b39e4893912b1e3a02b405091131f7a1a7c5c0c4671bb92de65ee8bcc8a572e342958c4d18a514ae296852b18952dde5c08b790a56149c5bb4b819836307c2948b8096f32e5c5bc4c4d8a523132189c3131ec9153602683910a9a03a41c79427015e152c28583e50b4d08b61168a248a9b01341c783910a9a03a619080e9025132a6026838d0722197a650cf6d02a2436263fd2a71ddd2f365f28bcd0a4e2f524a5c995133e26ec4d389b30db2252a008c9ab002200b24cdc99b133a00b25f6c66b2af52ece32294590d45252e3dc894a80ef01dc0954b9397662fb41ad8b9298330c64ae84bf184065e025f5c7ed0c45) (q (ReplayFast.packedGroup 6 0x41c68388b0f0f9e2c5a838c7c90f8a2c2a834caa9156a1f24558504d866642f2418c9270696283c53a87bf0fa22a044188a78a04b1efc3e88a5f1062296a810ca530f82297a7fac0ad1fd30fc479e4ead9d5a1efc3e88b1a9f8f3f1c3df87cb163d3f1e58987b5161d3b0e90c95fc9d5b2a8c3db8a9a9d473a8c54f87c315353a8e3e887cb162d3a6e22a86569cb31f445734a1f8c06287a6dcc461228e12326dbc83524865da26cfc9a7092a26726cec453089657d42bf4c1ba44e2284b8b49c1815e4bc2105c20b0bed265e37881fa924f3da449380ad2b6a270405091c3002e02a47568c1b011636744cb91529b3b316c0b681671b3a41ea4cbc0ad124e27048e195b507e602a460d83f104ba265a60dc25704ca09a488b8c1b22a50dbe229802913320dbc9ef8a9e9b3b526c87394392025360640c93c91035336e526835714c5276e57989fd0c1a2bda4e4c895113e226491388151176336a493c927138309b44c7c4550cb1249e1f883f30142263c5f980a9124e459474d8fe9138205a40b790c9287241a24e0ce9b1fd2461c4e492cd02c222ec83488112e9d249e4e09153131e2fcc0a580a904ca02841f9892713b60ae46c08825117222dc45d930b112e20446db8161213a41c472c8d9d1b3e3a8a6dbc8251176204445c8897261622dc2338d5d21ee433c7378db71b723a8e0ff93629b0316440a590251fea3e7c9ab92cd02c222e47da930b2b31249e4e0898f015209945f980a10056005c1f9816902de249c8128ff508c22a4c9c29020924f0fcc0158017124e3a8c76a8e6f03024cd49c28ed0924f119c1f9848707ee0fc4015801703fa07e46718217046e4ad461d84370302249c87949db87e600ac00b91f123461184549938523d927064c78bf3029602a405083f1286657c467989c91382404c761908f2872439a4e0c2b9207a506c7cf498f81420fc400b80a9131e09a462d808b029605b40b389c91382276c15c91f104b644aa4edd09d04b641324e0c0a9131e09a44e049c9a32a3a6c7f49187169643224e0c48707e20fcc4cb498fa2a6263c12c825d2265263e1f984870152263c1f88997886a28524c7c99722a611541f8844b04ae0a6c043925d0d1227244d7898f138226ea4e4c25705360a944cb925d1392454c05480a107e20fcc0dd81bf0362276c8b28e9b1fd211845c849db93b6306c8d693d72049276e88793d71f8d272622584550d12454c1f88a97146e2a8c4e0c66b232e44d460d91fe932f454c050845307e200a44e4899704ae021c0a389c113b626640a790f72192306c85849db869e0d441a589b71322276c9658321130e06d44b049c18052114c0a383f314c626540a781bf0362433c9eb8fb4932f005c0458997141e298c1b3835f14fa585c5254997802e022c505914d2c86265c4e0961f1b020d341a88a2a9b03284c1ad8a9e932f36040da8a1306b6265c54f4a0b9416284c1a98a4c94170d341a58a0a938327041a689ccac8725b41a689669b0306dc0da8a8a9393454c0548017054a0a7c153808b1b02590cb178783292205bc95989c906a6270450c81b712cd27264e48a6d036e25aab21c0170116454cb269643141e29f453a864904b244cab21d153076a590ab26c783292228340b78a53138a4acc0db8968ac8728ac1238a48876b0d6c5038a2313d2282c4e082032c22453451383b512cd360600b808b1b021d6caf787832c7358bc5058a5d06b6292ab17d62f141e0db453e562f86a60d5c51543b58dea0c6422283b5127d587e3c189db02d24b2ab0bc7830de205bc16e559f8b22567a5b2cb65109a0882b06c7670a95503e22a826b281d580e25a9582abff0fcc1f88432abf32a7c52e834b14f957dea0c80f2ab6b0fc48be41f384b658320f7c1ef03e600b294ec0fb06364a74385535d80aa5cc2778c8b7244e30f614195b8976b30f41a58363176934ae0418511283933762a280eb0a91304e0ae9314951334acac88cfe91d723ac0ae81591de124ae66e89448a7314e42a094a492070be42f98a888beb1a745b645af8be617d42d787a109021a22443cc1319451d6e965961888d711ac9ae42e38b56240c44382e312551ab639786e90fb61dfa355c93511de231449d88fd0f5a191430387f70eb61d4c18e83490d5a1aac2e780c903b60b52797c0d32b690f1e0f1864b0dba182c126893b126a23f447785cf0d5a0f1a11cc7350f09048e11c8027024523ae4758f2eabd7593411455d186364a7438655c3814e014a6a1c5170906350aa9fd003014a3aca905d005014a3ad2386c6d90e19333e37081e1058a54fc5144cc5858a333c90543298f960f7203bc32900ed04fe09f83c9198907c61cd81f08c370eb41ee449383ca182c36b83190c36124c114461b822e186a03bc10300ed1396285854885cf1bec17388d509c9015e02b809cab6b0c3451955a781aa03444b455a3a232429c888911f16ce3eeaad0c989132207944d542258dca079411243b581f20ed2958c6db019e4ac49364eeba7ae3d4a109c68304261a22475c15b02ba3baa107c20f0be60fdc016466389ee119c2c888eb2b2e1994331809511e21582acfc4671aba123aa25c3ad04060c44a25559d8c6a1a0a9aac4c5099a4d52a32d18328ca4412acdc62b04b64952903d049215a5aac89344d58ef657e490384d4aa4f549c9ca4b998eca) (ReplayFast.packedGroup 6 0x249a51dc1f51332249c51d89b316df1f444d74a3b83ea26644938a3b134e1f544d74a3b83ea26643d7921d12c214f44cf8029002e03bc1f894191322265e069905c8f5f249c22983f1002e0fd401489b70a961f1c4d986af28321bac97845f396162c4c3d78b0e8a571ee458543958dde135a1c8cd850ecd07d62f981f5072a0a941538a2307e2005c1f989ff072228ec52c8f3d03c2022c0b690ff015a02a48808e732f3641021c8c3f1071e0e421cac1f50be60a5c1528a23053e290c15389ff072a0c741f483bf22690e5651183f1147629640f0910904ba43e2196c02b002e265a0facff503ea0a5c493845507e2112c5b7832d2b5a0e5437489c30e5e0c921cac1f5124e0a5c1f8832d13c20a6422584552b5a2dbc2f9845307ee0fd4014916d072a0dfc1cb87671476287c0a390b10b520fc45e989a70a563cfa8b6c2a50be6249c14b83f1065a27841f4823f03ea1e0c22a801708960fcc311919729222f4c65280a1015257bc14f875b2a421a24ab1920104ba01d25e9ca190f9e289a1c8ca1f1e790a661c8925283eb0a5c49383f103ea0c7414c832d13c20fa41c7916d283207d214cc1f5283217cc493908f054e125431141f59fea07d2125c0ad1e7907d612591970be6249c1f881f50d3e0a641c989ab04b6440451dc23727050a6649381f50d3e092c8a2874b14ba2c5c3db8b1f054a4974b1741f5854a249c14b824b0be626ac0fa829893c3115422583c12e5107d61f8802b002e08fc1f181f5229e09648844299852e0fc4493832d049626ac2258455232e0a7c8128689048e0f141f4837d14f21f0c53e424ba32e052c1e98297124e0fc4193824b13c20cb414c8a3b22de16545e98279051a0a3c1f48fe502d64bac8624bd3864e0a5c22a801708961a241e28bd318b60fa251dc9270d3e28ea14cc4550896492414c972894770fc40158017054e07d488091ed04b627a24f0c24b064e1c6c5e186b928ce0cfc14b892707e200ac00b80ad054a0a9c0fa8bd32eea28ac3d88a2e864b0a7c344424b8496465c2f9832513c20c9c22a8017089600a45e180f31476184c6cec29f0d0d28ee22a8453089600a424b80ad0b460a7c0be81770d120df42b7814893c30a5c49383f122f20fc4348917a864b0c9c49383f1216216a4192432d865a1a7c3489170865b45bc34c9192864b249c57487b115d60f141f4924906fa28645368247053e28ea125c327232e052c49383f11b3a0cb44f090b10b522ba43d88aeb078a0c94924837d0d5e044c1e98297124e0fc41f583f3216216a45748abb14da2864324916122de460c230824b0a465662196cd9d064e465c2f98297124e0fc40158017065a049c17d80af04820c9492481f502e62f4c34f9775220247b44f44d9d8d5e0c9c8cb845327be15140b883e92c3204141e280af1b3a169a9efd197064e4f7c1c9816d0be60a5c1f888bd2c2e29745158afb2eea587e0f39108ac2f0fc47a297752b6b191450e55998396211445a53df88a64d8c49383f107d205ec1e280ad216216a457487b115d54d8e0b0816302ca0fa4b0c83bf2bf9465e50f8fe8a2db287c14b892707e23d1415289ab21cf191c3248afa943f005c152808a935728ac481ca270f86288a3d3c56f0f4d17ce15282a713560a5c49383f707e20fcc14f919722da029c0568ca513d2281c2f985ef143e439a2f9c45507ee112c1f989030d0e17cc1f4516da6c61a6c34f916ca6c7463c350916ea32f0fc41f98a23194a02b40548437156132966528f4493570a5c493919713560e4c1cb837d071e4d8a9c2c3f122f14d8e1f882a7053e4e0c9ab910923da27a44f7824713d54d5e34d8a23249b2bcc3258b0e97a70fc47a249aba32e114c1f8801700520a9404589ab07c60a9c4ed89250e32493437580f50a960f824edcbd313b526ae8cb82a7135e262430489aaa5e303b426b45f385da17ca8ffc6ef09b10b860318434845304c4859422384520b8411151edaee607840f18a56a347468c58b87d315d123a647485cc98a71bbc62951c396361ed458b51ad865648ea3e2c7c51515468e3e387cd15cd465e1f89176a2cb0fdc1f98a91256a27c28a6c56909d52c0e581860715dd240e22a83f708960fcc4815135848e29d2895c5fb0bfe27fa88bc6ff221f1cbc4e14a478612291a87bc24714f143ce1f883f300f610da873d19105063f8a812ca43148a1f0c5244ec38c0217ec57b4dd78bfa2bca150cab30c1a27ca14bc927052e0a84504940e85431154135865b0dfa1bfc15088319d5a2c4c58587bb152d0a8613583f1002e0e5c0458d12852f249c22a83f108963fd414b82f105fa1bf437f8dd72b5a378434c8b1316161eec1f48a96852f0fc47fa8455052e3cec1368658852f115432b83f1124e263c1368f2908aa4fc478a8a0907ee009422587631e7e163c15086991e8e0a941f88f291e2a095c22a844b21ce40941608eed1d861a243458297106227c40f28a8e9d87114c00b80290e5e49749e2883101ea3b0c54550e7924e4a3cb08872f1d594096493902514990a8612b892715e60a8454b90e716161eec589872f24ba4a3c4188a58a1cf58443748a5913861cd441842a185422834867c9ff03ca2962858c5930b2a45a25a9c45508a60c9c5a983e89d473a8c5878b0b0f8e2a5a847d07115ce2ba43e18ae2a0f726dc4d787c31365)))) (q (q (ReplayFast.packedGroup 6 0x14f454280d50722413c1aa836f14c51de639786ff0296114c1fb83f107ea00a43b389c30dde2a142a380d52432413c0a183552426298a1cac92707e20fd43dd87d1072a1de414b87830732052c1f880171b0a0a5c1f887830732052c22980170052051c8b0c38901160f8289ac3f10296005c6c2c0e913a309a404547798732052c493845307e2151c3bc89d107b2413a4e8c14b08a60fc40148d852432050c90989c50452292c06a8a6684530d3c11449c5938a03544e8477988a6052c2a383f707e20fd401487790722361437f9219250e1d9c0a18da313ba04c453a4d85958e035452f439187ee0fc41fa8d87072134461cc814b03ea249c1fb83f1002e0fd40148a9b132e344429e8ac3220a296c07a836101aa361c6c29160a20b249c1cc81f51536265c29e8ac3052e0fdc1f883f505660e1453c834f220a44d44be80d11b0e45863b3904ea26b1bc4159814b07ee0fc41fa832128f60b6c3b395e11a2544160a580170052441407743858de21cd41c2877ea20b0c84378814b07e229e41a790219b764a145f98f289b770fc400b895c9a230fc41fa93ad052e1e0c493839903ea2a6c4cb814b08a60fc400b802916163ab4aba92190de2050c07a891501d20e24045495d8736022c79e49159586052c00b802914b603d406a83f120be052c2298029028e037a472c0d520bd12ee3e987d115c50e6625d8915073223940fa892712ba3a8c3e887d30a822b8a4aec4bb122a0e64472892712ba15044cbd02115cd257625d916c91933a8c49346e59b761f543df8aea897712ec4ae802b002e50640fd44bba832249c48a82171a223f1c4ae81db0732147c47289970f961f3452c8ae315e61b94523853f229a21b45608acf1192126c25d51018056005c0fe495d873223944ae91012c2205c4668510192ba24541cc88e503ea0a5c4938ea3124e15041ce86f12536284a4aec1f5124e2574751895d122a0e6447289270a8239668108e5915c540863ea87d31615284e5098aeb0f762b9a509c7d30f822c6a4aeca1312ba344647283990a82245449391ad1a2136ee58987c115c534464ff87d513f12dbe3b382e92475257650986e911ca0e642a0895d122a0a5c49383f116de1b246dd877f073e47b25b7c6e90dfa0fdc1f883f50ece270c35687352042079487c834b14da1f045404a1392ba284c52e8ab516de136c5014b6f922a0c2414b892707e207948848b6f223a184c5878b050d22514a5b7c9270d362c3a509c95d122a0e64472892714261b743e687cb0a3e3f1c52c8ae3229a079429f8acf148e2b0424d886d119212ea509c915124e1f2c8b0495d922a0e64472892712ba150456d87d515e5257657d87cb15e524560fa8a8f122a0e6447281f5052e249c1f88a9712ba2a7c751864522122dbc4f881e503c6293489a8a1296df07d48cb926692bb0fdc1f883f50a822a2c3de87cf15462a6c37f86ad0ece05cc688491591ca00ac00b895d122a0e741cf81fc92bb2dbc48ac1f5124e3a8c4ae941912292576015801712b92dbe1cc88e503ea0a5c493854115162a5c3de87cf15461ab454d464b95461ef454b439991ca07d414b802b002e192c1cc8a9f0f060e741cf81fd03ea0e6454f82970f060e7c509839d149a0fc479e8a8f02ce079c880439983ea0a5c49383f122de0e6454794650e9245e21ccc3f1124e0a5c8b7910517d207d45b78a8f232e27c40f281e30731465e30c8a828733284c1cc8a4ca2df249c3a181f51d46249c14b83f117d25064015801704c607f248ac02b002e2a0c30c81fa8c97239414b892707e224545f4864b07322dbc13183f1124e0a5c88287cb15e629640f29161a2c227fa882d1090e9244128b0c4db156145361fa83f32299192e49387cb052e288c579864b27092dbe493874316dd245647282970056005c48a916f0f060e741cf81fd07e23cf414b8783073e249c0b68167232e0fc41f9910104b645848629065039e4c440508fe4a2030fc488290a1015202b40508e732202541c7db5197944e1f44511516f922a45b65b78926a163078c57d4b6f83ea3a8a48ac8e5122a2dbc4cb90b1226b0e64b0850b1932e42c426d8ab4a163297457d83f1140607948814ff591fe1a444974f3f8dd613424cbc3f10056005c014941914ba07ec1958bc3158a3cfc4c180f3132d3cfe11b925a96df00ac00b8b6f03fa07e411b892496df23945b783f12c2233440b68f3c96df245457d8a2b11ca0a5c49383f114ba0d7c0f3910916de43e248ac8e5052e249c3c189150f7e2bcc3df839d14b21efc1ce839f0056005c0fe938514462dbe1f883f31e7a079c0b390ff2142441427e935b11be02849138cf11f6d245647282970f060e741cf802b002e1ba40fe877d0e5e0fc45178a5f122a2bfc51dc6472c3d245637482970efa1cbc58948e583ea0a5c493899914762dbc4d988e50f9a1f044db89bb0dd21cbc3be48e596de26cc4729419132123964d38b6f136628ec0fa8999052e249c22a83f1002e0fd4225802905763cfc4b080ed1fea26dc3c186e909b21df4aba899f21721cd44dd80d307421efc832905f205a095c27e853311ca18ac48a4ff585762dbc4d98a3b03ea266414b892707ee0fc41fa87430f6a2fa44dd83a522f24a1c3a486eb20be034c4cf4f3f96de26cc0fa8999124e48744db87cb135d2dbe0fa899916de) (q (ReplayFast.packedGroup 6 0x249c25d8a8b0f922a5a25dc8c901fe14b452686e1152e2a0c14b84db0bf2184c4f88a8f15220c2c0f282050c8a12ea296d41911910e9629380d320f90dc650c87c914450d7658987c915d50d3e1a7898d06ba283a1a7c37106b62652155c31d077e0de41f44225844a249c3c482ab0be50c8e22a845305fa0efc36142c587e20fd449642ab8f6e1ec458b4225924e00ac00b8323069e08941629419074a2974373926b0bf20aac55a43a5924e0d3c11282c50dbe1ec4191802b002e49ac2fc8ab10557136c30981fb05550b1656287b115810aae3c4844b08aa1a0c49382ab15f62c3c52e8a03160a0794333912085571bdc3d8872314b22bcc4ff8b0105560c2c0f285ab074a57d4567849b1016219447c82c50e96173a1d2ca59095a005c01480f312f6034c821434f869e1ec43d98ae2869f2c3c3de8ae8864703fc4938a9f0f622a5a07fc3d3124e03fc7514321a50e29f207fc0ff124e2bec1a78b0f044a2b143718ab5052e136c2fc8613140650645828311040a29742d581e5044254d47fa884c844b0fc400b83f500521abc3758bc3074a0c8c97841f58bfe08141a5822481ff249c1a780ff03ea0c8429689270f960fdc1f98fc715822bcc8a6867f0dbe2ac45678b0109b61bec24d912b0b5627fca0c8a5905560794523886510d6202c47e87450b9d03fe190892701fe182c7e389270f964eec558844b052e184c4ac460b869e249a07fc92701fe0d3a296c3f107ea1bac1d287af09a112ee2d5953487c327640da897681ff0c8449387cb1f8e290c4ee914d159e1bec07f8af3124e1f2c55884db13fe5064188820314b207946fe43a587e20fd429f8f3e87330e1c92e41f5924e1f1c0fa8399074a06ec4be43a58296249c1cc91a3097617443e383910362277a1ccc14b002e00a41cc86af283203d21ccc14b002e00a46d8439187a2308a0fac1f506410a5e1f883f3092a10ca0fac29702960f840fa89270f960e442968ac08723052c1f0907c852f0a5ca0c8321924e0f4c75142978296249c1e9829707c23a8a14bc9270f9607d414b42c7ab4e29440678970852f2b0406a8a5883eb0fc426940e9924e0e440748fc70732052c16380e9074a0f8419081f5052e249c1f88a9f149a45e43a4905f019e03544b686af150903a61c881f5124e03a430582298dca192a074c0e9058e1bf41fb83f516de03a429e82c7243a1ba41d283210732052c0fa829708a60fc4014877f0e6a051c3868779045248ea3bcd04f029e40b2114c14b0052114c0a3822901424b2a386ceed1e52054c780460b872207d449385298dca2a2a114c14b0052114c0a183f1168a27141148a4b019e25aa074c2c70dd20e941908399029607d414b845507e2112c3c1877d21721cd41d0826901d10e9619082c70732052c00b802907490e4619082c70732052c00b802907220e9607a86af01d90e460fa85290722293454f82c70732052c14b892707ee0fc41fa83e117d20e9494386eb150a14b44724529858e0e640a5829708a61ba439791170efa0e56174971087230b1c1cc814b052e114c1f8801700520c841c886af0a9603d41ca83990296005c1908029058e0e4435780f508a6152c1f88a5d158a0d8406a904f20be14a457485d122690e461c8839902960b1c1908017005203b41f0829707e20e561ca917887c3114c1f883f50a961bac26b439587320da4190814b03ea0fc48a083a904d20f821c8c3990376260a1b7cae90366278a1a7c34f161e1f54574434f8f961f345714321a8320b1e0fa89271d460b1c1cc870d064229e41a783910052052c2298147124e0fc44cb87792432277c0988da3222e1e9c37887c486430b1c1c8916d06420e5415986f1222d0b1e0fa89271d4607d454d839106de282488b86f1151e0b1c30585fd22c90c861c8839902960fc400b8029064203d43778dd9222d0e460fa89271d5a2a5c49381f51d5a0e4449381f51d5a2c2a3e2c3f107ea4eb448a47a78732052c1fb83f1002e0fd401491050a7a1d9c52d80f5158603546c347798732052c14b83f1002e00a43c191050a7a296c07a8ac301aa413a386c399029607d414b8927002e00a43868ead0ef21e9c25d8735070a536c07a839516151e9e49381f50e1a3ab454b477994264da2386c1f5124e0fdc1fa92870e1a1de48d18a9b0f8a2a7a3bcc39902960a5c22983f1002e00a41c286ef01ea151c8b087828e1b0e640a585d124290dbe49381f506de3a8a2e8c4530052051c3d381428977470c3e387bb163d0dbe2fc81f5124e344416382b30de2445c756832106de0e463dd8b1286df0acc37891170732052c0fa8297124e005c55187b915163fa404581f1073627c43c182dd0632147c29e81db150a2a3c38686d90ba10c8614b83850732052c0fa8927064236ec3c1432185661bc488b80290296114c0a383f1002e0dbc55187b9151614f4077895d0642052c00b92852aa60fc41c8814f1e010e461f88f2886df0acc37891170052052c1f880170f76284c540853d069e03bc1909020858f0e640a581f5124e005c01482c701ea1bbc1b7853d09760fc454587b91bb2376c8878aa286df0e640a58017005203d41aac6ef07e20fd426842c7873207d414b83f107ea0e54526830f0db60d543c1834924da24d443382c723fe2a121aac92703ea0e64504814b07e21de455187b91516) (ReplayFast.packedGroup 6 0x1e243418ab1155e199c3a18aad0cae19148ee41a9956216041f989f303522acc1268ab502121eb43f687e115062adc188872307620a642f7820f155e199c301820528b655b48d4974712a2254c45c88511242225c110924f0d450a660d48ab3049a2ad408487ed15061f8455b83b10e4627cc55883110f5a0a641948889129a4a8c3c88a390cce1c3455742999562093455a81a9156604243f68a830fc22adc39183b108aa00ac00b801f089600a41b383691d3628544cd8087155a187c322870d0d121c7c51c424d83522acc55887e7124e293455b87bf15060c9c14f8de71472299412382a5142906a64f98ab10056005c382860d0c462ab40d48ab5049a249c3e887b715062adc1e28299078f293c0fd96c0849b2ac43d687dd049a2adc2f7893313562aba0d4caad1562183422a874302121f0c22286450cae24fc9468ab90fca2a0c0d483c70e76293c50a8a650702497255ccab1156e17bc1078aaf0cce47ea548ca09222d29ee38486d90a862a92529c9b306c2296a472c5f907ee0fcc47289da949b1ba4519d117145f0ba4af94a1d85661bc436849f18e560edc1fb83f317da1e444f88a3694330d7c5074a138e5e1ba49ee43838696248c8a2914f11121a4c1c14a0595020d3451749ff87620eac54044d981d61362294ce5915162a6c3e78a96845308a429449f18cc2199c6158a9093c30fdc1fa92f313c21b424f6c0170052267c077807093c3114c01487350ebe051c354452b8a561ef43db8ae68a5714ac571454387e20fd462944d987e20fd42a184d893bf49fc49449c58f6e1f3c57545ef87ee0fcc10785ee8f4f27143d38b12938b19ac3388b00895300ac00b81fb223a12a48f683932b4113ce2a785550aa2278c2798ad4935723fc333892e932f0fc41fa86f309a125ae5628645158125762688ab892b324944db48658db621923c7c78f2bf124b610981e514b2191452e4213940619144ff420f88aa005c012801f089600a41f98213041e1a0a472d2b511c924960158017003e00a40088645135d1e3e3c78cda922b1bf437f87f092073afc7638e9714aa3952464c8c9161623964648dd7160123267618b0284170fdc1f9820a90d7114c1fa844b07e613ac277810f0af9219618795df134513ce1fa83f3021e13ca3e6c527238903fe07f8109153d08960848225163d1f1e3e38a2b2b6a288a3e3d0e724991f1633491fa8f671ae43d247b18dba1b5457b47af8aa62b5a3bcc3190ef11e9e3348b068f1f0d8c1a88a4a8ef3089c94b84448e770c441d5835106511c362fc81090f5a0fdc1f98c2b0cc22ab45d987908def0eac1a883dc8aaf157c2ab46e588ae552a1b8c2f706e10c8e1e283228453160411446e1862228a2361c60d17e1192e18692ba8c930fbc6264089811232c2317c7bf192d18562858d548c1711dcaa04291806e5852115c7eb2921016602c822a842b0a4410a4573894e15ca084c743021117ce21f94b08a5b5b4c53d44db88da3cc225dc2590f1d0e9612e971287231b7cb5b438d8d2658d21b8c2ef16b50db62cd8c2c8573056c15c435d88de18ba1abc15d2c150cfe08480ff153e0a7c493810915d203fc54f9071161e1154015801708961a1c57d830b140618241528a2b03f2078c88e861315690c2e1fb83f30c290426493830b0212423a098c0790869042618584bb044a249c19f83c5229a0d7437a87c3159e0d5c52c82ab257229d483d85d1143e0ab4098897b063603ec0d789dd277615bc3308109011a0a3c153902513fe080ca5e4131872227740988f0686af0d5c1f883f306da125421a436d924e0d743e1836d12f601e41ab436d86ba0c3c1ab8927044a0c2c19f87c309760f141b683e906920dc4433893524da17e422a845307e200941f98b11015e10ca1b8c3f114663cbc06480cf15825c7483d436d86ba249c18587c309760c741f18a59186a0db415289aa86bb249c1858371204a2c2c112833f097611541ae4371853e12ea1abc30b06ae2c2c4938225067e12ec22a829f204a0d7615289030cb619241ae90f7078a1cec1a3837d0ba10d7692e914f06b629e21abc9270f862ac219fcb1b0f862c4a185c4bb064e1bf411283f707e60cfc5a983e905e60be41e283bf13c2270ca0c8a5f150217dc3698357156e136c185433f867e12ec193822508aa112c1a4835d052e136c30994190e361b4c35c830b078a367495341e7a3da27f44f681e713d10c2e5898a05160e2bfc52f864506160794662435d844a2adc1a4833f0b0212ec37e80e9124e0f14504940f054e0dc450f816702e605b404392b9053e44041ae9357240e1714556437189760a9c37e8a09281e0d2414f82a524d617e4a0c8017005607e41b8435d942a28e44f9835d149d0dc61b88ab1142a27cc32281e31e450dc651f89fd143a295c1aec30b199d0cfe493906909760c9c493822506ba28241e286fd08aa114c1fa844b07e60dc493582450e36184c35c833f0f4a15ec343810305110dc625d83271786249c112835d078a0fa4015801700520dc41d28925071e0e3430c80ef03f233421d2ca530f9229621b8c2bb09760c9c493822506ba1bf41e283e91412503c22980170052151407983a5157625cc57180d30a5a30543a489a724920dc4880904903ce2b6a296d08b0c8a2b6a1d2c2bb002e00a407987c915820e944bd44bb81fe))) (q (ReplayFast.packedGroup 6 0x1d843ae875f02ae0c04038808b01520a6c5d795210d121a4c0a7903a83eb0fc40268029002e03b4a6382c7041e1cd435c86c90d820c4c11581f50f5a0fc4a6382c708aa0fdc012844b060220c434f8699052e184c341909b0ec616a20fac7ad08aa0fc422583f306c20a8c14d88310d120a5c83c8613086a1c6c3d38063060e28dc4f58a3f146a28c40fa8a4086c318041d0914482af1d843af815720e90c0654b81bb12f5083e504831304560e5c1e58397062608ac026845507ee0fd422587ad060256b4107868313864bcc2fc86170da61bbc30d807906c10c062e8804d07e20fcc34582ff06020be44e1876b086a08ac01480a50e77331c1b385a08d170fdc1f985f7072e1c7c02645d18712174434589268e3f0fc41f98433086a01ec30e468b856a0fdc1fa8347068a0bf497945d1856a0e5c189822b10610e262298029028e17441c494a48ba3114ca1b802907ee0fd42e8868b25e65292345c4530052050c2e880170116051c1e48581009a1d0c181868b016206ac03c859b01da2a22345c04d07e20fcc1ca45d188a650dc01481470e6a0e5c189822b079720c449343978dfa1ba44e1431388a600a418996b9028d0c4e1528581009a0fc400b83f301160a9c9c181e706260e56052843486270fcc1e5422b8056005c00f844b07e61bfc39781a90d160e5418985810fba48641cb822b011617440fe82a7053e079c04e83cb9e323c5c76b8efd03024f5a1cbc31324321f741ca868b0dfe1cbc0d48029072e0d2430087832426150493d439786261f7439783950dfe06a41cb871f0ba20f2a38fc3130fba26fa1cbc3130fba249c345872f0aaa17e437f81a9229e4514356869f15e62c2c52c85c912850c4e1cb83950dfe1cbc0d4804d062601ec1f982a724ba5484300ca0b14c628645254397809a155418986190dfe0fdc1fa82a7141214a4979892686272934300871f124e0e5437f872f03521a2c9c180170a521cec1cb808b06251c7e37f86a387ee0fd450492f28c030e54345855507ee0fcc356861d0cfe2a4430086a300ea1e0a300c3950d161ab42aa871f124e1cec12e860122891cee5e98a228e3f0e541f983f70d161ab42aa861d0cfe1a8a300c6ff0e5e06a42fc83f707e6187433f860122a61a8e3ef82a88c031a7c30043cb87960e821cac68b0dfe1cbc3518395010e0a8c50489c3065a09da367cf4d252a3b821cac6a3072a1f6c3ef87ad0aaa17e437f872f035201341f883f30d9e1b4c377843500f201ec1b04709858e41440ae907c86c3018c00b802901ea30d43848c0d06c20b1ca614361ab4257ac4c4434b86c20d2c4ca470994a62a6a367c7dd0d161bfc39781a9009a114c1f8801707ea00a43c2854702624bc2351c3950fb615542fc86ff0e5e06a402683f707e20fd41f9834925e61dcc1cf843500f21b3c00b802901ea55cc5288971133e2b0c18692b0872b1a2c39784530d461ba435691170efa0e7c1ca46019616296430089428d47249c345804d054a282429482a30e5e1bfc4e1832d07ee0fc41fa83f3086a02a42d4876704ed1a2e37f845507ee00942258a09281e4e3c3b18a130cb2249c15285a90a51186e1f983f1086904c61f883f3026118068678af28aab57fc026452b88a6112c3cb8578879f27e44fb855313790c8e22a844b18fe42e447542f385e60c8a1e3ca09271d0e0e58d8a9b144e29e44ff834d0f224b24957436788a60fd422583f32d4d0d7e0f3911c865314ac58d89c516250c9629487f5124d0c2e1858aeb0f5e279a185c30b13aa15444e9430b8aaa156c56442c590d615e214cc44b08aa0c920dfc21313f906a61fb83f51439041e22a82a50cb21e0a026c04d1552041c5418ab10faa249c0d487f30fea1ba455b83b12da6112c24b83f707ea28249c792f30da21c8439a8a650706293c0158017003e00a40df81c11336547c4b741a988aa06a432b81a9020e01345548a8315621f5449387f7156a0fdc015801707ea0fcc55686450dba0a644f983110c120b14557867f14720eb438b8a65250e1bb438883c6858b2ab455889f30c12115422585d30b56081430f953503c6285414d8a390d0e1f1214cc1a9156a2ac43228107009a2aa454187d5124e1fdc1858aaf0bf60a7451c83cf0cd223fc48e86a2835328240838a83009a2aa455887d5124e1f6c55996d307ee0fd488b92f30de2239452781a9293e24fc9468922849b0fdc1f986610cce30ac5574107820e0a7c1528a39142a5ae41238a64820f2ad4083829f1472042415283e5142a091c0d4d25d14c9041e0268ab7155221ac553855108a6112c2bc8ab508aa2ac455686570c8a4742026cab1035209345598329156e1edc493820b062a0c6c1878a8312de293c3f582c5009a2ad4552810702062a9c4aa89ce84170a645598ab1156e1edc493832b07ee0fd41e987f114f624cc49f88ff251a0d9c1a4836914ca0ad439a820b149e1bc436882fd11ed082e1b48a65156e1154225835f142a1a2c3448a39155a082c8a88aae86d30d2c1a68a4f03e228521b3c3b10f6e0f72194cab103520934559832b06521eb43ee87e5156a2a0c36a83150e1224fc94682a3053a285451c83670c350cae1fb83f30bf2180495a8aae8653249c3e88299854e2a0a126c24d156e1f840848a4d156909360d4832b049a2ad43f3923a849b112c22a81a90616) (q (ReplayFast.packedGroup 6 0xac00b81fb020e079cad0837b058e1d046c589c2844f00ac00b8daf071e0e4c0f38106841f005c01492f681e71bf4112845508a60fc400b802907e601e40938c2108720bdc38889c30e820de41be80f481470044229845507ea112c1f980a300f2091499d857906160a94056865d0f8e3dda051c01108a6151411287ef014603bc056817c81df0c9c0158017005203cc3769611054e2c52051c011044a1fbc22a802b002e00a40778ce3054e0a9405680718cb607f40f387c71e4500861fb83f311924ad44ed40118052028c37886ef002e0fcc1fa8011048a03cc010804d092a21ac10784ef021e0bec3ef876b0eda114c03881792d8e0522038c029002e03cc384898700e206dc4b041079cee410ca4d911880230084056801081a3045c841401f95b6070454740118052028c37886ef002e041c07980d10042083c3b5876d0056007c0be88eb133e367c4d789b3134200444b089910c0e03ec18680d3119a161c83e410781a20084026845507ee0fc422583f3022601e421c80ad020e4cf405382a31e96388c76f861d16e625d42fb4107802e028c378802b03fa0084083820f0eda013403c80ad186a3d947118f1b23da097c2e494ca81470084068804d092a028c548832481470084026845508a60fc401280a3015e2c42051c021015a00840268495041e1f7c43580a30296114c22585790e8611541f58d211ec234944e1829f0ebe1a247af977f1ecd028e01080d1009a10c42fc8495041e1f7c1138021009a1254229820f0fbe112c435857904520c2c99d822b0ebe28244e183031a4a028c87e422b841e1f7c010804d092a0fdc00b83f500520d5411c80ef254a0b1c6c792f30e1108a60568f60844f114c225886b0af226ec6cf89a10aa237d46fb89c30e6a1d7c1aa894a841f0084068804d092a249c1948a91004203440268495124e14a4153832d054a02b41078f1a81a3272c3748a3301a2249c010813f0451034606886fd0d450346068923b0042041c504839701a21c8405686ad044e1ba4243845308961eb43f3875f092e1c7443585f90c2615e414b822b15c629b456e83b728b50a5e229844b10d615e4575822b9ebe161c7b040d1804202bc068845508a60fc4012844b0fce1c54588849681a3041c356892701a204fc01041078042041c09fc4950099041e09f872f020e28bc1cb41078456249c09f86ff08aa0fdc012844b0a5228243b19373020d08ae09f86ff078d04fe09f875d045628241cb423988a6112c435857906aa0ba417b801702565abc6f78df514aa362a115c021089604fc229832510d615e4504938f060637dc18580a721f9089e15a8735072d008602683f107e62ec401041f19cd63afca0d8e428043112c115802108a60b140f8420f83b628340f341f19ec20fcc02683f1072a0fcc76f8f4b27423d5a0abc159029e40d209fc927065203464e5822880e3269c4b981bb1515008601480d102ae0134b7b802107361bc42a18131002e03bc16c82f103521cd4038875f05d60bbc115813f01421cea09fc453005203440ab804d2dee00841cd86f10a8604c400b80ef05b20bc40d48735028e01c43af81f105ba276c15981db13c227b44d9898905361b645c5880881a301340ab96f70042021c2a0839b02f6052c03881f104ae1bc4159822b0e861154229844b13b603449c782392bfa0a6c34485a113b657fc30e85d30b02066c09f8f571936122a09fc3f3117222dc98592d12486489c45086cf0a6a14cc2238f651dbe3d2c632865281a34dec699407182ae5bdc010822b124e0a944184021809a08ac0ab813f004200a409880170a8603bc952808b0de2114c418892701a20b6417881a90e6a1d7c0a389ed00e226ec4c689b3132a0d346d340d182ae00a409f804d0262005c2a180ef254a08ac418892705660fdc1fa92f30e021c7a010c157005204fc0268131002e150c07792a501161bc41158021124e500c4184021805204c400b854301de4a9437882b307ee0fd41f987e715360084543870309de4bcc17782d8804325b407d89990f5a115400b844b005203bc54286d901a2008424d929d1266018c93f89e10162138cad680531b3504fe0ab86f1009a04c411584d9137e1eb43f587e7041e2a8c5428a9b12da2a5c0108933129a49fc4f88a63027e1cd44e681a916d21c0c543420f937e1f9c3f587ad02ae1bc42a0839d009a08ac1f883f3131e08e43c28721086610d42d085f900f602942a7806313fe114c05482a902f657f4097819d041e254444087931502281419a420f926e21441078311044e080414a86610e1e0e0a107ca01062a1c3a0abc04d07e20fcc0ab843483eb1a4cbcd415782ae15040268131045611541fb83f1002e112c01483f300f610cc1aa85a90b4203cc3f3820f02fa48249c181f5013e0d9c17f861d03ce17dc88680f71f75083e1fb83f5073e4e0c9bd81e725e602146de41f582ae04fc2a085a90fd600a40268131002e0d5407983f107e610cc03d81f50ec20e7c3b6938326f6270c0f38dc083eb05fc2d0858107e605e4904819b0c023f348a293d72285055e026813107e2005c01483f30626083c07681570e6a531c4cf899113322584373834b0612192c069886d100e186c03181b51992261c27889a082af083c1c483130456013422a83f1002e112c01483f301da531c16381f5124e) (ReplayFast.packedGroup 6 0x6d40dd887113ba04c41568dbf1b5e337c53a41e780221f1c56686fb01f6079c14d8a3e83cf004401080ff01a6047c388891515e627f45478a09138617e422583f304f225040f3866915de184c02641e7875a080c188919f1c06512c14281b52585047e06985f90022008407f83f707e61fc430e867f023e2bec57b89fd147e1b5410182012531047e1f983f70022008407f87f101a6187433f85f903ce1b7408f82130b92191452183591615047e069861d0ba6004401080ff0fee16041078227044a014408f804d08aa004432b83f107e610d40529004844f004408f84550cae46d2112c4612e8e53a4208420f8022115432b83f3233908061f9804d023e0fc417041e787e60fdc008802101fe1fc4069861d0cfe174c02687f7229a03cc2fc84550cae1eb41f58a9f14062c5c587898315aa292418886f5298a1b5c07d83ad040624cc404929924fe21c42e480650d66378c40288a9082506ce8d3901d23e64e848e041318022256200fc555004a115422983f1009a2c4403c84950022195c6d68021003e25da08fc011004203fc02684950fed042601080110f1d03be50d94ab116d034e02689c10aa9033e3228ae303662772010c4550022008432b80cf01a603bc084811f0fde0a943e382a7053e5bd48a7925d2c71047e0778109019e0084008845508a60fc41fa86fd0dd61f8c17984d109ae15240b8816514124cbc4e140ef819e0084008845508a600ac00b844b15d203bc58b8327161e01345e1927d10021f8c0698b05140621ac58f85790d0629740fd84f30cce2bec0f2912e81df004438280cf211e2c3c01083f101a6297436d830f01de134c0648afb298a24d443382c903ca04c2077c0110042033c5748705009a423c49387ef01a62974077848707ea0fcc28f811f15aa13ac2a789a311e6165a08fc0210e0a013422980cf0022152428f8ae9211e249c3f780d314ba03bc243830f0db61c2c49e88f50b2e153c2a989e328b2047c098c2a71405047e0088021019e034c52e830f0e0a423c36d870b12762484429804d124e1fbc0778487161e18347b18431053e4cec52489830d86124c35386a503c2199448840ef961e1c141fb83f107e610cc21a85f900f6527c501893b10a6187457d867f03ca1b0c52440d388a6491c2a48996819f00846ee804d07e20fcc24a843500f6018c079801108aa00ac00b80d3044a03bc5858b1b162e28044be8317019e296c32b81fb15ee0794322911e819f37740678b1707ea0fcc4cb859b09d62b4407d811f105e2534951829f1489033e1f883f50192135c26986f30a7e296c06789b281df0044010804d092a03cc1f883f3086617e406982250f5a10d403d80630b02115400b802901de1b543838933126a24f44a688ef100e04c410080ed03ce134c28f8657041e249403880cf14b2191452b420f8056005c0fd8759223e0564ad0420180220084026849501e60fc41f9843500f610cc2fc80d301de08943d686d50e0e24d44778bcd0de6265c28f82250f5a4dec4e187210ea60a943e341e780221154015801700520fcc076906b20e65d1c32b81fb1172420cb589042826308943d683f1248e14fc26985a10192153c09882df06360c3c4bf8b48826304c443282a503cd04c652f896912fe0b9408f410783ca2192077c01100423774026849501e60fc41f9843301a610d403d80630532280c2fc83f707e6187457d85f70dae080494c40d39bba1f9449381090b52169c4c1853f0ade41ec0d789e280e325ec32289768043034c01085f900e2004422982a7053e0a94077813102121f942a283e5020e02b47b28f5f0ea230d2083cc350bf20044098925d069e114c2a2804d07e20fcc3e387b1020e05fc21a91b52392018c05485911dd6482a098c227162d041e00b802b03f2423c49396392c5e0ed453a8a6d14ce29c453c89ef0a4e1aac60c40f3892a04c2069c0710022005c01487e302120a7c1528a49145608e4069941901ea0df41238a7c81a7004403886ff004217e43f18109141208e40698bbd0099034e1528a2b054e280c858829f14922b142298983041e0c5c514884f10ce33a452e86ed071e270c2a58a1f064626da010c07101a608e407980110056005c153829f054a49743e381f90042383c708914f223a041c12c831d1456288c4f48a27140e283c16a834f0632111410183b301c624cc3bc8871022a259a11cc3c5064e1f8c1f44107a7060d7a069c3f107e6034c107804d00f210e2069c071078a004422980170052041c3f282a502122b1458780d314ba0aac95c81470a96022c63f89b681a71f94084926b00220fc41f9804d162e453424a813115aa10dc879898301f6018c50180d30c1a5742083c07107ca041a115d1e92342175c8f74107878a0044493908f0e320cfc3d9407181e601c400882a50f8e041a113ca03158a292451590b105a5041e02683f107e612545d88f6481e70044077c455054a196a051c4950c3501c602680a30262004411280a30fde004430d807b01de004422a802b002e0a94054807081df1bf422a845305661bb44e1874106f203bc67140a38146004411287ef08a61514079820f08aa0fc40158017004a041cb0d8b110bde3a6c03d80ab03f636b457989fd15de180c2544107802203cc10783270dfa08940158017086218643888ad3041e089c008845508a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d42108d4f0835013634e92dc802f20e48c94011802e02b40084017802e0fc41f98435015200460088fe88057118463395c4804b02a479e401f814a3f7200bc01f004a005c0158a0913862aa4552801108a60fc4038402b803e2a940268ab30db22ac40158017004a004407487ad08aa0fdc1f883f508960fcc6ec915d0e0e270c499893f0e4225349468087156a028c5329287156e2fb451c824d22f655b407b83bd1fba02644e740a3956a004407487ad08aa114c19787410fca2a0c18a86f6810f005c012801107e201346ec89c3156200ac8bb80e907ee0fd497987350fd644dc5328a8306d2188a026c017004a007c552801108a60fc40268aa91412270c038c0710e5e2ad42a2852722e501c6554801101d20fc455b886b154e14ac2a89174809b004407487e7156a1f8455b87230fda2a0c1d88ab108aa0fc42258657155a1914026918f00e21c3451c86890cd6464a038cab71562004422a83f108962abc34186672325013655885f90099005e35f86b9002e0e5c038404d8bf617bc55740179566005c1878a4f0de201c200bcab1004a007c552801107e2013482e801700e32ad4558801108aa0fc432b8aad0c8a45e2026c01101d21eb455986d30e160fc4558802b22ee24d4462893b11fa009400f8aa507ea0fcc06484bf0d62126c0268aa7156a13ac2608aa90ad2082c311404d819200ac55986b90da6004407487ad03522ab452785cd020e191c4f982a3142900ae559832b0541005e35c86bf002203a41fb83f10056005c1fa876b271e4bcc0d48aad149e03544ce9209142a07f451d402980a2324c010c1890cc5007e00f8025002203a422a83f127d200848bc40259562004422a83f108961c0437f95ad155e2adc3338de0804300440748aad1562191455a86ef0ebe28244e1401f802211541f883f506aa13444cb86570dd645e400f82a30f8d007e22a865700220fc4015801703f6305c311911d231e24b45564011804a004403d804c8023013405180250022008407f83f3009a1fdc400807b0c32329c00f4025819e034c043804d0862004401080ff023e1c443f9802900e2115432b891508a60fcc8ce8dff1d6a270c012804b0f2e1e542a291d123ba472423484f701ca029c80240e587e6467404892a91031033e010801101fe021c3f9804d005201c4069811f0e22115432b891508a60fcc30d80a51bd6270c3cb80250a8a46748e491d1200a46d42c193d6804b0fdc008802101fe034c08f871107ea021c3f9928700e2115432b891508a60fc4012844b09a2135c66e92350212453a043c04d07e61154008865700e246742c08029092a186c05291b527ae4012014c07101a6004401080ff023e1c4422a8657122a114c1fb83f107ea009422583f302fe00a404387f3250e033c27580e501e6280c4f783cf13ea0d4470684d109ae48d48a740e581ca033c04380710022008422a86571516154c8e840f386220fdc008802101fe034c08f871107ea021c3f9928700e224543d68a0913861c84079813106a204fc37b86dd144104fe0dc8ada826300440dc8ae881e706e453640e581a6004401080ff023e0fd41f980cf09d60fdc38880870fe64a1c5678a8715aa27dc5668a69075e0c4438b40cf8042004407f80870fe605fc069811f0e22245422983f508960fcc2bd879709de0bdc4e140878022008407f811f0fc200a40bf807101a61c4422a865708a60fc41fa844b010e13742bf91d10ab62b1c268859f019e0132043c58101a6004401080ff023e1c441f883f507e603942ce859f09d62572014c029010e160409f80e587e61154008865700e24674026861b014a46d48028acb2e8d021e01484ad0022114c2a2802101fe1fcc03880d3023e1c4422a8657122a0fd41f991c91bfe270c3cb84eb15aa149c564402982fe01c40698011004203fc08f871108aa195c22983f707ea112c01484dd010e1fcc2bd928723a205240c190da810f021c28f84dd02fe01c4008802101fe047c22a865708a6112c3f0857f23a2156c55b84950b41021e26e84ad02fe01c4008802101fe047c22a865708a6112c04387e10afe013424a80cf8c3602948e881892009021e038801108aa195c2298545239101c6043807101a6004401080ff023e1c545d3804c810f01c406783f301a6004401080ff023e0fd41228711122a1eb417b81031386021c57d8acd13b22afc07280f30fc2255455b40e5957e2b340088afb004203fc2298adb0a5615142a987cc819f034c008802101fe047c388845307e20fd426884d701ca1524079804c810f06fc2e4801100e2040c3e3802b002e01340798127019e04c404380e303f63c6a067c011019e0dba0dfc07100f20132038c1bf0022034c01080ff023e1c442fc891507e20fd422583f300e213ac27782f7021e270c39087970fe64c1c2ce84d1009a186c03180a91ebe079c2e385b90b9225ac11184af109a347c691880a83cf00841f08a8e837f00440df407180221f1c069802101fe047c38885f90f5a01c454f8a0313062bec56a83110b921bec07d81e704422144429888d04020f744398349036a06ec15689e3136e337c53e420187ee0fd41d883ab06422c7a0f3c0111406080c14d8a4880e3004403881e7042617243228acf0df603ec0108a97062e00443e380d30bf200ac00b829b1486080c1d686e1109a) (ReplayFast.packedGroup 6 0x21ec05b94e0804b00d401243dd814a02a496688b707ba18d476f805125b232042408f6087bb4b3445b88a1244e22e444b80a5015211841f783f507ee16ec1fe8d231a3e3b7c1ee8f6687eb4b3445b922707ea3c92158c1e505621044714804b259a22dc4508a6b0ba610c47bf86351a4e3b8c96c8c8109023dd2218d2cd116e489c2438053293a3b8a208c1e505621044711863500964b3445b88bb1142204453585d31a4e01ac76f821727a6195c14c861d04d6284a208c487259a22dc9138f6700a6527476f43f5a93a3b5a1eec05125b248a4aa392952bb25a2c33684fb10f10ac613693d307ba447415883f51d650ac623094f90142400c8ec8eb31bf237ec15843dd84da118420883dd0076104e53f84090cbe0eae0a584ad07550f76050826d07ba3a3a208c461090e0fe49668435116e489c05083b12e9638ea1d8c8bb1022012ca0283b087ef2bf496643f584da02842c8846107de012c9668c61117222dc45d8117023a0454985922711422044535958500d61be410c83eb14fe052c1f9915925b2046ca2743f3829609b423083ef1f32476c7d783f189fa26c21f5cfe320c6541c8ed90c287c3394ca0d91db1cd10f762c8846107de012c96688b9116e22ec91388a1102229acac294230df20f3c630806b023a045410c83dd216a4b648ac811b035e21ec4d888d709f213821eec4611fce3e343b891db1f924c8c7d243cf9f6e4104a0d91db21410f2e71891db1c6507960f280a91ebd0ec645b88a126f210420f2cf5f03ca0dde13693d283cb471c0f280a11ffe3abc136808522e600ec32c84090cbe18e431b86ef1be6472c36892d5098e045c83e41e584da121c1fc9119014210d47ff8eaf00a24b641e291cb128a306c4068895284656ac1ff907d042e078c3b88c090c45070631a81c11dc20ec496c88b71ed65d1c18085951ee5070669385d3044a16542c58f73263a3daa0ded5ab16e607940f181c1037a0dda1e3d2271142306c9149547252a576410488d0878b012c23088b9116e22ec44b88a110220ff41ff958516e6508c2e5970e877b38f44c58f94876f3cf401a8f62876b12b414843b3a6b20d021d8c05125b232042408f6a848b22ec40883f90096501412243ada87a0d5a1d5c74329250e9608b8c60873f174c112439d82ba1e021cdc15d02a239721cbc74313f50e560258c6114d601ac08e85ab040a54d21c9ce79131641121c7c7890fad0ca602883288713490cb2042718f3216a463341ef84e22e6432e4011802207ba108c01104210e0e008943a86fb0044ae6437b8022510a1b7c01128610da6008864286cf00449db4361802250321afc0110cf90d76008873086b30044aaf4355802248ca1a7c01128910d36008923e8697004422e402d802200b219fc62b2c824c4c190432da8c22062195d2272a6d0ca6141863108d50c9612c93a286474f64640409b80224edc04d8a7686431a7490f431da4ae22849da967d25290c6e65593ee86171a7418542d5a49e0c3460f82d4849f093c4b1431982d20314a9e431789922ea218ad49d2a02258a189cc6b27665d0a187c581277d0c3661b924e8617123445c92d122250c2625a8530860318d426d42f78e9a163ca0442f5a58e1d342c7957085e73664ac342e98e7e0d12172c4f70b0614ca170c00b2c7d0b7e92a93a707fd06fe0088635090a01fc32181bf0bc2195c9f494e52b390b6634f874b2c0e251216bcd3122950246025850b1126166c04893be85ab535c8a5409182fe137404892bd2b090b4e38096e0859309a462d42c78c6a121469395ad0bc206fa0a9c8b9116e22ec44b881107fe0ff403581df2cb504e60a98138858b454c15ac25903610ace2a99584856311841f788b9116e22ec44b9227114220449148a6b0be619b443a42af84b21b32155c43b1a610a8621d909e8533012c91388a12b9659f4535429796da08249fe8b81062e2d92142c5fb14d509fe44996fb2ca103ee23083ef128a2db458e958327fa22e445b88bb0b56171c49794af114220444808907093a56145b988fb11aa03ec3fd4057a8e2015a09fc26713025e3411b813f051e33f2126c0750efd09160318487116e2284b808a6a844f09b4a9684350aad044601c826d27e208dc64181108447142ca974213acb60d74b33420f839e096c3158bd12c81082e92192d104b65174bb792a922260a043969620840311841f7979483fb0ffc60d889483f711844a28b1d2b062db445b88bb0dc616ac10288a11022173c9fb951116e623e407d89de83cf53d450d41bf8c6a1214040936c83731d4432893092d4506d634b888a83630a0c5bc93a28353011423388b71176489c4088093012256aca12827f04f603e4916413f890a18d44c0828f04ce08dc34482a90e5e137c3ef928e826307e400a81d70de61b4208fc011017e00fc016411b855e0ac43fc401f803e3a3a086cfb721fe527488541098d421242083ca7f248e2ea2081c2611d0503fe0568f5e81e718dca038c2481d3046c0dc81b503622cb2072c16f2a5a01fc28880ce81ab1d2434f8ba9095a03543288441088e123c9a0852e81ab244c96d9251117e0bd429740d3829e0e92067c011017e00dca358143253e06aca438103021a505416b80ec814700440b28511017e529494f8a77006e48cc2a494cd0ada521cba981aa810f50b43bd962a80e3)) (q (ReplayFast.packedGroup 6 0xa94074455b8ab60c542b742978c4e11843498963117e246cb6195b3151a0a5a2b7c48700a615b6ad98fba8ab707f489085c90aae10cc293c0a91d6d07f60509006837b0144a118117101e20349d58c87112e11641fe40d5804a03540de91dd223e02a475a805103fa0f168418313822e4b520fed52d04ae06c20dec02501aa06f40fe8313015254747474313890e018c136952d024e5474031843500a24174a118117101a306c5ab41fdaa3a45ea0dec025090e0fe40de855304da02a4a9684351d663934ab7950d186a3ae41608312837b035402892d90a3e156c1368527078a07f4ba389451836197cab7880d11061d0c0de82608a4f147ca8685268ab744842ab85952a2a47820fec1fd266d155e02892d927ae5d1c1128185117222dc44b922711420ff41ff92292bb216ec2aac2091252234c2ee40d581aa14fe243900500a6477206ac53f2a2a0352207c0531f25035606a84870152084e75b80531c75035606a84872a3a3f74029917a81ab09b428f952d042654b428f854f078a5d1c2c080d5081d154e0548e768a7f121c7dd80532241149e891859507ed084e243852700a6084c2ca858b2035084e025846107de5d1c6308225117222dc45d83c5022e1be42ec889711422044a7e8d4107fa56142e581cf0425149e25d85950b1647e225dc04b08c231841129747022e22e445b88bb078a225c450881129fa0ff4ac2806b0b965692207c04b0a3e11841f78487078a122c2ca9153081e014c7cf82c102b2045c25d954d2f223ed2207c0a1204d09d63bd82750cbd0fde02584612e8e089463088b9116e045c44b88a107fa0ffc20786e328a9081685780531f4103563bd817309c9009601280d5040a149c29f8f1b1ec60fdc01a81af1c450fde1fb8f3c8aa31a7c3a496072bc909c6138857e8a87114c4a24205804a035476f80a5004a035476f853f0a4e009406a82051c460a3c330859108c20fbc02592cd117222dc45d92431142204453595850ba61be426e937d0d0a1894a71854318c201ac08e8115043213c22a1c4871dfa565c78f8799292d08162c8848700a638b469d8f251a7a012c96688b9116e22ec63092431142204408e811514d601ac102820e8a7f009406a8f5e8a57073c12d81358c56490c09a88788a4f009406a8f6489c3317461a43f78b920fda1b1c8b911824c2c41388450a6a03741b181ca89a3506c85a817f09c111a60288591232604949eb92d92836426c0bf91f72a5643d2196c0510b22442409293d725b2506c0bf84ea863b02947f240d581520352067c0cf14fd082e230968483cb33c40c0832c81ab079488e8469041601440d78ecd09a22d9c74a8e6918ba3a1c0d7859104be0354768846118aa18ac76785271d8a1e6418e94f88417447410580a11c811346b6f83f68417164423083ef00964b3445c88b7117631844508811023a0454535806b0df20864268852b071a1a4c1f7811b041514ae37c924309e3046c10744d1814240720f2c1e508d213442788eb51d1e14ac62e8461020614be3a8815d195e524a295c05116ce398a18ec31d116d14a6b95948903fd149e23083ef09ee5344b9544f180a24b3443e950725b222ec0bf8811284606bc2758315035e014496688bb1022508c45b887d02fe22e496c950708c20fbc24384f10a4e412c8238517090209c414c452782fe13cea9484f5295d13c623088a12b0a137424390af2156120414c9517190113be82090a12a56441a0d7d2cd116e489c91488a114d6082437c84612b0a22ec40888b9261621f40c2818700a24b642c883ef2b56509408d821b035e513a275d049215a54ac89644e1a0ca4314a95918a89a311a426884d9814238ea26bc7512605103637c86fb081913461f7848700964b3445c88b71176490c450881114d61be4235849300d601a410d8219022a1344029824f0d26358410544d18142358410744c1895a2efa25fc161095302fc94f8354892702847dd4491a13e12b4b1b446b81424012234c3f522323abc028846123924b6422996f112c657542c091cb238a12048e6879909b6115c9df857d09ba05fcac292bd2965117624095af25f5114e02892d908c20fbc45b88bb244e228408d88112452551c8ac8a6b2b0a56ac37c8209043621ec48488d709c21ac424f8f210bb90f7608b939c8563028471e41e588c207942c88125259a22e445b8897244e2284158808d00a24b64a0d90b52452551c94a95d902fe061c10486f9076a0f749278e5503e254ac76342b183ca4b3445c88970562493c22984558142390a229d2cd07f21184243844b886a0ec2222ce4300a63b4a21cc63310f10ac696688bb102222dc45088b9112e164415886610862028471a443180963184535806b25020ffa158d2cd1176204445b88a11172225c092859108c20fbc24382b100a644c473e8dc71b925e4a0f2c3f500a24b6488c81e52e8e10c42e495b3249e10cc7608c371d7510ce96181b7119510c602892d903ca5d1c2ca894508c23afc1e3880d112a508c5b983fd07fe04540db85cb082352cca2888a6852f01444b18693116e55a4913829729650fd60508ffe87bb392473d952b1cb50ed61f78c6107fa046ca228bc085630fbc7e28e351f863e241278c6107fa3e8408983b483cb22e41e28897249e3afa012c1e5056202a47b183dd004902de0e7827b001a) (q (ReplayFast.packedGroup 6 0x3b7c54a823d04ce5e344c08a9d01ce075c2fb861d28321fa4a7c82a9065622da088c837259900a601483e10222121c1f5c0a9299104462c884611dfe04445d484ad29f222e445b88bb2616489c408963707d6527477f8e430096508ca918f9a87d71184a7c88bb10223b4c81190f50096508c85a92d9213605fca9591f687c300a48e391c9022300e4139941f2a465e344c082370d024a949b78a252e9100a624383eb0a5600a40d9859103b6507c1f0850f259a4e8445c8fe3024a0fca014c3ef022211a42b7918b00523f922b7c46107de049496688b7244e22842b78051283642d496c9229252a43a40bf90910cda51fca94456fa59a22dca5590168a570fac2958111201a4e848f1452ba3ca4e8480743eb87d614ac2bc856f07c302a474a8e41024a0f822cbd191203e0494a0d909902c243c22bcc1110adf02a42abc5911c863a5c9eb812502fe07c4a958e5488d311a4811452b87d614ac2a1c0a91d7914ae8e48111890e02a408843eb8a9e076c2438063009614ac2c892cd01aa22ec408942309a204441f544d189a23f92295d1c700c6121c08891c88a1f03548c44395a84641f2029c0a1090e014c7b3430d8c62538a17eccf31c950b167368cf31d150356ba388bb102222dc45088b9112e0fdc1fe83ff09660e52035c30305fa068c97e403582fe1e242b14025803e3d8c012801f01aa0b140358f1b061a3cf476f8051006a136696c8f60806b00d42308543012210be34f8f68861b021479e830d1ec200d42c58c61022e10469908eee861b0c3401ac0351c450c36242850b04b634940408461061a16042ca93391ed21dcc1b693bf0f32224c130854709ba350c0bf814b2b0a3c1ca3088a2861b012c23083ef18c2122c08b88b91dde14acb5f8f06858b01ac04282c51eca118476f830d1e7a3d84217932103122e4408b8eee861b3b7c1b78f3d085e3c1c99094391ddd0b161628f62858f20cc77a42c5858e3d92035c2c50822162c78d806b1ec20c3476f406b814a388c046924f113e205444a88a1113a2174330846107de012c5b9806b2b0a047408a82190df613c2208d6472e8d0b167b182c50b2a162c7b084bb1dbe3d941808f68836f162c0de9425036e045420844bb81020da47b242c5810a3c6c330851f0aae12ec16284ab814a3b7a162ce2b058e385206ac01f058a0352249c25b27350b167b38f1b18aa3d9c243820d1dbd035600f8f65004a007c1628f6701aa3c6c028842f2ade0ad413042c581aa007c0128f6500a24b641628f1f1ef255bc15a914a858b3c6c7b380512ade20dc4a2972d183622541fe84ad17f20b12217c3b71c45035600f80d4837f16542c58f7a81ab121c7b380531dbd007e01280d5037e007c217850f092602a402892d900763ac418b9321059241fc093914b05ba50e408b81590582435c0b48b2689270144229d2d922e910be0df801f0af202a426c80a12002162c9908c6105ab045c7c9424d84da54b200fc1bf010a007c126842f092600ec164805108c20fbc61a845301524c8403f850b19de393418b885b27020b54731445384be01fc1ac863d0c4a12041b4850b08c2114c04882d92baa381418b85810efe4ce2249c56f08c2114c04896f122f910be03f850b010a4474881803b062e10bc99082c9186a124c6708e4904ba4e040ac84c303ca0c6472d449388c2024482191230d3e5e6a16ac4c3063109360df820b00fe0da40429179264201fc1b482d523ad007e0df8085049a124c2cb801f014212aa217c42f04825c8c698459780fe11841f7804b0af20c5c99080a11ace3e4c0e7825b2702508c08b84c3101e318409a8581057e3ea22bcc0a11fb912ae71d8d67200610bc698424d80fe0da40df8085090e082c126918f203a384c698809f08750c7618e8e96849b021412682d580fe0da4285846107de38048419179039e34c418b842f27023ad4261804b2846203c406800d114202cc2559584849b01fc1b4932122f106fe0df824d0a1e15e416a81732dc915e6330857900a24b6483f80a9037a3ac22bcc05125b20234a9680e504ae02348e8936121ae1dc4a59914b10320ccc0a78553906a490c09d450f80a20ec696c911a849b06fc03f8369049a447418691d6849b06fc3308085049a0c341d89043037a154a1d8c3f908c2121ca96846b015209a42c0843501464f5cba383b10302396a126c07f0902142c91783690cc2021410583fd095a143c03f83590c7a0da4285952d08d6598c134859b0499143e28782bf0b02155a287d0db16c2420a105c07f06d2447a0dfc1bf0416124c2e494fd01424002105c49304161a7c0509009183e143ca13446b8902142c97d807f06b218f40b793552a6506fe330851f0af211ac0df953f0976162c8e741bf810a06fc1bb920a837f198428f84bb0b1640040df91d088d701fc1b4846a8af3021488e911f037e3eea2adc14f03c9132e99f9328842709740f241fd983e452a0fdc1fb27f906fe31a81bf090a56b206ac02501aa156c0fe821318aa132a2b7c0a91d1d132e88180a90d2639dcbcd84ca842702a410981fc881f285c59342138ab6103c24382128a4f2174b75440f8d26121cbcd85272642103a293c0531fb9132e990904283fb156c0fe91210a4e0144230806308a64b64aea917b23a6160401d850b0996049c8429439022e43745c881692bde) (ReplayFast.packedGroup 6 0x11841fb81fb0b2a0f1c406974f210501ce74b9065218a20cc8c54029a09e5e6c73f4011827e041c012802901aa3d8c96684ab116e489ca59817f245209e423088a11aba3f5c04292950ba61a1478386ff047a00cc30f861d2dfe497411c82a900e601e4008817d19c6576c0a04011810602fcb6480110dd6577209fc0250052035409f8487011a02c20d9c4810a2e511a09fc107004a00a406a866103b6121c09f8e2900964b3445d881128463bd416289571e8504fe08392cd004a00a406a8edf004a00a406a8107027e06cc45b88a111724c2c2c8846107de121c2428237051e07942e98a6b0c5652bcacb94e309ea389c70c819b2bc6484400d80432696050c20a83992d49079614782370c3a187cb7f93e5098254820dbc62529c506ce45d8811116e228445c88970b2219840ed81b31c2a10c476d41b39176204445b88a1117216440ed846107de0a3c0d98e1f024a18ac70b94e32b2e3864713819b2bc64d64908925d00860e7c34241b3851e225c2c8866108c20fbc0258a6b284610c42e98eed26fa1a14315863d29c6565c7808f412bc61e841d9413f804a00a406a8edf004a00a406a813f1ec904c61fb83fd08661b8c0db4107804a00a47af80d5815206cc06a83950cc2076c04281070262121ca64413180a22d9c23083ef29f242d445c88b7117605fc44b94af1142204427a813121863a54a9483b48263164409284311ca654a4734410784ca00e403f8461046e041c132813102ba09749668751046e22e445b8885244e48a445e827905765b6c1544131a59a04c411b826500a200e423083ef117222dc45d8897295e489c450881109ea48a4a59827902fe0aa4a9481e505fa059c0a2814306f258f217ece7f2846413a0f2c5910cc2076c092843105f904c6966823704ca01445b385910cc2076c45c88bf116e22ec44b88dd244e2284408922904f20aa41e981312dea07948648e5f0d3e1d243ec8789053107962c881db024a10c426f8e46826322ec40888b7114222e444b8e5d086242ca083d523175222f49bd812d095a041c09894f903ca0aa425288b706be0a621cac1b301aa02a4132846107de0e540508a7f0756390402592cd0c5622e445d94e310223ebca1181611f310eae1328a7f029602842c884612a462ea425694f925ca0794a4988b9102a012ca11875126163e2cb1b8c5d1f0d0e5605092cd03b61984315859100fe11841f788b9116e22ec985889729c6565c4508811072a012ca1184311f1a3e947f0848107050e5671c8cd9024a0f8471841e588c253e445c930b0b222efc0f28cf30205079623094f911724c2c2c896371cc506ce06a83f50366471c054826500a2548c11b88bd020e0aa413c9229103620441ca8eae836701440ed81e51c12382c8c092d923c6150c33084610352122c61b843307fa171c22c81b283cb02a40f2438d84ba156a0f2c1e51d5e45cc33081bd20f90c3e5b6979b0df2417c6c880fa83cb0c3c26f8e8504ba0cac5f98e6502960792187c05125b2198423083ef071a1a7c19590d519e2206440d9227295e229445b84f52bb2122c26e91c5061e47321c6c46107de12345b688b9116e1be4a57922709ea33c4a59817f2a5242fc6d580fa836720340db4111814a3ffa06ac461022203540d983ab23ad06ce06a838d02221644046848727e6463c09281b327ae506c84b817f2a5643ba06ac38d0222118406a94f9116e489c914827904ca08dc45e810705510356641838d0222076c0548051011a4b6406a85571d8d035623094f9117620442c880d528461342287c5150c7a0d2a1d5c635283e4f941d589ac871b02846419004858b4b3445d8811116e228445c88970b2210c2088cc83239101a699f89a880530094029802900d23b7c7af8f670b22143a034c11100d20b1402891c70b222d9c287838c87e739a4bcd9036871b43c45f980a902c23b3c6ef9098858b11841f7901f201a1a4c1c685912bca3ebc45c8cf326163f44100ccaf177d01a60348051040216445b3850f05890ed6a119062858b164402891910b2e43c409293d725b242640bf92ff23e9080618a91ea80d311841f7901f201a3f8c6ba838d024a4b347cc88b9116e22ec98588971142204403480a91c810446230811127ca12b41da8051040216445b394f9117222ec9858811177e0c5477f82c52846548c81d8c5d20ad0ed69f284ad10c63bfc23084871ffe1644a7c88b926162efcb1b83b50d26548ca908c5d1c665e6c7c343b59f6631747ea411182220fcc2c883b50a1f20dc89e44699cbe5e6c81643b582220fcc0288b67044b02a4104c05104123a6486392cd10fa4b6445d817f231a204428b94232a52419a104c59100a20494966822527ae4b6445c88b70df205fc0c28187112e489c45092292bb208241da8e6d1cae54ac76443f38222080618a91ca82233ffc08880a908c2164489e88bb10220fbc1c682011c723e94025942306563e32100c6930c4e11842c8913d117e246cb6188bb102222dc45088b9112e4c2c1f7838d024a0f847188d4104010f860348e33065705845f940698b22012c1fe8069095a044cb1882911a8e3e8c2f984d682233f9c08880a91c89044696688bb102222dc45088b9112e16440ed843080530094029802907c20cac7b68f7f02223b8a1f0cf831ede0444772432b804a014c01484611ebe)))) (q (q (ReplayFast.packedGroup 6 0x44409d94af063901e603d8461081602a411c80a1002253e445b9227114209cc09d9559049a4fcc03c427384da02840548e332b1a4f4c736424d9c8e40a40d78f86847309b423083ef09fa08e453f814b0b2209cca7c42398152027c03d80a128363e3471c813b8b220e92088d4af20c9027e2058011022204ec109809f01520ac204fc0a9081600440289557011a118404f811102762a4c109826503e24f4c760413b80f640cc09d807b19e2206c9138811114a22dc49580b88427084c6dc4125a44e33c47ca41118816004403d846129f204948a3811103f702a40508e30822301eca0d80a91c8d027e2058011013e0444054807b027602840fd42138096508c08b880d2756228414241fb9f7a38f42e2967a827702847ca4111813e102c00881112152318c0548e64822301ec67888191036225c40893cb01520e4a04fc40b002201ec23094f9024a22e48a38897279640a4724941b013e3e22064c051063502e60548e4e80f701ec0b7803701720b245f980a2817301eca96825702de00dc243840b0222018c064813b05922fcc15180250bf21a742fa94f70c5626142ff93210171032608880c900f654b412b803708c204ec16480a1229e084c0fd93211fc9084e99090c483f7520c40c88352486041a09dc04b00c601eca96816f090e102c1fc8bf3054600942fc8db9086e30442e98a6b114622a444b881523a904460548111027607ec990807a83f7102c03d816f1cbe02845f98e3906e6009209dc07b02de121c20583f917e600942fc869d0b7e10dc6514111819201eca968257006e02a473582c90142453c721814f030233c419985531031041e0c08333029e04ea064c24d00f502e621b90a121f2053c5ba407b842608e406482f700f6044410984870172102c4ab40b9842608e406482f700f602847ef407b8152041c050839500f6118420594f91176204445c930b0b22121c0fd8bf30296058405c952109223e8a05cc46129f222e441a8299116e22849858591027a390c6bc8fb12b0a29ac2ea80b883f707ec1d5c13d18690e56134816d14fd07ee721942b1f8501ee205803700fe121c3b8807b1b9609b40a58161014230d423094f9117216441f781fb08c253e445c8835053222ec40888b7114216441f7839516da5614a1586f90baa02e47d0439587e238ca0fdc6971362111c27a84fd03f64f547d941078756028423094f91182211445d881111724b442c881db072a0fbc7f28e390d3a17d4185862b295e3f24a7184f502da3e940839327022605fc03781c50bfe5b421d5c395073f02841cccfe51c7253dc7db4395806e11841f78dcb04da052c0b080a11f4a16441bcd4f909fa09ce4d888b883d7012c0f5924a827b164410040b9906a4c2c0ae83ef09fa538cb1b813d2cea14cc31986df093602e491b40c98472084c230848707de102c06482f704e61d5499a88b902fe0604a5784f52a520de485f439181523a42139c273019208e410984870816460c1bcc0a912ad0dce0c0933484e70bdc0648239042600dc243840b0ee2372c054816112ae44e485f8cf11032206c9138835114a22dcac68109230a461c180967522fd01eea0f827326d64f944ab807b1231032605480c886bf13d41a540c985ee0d7c11c8213090e102c1b9895708c20144a0d92d9011a0324268943317e6058418590b286e7014411c82130192121c205837325b242d4a0d817f12ae13ba1b9c0510472084c243840b25b242d4a0d81af02fe255c749952b1cbd0d7e02882390426121c20582f72aae02a41af941b27e6255c104435f811a00dc06484870816372c0b0941b06be06bc4ab83ce86bf255c72f42f788160042162c0512aae47bc89393cb29ae30dc8f24239815208e214ccaa11a8d08e6230840b00222a4c162840b002208e42308ebf1b72451caac86a110d247bc8f891e50f320a64050900e853311848a397471b72012c2198299101a4e92162c40b002208e423083ef29f222e444b829705771a7413ec5bf07f64b4413e42978816004423094f9228e1154230840b002253e48a383f9011a155c02892d91d8d09f63158ae5295d08e62058239002209f413680a11c7a55649e9901084fb102c0088239006e032423083ef0b2253e445c91471b9609b40a580a107e20f2a11cc77108161184028801123b6555c11c826d27a63b04872975119e108e6028955725b20fe403f846129f2506c8a382091cba399c1cd863509020c041a58e6f09ea0bda109c40b0bf200420fec461090e102c22541fbab2e538c7d641f583fa3efa0f2c4810a1d075e28a834a837b3f5460f8fc4820f3edc7d296131f9100a601c95f100524c841328237117a07e45128ce303ae5ce206ac1bd1c6101e67ce8cf1207501a6025811700d2508a014d5f10072147c243826517e654b4af7814b044e01e406a810703ca1a4c23482130051079689f8213218d041e08383151cda084c74541bd9c8e084c7254107852e06f481d821320ad0356132952d014203547f38e3903ea3e3206ac0a117e6052c01c82652bde54b4af880d51c8a38cc71b8e3112c6097419988b906e60aec45e40d581aa5e6c349900681ab11841f78f9d1a8a35047c58f870d26097463c8b6d2b0609f42ec839080f3453c29f80d500f24194a1c90c481ab3b4c7358e55293a0ccc0c080b51a9101e602892d903b6) (q (ReplayFast.packedGroup 6 0x206c40880a9284639e2085c05125b2555c892836f225102de039840b0022014400f807b08c242d4a7c92d92aae05fc45f88b7117623744508811252a576437c84dd021606bc62e8119024a02dc0548e8a824b02a472b411998ba102c008817f117e237445d881109ba042c0d7807b090e046405b914b06de453a05bc185030e32bc05b4119823202a41b78e50823306cc84840b7916e01441f7811b02b6489c91488b90b220d8c08c80b682170144aab807b0122508c62e8c35021602a473e410b8b220494896810b0a2e1204350857f0f3244ca092c0a906de39ea085d12d0a2e12042bf87890f32062c8994091a09641241b7904680e7102c0088091024a1a743aa88b925a2042c2308a9300e50496205801100a21a74aa284dd0eaa22e4968933502fe555c96c801f090e0324085912903664492064c01f18ba1d5445c930b0755024620580110eaa22ec40888b92616007c03d846100c653dc549974f04e6410409e8c5d207d01ce0548e72803f01cc00f80a11f5100a69708fd729b2102200fc0c900e6027c03d8051003e57c409292d900521a74aab979b012240ea014c40b003e027c0928063019201cc03d8131005243c434983f282630144064801f013e4b6409295f1011a01cc03d807f08c2024408b94231722321c406817f0b022284aec84dd26c24b5c1ac409188c240d481580910c56097416c903c824b01cc0548e62803f0324039840b003e1d5434e88b925a2429c085c5c10c9d0326039809f00f6121c20580c900c6042c09280a11f0e3ec4a8e8fa5044e084c7d74125821603240398487022204941bb8205107202847d9412581423ec2088c40b0049042e0648073013e01ec08581250222547481c948f21e9044602581110426523c8634111aaae40ea085c10b081603240318073013e044408b812500524b54878412580e6042c64190da822301ec81c8d7f01120e42085c40b0192018c039807b090e007c2fc810b0222084ca4794c9218d044681488392075042e205801f0bf20324031808500e6027c03d848706ee42b481c8db3043a084c61790c5055643a2064c073019202a40508e328193027c039807f00a203240548e6b024a4b64aab8e6706d239b2064c0a900e6102c00f8e6b04da4f4c9c58e6c80e7027c03980c9021657c4088813100d230d2098c0a100f63e4a088c09f00e6032408595f1071a30d2085c07b0816007c3aa869d29ee22dcbcd922719e202847c44069829e012c23083ef016a5e6ca1180690d3a1a4c407880d0236003441388a12c12561453582c30df6126c10385ad0bba240447d850718f1032606480a1015238ea06ac62b04b60c82064c08500e6027c03d8487081602340288cf103024b6440c9227266a20d445b802512c657c45f9814b0152035405a8137055a032408580291d9d042e05495f108160e3473f952119ca0b5a064c18119e2206441a92c50a0a141c223881b114a4a5437c8461244e22dc2468963112e0ffc98886470b72081c16f4073815204c40858111013e121c0648073088a523c050902280e7027c088810b026203242fc807b08c2121c20584550096508c0348213101a204425688a11176561408484dd0542465411180728193053405a8cf12872032440d92271d8e229445b958d2bb2042476984dd04463b52098c10b0222027c03d82bd00f60c7403d846119e2206440d9227106a204445288b728565634084904921364274af88091229e59d4848410b822217e4243840b0152532418d8111013e0ddc050807f015209b4085813104260e96a478fe6826301fc054826d1c76042e0a680b519e250e4064881b244e229445b958d0212042c0988e9882170da40858eca8637027ca8e80a9022201ec18d8377072702841b9ce312ab23e7218dc487022217e4054840b086e09b404f807b00fe33c440d92271022229445b958d02120c6c4958e56863702341b486352aca042cafd81a524f2224484a413199e2206440d9227112e229445b83ff252a17ec4a24111813e102c0128039026202845f9814b01525474088831b1c864ebc034431b816a102c012943901920c6c7664131813e028409890050262102c01280a90142121c11390028263102c01280a917e6052caf88cf10302206440d8835112e20441c9914f06e6102c01281db0a3e01ec84b90651caa00a43308130872733c440c88350302102c01280a917e6052caf88487044e0e4405a9439026e0ccc7434391890e102c01280a9044e01ec8404373816a0ccc09b41eb84b217140f5431d81423e6a18dc03b010a01fc205802923a238046948408824b102c7348c830051027e054840b002201e403d809f0eaa1a7445b88bb244e204405083bd19e240ccbcd8e64813f102c008807900f6027c81990e31cca09b4a4793d321c9027e2058011013e121c09285f92ab90a6645b8108824b01ec03c809f081600440928299195e01a214cce7916c20ac2092ce4f208a50ac050812510190a167279559211909ce72794f72089027e03c809f00f6417c85f840b00220e4402588332872523ca11917f1fbe461440688110906228445d8a6b0eaa04242e99183295a461a03cc40b00f20044054824d8bf2121c20594c88473218471b411180f6420a03cc079013e102c0088111218a01ec34e80a908d10446a0d84fd08c253e445c807b07de) (ReplayFast.packedGroup 6 0x5c0e0848707de120490b81fb0b52145ca87862b1e1d089e28b81fa8383089c0318051002e0702113c63500c6007c23094f9116e099c1914063802e3b7c00b8f5f0816004400b82852ab23d9c205801108c253e445b88a12b0a137462f85d30bf2121c031843b228e04ec45f88dd1172164400b83ef1a4e093411385a11eca1a7464e4227803e00f42e980591a4e0a3c242840b00221184a7c88b9261617e40428487242e09f411385a926fa117431d9397080509362e98d27051e12142c88ef704e61a7490b824c850b005c68d427d8f3e251a139cef32d023bda138c69d0d423e12113c01708c23d147a4830b2f06089a126d2d126163bdc77d94af0c565e0c3a484f51dd219340cd85fd071e15fa115c74f0b7a1932113cf2926b23c02102c501087107a63cf80f683af538c78341af89864f92088c63903ad007e00f81af02220814a15880d0456118440888bb002e122c2c0822703d23d820d7c111040a50ac406822b08c2204445d81af091508ae1138111040a50ac230880d1142317c2e994f7002e3d946938ede844f044410288390215089627d8438840b005c711820504260894088869700a2005c7b392d9044d08961098051040a089464982278c6a044400b8f61060212047b48c8105310896088821300a2005caab8f668427005c255420b890215fc22b868c841338b40528ee6840f224c111817f09ba229ca594205802e3d94088869d0b821d5445c92d10c9d07ee45095d909ba489ca59817f090209c20f5c42f1ec907a6240937483670e2445c41afa44e228415994b28317549c32c413faee2453a09ec0171ec904be3c494d2824b005c7b44119ab2e4ee2086c75d0fe1042e00b8f6681b7005c76f40c98d3e5dda03dc4dd0ab901e600b8f6280e718d449c4025802e388a00fcf1b002f01cc00b803901b5005e20580a9004a005c00f807900f60284722934f1c6901ee03c801f002e102c01280a900f6084c1c94079803e005c2058025015201ec02895571d6e0144aab821318c6412a00fc01708160464012810b00e602a403d80a100f2007c134812f1c86084c7cd401f80f201cc08c840b004a007c0508017021602a4a6f914f1f8607ac7214079802e01cc2058119004a007c288810b0152014496c80c904d204bc03c8c6327963b1c240922e8193102c08c8025002e014496c801f090e01cc05480c90bf210dc085807b29be453c03c8c630b8a39540ac8bc8802f0284086807b00e6032408c810b08160094054801f002e38e41d28372821b01ec03980c90232042c20580250152007c00b80a10732537c136812e802f1444054840b011a049409e881b296605fc0a180131b96043400b8e96827b2044452958d20ce5d3c74c412580a202a409282690592004c93d817f2966206c408812f1d2e508c832412f8ef65592092d4df22f104660398169003d042e230840b004a2a4c20580250c82032408580a9073d042e3aa88b7114201cc00f8511090e02a4064840b0bf210dc34e9335252a05fc2e981430026022c1518886819301cc01d80c901b70994af7801e8193102c24380250bf20faa05bc485016e101205cc1690a2257b42a4865525c6529205bc0290875027e29e865680f301cc105912c80e702a403c809f00e601ec17b80b70172032405082b11f2a084c7ef40c980a2036caab92d901923b0206dc0db0426523c08b9185273a032206dc05125b20a14064c36f027902e68458ebf0426460a03cc0a900f2102c008875511762044039807b01420ef203cc40b0022118454980a9081600443aa88b71142563434e807300f602dc1878e9080e702a405c807b08c2102c039813f0b22122c03c88b7025e489c45080c905720a5c8a381fb2e565634728836f0411032603d80c9024a036a064c4610b22122c45b88a1244e04bc03d972b2b1a082408c813b20ca0dbc8304073817201cc23083ef081604fc3aa869d00f222e444b80c904fa042c092c13b014238e2085c07b01b702847c640c98eaa22e444b869d08c20fbc13e875508c2014445d881100f60c2c67982fc817302a405bc40b049a04fa048c4f70b0655c4992407381520bdc05b809100e6028471e94f71072403c1bb9010816f4464048c07308c2024405b82f729f222e445d889710224f2ca1580a1015238e2048c07305ee024405b80a908c2007ca7c88bb102250ac45c88272616317401d812f08aa372c136814b01420f2c61a82c101723914aab8001195e036a05cc36f2aca0e5c71f40b780e602a403d80a11f1204ec71a409181920bda039c01f00f6102c0088073016e0244092818b0152042c05c81af291e4d3c74841afa30a084c760418b8816004403980b701220494028801f00f60dbc05492d9027b45fc84482131d75049616291828123014400f812f2aae089423094f91172225c028955725b2007c04881af279604668bc836f01523a4a048c46129f222e444b805125b2007c03d832d06de02449f39106816f01cc205801100a2007c03d803b016e0464092813d18ba02a46e5814b0172062caab8ec08317523cba7811722ae203c1608827195e037205cd08d107202e209ec5f9081647bc1158697065104961bb812482635d3c10e81e8824b01cc05b91c8823302dc039840b0022007c03d9127208a0464892836f2252523c0548e78823301ec82280512e56))) (q (ReplayFast.packedGroup 6 0x63623e8f611ec61e642f2959c82a7318c76f411b831e064479e84630b06122c45b8edf07da01140c6811b1a46054a0c8c18f00b206440ef88b31ec5077e76f821d08ce011444595ab0d422034913809304f23da40398f6083230164459818f143622dc45d9227102206445088ee283230874ad58ede831f041c71140e989ee160c231828f03ce010c50d921101d222da0c6c18d0b06540a0a9c3ed008a160c50d9503117222ec0a9818f0322225c40883fd07fe56ac257821b0432077ca7941e783ce492a083c0a501523d5c0548edf042607f41158d2b2aee3d8c8178f1b2796227444a885d244a3c1c61a8259020d08ae76f81fd2aee084c7af88251172225cbad8f1a844f008c613421383fa109479e420ba90e5862103c59303024ef202cc0591e9507f602c80a91e9507be826913683d7160c27b93432649070623184671fd904f632f953b29d501661bb8058825f1634b02412593622102085c2dd0de61dd42a541098166546a074c8db01d103ee25884b911f503a6242817f013204bc2b040db89ee161c2b040b78a3a0d2a03cc083017e00b2034cb7d16f6181c5bf405980223d5a029d3fb07fd012e9cb9400803f020c05f8a090082098c168801f2af25aca014c0e916d500960b884d4803f1ca49cb93f8802f4f9426784c7282607ba008c017090e00a404680b10052009418a8011003e005c0258af11ec9012e012802900a2005caab8f6280571334a3a4025804a042a014c0171dbe014c012c0170052014426c80290022007c01292e10082070404280170816142c0158fd70812130c1b681eb09020144230848d2ad222dc13c9227114252ccaec929502fe13742e992fd268a082a015c059002e34cc11580290022007c01292e1010a11841038f81019222dc91388a119e2576478684dd049900a60088025003e010404280170056036c04084851a4a00a2015c017003e02140088059004a0104243840b1dc634cc04080a5016d00960158017004a014426c4025805601640088085003e005c03480251db63d0c6898f41090a02947eb88690c56387c45b88bb00964bbc4088f0128463bb41138366804b00ac02c8079002e102c1098025048a21a47b04069805601640e080110a3e007c0ed80171dca3d147bb80a50b160fdc715402b838201a40088207027a00ac34f81248057007c0e0848100d20044103813d00a2142c2a78059002e11841f7848d2ad200ac45c88b704f216049689227114252cc67895472bb24a540bf84dd0ba6082c3c48079046e3204312887901f63d247808109194a58ec7944109803e08dc230848d116e489ca59817f2e0903ee230848d116e228420688bf11ba22e444b80590cc2004428f801f002e049407d83d307b25b9c79640fb893e1f643a38745115a22bc46782e312520fea034c109002e01a476f80170022007c05280fb010a01647b18e23042a07040fe97470b0211740f5889304fe0f9ca3840fb80225afc052801f010a005c230848d117222dc450840d01f609c40fe92d11c3a3864315825d029e5184328817f0e9638ba07dc0590cc2005c6978f4301f638a2034c0171dbe09cc08480a504fa1a7c034801f046e029400b8461090e102c7778e230096508c40688a12e02317a034c0590022005c7998ef51c523e04034889303363c3213ec0a50212005c230848d116e2284206828504fa3bb2142c017014a1984142979b1c450a1600b8cfb01f6385a139c0171dbe0164042801f002e3d8c138c28f0902085411b96e707c60f7c1698056844f48849fc87292c9104260e08011002e12ec7724059802e016402884d90022089c00f92e100b2070404280170a16081c240827102124cd4aa2817f0302137497e8f07049b142c126410980220164103850b044e007c97081c1010a005c69c8f85021222dc91388a119e2576478784dd049b020c1a78d291885089e0e0813d002e11845498f3c80b3036c00f81c10022005c0408485014a0164126804125c209cc3aa88b908c20fbc1134273808202040428487081634e405b424d83820294126875508c2005c13991471e7909ce00b80a5063e387a126c01708c23d147bb8e2b228e21a202cc0a50102007c0e08011010a005c243840b00b209cc5fb8625049a1c0c69c8d0f0446097416c8d3e84e7016405281c1002e11841158a93194a53bc70f41fb84ba561a02cc01703820214008808100b207ec13880a5003e121c205824d19aa5e6c9908cfe849b020402080b680b3004428580a5090a0204042801f002e1184115828504e605c491080590c7a18ec5498d1326aa583202cc01f08c2005c052828504e60b440088171051e09341318485010a0c7c6898e1f0bea174c34680590f3e1e8402b834707c60e82142c69d002e1184549827daf36387a139ca931dd909360cd816b2422006c93d4227a95e13d404294070c76089a115c1c10279089e2048d2529b107ee240850b0446166c3b98703267107069f9801e80c759d4796401180c6014420580112aae042c03180510816004400b848703824b640fd8f6f1ed61d5499a88b70302089c78441fb88160044031846129f222dc45092950baa1034aec88b925a2014485a8185002e070496c83ef03f63ddc696869d044a18aca57822b09f248e20fdc06308c253e445b88a1252a174caec84dd244e48a413c80512836) (q (ReplayFast.packedGroup 6 0xa9c14f84f5108a307462b936306ae072c10182ef060e03e427682e71965069602c81190f5a16142d2812f23a61a64135827f1e823dac0dd8bd91ed61e2434c87ad0b4a16146278ae108ca5cb445b81a5053e315c337824710ea31f4292837f197506ee34c826b189e058c779882d2a62389c7ba82410d02307478f81e32e5a4b4c9c941a58f5a322413e830103764b3c5ac412f8f5a16942c2811900b204bc8a58b9502f60f645ec8bbb2d1207f45ef832707d20f045cd866b23a504be02c81190f5a16141358f5b23a611947b58f0b02a213f424588b92616357a08cc2090b1a04643d680592ade45141ec8271015209b4097878b014201641368cb72a5a45140d2851102d22fcc971810b24f6521cb0c8bc5188a0dac63441a5a28a01649a48285034a0924105412faa5a3aac83c8159025d092665b8bf516e2150432d8c072cee0d6c5fe420b850a0694105968917fd082e14281a51809082618e8119041245141ec87ad0b4a163402c824904da32dc19191bd0f16323c0508ff90312082c602432384da1eb402c8cb707da45141ec858d09ee057498a88df06461e2c237831f191e21d4332829f18b10c8e0ae80a900b23aac097c12f01423ff2124c31d023208248a291af04920fb40ae874d2efd0c7608c8209228a45a40ae8f3b01523a3409780a11fb504be0c48a11287a04ba13fc7ad196e32f2104c26b0f5a046402c820904e202a43b88cb704fe02843d685a50b1a1e2c18e8ff91d4e41d40c48283022e301462c926916b90c76318846f07da13dca55844911be23b49e7856103123e4213fc059237a295483c427182323d5a124c0591eb9082613587ad0b4a163408c805922e245a43c5846f1e761dc465b905b02b634745ef81672175060e39b87a30e720d2a092c5a7195104660c180a1023204940c182090f5a01641384183824a04642c487ad00b209241368cb70e4a09b4a9680a908c6162424788b71182489c422827504fe0f6418e8e4503063e7218ec189142204bc0ac8e5684ff3f545088e8a8493049408c87ad00b20924138c78b0b4e16243d682708493118c2c48ee7091e062446088452ade3cdc0978159029e3be4ba08f10824b046434c81250142082604684630b120164104848b2ade230479b884507b2063c78897411df2060e08b85e6824b01643d681250b4e32a4136952d01521a642318589030639147ce8fd50916045c0ac83d92665060e05485890f5a0624a818eb8824b016434c8f6682331eb402c85a5064604642c487ad024a0cfa08cc5890f5a060c08c81258f1609c208cc58915c20464054826d024a118c19c831c8233118c2c4848f116e489c45c930b15c23dc4773835302320624adc826b0492313a0c1c589010a1eb4196878b197a1bfc3d493e12d121e8c95683d10e72300c0c1978d04fe09b465b432380b20c8c34c833e86a73dc46098f36867f02847b343238d320cb41f686990b120cfc092c353024a02a47b88ee71e6e06240ae832306ad0d4e2318589091622e445b930b244e28448088c131fa9049623185891d1638b47608e4507b2057413684f7031204940e3433f88c609ac19c831d01523d9a19cc463091622dc913865f14221d0c8088ee72b221dc47ce431d9c5a3b043b88e5702b60c72196c4630b123f9c7a39185031202a474c9319103a4c341ab95d7227e1dc4833432991ae0f6c43d42dbaade30d213fc6c50d720bac0a296c92bfa02fc13582db04fd0c8e470931484e30c7c65e83d3255a5604138431f997a5a24644431d89ee373a18dc04505690c66ae988f12b1d0c5602282832b950c3e63e835318d90c0666081e706021f4c3e08ccc8603079c6608c950f723242178c2f1048a4dbcabc41fd83fa1f3c3de8bee831b063493a808306950bf68cc915d23360ae483542f7ab265ad2139d67704e50ade2868318804b2ca40124017856e005a171c25b067d0b7e23d837085b3144ca3141c188c2070208fc083023d0b5e01e8ca0858b16fc5bb42c38df65a2a15ed5932d0d0ace17c85ae803b108c00e42b18e0a2e1a156c08307050aae23994408543096c98d4299adbe330a11dd419247608ec00a4297a296223c8a2428583123e9a0c1c1831fc2060486041838312060c7d2427f8eca0ce41d1427d997a32ec3da8c8884e749744b2927484e356241388cbf0fa23232138c7cb0f921f0c645424d976a2e7c5d58351174109163819560845f02fc109410d821a4fac3f8422b87a20f343444213a7a2050a0f3ccc124de32e43dd8c8880d3079c03441fd97b61edc5ef41e783ce18345f041e797ce18245f141df845e2f94665862f0f86326202cd3f300b10646ad588170125063e43495c12ce9063639f834082a7045c0228d968237045c84440b187b259aa03dc03702c2022a02cc3771eae0164058807b010a11f431a95ad0102349c2f5936c80f701ec78d410789ee118c4a4848a8163041c05840e98aee107a03dcf5f02a613dc2c1846301d2016408d805b08fa286c45b88db1ec6179403d959c82a7016408d80e9020e020423e8635051e4d7c34492e91eea15d42bb94071eb101ee03d841e81d3046c02c8107031e020423e8635051e03a4974868902a617e421e8c850aee3d820a9d4070aea3d8208dc059031e064479e811b1dbe054c31a818d008a119c7b18f6925f2163c13c95670915) (ReplayFast.packedGroup 6 0x3d8c02688b9117620d44088f071e3631cc000924a8373066c7b0415f851e4ba40bf805b0142480c242846329f222e445f88b72616200c46d81ff171a137420f85d31ec61a740dc8f1b0082164446088452bae3cb4777815f05a20d4a1c4c13b0142078a048c7490d3e02421b6c48700b202847b2434f88c6160c56c430b922e3bf209dc13b036506e610e93b0827704ec54a415f9e0e3bbc692801f06163cb20aac36d09ad04ee0af813b28360e2209dc15f169604ec0088feb1c0e400c0dc8f93072a3f3209dc15502763faa0aace072006045c2c880b502aa13f402688b9117623049858827106a204442297830a66035c92f8cd30396291c945892282bf28240af834f21ba121c1c6c05921b50d9e7d980591f610d3e1b38c5d090e00441c6838f008a0d3c8d591db20dd0d3e02c914f1bca41b40ae8ba9095a133c263948b069e46921c6c39100760e341c991dd166a476c84c4393808a209496c88bb1022492c1c991db21090e4e8fb909b226211ec156438d890e01641c6848700b20114412887d25b222ec0bf8811249613ac5f9816121050e460e0902323b63e721c7cff300b23fc21b3c3890b220d9a1c6ce0723ad0e2680381c1890e016480241b98b22013445c930b0401057e0af8591002207043a8825d02ba218c0dc90cb084643620e0c1c104c20e5481841c1822e16446438fa882bf31741c6845f08c2119c23184e102be05741c781c107123e3a1c7c25d0ea2164443181b9084640547cc83898a2e12fa0afc46708c23fac0af825d0ea216440dc8388871b14bc27043898b22045c4318423190e400a0d9c1b31d1d002e27e86310942096442e800b10ed0dce18d910883ef11940fb41b39e7a0dcc0d94383aab653d46694373814211941b98fdc86ff11941b9c315244e22dca7c436382fe575a0d8c25b03610ce60ad8338836706cc747435b89ee26d20d9c36322f63cf40508fdd0366011422941b386b600441b9915d08ce1794315825b0aa245f490b8279036620921b9c35b216e45da1b6c33310bd0d6e1ad8363a2f60d5e243835686b73cf4050835b22f60d8c8818fdd06da0dc624082ac86db16441428c8686d71a7466b40778a2e4c9c03b961286cf045c643407780ee5b5a1b1cfdd169642f21adc0a122ea3f7402292d885c30974170435780b245e21a8c259196a51741a8966081d317940748684843f09e490b41b98d3a06e20c9c465022e16440af94a3116e22ec460932310222114a11806f2bae072c0028049008e087c1ea947d03250d4e4608845117220d498581512c6e31cc0e284ad29810ce608b85912ab622e445d88c1104e204442280d9284601bcaeb81cb096e00040248047043e0ebc918960882470b440919725253e4a84a17830484e309c4b92432d8a2e35aa193c8212e3d0c062318300864700448af41b983724c24223957109110c7e2df93c2863b00448ae430f8022466a184c0111ea90c06233973a85eb2084adb40cf80fe033a027c4710b0e13dc0ff804f11be189c4da404f831213dc0ff815d11be239c91388db136a2114a1a9547012a158431481c7009e55ec1dd939085cf13dc231969e854f118c5494285822e4172097c12f117109fe242805b0bca4ba420f868507a258a213ec5c91f7509c694f8af52c2508f611e807c849311f4b34422d80223ce2105c0112339082635b822c83fb245c8e341e380223d2a0e1cf1b122e3d8a067c16127a2033a07acc9f2d3203d20ddc159165d042692181cf2a120424ac341a5ad263a920abd32d2aa904be00187fc824b058405f93c8823349cc204410b9412099c97081af2975007600e8e8908fe356a07cc6d70b5617f447440df82321eb406f80f904da54b40979077024a452c1ec815902ae14440b48bf325c649ec08591150142521c1608da11741055e8a5815901523aa408b8059237e434c0d281c30302055a0d2c83f244e046c0abc0a11ff504be07c80df04da046402c812f02d24b8c93d973f2a3104be2ca826d2a5a02a4ab7914b07b2055c09785952e5a230442281cb038e06947338181014238fa0d2c117206a54140508f96825f02a4050812e823711cca4140f982323d8206fc1190f5a01642c285a501f202a41368cb701be45ac8dd8ea9023601ec83b815b096a045c0d2816722960f643a69350834b1eb45ec81fd17961abc596411b81523aa402c91bf289a434c0a8811b20ee1dc48a5874d014214cc7fd88df08e62faa08dc151061251e49f640df84da02a43d680df00f606ec0d2869903c6452c1ec8c8925662d641048cbb0e9a046c75d4209989e4a9418783bf2e65078e1368699189e01ec0548cf302ce2f64050972d1176078c0ad8ebb2016046c5c041e39ca2411c6ea8f968377498c8c6917f1d26418434c815b022e123c5ec88c102ce21146c1914a81bf02a406f8771006e452c6e583d90296028409786990376322417a829f09fa315c1418fac825f43ac76495052031037e13680a901be06940dd812f02a2056c81a41bba1be3aeca8280a1201504be23283ed025e55f427e882d206906968f38ec9105a424a06fd263231a45fc860869901be13f4570812f936222e4b9640f982323d6c09787ad0b4a161408c805923a61a640d2914b07b20c7c7b58d2d02ba1d345ec8cbb02fa2b7c34c815d17b21e341ec8c890f5a0044b9682f51182))))) (q (q (q (ReplayFast.packedGroup 6 0x73c9d480052489007e34b8eb2802f2af4adc400b836604ec00580a1036604ec005815f1412009c243800b041a1644504815f0016005c00f81270cc2147c0168c7f02ee00a40bf80990256108c1048c8501a215ac596409991822114aeb8eee8053147c23f805b2b26020424392e905160a6c014402d890e28240af800b002e11fc02d95930102198428f819b282e4ba414580299eca0824062401f890e002c106815f0016005c504847f2b2602047b2851f04d654ec0794017890e002c1068a0902be002c2328661002e049c7b2851f0412007c63f817701324ba414f8028803f147c10492ed08ca198400f817f025622dc46d8f6109ee15843c58c011ed1007e135847f00b6564c97497450d9655fc20f86cb0d7a327c10996c90716197a00bc4870a3e1684976847f00b6020401f8017003e02dc0bf80bd190a107c211848b24e222e40168835016631cc78740bd821e327c0d384ed005a0be408286cb09460b5c0ec40b78a3e4bb424385a1002e007c01f847f00b6564c04092e9050e0a2c14f829b016e321420f84232afe122c93886c5117200b41a3930b017a0c1416683a10746052c3a182e51eed02de040805b007e327c01692e9050e11fc782851f2dae089a00fc47f00b6564c00f8163023e038439380b725d23c149f0833705de520414f94b916621aec211871d27c618140f391fc802f00fc23f805b2b260204104801701ea030407c81a705f2089c0168c9f0282107a060c47f00b6564c04092e9050e089c01680c12e8903d6135816301c254ec99340e182c6065405b402780d2009a05bc47f00b6533c08f813d190a107c211927080d3121c10640278a3e009c03480e1016e04ac2118c85021e2cc42f495931d1203d4251823f28e213b205bc17f0a3e23ac2328631016d04aeaad8f62816f22dc460938d108a3ba42c8922a813311fc02d80810cc2121c97685a101322e6c07c81a705f20f445ef8671016e2f5a07cc2ff021e107c05bc5f11a0a02da070c0690a3e11fc02d959301024ba4782828b053e0a6c0708423190a03d62118e8919da188a070c1270a3e05f44758661090e00a407080c5aa76501c062867b0b52107c2739472818b04442bd94070afa139ca0994690f4901a628f88eb02fa049c24380690336066497685a1165a02645cd80f501a211fcac980810a3e02ec0a3940700260314a098409095a1bcc61c95b1052d03d64d281990336119433084f50a361eac5ef866b0cde53fa05dc3410e7a0632034c51f11d605f4093847f01024ba4145829f0052145c39983410e7a501a014c51f090e4bb42d08028804f00fc59a851f01ea1aa40bd866101f201a45868027017603868a7846529f25de478740bb8102016c01f802d0182147c354817b08fe564c9ca80f301c2159c08180bb054a16445d14027961a00fc23f805b2b26020428f802724e2107c2b980f3229e50a41a585b3272e0d740bc8027033e51c409581d5282105e617681d9059e5804152824c81e704449ca80f3272d01a601f847f00b6564c04092e91e0a0a1c145829f053649d40bc802d018202ec8a783652c3601a47be40bb81764e520bcc03f004e49c420f82df09ce0c144eb84cf297658048a781d906ca1b142d9931f2c360d2c5c980690aca15c4158929123f903e628f86a902f600fc23f805b0102198407c802d193e107c0bc967305f205062f88d05028105e623f80810cc24ba4abf867b02831474a03413d807e498426384ec81eb00fc33080f502962cd4a6780bf00b6047c01f847f24e2107c93084c709da0bec0ca837b028103d6330805b023e03d409e8423166232142f49481080e131c07588bd282e13b4177829b05ed04f609e81b92f121cf4516413d890e04f40c98297095a4e5209ec05b023e198423f84650a3e4bb405f959303aa05e417b937705160a6c09e8f6482f3047c938841f017e0bbc17582cf046613b4a2b86c70a3254940bc419388fe119428f92ed0916230442288b924864c2cac9808103264e5425684cf098e14c4a09835e83273ddc791835105c903d602d811f007e564ca6780f908462cc464285e9290216c493080f5059e133c9bb822e81f3121c28f85a125da00fc23f805b24e2107c5eb926101ea1144b0d8bd5165a2f6c08e80f882f349c420f848b09ba22dc46d8ad91eed002e0af8a9506fe002c1a483951c0e35846b2900306723e4a005ca0902be2a541bf800b08ca1a4c2c895e511724c2c1008fcc8017064c01d851f0b2240141ce8e071b9605e400581eb08f62fcc13293e5031603acabc824483d7119424393e5095a122c14b81eb116e4c8c7d6400b88ca0e44005818b84da062a005d14f1f86002c7d843919a9a35640058d5083270e447038fcd1ac2359480181931f250e468ed900483d707ac34b9002856b0ad4896438f8636447a1c4c4c724ed0e0e3498b96867f57a418a420988463a2459a8b4d04d6082400793d91afa5d120afc33f02bd0ce608b838306710cfeae1833e86db3c6c0058f0686a71284783433f81423d2a0afc15f00223fac34984652bca082e45b92270629057e232820b03c600ec1368412827704ec0af833e8373066cbc4935928ee4ba20afc1b302762824147836d0712564c90192e9014205fc2c8815f03720e3c02085ed1ec6013446088452bae05fc7b08f071dde51c41678352871f) (ReplayFast.packedGroup 6 0x50e484141b19f864124a1c90ac82f711f401d9321059222cc050848700b2198403f817b0a222c240b495ef0c760a6c169818d035f53645d4418d899201d42a5417b81a2453c243811f203a0d9c0bd8f9a823f03448a78467172206048779039039e047a098c48700b2472208fc259058204c2067ca09116600ec05080cf0592047c9908127031a05a4af78bf3054a447461a80d90d3a2d1c0d3c11720850636504932100760b24050807f031a3eec13282d503323ea401d82c9186a068612e833316750666174967716a10636990847d116600ec164807f08ce01140c68bf30296064c34e848d116e22ec913881129f65d3c6bf853b1751064e23390d9008a50e40c094fb0326414a0c6c04508ce447434e848d116e22ec913881129f65d3c814411f80760b2445980a100fe076c99080d9024e063416a811f02d257bc15181990d3a087459b41999f3206ec7e8411f922e3ebc7cc8fd1023e0ccc1608bf72cee2d0a0c6c2c9216e06640b48c35031a42020ccd0b7008a119c61a908121b205640cc411f9fa20a8480a40cf9166047c06781a104ca069c0d78c5d024e06c47e7900d1f2a097434e8b3e836341f408b8b810d3a471a0d7cfab20660dac87041a79ffe50e483e41a19f7a44741b59044819f01fc1ca80cf03422fcc0a590d5034e35bc7e7818f2016007e0f28389003d069e8a4804508ce06620d0cfbd215230d42338045033f053c0ccc18129f6064e6db8818823f22cc0fe40d7803a028406b40d9862e0b7206bc01d001603640c980d700223f6206bc3230022458c06b811f062641620c9c30f032600447f580110332364c8ce4199a64205da0c9c0111fd600448cf803b05921a4c990812702ee05a409d8117116230d20bbc13b002250e486540d9803a002c06c80d722e63f7408f917b22f241741368177220600e4af7813c82ef09b4233813d02d24b8ca8c927b065e05fc98c8819248618c414181cf04a904f6a1c90bc823f00dc0b782c91b962fcc8a7919306e63f9206bd173027a3f742338285023e00e41328bf32be257bc0a5905d226e42f40c09483016a206440e8827106a4c3406b85db026d04f60b78bf31fba047e022917b0362440a06cca0901b205dc08f813c82f7132c6694179a65220ac42e84a0827b5474802411f80760b249908127027a0994af7811f01a205e209ed3211c0e00ec0bd8d93027a364c01d82c9186a0c6c0c5d0432872429a0bdc4670592453c0688b9103020f148fd909b21ea44c410e815902d257bc1518b2082f3119c5d28b9082ef3ffc8e58177062641f20bbcdf30316472206cc03b01b20c040bc8e07264205dc0bd82652bde04f20bbc03b02ee0994af781931f2640044198fa883271a4c0228c9312c622dc45d92271022520cba7903482ef189c164819312c622e4968817683271a4c0228c93239e06d488d418d822e06ea0bcc0d923963ffc976913d116e489c50891c481b300ec03f847b1c0e055c990850b280e05e413295ef027a2fcc0a593210706258c45c88bb104e20447c98117195e03620bcc17902f7401c8ec90b7224105e6312803b0592258c45c88b725a2489c18a8177a00630d47dd825f0641057e34e8b8082af472c1c18ffe827b43748429439200d0076005801d1e7a055c7af81e3090e01647b28a09027a480cac980812642070c970815f0a2206bca54415f9dde3c1c4198f60827b02045fb828f25d2066cac98d292406016c242932127ca05fc31d813d083e19e40af415783c628247af88b302ae3b7c02284d882af121c02c8f651ec61a740ab8edf08ce123445d881102eb5d3c77741579ec63b7c1c489e50d3a11f42858467256e123413c88b7244e4c640bf92fd14ee055c970801f265a1e7caca857e82af119ca41830a82ab59fc796401d9e7a00740f1413b802241aa085cf6129da3c1a00eca9500163d7c0348a092b263d94085801d2b2605540ab932102763d9a0abc581037e1dbc57c954e82773d8c7778f1b0d2e045c09d4155803a11fc040850b280e564c7b281110c6e542c9f2939517f2055c0bf81a103361e940aa815f9772160478d8f631dde3c1c10e8117029a210a0aac50b02a9055e23f80810a16501cac9805b25d20a6c33d841f09ce18420aac4e70ad60d843ba8544803b0204ac9801d1ec905062cd890b0a5904f628584e70ad6486c2a28767264205d209dd5cf19a501a60348f668257086c107411fa642099c085978d27b20bc207ccf0d058e3dd207ad37b270e187a079c44101c3054427e825d02a9007e9f284cf02ae4e5a005c00b003e0302048ce1d1c320b84715404f82ba02440274017a44e005a060c0111d3d007e00581b3003e02840058e22817b099c455401f803e2a5471d8eb7018a22cc0608c5d017a1a74a0d8e688183119c75b80c5116603042c8848f11724b448898e82819f11f401d8161175212fc04584cf08ae145c14d95ad0d0e17ac06740c5890e016475a40c18d3a3aca04cc48700b23ada00fca9501323174703801f1c7602f6acf8e6281332a5404c8591017a381cbc240bd8206119424788b92616080475a40b79c9639440ff8e548133381c75986971c76164401d8dcb02961194247809911724f9498584ad0a6a1d0cbc6409988ca123c73b8e831172490c19240178312005c1ad402da7320842014d40b116d009e313828304b6)) (q (ReplayFast.packedGroup 6 0x3bc7cb8f9b293253e2077c19901de0fb4127869312c6560c45c88bb095a4c2c408963106563eb40ff8fa2833752ac7d64199a9f222dc07783ed2b66189c3ab8fbe831b12d49f3958311321a4c45d8a1b202d03be077901681d703ac803417b87da0de20afd30b09ae137c7ea40eb81d604ce15c8f9281d703ac136846507da00dc8ed8dcb02961644a7c88b907e23ea2075c465026603ac349882d1f3504ce1fc813302be3f041329601200a00dc232801100fe0fb4549824f1fde35dc7d7952b017e065c0ce96ce82bf11945768b1d0d264072099c101200a08dc132803708ca0fb412786932b0612b4b2f9601144a3ea428b952b28d6065c0ce8786820315b480240eba6ce560a06bc04d003a002c06b837f008a0ae4a0d882525b243ac45c88bb26a6424a06bc00b009a03ac06b82b92109035e005801d009a035c075810123b6506c86e41018572506c43e909b1e6a43d2075c37f0099036615c908281af036407593e7210a0ff42568b4b21ba54ac06b829081d7226445d882481b3119c1f686270d26258cb199583163a2a3445c88bf0a464b4448d96cd2d860b12026c0d9009a007400583ed141204cc808900b10d222e445b88bb104e2044075900f04da04047de941f029618c4a768fab23b65aec7ca410184da402ca7e88691172225c1fe86e31176204441388b71ade35b46b4807f07f20fb424385bb27b2037c32c865f06ba404c31286370ed21b44600820529da12647e7880b1f56230c8ed81571f2a000408b977081d74044a7e88691172225c1fe86e31182211445d8811117e246c45b858b1ada35a4008804d07da2a4c07595b30c4e1a4c2dc8fbd04ca08dca5a820509fe1ad440588fb118624040ab8049008e177cb768673020209e4140855920265bd443d8fcf07ae04740e44157a84612f2099c0d9008a04cc02692ed0416122a099d2d923cd0366005801d009a03647ff91cb067e1a5c8e340eb809a2a4c806838323d50366504815701b208dc132801107f24724a0f89812f1a4fc49bd86f127fe504c07582d9233503ae07584d281b33ffc88c91cb01ab01141dc404d88ce1194808401d8016007406a828f090e01641f68011009a3d7c09992e90b2205fc06c815f1a6a34dc7be8f7708c64cc450d85c30b6e22e445b88bb112e236c40883fd069e081425788d911aa138c023970282bf057c0bbc69d063d057e1f682e71ee90366099828f01b104ce008848700b23d3c23184f7143622e47a9810787da52ba06cc59125d217940bf86850f12041c7b0404d890e01647b280d9026601347b1413383c603a6242828f00b603a497440d980221214147848700b20fe47b78f4d00b64ba40748f6d17ba2a4c42c869d0b7e174c220889d27864b6c40185810b2a19343078f730e861c1497340d5890e002c00e80591ebe03547b2800b01b2013477140d988ce247a06ac48700b23d942fc8edf1a3e348c41288b92d6206a200eca95003a002c7af8f651ece0364232801107f2121c21e8f4b1ec60ae4a7c8b3100b64d3c77788b724e23c6c67380d526463cb206cc5f908ca00441f68d1f1a463d2c2c882b929f23bbc45c88b72616225c1fe83ff096612bc0af813303b6137c31680d903ad057ea558f60826704cc13593590cbe3c1c3a184fd02a214ca099cf2d06da036602d819b282e0cb497493f50cbd035e0bf8113176d0076034801c809b2164969804c803b3d9c0058c9b152600740ed86270d26258c45f891b2d863b7c68f81a881ab3bbc783803d00f102260088f552b663c5a00ec0690016326c7b383ed2b66189c34989631e3a3b5c6818d07163a560c45c82c525a221e429186508017002c00e8e8e80170074060801d0016121c06b8eaf0112016475a88b3014200ec16480d504ca2fccaf7814b1d6630d471d8e630d3a119c0c08db72b7d035601d88b326420b247598e771c9a035461a408981ae002c00e8eaf01b204cc75a8cef011104ce06c826501423adc01d95ef0592189c61a8e3b1cc6097414183330a4e094206ac5c101a90366a8e8eb5014200ec16481331d6e38ec29380d88267097461a40d581aa212c15740d9a74639da06bc01d1c45033e14186930c4e119c4b19569117222dc0019243244e2a6412a813301290076005801d019e0c7406b801101423faa06bc0d7061e00ec1648011024e05dc0b48bf301b204ec08b910d0376450a06bd321061d033e06b801d0016033c1ab800b003a035c06780a100fe45cc0bd815f1fc61a740c689171f6e00e413295f12bde06647e48fa5066631020afc47d035e119c022815f00720994af895ef036a0dac0d941b5a09e067c816415f836a045c0af9176836706cc89d41b5a0c6245c82041af806e05bc1648bf3014609cc05181ae8367067c86141af890e10f414c81ef18f505ee00e800b01ae033c050817b1fb9063612d825d1f6e57c47e4417b890e282400e80d700b2002c06791730262119c0bd8169024e0634164801324f605fc1428b90831b05a45f98c3520ba05a4022811702b25d3c881895f101e042612d810882f7121c02c8131027b04f482e41318bca11f403f803702de54b416482a305364be4169868508ae18f49aa973d0d5a1872067c47d090e016403f8a09019e04c4990817b0366144458481690c762fcc0c68dc5035d06ce243805901424014243805921b6) (q (ReplayFast.packedGroup 6 0x493c026886f113a225408a811d00ca086442e84f080eb03a47b1959b1e35015e02d8483051e17b414982cb00ad00e600e800b152a01d405c80c704da54b406880392be22fccaf7814b01de045c80088690b1620cc4608fa32a1a21146c18fb481a309b4a96900110d222e445d950d104e225c40883fd04ea12b406881171066508c00080d502d254e497185390cbd03567d097711f45034624383f901be3e7a063c0b900ea2a5400e800b07f2282406c825704d2099406a94fd10d23f0445c88bb104e204406880c7022e508c00080ea81a3035400880d101ca04c40af80d7229e063c7d840d98016007454a807501720fb4a9680d9007257c45f995ef029603bc08b900108c653f4434858b106622e445d88c11f62352c6a38897040a204442285b907fa508c03781cb038a03ec024804706220ebc41140ef9f2e3e2c0c78f8681b354b406c811701de53f413e900481df35c46b990171f7e56cc02640eb9f76172409f40d99f363e5c0928f8881af0fb431389632c9e22dcac58fa081ab07d480b40c781b23e6a05cc075152a007402280c704da54b496c907f008a4b6413681172872321c2c085951952543405c90ec818f00440228075152a00740058a0925b203ac13482652296031c07280d5234a44b415a8c6323ee04c48f940d581d609940638269008a4b64008846714120e0c06b8a93035e035489740eb808a4b64a9680c7007257bc075943921ad03ae022818c818f011496c80c7022e5d3ca1c8c87101e160444b83fd095a0afc87480d72155031e02292d92122035c82340b98a2205a4af78013028652940bf85490b02540a03ac01d152a02e403a826d2a5a121c02c8127200e09b4a9682d50022142c03f8275018e00e4af78feb04c23ea423d8333069659dcbc68b4f0ede1a6480440c784ea09b4063952d05aa3eec130817902b209640d48fa8818f09b4a968f9280eb02e4005801d152a031c12b826904ca01d2068c0ef1fe101d6504810100ea0b540688fbb200a20a46a98d57009901d603f815f06b218940f2801101d6142c23580a30b3601ac9aa96630e861dfc03a80ef2ad65ba406ac1312239031e005801d152a02e4063952d0a1601fc09382d5002203ac1a580d5007257c4af79677200a3ea40d0826081ab54b406a40eb890211ec7f940d585aa40146b28d61009a3eea068cf9b1f1235146a0804c818f54b40938101007257bca9681012be2004416a850b00fe40147f58fa904c211ec1a5833304ba59dc59d40b9890e002c00e8a95018e0164136952d033609b4a9680b9007257bc18990312a0a5e3c84340b9aa5a03440b492e31af605fca818bb70b02045c05c8a2d0275034606a818a818f2824005801d152a06640c9826904ca004402284670a1601fc1f681b309020d6431280eb024e069c068914f190e50945c88581101e20340bf845d104e225ca8789310afa0ff405d8679095a583c2a281b1018e1ab40bd811f255655220d3c01108ce2a4c06b81a7223a44345c095c90bca1a7c13c9217224503ae03f81e50902142c0b7846b01d616042cd806b190e4d540899663132603c20d9d1dd01ae44820c9c01d152a06640c941afa1f6067c8514193803a54b4233850b0016066c0c980d1190e50945c88581101e05fc44b83fd095a151c2a28173240216548ef4193803a54b4093846700160fe42438a93035e00e4af88bf32bde052c0c98237002a338c30e86230bca10d20d7d52d08ce035c82181a728722e0464388cb214e5cbc32381a982d22c8a0cdcb2b07fa12b484281172872321cb4b90dc83330e0c0cc826904ca0e3c8a74199aa5a0f120bdd06d265243320afc1bd204504d63a5960682673e0c5498f7e825701647b3404d8b92493c12d885727562274a658203008e2174095401d803a028402640e18c560382092c5c929f903667c48c1f1f15013602680d90382002c09a80d90266036409a804d003a002c09283ed05ce4002092c1251f761644a19862b06e23f340708fa8824b493c44d889924a222ec2c894f9087e135c0af8fcc81df3ee460f8fca81b304d4243804d00b2007400580ef01b201142438059006e05eca0d882525b243a445c8125117505ee075848728360e32077c00b026a013400e80ef02f5063696c907e82f705ec0ed846715260ae44128d8d1b1206a20bdc0d72712410a077c0ef02f6011497695d52a0622e445d935326c105ee07581db08ce2a4ca0d88251b5236940d440ef81de011406b83b0826b013400e800b026a3ffa0afc26902da31d209ac045026a057c24380592392119c54980d7061e471c2f28df11bda41f40d481172de2572410f91cc826b011409a815fa5b2471209ac48700b24724075803708ce03bc132813502da2724618413588ce2a4c022815f046e04d486a415fa2aa067c8704135808a119c1f694831032489c44b88b707fe123432381f9039a04d2077c0eb008a121c02c80d72b4503ae233952b02fe2edc98c81131032535414840d788ce172492788cb112a226491388bb2e110136026801d0016121c50480d701d60c0407790190b0613dc50d88b9112e4f9c7ce815f204609b43b891db06ce0e740bd415f912e4f9c7ce8a93249e407c0af8fc481df0c04077818d29f222e445b889727ce52ac7cb418d84da476ca7c83ed117222dc32c81b7033503be18083ed031a) (ReplayFast.packedGroup 6 0x122c45c8897249e4f9c00b80652836015c26f8cf31c8d015e00e8e76808f007475b801700ca011caf88099003a5e5a023c01d1d5e01340328017008e059c04c86930c4e11941f685912bca2e1445c88b709ea490c9138283187a572c0bf80032c960512026c091003a38ea023c091009a026400e8047019e3992023c0990d263f4c45c88b72b66005c00e846507da594c0238dc31cb6137c734404d803a198402683ed00ae38f204cc04d003a3ad2040c58b0b223aea026c04d003a0302026c081009a55bc00b404d803a02642438065002e1dc402c80a1009a3aba04cc065002e01fc23d811104d202142438059180216a423d865f0cb254ec3bb86370dca4beca42409181420192040c01d013101be243812a80d33bbc25a8f5e809331d473d404398ea39d200bc01700ca012400e800b00863a0c062816917e601ba021c01700ca01240b48bf3003a002c04082391d1639c40348283229e590434985c924ae010a040c16917e601a475a806f983e39da034c1690a2209b49718143294a54641e4844f0175016e2888165095101260088017003a002c1f6848714120194024805900d2016c72e82391d02452c8a78467054e3a1c0988e4b0c56589a02dce630142053c0378467018a0ccc12e862b00b501be243805907da390c71f84630a06588a034c0491412007400b80651d0601fc1ac8625090e0164050801100d239847198e6b0072119c12e8e6f01921a7c09a4069814201a2035c33300b501a60a7807f06b2189424380591c760ccc233805b04ba3ad202dc1810aa62064a7d80030002366412940398a161204035859b0446224c3cc84e909ce068caf38038809300740328e631d0602840a783331c7606040378eb6802f007475780650092007400580170142016c2c880810122121c02c80690b220ae4aea9341016d0246243805907f2240a040c0c5020601a4233815d07da0244aea817f09e622e2034ce3f08c613dc1f6969e80b7002c00e804900ca005c034804f8a2e120425f401780ca007400580a10102027418080171da63a2c67c8cf71d92013c722401787da016caf288b7013608e400b914a8137026c00b81f71d8d016e349805a813b002c00e804900ca004428b809d1d4211ec25f82b91cad0276040800b003a0124032809d186a0ae40fb8e54813b145ca95946b033a0d04a958161017e00dc1fc92652851026e0fb8e4281231644a7c88b91182225c42281c502265254148408180920194005801d04da01ec034c2b91c99013615c804d1c62394400b88b680cb0074711405b80b6390a024c01d00ca01a47328e850666012424380a11c7a119c0c0806f1d82016475f825d033e000c00082f280df18c41418c3d103220d49218007800e04da034c065003a121c050806900b207c461a8e630b220382034c01d1cc6002c1f6801d00ca0284034941b00ad01a600e80650142012461a806928363912034c26d09fa1644232932311be357a032c01d1c4a002c00e8065090e016470c85911c3a02440798e2a80cb389470c85911c5a0fb4232848b061a22e202dc69300423b1a02bce331c86093c722404d8b22286cb50848a80930e6c742814f1cc9011e349846507da093cb018e4680872434327403987861fca01ac48109ce17949a3401d8072028401c801d0016282401a81e30086121c1fc80df1ed2121c02c975907da1dbc686848b117222dc4608897108a0ff425693e92a1a1894b9e814b16aa05fc0e281171dde5d04085404380223d2c2438059008655bc243805900b60204241850b06961894023804904c23d9c78d825900ae22e4921804d2a264ed202bd72d1ed10136921835280931dbca868e1b29b9011e24380592b260204241850b069618dc31281110a9e147cb5f802b068a2fe493b86110da2095c32a86d32a9e16040238f251e263bf479383330d320f641528c76808f09847b383ed08ca122c45c9243112e0ff41ff85bb18e2128465a88791a021cb424e85088087564c04084830a160d2c088826716be5e34a86861127fe139c16c853d0dc900d601c801d0a3e002c504804d002200d47a98011090e08347a78d191a2e34547aa846329fa21a41478485152617242e385b9117222ec7a88f172486225c0838811042a0ff427f85030a02202c35a8f031186055c00180430092011c04e9377060e0b2c43d8f2b066207ea01ac00b003a00e40268f65090e28241068057006a019423194fd10d2162c54981332dbe230477a80f9051e17b4422811725d20bdc0bf82cb038a05647994065890e0834ac98ef31eea3de408b8859152655ac0bb828f112a227c12b81bf25d2489440a817f147a334c0378f0b1e3e085c0ca85ed269900d602d8f6108c621a42c588b711b601a414782490bca4ba426e80350d09015e1f6806500ae026c23194fd10d22a4cb6f88b9116e225c1fe862b095a53b415e8f0c81373dd403acd0d02ed0196243820d07da3de4a7e88690b9222e445b8f25112e18ac1fe94ed095a0af4788405780b60a3c12485e525d209fc08785730d0a059404d92590ee63422014c3ed0052556a026c1e31eca00e42438a09009a002c1068f6701d2564c7b1956b04ba015c796404d802200e40058065233a004404683ed090e083478b8d171a2a0132032cf65090e002c01c808d041a01d41f68d3d1e4a34ec026c25b039e)))) (q (q (ReplayFast.packedGroup 6 0x2e62df92d1112e02e4b7140c1815e03044ad95bd08e6388c7b28f4b1e7a189c1f780c91ec228449ce93171032206c08b8f07112e20447778165017e2aaa064ce2312b63cf47b28f4b2b7a5b64406889528462dcc1fe8eef022612b401e84df25be30d40cf8f0681833d8c7b2868f1e9502e61fd87432e31017600880b900ba3b7a05dc42b0801017602e8e231e36011405d80c11ec6109c9418f61039e0624155825905b50306711821d008a11cc14181908177388c78d8d251e9602ec7b08a110312206440d924310225d3c77781ad064a095c0128c3481771664a4e96d910322034921974f064a3bbc9e68c3480bb3b7c33080c1017611d40648427092e29bc2c08e231eca3d847b483190d221e2c783808300ba060c0938eef022e2d8a064c0c11c46031e7b18f1b188e3d8205dc0c10176388c78d8f651ec2284440c8897018e493c79e40c79c463d84508881b1022030c0ba40c181825c340628e231ec63c6c6318f3c818b16642108bfa818302ec941842b1e363d947a58f3d2db25ab205dce231ec63c6c41c8f4a817302bc00840b78b321392005c00b034902960058cea813b002c868409b801637a204cc00b2369024600591b08113002c75440858016459a040c00b20e501f600591b680eb002c8dc406f80164292032c00b236501560058e9c8093002c8cc403380164442018c00b1d4900be00591148053002c7fb4021801646ba008cf570017002c05484ab001602a4243802f00b23d9c010802f0022099ca9d978d001608d49bd80e713022bc4054803325ea00a426f81e3085208f4018862301c6019490e8bc6805300bc00882672f1a002c11a898115e200cc046848700b24a941548091273204a411e80888043002c0548f630102556c45b92271172490c017801104ce002c054823508ce2a749ff81cd0c620a0c0148c3d04aa13d40bf8181065e05247834011801600bc054806f0022002c054804900ea0fb402a8f6100423d7a02ac00b005e02a400881e300aa012434c869708ce021423d82451ec60904214935d083a13a427385e31ed217a4485809d0f3a04343888c0101ea504c3ae85150e820cf47af836d186901d600580a900921a5c1db4011801602a402486991ed201f4008800b005e02a47b08189035a095ca864011801602a402486990d2e0044233802f00ea020424588b9112e026c1fe4049801602a404c808100fa0294005802f0152119c024848725ea123c45c88bf116e490c44b891b244e078c02a975b085218c414181cf064a30f412a86750cee06040c481870e560cd42e9887f083a253c23d80df25110296040800b005e02a4008846700fa4d3c03a848f117222fc921891b1ec63d2c214863105064ed4192867504ae3cb42e9877b089e51ba03ac00b0152021468696451a4a3d8c7a5842900e901f6bae800a8063002c2148055010a00c4121812100f9027600582410852021423d935d09d22c9203ac05500e9026e2568bf91ed10266243812b005d01ae0a7806a805f002c054802f1ec901d623d841d118e106a017c00b0152002c052802f01323b7c04d81e300ea002a04dc1890b163bc489e4075aaee3d9a026c163024500be0268f63005e01d40404099805e3d82040c04d01010226024848700220bf2017c04d005d015e14682b30f3500be017800b014a078c23d9577085251bc2e98edf1ece1a4c14196ec805f00bc97a80810112015c23395d51172026c7b14089810200bc00580a51dc236d47b640578956002a017c00b0152002c0528edf005e002c0f195771ec636d4040402f8016026402b802f0591015e04c805704c6002c019808503c6015423d8245011208f4214935d28de139c27485e90bc61d9c04e8129060a05c416883df0751027611a80a507c64e64b7340898016029464d891f0101015e7b3800b0132021402b808900aa11ec214935d048a51bc27384e90bd2178c3b3814101023c6c2e48f690b2a124a02bc00b014a015c7b1934f1e35015e0248f151db6015c7a14099801602a47b3800b014a02dc02a847b048a0214349809908524d74a3784e90bd230d476f825d0506027448681552d9a3da43a181408133020400580a5017602e42df80991dc502ee7998db51db102e612e890e816f002c054800b014a0c240088edd1e56026612e8098813b489c92b96a92b95026614186930c4e258c097956881130224024822c81230becb12408180923cf203bd30b26b501960a5929f0d51007e03f801e8093012400580a903c5015e14182e2809b02a40054049884a002a023c26f2655010e28b834a802f1e6449c868508ae105c9df400b802e002a00ec5e508fa303cad484ec802f026400e801700ae0134233806504d257c40b98a9318ea447200ec01d0022011c04c801700ae388413495f102e6010a023c099008e282400b8057003a019423e85e500fe09a416495f102e6004c0078249048a01dc02494fd0b9239da03bc3590a160794273863b0da21d9c90d854b0ad615a4379927b0d0a25e41d34057803a3abc04c804d08ce007402b8081091622e444b924f27ce22dc00b806507da023431594af06b613d4abe8e511cf6059c1384057802e0264032804d08ce00741f68591091622e444b93e7249e024431594e300ae01dc04dc89707da0aea03bce691ca6059c03b409181320134233801d0b22) (q (ReplayFast.packedGroup 6 0x58405f8517055a010c02780ab0116051c31d838101da4cf40ec806080a33d2c028846d1e7a0fb408680631ebe036c0908f0681b700ac28b8069017e04347a580631ebe3cf4320847901b63cb40ae80af01e203e460f8f690f063c6c07d803d095a03dc0bf937f24ba0d045e781052bee077a07bc3ad2965036e7af8f4b08da3cf41f68d1f021a01a4330972502fe52cc40c94af044a13e40578e23021e4b0c0888c3a80c711b479e83ed1a3e19040348661011a016c78380af030233c40878e23103252bc9618c3b0a0a141c088402b821a11e40568f611e96046c7b2863500a206242388a0900d250d407b8819103a1e2441a88ed0056036c7af402b9a4a00ac81780631e0d046e08680ad1ec206247a594b3015a3cf423883ed1032046cb408f5e8237206403480ad1e7a190423883ed011a016cb4e8f06821b004408d804900a211b402c8099010a0fb4034811d0042043404e81218c560352086c037010a02a40b080bf2a5600c40bf810c823b01a401b8481179a026c04680f5059254b40728625186a095c035809c8237004404881890092016404c8085015210d401892c3185e043c2df82170ba6187c032410f88da0144a1040f381e63122069c46d1875011e10b80d3008e3122086c0451b0252ca037c2e100dd03363a8810c813f0fb49cf4069819a01a404f810f06de04f2087c06922ea417404f811d02a645ca034c10f019a027c034812106ee046a090c36f0c6a03d408fd4391e0d01a6034810f819a043c02c4069813e0114066811d06ee01a208ec0cd00b211e431a80c52bf630d40568f6102723c1a08dc36f1ebe01cc78382071ed10466028846d1ebe2ccc783409f819a0164081809f019901a67b080692a863d7a089d5512e9d041e13d85932942072c1948928819b03341258084819b03347b280ad0132033608380cd021d041e066808081f7041c1fe40cd8232033407d8113015a3d8a08cc0cd01f60194089c859113e2054ba740cd81f64e2408980fb019a03fc2fc854f0cc216640568dcd02323d2a066c0cd0041046623681172e9e2e44407880d030a225c91388a107fe0ff491495d918be16e42aa40cd81f60044022974f2872203c04e80cd02d22fcc01941138232043c08c811304510466040809102270f7407d41118b8e2eb2087c0ad1ddd04063158100821b097448840cd839e096c2e483ed108e225ca8481ed019a52da085c0af1c45041e47194a081f7041c07d8030820f02bc081c0ad1c4503ee054801081eb01fc1ac406d8b82087412d806c81e711b41704095807e0252078c4790f32167407d404b91423204aec84570095017e213805f1b9a006c2d140e98e921a6c3264035806a312412e87511681031604185110695016e062805a813f02bc02c409580b211e431a842b27a64b0432b82a30c461f9c04a407380e60a6c9e9408780b211e431a80bb013e4b02015c51101060d2c015808680b711e402d40cb82c6032c07440c588f2144461980f1018a03d2072c07f28da03944dc804f0a2e0cec9aa40c58b324bea05bc511069618ec06282b72659008e23c850b0b324bec0b88615016e1334262876729524cb42f580230b6903c623c80830a22059405f8a7728da4a7c1aa81ab06762bd4181935501e603c4b15859f0709015e24082231126043c0d1822b00ae116c01c410184ba1d2c48840f58b3211e404180f481fb11e40418a090842125c20c853718dd033e0ff8c48806b0d74067401ba41e0064007801b181e13a42f29055006a1a14146829d04221c4c31040fb89b6539c22b88a9064e15f207cc63d03d103d60f280f38a22020c9aa8d9481df10849e0404b8c764cb426e804a81d7020c0b5859926ca117469440e981064e541a681e50c764e5a01fc03f1209010e23b804281cf08dc13389812f1a188c9ec96f7092d038e2fc8dd319da483460b40df8842101200ac5f901fa005203cc2dd0de62ea2030c08300c201e206cd43f26310056302961b0029035e1418b9c81ab538c40c94fa81a3170410e81f2804f11cc01340cf80820462064c2fb05bd031626494d88183133c9f2406186fa0182012c4730049025605d86590cae04b413593c4801b001c05480ad0066003404e80c502d200cc093800b010202d41648013012a49ea05ac169189203040dd400d806201140c0811b1032206c40880c9106a209c018800b0102019c05a814d2c124b140ee8443001902560bf8094819354b412b81ac812b05a40d6809504ae0cbcaf780132a310316a9682690145025623986310506073c6b1809481830b7437886f32c59017605680a917e605a40b7805c81730204a1c809c80bb020404e94390061001e0038f5e804b0a0c9209370800f004402e8edf017219841338007046e5e349f8855f2a1a08ec31b86230c3a109c0124007800e02e413386612f1e32dc7b48f631ec21a542c6878b197a125465640078172099c057850b08ee166497d8006804b4afc31f85f6800f11cc71180450c620a0c0498819103620d492188112e9e3bbc0128c3500b63c1c0c08333029e001a05ccedf018211d423980af1c463d9431380b91ec206245088819103e207444b891b11da03142138a6f092e3da42c086910f1648f42b140c5a2b63d8c42c8f3c81735c34711804508e63d8c0628f3d0172203c40c942302364c64777969b1e0d) (ReplayFast.packedGroup 6 0x20849218811114a4c340078f63002a3cf41f6802501aa22d47a58f0709ea109c22680e70b023c6c0e783250ffe095479680b3065e15340a483631ddd005614184730126206c40888192486209c004803f12b602ec7778f1b095a056c08b93a300ce078406e400f8506002400584730126206c45286610a3e517c7a580151e7a03bc00740158506002400584730126206c4088819112e1984ba793cb2b563bbc78d8217007a099c00a4025912e0fbc1ff8c5f2bb22dcc11283fd0b560454161400b808a042a004c011001200ac2398283015200c400595c6801300dc0048c4902da2742004c15d001200dc01584730086011c022802f05060974012809300de206413292431706529c14e93c6805f00240218047006e02fc022802b0c4e00ec3a88349141201fc011808d005e35ec28b819d032e529404d8048805f00945f9802e808f00ac313803b0ea20d2401b8a0900fe008c0468047017e02a405280891af6145c0ce8197294a012601680d6808f00ac000809c8087010c04c400980860264015816108e60b8404e40058b7e5b8a000c001000a11cc0048000808700dc3b8826d0152372c624807b029600c4022802b08e60a0c0498819106a481404e400189fa189c23980d51852000441d97348083148c9d4403b83fe0d6c46f400980124c3a01cc37504a100d614182f50c91003e03884e70842037c00784e91712038c637402b80fa008e0098022803f00a405080108033007c0098023015e040c00c802b015a031a015c0130046005c05680951ec9007e0098023015e040c00e801f205e02b47968f611e0e59d49118a10803f004c1a18022803b008c23c80ad018a18d47b2401b8046021c1a140198026008c9f9834280270064056802b1ebe007c78d825b003219040578e2300363bbc093801302b6045c13b817d1645006e00b80af1c46096c0e780ef1e9652fc01f8f628027005c0578e23008a18ac7af80351a4234947778127022e01b47b1842b0036004c08c8f4a8027145c77781171ebe056c12d80171ba2182c2c08f690e9200740bf89050026050c0a4838707162d02015c01f1e36096c0e780190c82005c0578e2300723bbc093811700563cb413b82c116720b743788b3c807331440618f4b297e3d8a015c0af1c46047c00b80af1c460114690816b01d603f47b08f4b14220fbc08488188033007c008802b004202a400b803304b618ac0188045007231240ae875101a20194703804900320fbc236809101aa02740278081024e002c03c82c1081d00e6018801718ba0e5405c402b802e00ec16480a9006200ac04e943926420202015c03301460204093800b0169007e00f80ad0c56007c00b895b1ec634846928479005602340578e23008a00d401c80c101de3d2c1f7846d01e2035407c8f691e0e012c34d80cb121a055201cc62b006a153c00b80af1c46348c68f8eef02b6045c9b584212e9e3d2c407880d102611b4078930b244e22849868f692a8e48a48ac81072b0900d600b80af1c463d8423884f702a62844777881910f20fbc0778f4a803f00ac00880170c562f3404d80a904ca00e40488481006a0ab400f9433013a03cc02440358062005c03f851f0c820204093800b287202746798034807302a4018804517e6052c41e835b0016237ca1980ce805700e40568039002e010c2168421008200ac2408f5f1c463d2c28581130821010e02080390056120424b4041807200ac2cc80fe807300ac240801701362f3400880210c5601fcaf892e118924c8405b825d01020274a1c806b006211b421280488057005c020802b002e02bc0568f5f1c464c847b083dd1ddd00ae0488011004211c431595f118920974035809d04ca57ba00ec1172bae0364420843f00ed00660ff88df244e28442948054802f005c79e8017015a021200bc017004602b400b8019003a3d947118f630c6a196463182671e35007605780228033005c01580190046109c941847d0832282402f40198056008c2138c0f09ba587400c800f2aee01a400e84a3094e4984a0e8f651d6a47440b788492391008e02c8098802f282401c80af07da00ac0568d251c46011431580431e0e060498b8f6100463d7c02f8f6310b216fc44e889525b6489c07495bb1ed209e42ce80171a15008e03480ad005602342cc8dcd1ec6008c02b85bf1e5a04047b4404380d202b404680431ebe388c0228d25005618ac02f8f6318c616fc0298f1b042e5b5c0668f2c80732824008805b013a02a4018804501360fb401580690c564c5c048803900c2018c0328c6310b216fc019889d112a014c42e9225008d018e2f280c9242e1e6c14482310e2a1872030c02102a2060403a85a90b265e0c07088df1892489c912816d04d2023c5398247171d00e604e8069006e01fc015808d01ea0b240b78b19007259dc62480b100e9016e0348161006e0234015847d0136039405f80a9006200843158051012254aca1492650a2e51ac94f89d10681014623894f1013d010e041847900b6144431a834a80570434056804300a200ac0868f3d1e963d9478383ed08da01cc0c08cf11ed220640308f5f09fa054407b85931e5a09ac4d84061811a01cc7b48f07030211e40348cf506d23cb4139833307b2271c3ad8a6080870144015810d00d202341b780431ec9014608680ad00a1010e01b807f08f2))) (q (ReplayFast.packedGroup 4 0x11cc31382832602073c12d80408003002c00a8f6700063da414180090b3a0094777803d03b600bc25784b307da11dc2398f650c4e349468f8d231a4202340008f2d0ea20b8412e8f07010602fc94980af02fe06740cb8e23263200b4b2e804500562064155890d107e21e411281d103a6001429086b5038e302c42a83d70441000e0128eef005e12b41f6800b002a3d9c2398f650c4e00c478393f9000500c627e948d2f05000e00580151ece0a0c7b287490d2211cc313851f1e5a05541ec825d05c2243401c8f07244e495c19794a7065a000c04b402f801202bc711802b112a0ff2015d227001600549ed8f66800300242ce84771a4a002c00a8f671eca348404683e500560004783402b84c6145cb098163009a4a4c94f933d032e597414a96e6804b002405793891c4500560098f648017002c004851f1ece005c04a800900163d9c00b80af02064fcc78d8f63043a00641b780731e0e3da40c0859301a63d2c0778c4b1ddd003e2108c3b08da3d2a005c631001e3d840128e230056002c7b180251c46003c7b08d251a4200240a98a1110923bbc40d84dd017a20440388f1b28563d2a005c0251c4600240058015004a388c0078f610c6200ae0288f3c804b02bc004400f8012042c004854f0016347c318828308e6024c40c881b103a) (q (ReplayFast.packedGroup 3 0x2bc00d81031e0e00647b1818125060874007400580060004010802300fa000404681db0019000e00280030022000402e8020800b000c0568f650002023400393f31ecd000e01980ad1e35000600080ad001100060008f61031213dc00580151ece3d943138009004e00d478d8f4b22b602bc79e80511c45000600580151ece3d9400480011e7a000c4ad8f630d1e456c7a540039e3600240008f3d08ee002c00a8f6708e63d94141937104b6217492b881f121a4c14b328e231ed210b461f4001801600547b38f65004a3bbc01784ad000205740a88f2d1e0e4fe40014001805e002c00a8f671eca0004001cf1b07da) (ReplayFast.packedGroup 2 0x180a7000202b4002400180023b7a002c0010051000e00f80018002001400180ad0041000e04680010006001402e800c800700140018013015a01f2002c0030026000404680071ecd000e00280ad000a000c000808d000e3d7c7b38017003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38139 : (runProg 6 (evenMask 217) (s38139,get4 s38139 0) p38139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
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
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h102 h108 h114 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38139 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R (R Z7153 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z936,Z4304,Z936,Z936⟩,⟨(R (R Z1759 u102 102) u114 114),Z5265,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2652,(R (R Z6644 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3593,(R (R Z7274 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1163 21),Z4512,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1998 101),(R Z5704 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2852,Z6830,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z541 91),Z3786,Z7523,(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),(R Z4696 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),(R Z6039 u6 6),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6922 u6 6),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4115,Z7755,(R u16 Z726 16)⟩,⟨Z1531,Z5086,Z1531,Z1531⟩,⟨Z2435,Z6178,Z2435,Z2435⟩,⟨Z3207,(R Z7033 u6 6),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,Z7169,(R u65 Z28 65)⟩,⟨(R Z1011 u24 24),(R Z4354 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1845,(R Z5403 u114 114),Z1845,Z1845⟩,⟨(R Z2698 u120 120),(R Z6722 u6 6),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3642,Z7310,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1238 88),Z4550,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u57 Z2080 57),(R (R Z5774 u36 36) u114 114),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2876,Z6854,Z2876,Z2876⟩⟩,⟨⟨Z593,Z3829,(R (R Z7550 u44 44) u108 108),Z593⟩,⟨(R u91 Z1423 91),Z4905,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2330,(R (R (R Z6074 u6 6) u44 44) u108 108),Z2330,Z2330⟩,⟨Z3105,(R Z6955 u6 6),Z3105,Z3105⟩⟩,⟨⟨Z770,Z4160,Z7784,Z770⟩,⟨Z1547,Z5116,Z1547,Z1547⟩,⟨(R (R Z2483 u80 80) u108 108),Z6250,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3257,Z7054,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3470,Z7205,(R u65 Z71 65)⟩,⟨(R u88 Z1034 88),Z4404,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z1880 37),(R Z5450 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,Z6744,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),Z3696,Z7357,(R u65 Z441 65)⟩,⟨Z1324,(R Z4608 u120 120),Z1324,Z1324⟩,⟨(R Z2143 u44 44),Z5851,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2935 121),Z6872,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z665,Z3866,Z7696,Z665⟩,⟨(R Z1495 u85 85),Z4964,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2371,Z6101,Z2371,Z2371⟩,⟨Z3155,(R Z6996 u6 6),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z796 16),Z4196,Z7812,(R u16 Z796 16)⟩,⟨(R u91 Z1584 91),Z5145,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,(R (R Z6374 u44 44) u108 108),Z2554,Z2554⟩,⟨Z3274,Z7091,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z139,Z3531,Z7252,Z139⟩,⟨(R (R Z1121 u6 6) u24 24),Z4470,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R u37 Z1959 37),(R Z5598 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,Z6770,Z2806,Z2806⟩⟩,⟨⟨Z495,Z3743,Z7384,Z495⟩,⟨(R u27 Z1364 27),(R Z4659 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2193 u44 44),Z5976,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2953 57),(R Z6895 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z702,Z4052,Z7738,Z702⟩,⟨Z1512,(R Z5047 u120 120),Z1512,Z1512⟩,⟨Z2406,(R (R Z6141 u44 44) u108 108),Z2406,Z2406⟩,⟨Z3188,(R (R (R Z7017 u6 6) u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z894,Z4246,(R (R Z7832 u44 44) u108 108),Z894⟩,⟨(R u88 Z1641 88),(R (R Z5179 u114 114) u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2621,Z6564,Z2621,Z2621⟩,⟨Z3296,Z7132,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R (R Z7157 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u27 Z954 27),Z4318,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5317 u36 36),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2660,Z6657,Z2660,Z2660⟩⟩,⟨⟨Z290,Z3614,Z7278,Z290⟩,⟨(R u88 Z1181 88),Z4526,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5734 u120 120),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2856 u120 120),Z6836,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3792,Z7528,(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),(R Z4710 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2299,(R Z6048 u6 6),Z2299,Z2299⟩,⟨Z3074,(R Z6926 u6 6),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z733 16),Z4128,Z7759,(R u16 Z733 16)⟩,⟨Z1535,Z5091,Z1535,Z1535⟩,⟨Z2443,(R (R Z6205 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3211,Z7039,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z7174,(R u65 Z32 65)⟩,⟨(R Z1015 u24 24),Z4362,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1854,Z5409,Z1854,Z1854⟩,⟨(R u37 Z2708 37),(R Z6727 u6 6),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3651,Z7314,(R u88 (R u72 Z391 72) 88)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z4564 u36 36),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u121 Z2106 121),(R Z5780 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2914 57),Z6858,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3837,Z7555,(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1428 91),Z4909,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,(R Z6079 u6 6),Z2342,Z2342⟩,⟨(R u57 Z3117 57),(R Z6982 u6 6),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4166 u114 114),Z7792,(R Z774 u80 80)⟩,⟨Z1552,Z5124,Z1552,Z1552⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6267 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3262,(R (R Z7061 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z7212,(R u1 Z91 1)⟩,⟨(R u21 Z1046 21),Z4416,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5470 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2768,Z6750,Z2768,Z2768⟩⟩,⟨⟨Z459,Z3713,Z7361,Z459⟩,⟨Z1331,Z4624,Z1331,Z1331⟩,⟨Z2160,(R Z5863 u120 120),Z2160,Z2160⟩,⟨(R u121 Z2941 121),Z6876,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,Z3879,(R (R Z7712 u44 44) u108 108),Z670⟩,⟨Z1500,Z4990,Z1500,Z1500⟩,⟨(R Z2379 u102 102),Z6106,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3172,(R Z7000 u6 6),Z3172,Z3172⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4208,(R (R Z7820 u44 44) u108 108),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1591 91),(R (R Z5151 u36 36) u114 114),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z6395,Z2560,Z2560⟩,⟨Z3278,Z7118,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3566,Z7256,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u88 Z1135 88),Z4484,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z1969 37),Z5607,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2813,Z6775,Z2813,Z2813⟩⟩,⟨⟨Z501,Z3750,Z7389,Z501⟩,⟨(R u91 Z1378 91),Z4668,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2214,Z5994,Z2214,Z2214⟩,⟨(R u121 Z2973 121),(R Z6901 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z706,Z4072,Z7742,Z706⟩,⟨Z1516,Z5065,Z1516,Z1516⟩,⟨Z2414,Z6145,Z2414,Z2414⟩,⟨Z3195,(R (R (R Z7021 u6 6) u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z904 u2 2),Z4256,Z7837,(R Z904 u2 2)⟩,⟨(R Z1655 u80 80),(R Z5188 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2630,(R (R Z6604 u44 44) u108 108),Z2630,Z2630⟩,⟨Z3303,Z7136,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7161,(R u65 Z20 65)⟩,⟨(R u91 Z979 91),Z4326,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1788 u36 36),(R (R Z5376 u36 36) u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),Z6691,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3619,Z7284,(R (R Z322 u5 5) u8 8)⟩,⟨Z1193,Z4536,Z1193,Z1193⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5747 u120 120),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2861,Z6842,Z2861,Z2861⟩⟩,⟨⟨Z560,Z3813,(R (R Z7539 u44 44) u108 108),Z560⟩,⟨(R u27 Z1399 27),(R Z4718 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),(R Z6062 u6 6),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3089,(R Z6930 u6 6),Z3089,Z3089⟩⟩,⟨⟨Z744,Z4140,Z7764,Z744⟩,⟨Z1539,(R Z5096 u114 114),Z1539,Z1539⟩,⟨(R u16 Z2450 16),Z6209,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3233,Z7045,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R (R Z7181 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u88 Z1022 88),Z4372,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1863,(R Z5433 u36 36),Z1863,Z1863⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6731,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3666,Z7319,(R (R u72 Z401 72) u80 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4576 u36 36) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2126,(R Z5805 u114 114),Z2126,Z2126⟩,⟨(R u57 Z2926 57),(R (R Z6864 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z621,Z3854,Z7564,Z621⟩,⟨(R u21 Z1449 21),(R Z4917 u120 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2351 u38 38),(R Z6086 u6 6),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3136 121),(R Z6987 u6 6),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4178,(R (R Z7798 u44 44) u108 108),(R u16 Z780 16)⟩,⟨(R u27 Z1560 27),Z5131,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),Z6282,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3266,Z7065,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,(R (R Z7241 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4436,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z5491,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2777 u38 38),Z6759,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z472,Z3719,(R (R Z7370 u44 44) u108 108),Z472⟩,⟨Z1350,Z4640,Z1350,Z1350⟩,⟨(R Z2164 u108 108),Z5872,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2945 121),Z6880,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z675 16),Z3883,(R (R Z7716 u44 44) u108 108),(R u16 Z675 16)⟩,⟨Z1504,Z5003,Z1504,Z1504⟩,⟨Z2388,Z6116,Z2388,Z2388⟩,⟨Z3178,(R Z7005 u6 6),Z3178,Z3178⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4220,(R (R Z7824 u44 44) u108 108),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1598 91),(R Z5168 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2565,Z6510,Z2565,Z2565⟩,⟨Z3282,Z7124,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3572,Z7264,(R u72 Z172 72)⟩,⟨Z1139,(R Z4492 u114 114),Z1139,Z1139⟩,⟨(R u37 Z1973 37),(R Z5647 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,Z6795,Z2824,Z2824⟩⟩,⟨⟨Z508,Z3757,Z7393,Z508⟩,⟨(R u91 Z1382 91),(R (R Z4678 u114 114) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2221 u108 108),Z6006,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2979 121),(R Z6911 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z716,Z4088,Z7746,Z716⟩,⟨Z1520,Z5072,Z1520,Z1520⟩,⟨Z2420,Z6149,Z2420,Z2420⟩,⟨Z3199,(R Z7025 u6 6),Z3199,Z3199⟩⟩,⟨⟨Z920,Z4272,Z7841,Z920⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5192,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2642,(R (R Z6631 u44 44) u108 108),Z2642,Z2642⟩,⟨(R Z3312 u120 120),Z7142,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,Z7165,(R u65 Z24 65)⟩,⟨Z992,Z4344,Z992,Z992⟩,⟨Z1812,Z5383,Z1812,Z1812⟩,⟨Z2693,(R Z6715 u6 6),Z2693,Z2693⟩⟩,⟨⟨(R u72 Z334 72),Z3635,Z7288,(R u72 Z334 72)⟩,⟨(R u88 Z1229 88),Z4542,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2064,Z5751,Z2064,Z2064⟩,⟨Z2867,Z6846,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z577 16),Z3823,(R (R Z7546 u44 44) u108 108),(R u16 Z577 16)⟩,⟨(R u27 Z1403 27),Z4726,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),(R Z6068 u6 6),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3100,(R Z6951 u6 6),Z3100,Z3100⟩⟩,⟨⟨Z764,Z4148,(R (R Z7769 u44 44) u108 108),Z764⟩,⟨Z1543,(R Z5105 u36 36),Z1543,Z1543⟩,⟨Z2463,Z6224,Z2463,Z2463⟩,⟨Z3245,Z7049,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3447,Z7185,(R u65 Z67 65)⟩,⟨Z1029,(R Z4384 u36 36),Z1029,Z1029⟩,⟨(R Z1868 u108 108),Z5440,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u101 Z2734 101),Z6738,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3690,Z7350,(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4592,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2137,(R Z5847 u120 120),Z2137,Z2137⟩,⟨(R u121 Z2931 121),(R (R Z6868 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z640 u5 5),Z3861,Z7691,(R Z640 u5 5)⟩,⟨Z1477,Z4953,Z1477,Z1477⟩,⟨Z2358,(R Z6092 u6 6),Z2358,Z2358⟩,⟨(R u121 Z3143 121),(R Z6992 u6 6),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4186,(R (R Z7802 u44 44) u108 108),(R u16 Z787 16)⟩,⟨(R u27 Z1570 27),Z5139,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2547,Z6291,Z2547,Z2547⟩,⟨Z3270,Z7086,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,Z7248,(R u65 Z126 65)⟩,⟨(R u21 Z1100 21),(R Z4456 u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1902 101),Z5571,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),Z6763,(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R Z481 u2 2),Z3735,(R (R Z7379 u44 44) u108 108),(R Z481 u2 2)⟩,⟨Z1356,(R Z4650 u114 114),Z1356,Z1356⟩,⟨Z2168,Z5959,Z2168,Z2168⟩,⟨(R u57 Z2949 57),(R Z6890 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z683 16),Z3891,Z7724,(R u16 Z683 16)⟩,⟨Z1508,(R Z5038 u120 120),Z1508,Z1508⟩,⟨Z2398,Z6128,Z2398,Z2398⟩,⟨Z3182,(R Z7010 u6 6),Z3182,Z3182⟩⟩,⟨⟨(R Z878 u85 85),(R Z4232 u114 114),(R (R Z7828 u44 44) u108 108),(R Z878 u85 85)⟩,⟨(R u16 Z1622 16),(R Z5174 u120 120),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2606,(R (R Z6542 u44 44) u108 108),Z2606,Z2606⟩,⟨Z3288,Z7128,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3578,Z7270,(R u72 Z185 72)⟩,⟨Z1148,Z4504,Z1148,Z1148⟩,⟨(R u101 Z1987 101),Z5660,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2843,Z6800,Z2843,Z2843⟩⟩,⟨⟨(R u27 Z518 27),Z3775,Z7512,(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),(R Z4686 u114 114),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2281 37),Z6023,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6915 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4106 u120 120),(R (R Z7751 u44 44) u108 108),(R Z720 u80 80)⟩,⟨Z1527,Z5081,Z1527,Z1527⟩,⟨Z2429,Z6159,Z2429,Z2429⟩,⟨Z3203,(R Z7029 u6 6),Z3203,Z3203⟩⟩,⟨⟨(R Z932 u114 114),Z4288,Z7848,(R Z932 u114 114)⟩,⟨Z1712,Z5236,Z1712,Z1712⟩,⟨Z2647,(R (R Z6637 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3326,(R (R Z7154 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z4308,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1760 u102 102),(R Z5294 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2654,(R (R Z6645 u44 44) u108 108),Z2654,Z2654⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3598,(R (R Z7275 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1164 21),(R Z4516 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1999 101),(R Z5710 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2853 u120 120),(R (R Z6832 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3787,(R (R Z7524 u44 44) u108 108),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z4700,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R Z6045 u6 6),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6923 u6 6),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4116,Z7756,(R u16 Z728 16)⟩,⟨Z1532,Z5088,Z1532,Z1532⟩,⟨Z2437,Z6190,Z2437,Z2437⟩,⟨Z3208,(R Z7034 u6 6),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3403,Z7170,(R u65 Z29 65)⟩,⟨(R Z1012 u24 24),(R Z4356 u120 120),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1847,(R (R Z5404 u114 114) u120 120),Z1847,Z1847⟩,⟨(R (R Z2699 u114 114) u120 120),(R (R (R Z6724 u6 6) u44 44) u108 108),(R (R Z2699 u114 114) u120 120),(R (R Z2699 u114 114) u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z3644,Z7311,(R u72 Z383 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4552,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u121 Z2093 121),(R (R (R Z5775 u36 36) u114 114) u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2881 u24 24),Z6855,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z605,Z3830,(R (R Z7551 u44 44) u108 108),Z605⟩,⟨(R u91 Z1424 91),Z4906,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2335,(R (R (R Z6075 u6 6) u44 44) u108 108),Z2335,Z2335⟩,⟨(R u57 Z3106 57),(R Z6956 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4162,Z7786,(R Z771 u80 80)⟩,⟨Z1548,Z5120,Z1548,Z1548⟩,⟨(R (R Z2484 u80 80) u108 108),Z6254,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3258,Z7057,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3472,(R (R Z7208 u44 44) u108 108),Z88⟩,⟨Z1035,(R Z4408 u120 120),Z1035,Z1035⟩,⟨(R u37 Z1882 37),Z5451,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2755,Z6745,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z443 65),Z3707,Z7358,(R u65 Z443 65)⟩,⟨Z1326,Z4612,Z1326,Z1326⟩,⟨Z2148,(R (R Z5853 u114 114) u120 120),Z2148,Z2148⟩,⟨(R u121 Z2937 121),Z6873,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z666,Z3868,(R (R Z7698 u44 44) u108 108),Z666⟩,⟨Z1496,Z4979,Z1496,Z1496⟩,⟨Z2374,Z6102,Z2374,Z2374⟩,⟨Z3158,(R Z6997 u6 6),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4198,Z7816,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1585 91),Z5146,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2555,Z6378,Z2555,Z2555⟩,⟨Z3275,Z7092,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z141,Z3539,Z7253,Z141⟩,⟨(R u88 Z1132 88),Z4472,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1960 37),Z5599,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2808,(R (R Z6772 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨Z497,Z3746,Z7385,Z497⟩,⟨(R u27 Z1368 27),(R Z4660 u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2194 u44 44),Z5986,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2954 57),(R Z6897 u6 6),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z703,Z4054,Z7739,Z703⟩,⟨Z1513,(R Z5053 u120 120),Z1513,Z1513⟩,⟨Z2407,(R (R Z6142 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3192,(R (R (R Z7018 u6 6) u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z896,Z4248,Z7833,Z896⟩,⟨(R u88 Z1643 88),(R Z5180 u114 114),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2623,Z6589,Z2623,Z2623⟩,⟨Z3297,Z7133,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,Z7158,(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z4320,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z5333,Z1765,Z1765⟩,⟨Z2662,Z6659,Z2662,Z2662⟩⟩,⟨⟨(R Z298 u102 102),Z3615,Z7280,(R Z298 u102 102)⟩,⟨(R u88 Z1182 88),Z4528,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5735,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2857 u120 120),Z6837,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3799,Z7529,(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),(R Z4712 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2304 101),(R Z6057 u6 6),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3075 u44 44),(R Z6927 u6 6),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z734 16),Z4130,Z7760,(R u16 Z734 16)⟩,⟨Z1536,(R Z5092 u36 36),Z1536,Z1536⟩,⟨(R u16 Z2444 16),(R (R Z6206 u44 44) u108 108),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3219,Z7042,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3418,Z7177,(R u65 Z33 65)⟩,⟨(R u88 Z1016 88),Z4364,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1856,(R Z5412 u120 120),Z1856,Z1856⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6728 u6 6),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u72 Z392 72),Z3661,Z7315,(R u72 Z392 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4566 u36 36) u114 114),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,(R (R Z5783 u36 36) u120 120),Z2112,Z2112⟩,⟨(R u57 Z2915 57),Z6861,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3839,Z7556,(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1429 91),Z4910,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,(R Z6080 u6 6),Z2345,Z2345⟩,⟨(R u57 Z3118 57),(R Z6983 u6 6),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4168 u114 114),Z7794,(R Z775 u80 80)⟩,⟨(R u27 Z1554 27),Z5125,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z6269,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3263,Z7062,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,Z7213,(R u1 Z92 1)⟩,⟨(R u21 Z1051 21),Z4424,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1894 101),Z5474,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,Z6753,Z2771,Z2771⟩⟩,⟨⟨Z463,Z3715,(R (R Z7363 u44 44) u108 108),Z463⟩,⟨Z1344,(R Z4626 u114 114),Z1344,Z1344⟩,⟨Z2161,(R Z5869 u120 120),Z2161,Z2161⟩,⟨(R u121 Z2942 121),Z6877,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,Z3880,(R (R Z7713 u44 44) u108 108),Z671⟩,⟨Z1501,Z4991,Z1501,Z1501⟩,⟨(R Z2380 u102 102),Z6107,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3173,(R (R (R Z7002 u6 6) u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4210,(R (R Z7821 u44 44) u108 108),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1592 91),Z5158,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2561,(R (R Z6505 u44 44) u108 108),Z2561,Z2561⟩,⟨Z3279,Z7119,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3568,(R (R Z7258 u44 44) u108 108),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u88 Z1136 88),Z4486,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1970 37),(R (R Z5613 u36 36) u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,Z6776,Z2815,Z2815⟩⟩,⟨⟨Z504,Z3752,Z7390,Z504⟩,⟨(R u91 Z1379 91),Z4672,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2217 u108 108),Z6000,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),(R Z6906 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z707,Z4076,Z7743,Z707⟩,⟨Z1517,Z5066,Z1517,Z1517⟩,⟨Z2415,Z6146,Z2415,Z2415⟩,⟨Z3196,(R Z7022 u6 6),Z3196,Z3196⟩⟩,⟨⟨(R Z906 u2 2),Z4260,Z7838,(R Z906 u2 2)⟩,⟨Z1659,(R Z5189 u120 120),Z1659,Z1659⟩,⟨Z2632,Z6618,Z2632,Z2632⟩,⟨Z3306,(R (R Z7138 u44 44) u108 108),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z7162,(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z4328,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1789 u36 36),(R Z5377 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2681,Z6692,Z2681,Z2681⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3620,Z7285,(R (R Z323 u5 5) u8 8)⟩,⟨Z1194,(R Z4538 u120 120),Z1194,Z1194⟩,⟨(R u72 Z2046 72),(R Z5748 u120 120),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2862,Z6843,Z2862,Z2862⟩⟩,⟨⟨Z565,Z3814,Z7540,Z565⟩,⟨(R u27 Z1400 27),(R Z4720 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R Z6064 u6 6),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3093,(R Z6948 u6 6),Z3093,Z3093⟩⟩,⟨⟨Z750,Z4142,Z7766,Z750⟩,⟨Z1540,Z5099,Z1540,Z1540⟩,⟨(R u16 Z2451 16),Z6210,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3234,(R (R Z7046 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3441,Z7182,(R u65 Z64 65)⟩,⟨(R u88 Z1026 88),Z4374,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1865 u108 108),Z5436,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6732,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z406,Z3668,Z7343,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4580 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2134,(R Z5819 u120 120),Z2134,Z2134⟩,⟨(R u57 Z2928 57),(R (R Z6865 u44 44) u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z634,Z3858,Z7565,Z634⟩,⟨(R u21 Z1455 21),Z4918,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2353 u38 38),(R Z6088 u6 6),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3137 121),(R Z6988 u6 6),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4180,(R (R Z7799 u44 44) u108 108),(R u16 Z781 16)⟩,⟨(R u27 Z1564 27),Z5135,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2532 121),Z6284,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3267,Z7066,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3512,Z7244,(R u1 Z103 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4444,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1898 101),Z5492,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2778 u38 38),Z6760,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z475,Z3721,Z7372,Z475⟩,⟨Z1353,Z4642,Z1353,Z1353⟩,⟨(R Z2165 u108 108),(R Z5954 u6 6),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2946,Z6881,Z2946,Z2946⟩⟩,⟨⟨Z677,Z3884,(R (R Z7717 u44 44) u108 108),Z677⟩,⟨Z1505,Z5005,Z1505,Z1505⟩,⟨Z2389,Z6125,Z2389,Z2389⟩,⟨Z3179,(R Z7006 u6 6),Z3179,Z3179⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4224,(R (R Z7825 u44 44) u108 108),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1606,Z5171,Z1606,Z1606⟩,⟨Z2594,Z6514,Z2594,Z2594⟩,⟨Z3283,Z7125,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3574,(R (R Z7265 u44 44) u108 108),(R u72 Z174 72)⟩,⟨Z1140,(R Z4498 u120 120),Z1140,Z1140⟩,⟨(R u37 Z1974 37),(R Z5649 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2827,Z6796,Z2827,Z2827⟩⟩,⟨⟨Z509,Z3760,Z7394,Z509⟩,⟨(R u91 Z1383 91),(R (R Z4680 u114 114) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,Z6010,Z2222,Z2222⟩,⟨(R u121 Z2982 121),(R Z6912 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z717,Z4096,(R (R Z7748 u44 44) u108 108),Z717⟩,⟨Z1521,Z5075,Z1521,Z1521⟩,⟨Z2421,Z6151,Z2421,Z2421⟩,⟨Z3200,(R Z7026 u6 6),Z3200,Z3200⟩⟩,⟨⟨Z926,(R Z4276 u36 36),Z7843,Z926⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5210,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2644,(R (R Z6632 u44 44) u108 108),Z2644,Z2644⟩,⟨(R Z3314 u120 120),Z7143,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z7166,(R u65 Z25 65)⟩,⟨Z1003,(R Z4346 u114 114),Z1003,Z1003⟩,⟨Z1813,Z5388,Z1813,Z1813⟩,⟨(R (R Z2694 u114 114) u120 120),(R Z6717 u6 6),(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨(R u72 Z335 72),Z3637,Z7290,(R u72 Z335 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4544,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u57 Z2067 57),Z5752,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2870,Z6847,Z2870,Z2870⟩⟩,⟨⟨Z579,Z3824,(R (R Z7547 u44 44) u108 108),Z579⟩,⟨(R u27 Z1404 27),Z4728,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),(R Z6069 u6 6),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3101 u108 108),(R (R (R Z6952 u6 6) u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z765,(R Z4150 u36 36),(R (R Z7776 u44 44) u108 108),Z765⟩,⟨Z1544,Z5108,Z1544,Z1544⟩,⟨Z2464,Z6228,Z2464,Z2464⟩,⟨Z3246,Z7050,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3449,Z7186,(R u65 Z68 65)⟩,⟨Z1030,Z4396,Z1030,Z1030⟩,⟨(R Z1869 u108 108),Z5443,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z6741 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z429,Z3691,Z7354,Z429⟩,⟨Z1307,Z4596,Z1307,Z1307⟩,⟨(R Z2138 u44 44),(R Z5848 u120 120),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2932 121),Z6869,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z642 u5 5),Z3862,Z7693,(R Z642 u5 5)⟩,⟨Z1483,Z4954,Z1483,Z1483⟩,⟨Z2362,(R Z6093 u6 6),Z2362,Z2362⟩,⟨(R u121 Z3144 121),(R Z6993 u6 6),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4188,Z7803,(R u16 Z789 16)⟩,⟨(R u27 Z1571 27),Z5141,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2551,Z6362,Z2551,Z2551⟩,⟨Z3271,(R (R Z7088 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,Z7249,(R u65 Z127 65)⟩,⟨(R u21 Z1102 21),Z4460,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1903 101),Z5587,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6765,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R Z484 u2 2),Z3737,(R (R Z7380 u44 44) u108 108),(R Z484 u2 2)⟩,⟨Z1357,(R Z4652 u114 114),Z1357,Z1357⟩,⟨(R Z2169 u108 108),Z5962,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2950 57),(R Z6891 u6 6),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z684 16),(R Z3951 u114 114),Z7727,(R u16 Z684 16)⟩,⟨Z1509,Z5039,Z1509,Z1509⟩,⟨Z2401,Z6130,Z2401,Z2401⟩,⟨Z3184,(R Z7011 u6 6),Z3184,Z3184⟩⟩,⟨⟨Z883,(R Z4238 u120 120),(R (R Z7829 u44 44) u108 108),Z883⟩,⟨(R u16 Z1625 16),Z5175,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2613,(R (R Z6544 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3291,Z7129,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3579,Z7271,(R u72 Z186 72)⟩,⟨(R u21 Z1160 21),Z4506,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1995 101),(R (R Z5666 u36 36) u114 114),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2845,Z6801,Z2845,Z2845⟩⟩,⟨⟨(R u27 Z522 27),Z3776,Z7513,(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R Z4688 u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2284 37),(R Z6033 u6 6),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6916 u6 6),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4108 u120 120),(R (R Z7752 u44 44) u108 108),(R Z721 u80 80)⟩,⟨Z1528,(R Z5082 u114 114),Z1528,Z1528⟩,⟨Z2430,Z6162,Z2430,Z2430⟩,⟨Z3204,(R Z7030 u6 6),Z3204,Z3204⟩⟩,⟨⟨(R Z933 u114 114),(R Z4290 u114 114),Z7849,(R Z933 u114 114)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5248 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2648,(R (R Z6639 u44 44) u108 108),Z2648,Z2648⟩,⟨Z3319,Z7147,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3327,(R (R Z7155 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u27 Z945 27),Z4312,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1761 u102 102) u114 114),Z5297,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2656,(R (R Z6652 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u72 Z284 72),Z3599,(R (R Z7276 u44 44) u108 108),(R u72 Z284 72)⟩,⟨(R Z1173 u24 24),Z4520,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z2000 101),(R (R Z5711 u36 36) u114 114),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2854 u120 120),Z6833,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3789,Z7525,(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z4704,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2294 37),(R Z6046 u6 6),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3052,(R Z6924 u6 6),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z729 16),Z4122,Z7757,(R u16 Z729 16)⟩,⟨Z1533,Z5089,Z1533,Z1533⟩,⟨Z2438,Z6194,Z2438,Z2438⟩,⟨Z3209,(R Z7035 u6 6),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3410,Z7171,(R u65 Z30 65)⟩,⟨Z1013,Z4358,Z1013,Z1013⟩,⟨Z1848,(R Z5405 u114 114),Z1848,Z1848⟩,⟨Z2700,(R Z6725 u6 6),Z2700,Z2700⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3645,Z7312,(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z4556 u36 36),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u121 Z2096 121),(R (R Z5776 u36 36) u114 114),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2884 u24 24),(R (R Z6856 u44 44) u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z612 u80 80),Z3833,Z7552,(R Z612 u80 80)⟩,⟨(R u91 Z1426 91),Z4907,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2339,(R (R (R Z6076 u6 6) u44 44) u108 108),Z2339,Z2339⟩,⟨(R u57 Z3111 57),(R Z6957 u6 6),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4163,Z7788,(R Z772 u80 80)⟩,⟨Z1549,(R Z5121 u114 114),Z1549,Z1549⟩,⟨(R Z2485 u80 80),(R (R Z6265 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3259,Z7058,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3475,Z7209,(R u1 Z89 1)⟩,⟨Z1039,Z4412,Z1039,Z1039⟩,⟨(R u37 Z1883 37),Z5463,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2764,Z6746,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z450 65),Z3708,Z7359,(R u65 Z450 65)⟩,⟨Z1329,Z4616,Z1329,Z1329⟩,⟨Z2150,(R Z5854 u114 114),Z2150,Z2150⟩,⟨(R u121 Z2939 121),Z6874,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z668,Z3874,(R (R Z7705 u44 44) u108 108),Z668⟩,⟨(R Z1498 u85 85),Z4980,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2376 u102 102),Z6103,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3160,(R Z6998 u6 6),Z3160,Z3160⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4204,(R (R Z7818 u44 44) u108 108),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1586 91),Z5147,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2557,Z6392,Z2557,Z2557⟩,⟨Z3276,Z7093,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z149,Z3563,Z7254,Z149⟩,⟨(R u88 Z1133 88),(R Z4476 u36 36),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z1961 37),Z5601,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2810,Z6773,Z2810,Z2810⟩⟩,⟨⟨Z498,Z3747,Z7386,Z498⟩,⟨(R u27 Z1372 27),Z4662,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2195 u44 44),Z5988,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2955 57),(R Z6898 u6 6),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z704,Z4062,Z7740,Z704⟩,⟨Z1514,Z5058,Z1514,Z1514⟩,⟨Z2409,(R (R Z6143 u44 44) u108 108),Z2409,Z2409⟩,⟨Z3193,(R (R (R Z7019 u6 6) u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨Z898,Z4250,Z7834,Z898⟩,⟨(R u88 Z1647 88),(R Z5181 u114 114),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2626,Z6592,Z2626,Z2626⟩,⟨Z3300,Z7134,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3351,Z7159,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u91 Z973 91),Z4322,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1786 u36 36),Z5341,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,Z6678,Z2665,Z2665⟩⟩,⟨⟨Z300,Z3616,Z7281,Z300⟩,⟨(R u88 Z1183 88),(R Z4530 u114 114),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5736,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2858,Z6840,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z555 91),Z3810,(R (R Z7532 u44 44) u108 108),(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),(R Z4714 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),(R Z6059 u6 6),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3076 u44 44),(R Z6928 u6 6),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z739,Z4132,Z7761,Z739⟩,⟨Z1537,Z5093,Z1537,Z1537⟩,⟨(R u16 Z2445 16),(R (R Z6207 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3220,Z7043,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z7178,(R u65 Z34 65)⟩,⟨Z1018,Z4366,Z1018,Z1018⟩,⟨Z1857,Z5431,Z1857,Z1857⟩,⟨(R u37 Z2712 37),(R Z6729 u6 6),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3663,Z7317,(R u88 (R u72 Z395 72) 88)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4568 u36 36) u114 114),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R (R Z5785 u36 36) u120 120),Z2117,Z2117⟩,⟨(R u57 Z2923 57),Z6862,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3840,Z7558,(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1430 91),Z4914,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2348,(R Z6081 u6 6),Z2348,Z2348⟩,⟨(R u57 Z3124 57),(R (R (R Z6985 u6 6) u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z776,(R Z4174 u120 120),Z7795,Z776⟩,⟨(R u27 Z1558 27),Z5127,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2503 57),Z6270,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3264,Z7063,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3508,Z7214,(R u1 Z99 1)⟩,⟨(R u21 Z1053 21),Z4428,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1895 101),Z5479,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2774 u38 38),(R (R Z6757 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z469,Z3716,Z7367,Z469⟩,⟨Z1345,(R Z4628 u114 114),Z1345,Z1345⟩,⟨Z2162,(R Z5870 u120 120),Z2162,Z2162⟩,⟨(R u121 Z2943 121),Z6878,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z672 16),Z3881,(R (R Z7714 u44 44) u108 108),(R u16 Z672 16)⟩,⟨Z1502,Z4994,Z1502,Z1502⟩,⟨(R Z2381 u102 102),Z6108,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3174,(R Z7003 u6 6),Z3174,Z3174⟩⟩,⟨⟨Z830,Z4212,(R (R Z7822 u44 44) u108 108),Z830⟩,⟨(R u91 Z1596 91),(R Z5159 u114 114),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2562,(R (R Z6506 u44 44) u108 108),Z2562,Z2562⟩,⟨Z3280,(R (R Z7121 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3569,Z7262,(R (R Z165 u2 2) u36 36)⟩,⟨(R u88 Z1137 88),Z4488,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u37 Z1971 37),(R Z5634 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2819,Z6777,Z2819,Z2819⟩⟩,⟨⟨Z506,Z3754,Z7391,Z506⟩,⟨(R u91 Z1380 91),(R Z4674 u114 114),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2219 u108 108),(R (R Z6002 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),(R Z6907 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z714,Z4080,Z7744,Z714⟩,⟨Z1518,(R Z5067 u114 114),Z1518,Z1518⟩,⟨Z2417,Z6147,Z2417,Z2417⟩,⟨Z3197,(R Z7023 u6 6),Z3197,Z3197⟩⟩,⟨⟨(R Z908 u2 2),Z4264,Z7839,(R Z908 u2 2)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5190,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,(R (R Z6629 u44 44) u108 108),Z2639,Z2639⟩,⟨Z3309,Z7140,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7163,(R u65 Z22 65)⟩,⟨Z985,(R Z4332 u36 36),Z985,Z985⟩,⟨Z1791,(R (R Z5378 u36 36) u120 120),Z1791,Z1791⟩,⟨Z2682,(R Z6713 u6 6),Z2682,Z2682⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3632,Z7286,(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1200 u85 85),(R Z4539 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u72 Z2055 72),(R Z5749 u120 120),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2864,Z6844,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z570 16),Z3816,Z7541,(R u16 Z570 16)⟩,⟨(R u27 Z1401 27),Z4722,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),(R Z6065 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3096,(R Z6949 u6 6),Z3096,Z3096⟩⟩,⟨⟨Z761,Z4144,Z7767,Z761⟩,⟨Z1541,Z5100,Z1541,Z1541⟩,⟨(R u16 Z2455 16),Z6214,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3239,Z7047,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3443,Z7183,(R u65 Z65 65)⟩,⟨(R u88 Z1027 88),Z4376,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1866 u108 108),(R Z5437 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u101 Z2729 101),Z6734,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3670,(R (R Z7346 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4584 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2135,(R (R Z5839 u114 114) u120 120),Z2135,Z2135⟩,⟨(R u57 Z2929 57),(R (R Z6866 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z637,Z3859,Z7566,Z637⟩,⟨Z1470,(R Z4933 u120 120),Z1470,Z1470⟩,⟨(R Z2355 u38 38),(R Z6089 u6 6),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3138 121),(R Z6989 u6 6),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4182,(R (R Z7800 u44 44) u108 108),(R u16 Z783 16)⟩,⟨(R u27 Z1565 27),Z5136,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2537 u114 114),Z6286,(R Z2537 u114 114),(R Z2537 u114 114)⟩,⟨Z3268,Z7067,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,Z7245,(R u65 Z118 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4446 u114 114),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1899 101),(R Z5503 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2788,Z6761,Z2788,Z2788⟩⟩,⟨⟨Z478,Z3722,(R (R Z7377 u44 44) u108 108),Z478⟩,⟨Z1354,Z4644,Z1354,Z1354⟩,⟨(R Z2166 u108 108),(R Z5956 u6 6),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2947 57),Z6882,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z678,Z3885,Z7719,Z678⟩,⟨Z1506,(R Z5008 u120 120),Z1506,Z1506⟩,⟨Z2392,Z6126,Z2392,Z2392⟩,⟨Z3180,(R Z7007 u6 6),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z859 65),Z4228,(R (R Z7826 u44 44) u108 108),(R u65 Z859 65)⟩,⟨(R u16 Z1609 16),(R Z5172 u114 114),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2597,Z6538,Z2597,Z2597⟩,⟨Z3284,Z7126,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3575,Z7266,(R u72 Z178 72)⟩,⟨Z1141,(R Z4500 u120 120),Z1141,Z1141⟩,⟨(R u101 Z1985 101),Z5656,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2829,Z6797,Z2829,Z2829⟩⟩,⟨⟨Z510,Z3762,Z7395,Z510⟩,⟨(R u91 Z1384 91),(R Z4682 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,Z6018,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6913 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4098 u114 114),(R (R Z7749 u44 44) u108 108),(R Z718 u80 80)⟩,⟨Z1524,(R Z5078 u36 36),Z1524,Z1524⟩,⟨Z2424,Z6155,Z2424,Z2424⟩,⟨Z3201,(R Z7027 u6 6),Z3201,Z3201⟩⟩,⟨⟨Z930,Z4280,Z7844,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5221,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2645,(R (R Z6634 u44 44) u108 108),Z2645,Z2645⟩,⟨(R Z3315 u120 120),Z7144,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,Z7167,(R u65 Z26 65)⟩,⟨Z1005,(R Z4348 u114 114),Z1005,Z1005⟩,⟨Z1814,(R Z5399 u120 120),Z1814,Z1814⟩,⟨(R (R Z2695 u114 114) u120 120),(R Z6720 u6 6),(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨Z352,Z3639,Z7291,Z352⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4546,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u57 Z2070 57),(R (R Z5770 u36 36) u120 120),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2871,Z6848,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z582 16),Z3826,(R (R Z7548 u44 44) u108 108),(R u16 Z582 16)⟩,⟨(R u91 Z1421 91),Z4730,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,(R Z6071 u6 6),Z2325,Z2325⟩,⟨(R Z3102 u108 108),(R Z6953 u6 6),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z766,(R Z4152 u36 36),(R (R Z7779 u44 44) u108 108),Z766⟩,⟨Z1545,Z5113,Z1545,Z1545⟩,⟨Z2469,Z6229,Z2469,Z2469⟩,⟨Z3247,Z7051,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z7187,(R u65 Z69 65)⟩,⟨Z1031,(R Z4398 u114 114),Z1031,Z1031⟩,⟨(R Z1870 u108 108),(R Z5444 u36 36),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u101 Z2740 101),Z6742,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3692,(R (R Z7355 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1318,(R Z4598 u114 114),Z1318,Z1318⟩,⟨(R Z2140 u44 44),(R Z5849 u120 120),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2933 121),Z6870,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z643 u5 5),Z3863,Z7694,(R Z643 u5 5)⟩,⟨Z1489,(R Z4960 u114 114),Z1489,Z1489⟩,⟨Z2367,(R Z6095 u6 6),Z2367,Z2367⟩,⟨(R u121 Z3149 121),(R (R (R Z6994 u6 6) u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4192,Z7806,(R u16 Z790 16)⟩,⟨(R u27 Z1572 27),(R Z5142 u114 114),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2552,Z6370,Z2552,Z2552⟩,⟨Z3272,Z7089,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R (R Z7250 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u21 Z1104 21),Z4464,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5591,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R Z2804 u102 102) u114 114),Z6768,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨(R Z485 u2 2),Z3739,(R (R Z7381 u44 44) u108 108),(R Z485 u2 2)⟩,⟨Z1358,Z4656,Z1358,Z1358⟩,⟨Z2170,Z5966,Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R Z6892 u6 6),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4050,(R (R Z7734 u44 44) u108 108),(R u16 Z687 16)⟩,⟨Z1510,Z5041,Z1510,Z1510⟩,⟨Z2403,Z6134,Z2403,Z2403⟩,⟨Z3186,(R Z7014 u6 6),Z3186,Z3186⟩⟩,⟨⟨Z885,(R Z4240 u120 120),(R (R Z7830 u44 44) u108 108),Z885⟩,⟨(R Z1628 u24 24),Z5176,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2616,Z6546,Z2616,Z2616⟩,⟨Z3293,(R (R Z7130 u44 44) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z191,Z3589,(R (R Z7272 u44 44) u108 108),Z191⟩,⟨(R u21 Z1161 21),Z4508,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1996 101),(R Z5689 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2847,Z6804,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z528 27),Z3780,(R (R Z7515 u44 44) u108 108),(R u27 Z528 27)⟩,⟨(R u91 Z1389 91),(R Z4690 u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),(R Z6035 u6 6),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6918 u6 6),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4112,(R (R Z7753 u44 44) u108 108),(R Z723 u80 80)⟩,⟨Z1529,(R Z5084 u120 120),Z1529,Z1529⟩,⟨Z2432,Z6170,Z2432,Z2432⟩,⟨Z3205,(R Z7031 u6 6),Z3205,Z3205⟩⟩,⟨⟨(R Z934 u114 114),(R Z4292 u114 114),Z7850,(R Z934 u114 114)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5257,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2649,(R (R Z6640 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3320,Z7150,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R (R Z7156 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u27 Z951 27),Z4316,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1762 u114 114),Z5312,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2658,Z6654,Z2658,Z2658⟩⟩,⟨⟨(R u72 Z287 72),Z3613,(R (R Z7277 u44 44) u108 108),(R u72 Z287 72)⟩,⟨(R u88 Z1180 88),Z4524,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2011,(R Z5714 u36 36),Z2011,Z2011⟩,⟨(R Z2855 u120 120),Z6835,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3791,Z7526,(R u91 Z548 91)⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨(R u37 Z2296 37),(R Z6047 u6 6),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3073 u44 44),(R (R (R Z6925 u6 6) u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u16 Z732 16),Z4124,Z7758,(R u16 Z732 16)⟩,⟨Z1534,Z5090,Z1534,Z1534⟩,⟨(R u16 Z2439 16),Z6196,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3210,Z7037,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z7172,(R u65 Z31 65)⟩,⟨(R Z1014 u24 24),Z4360,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1850,(R Z5408 u120 120),Z1850,Z1850⟩,⟨(R u37 Z2703 37),(R Z6726 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3649,(R (R Z7313 u44 44) u108 108),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z4560 u36 36),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u121 Z2102 121),(R (R Z5779 u36 36) u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2885 u24 24),Z6857,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3835,Z7554,(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),Z4908,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,(R Z6077 u6 6),Z2341,Z2341⟩,⟨(R u57 Z3112 57),(R Z6958 u6 6),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4164,Z7791,(R Z773 u80 80)⟩,⟨Z1551,(R Z5123 u120 120),Z1551,Z1551⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6266 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3260,Z7060,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,Z7210,(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),Z4414,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1885 37),(R (R Z5467 u36 36) u114 114),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2766,Z6748,Z2766,Z2766⟩⟩,⟨⟨Z455,Z3712,Z7360,Z455⟩,⟨Z1330,Z4620,Z1330,Z1330⟩,⟨Z2152,(R (R Z5857 u114 114) u120 120),Z2152,Z2152⟩,⟨(R u121 Z2940 121),Z6875,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,Z3875,Z7709,Z669⟩,⟨(R Z1499 u85 85),(R Z4987 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2377 u102 102),Z6105,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3169,(R Z6999 u6 6),Z3169,Z3169⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4206,(R (R Z7819 u44 44) u108 108),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1590 91),(R Z5150 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2558,Z6393,Z2558,Z2558⟩,⟨Z3277,Z7094,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3564,Z7255,(R (R Z162 u2 2) u8 8)⟩,⟨(R u88 Z1134 88),Z4480,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1962 37),Z5605,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2811,Z6774,Z2811,Z2811⟩⟩,⟨⟨Z499,Z3749,Z7387,Z499⟩,⟨(R u27 Z1377 27),Z4664,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2207,Z5990,Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R Z6899 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z705,Z4064,(R (R Z7741 u44 44) u108 108),Z705⟩,⟨Z1515,Z5061,Z1515,Z1515⟩,⟨Z2412,(R (R Z6144 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3194,(R (R (R Z7020 u6 6) u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z901,Z4252,Z7835,Z901⟩,⟨(R u88 Z1650 88),(R Z5187 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2627,(R (R Z6602 u44 44) u108 108),Z2627,Z2627⟩,⟨Z3302,Z7135,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7160,(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z4324,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1787 u36 36),(R Z5363 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),Z6689,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3617,Z7282,(R (R Z321 u5 5) u8 8)⟩,⟨(R u88 Z1184 88),(R Z4532 u114 114),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5737,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2860,(R (R Z6841 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z557 91),Z3811,Z7538,(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),(R Z4716 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),(R Z6060 u6 6),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3077 u44 44),(R Z6929 u6 6),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z742,Z4136,Z7763,Z742⟩,⟨Z1538,Z5095,Z1538,Z1538⟩,⟨Z2449,(R (R Z6208 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3231,Z7044,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,Z7180,(R u65 Z62 65)⟩,⟨Z1019,Z4368,Z1019,Z1019⟩,⟨Z1860,Z5432,Z1860,Z1860⟩,⟨(R u37 Z2714 37),(R Z6730 u6 6),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3665,Z7318,(R u88 (R u72 Z398 72) 88)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4572 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,(R Z5796 u114 114),Z2122,Z2122⟩,⟨(R u57 Z2924 57),(R (R Z6863 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z618,Z3841,Z7559,Z618⟩,⟨Z1447,(R Z4915 u114 114),Z1447,Z1447⟩,⟨(R Z2350 u38 38),(R Z6085 u6 6),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3132 121),(R Z6986 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4176 u120 120),(R (R Z7797 u44 44) u108 108),(R u16 Z778 16)⟩,⟨(R u27 Z1559 27),(R Z5128 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),Z6274,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3265,Z7064,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3509,Z7238,(R u1 Z100 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4432 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1896 101),(R Z5490 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2776 u38 38),Z6758,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z471,Z3718,Z7369,Z471⟩,⟨Z1347,(R Z4636 u120 120),Z1347,Z1347⟩,⟨Z2163,(R Z5871 u120 120),Z2163,Z2163⟩,⟨(R u121 Z2944 121),Z6879,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z674 16),Z3882,(R (R Z7715 u44 44) u108 108),(R u16 Z674 16)⟩,⟨Z1503,(R Z4998 u120 120),Z1503,Z1503⟩,⟨Z2382,Z6114,Z2382,Z2382⟩,⟨Z3175,(R Z7004 u6 6),Z3175,Z3175⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4216 u36 36),(R (R Z7823 u44 44) u108 108),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1597 91),Z5165,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2563,(R (R Z6507 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3281,Z7122,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3570,Z7263,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1138,(R Z4490 u114 114),Z1138,Z1138⟩,⟨(R u37 Z1972 37),Z5635,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2821,Z6778,Z2821,Z2821⟩⟩,⟨⟨Z507,Z3756,Z7392,Z507⟩,⟨(R u91 Z1381 91),(R Z4676 u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2220 u108 108),(R (R Z6004 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z6910 u6 6) u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z715,(R Z4084 u36 36),Z7745,Z715⟩,⟨Z1519,(R Z5069 u120 120),Z1519,Z1519⟩,⟨Z2418,Z6148,Z2418,Z2418⟩,⟨Z3198,(R Z7024 u6 6),Z3198,Z3198⟩⟩,⟨⟨Z914,Z4268,Z7840,Z914⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5191,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2641,(R (R Z6630 u44 44) u108 108),Z2641,Z2641⟩,⟨(R Z3311 u120 120),Z7141,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z7164,(R u65 Z23 65)⟩,⟨Z989,Z4342,Z989,Z989⟩,⟨Z1799,(R Z5379 u36 36),Z1799,Z1799⟩,⟨Z2683,(R Z6714 u6 6),Z2683,Z2683⟩⟩,⟨⟨(R Z326 u5 5),Z3633,Z7287,(R Z326 u5 5)⟩,⟨(R u88 Z1228 88),(R Z4540 u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2058 u102 102) u120 120),Z5750,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨Z2865,Z6845,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z576 16),Z3817,Z7545,(R u16 Z576 16)⟩,⟨(R u27 Z1402 27),Z4724,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),(R Z6067 u6 6),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3099 u108 108),(R Z6950 u6 6),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z763,Z4146,Z7768,Z763⟩,⟨Z1542,Z5102,Z1542,Z1542⟩,⟨(R Z2456 u44 44),Z6222,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3240,Z7048,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,Z7184,(R u65 Z66 65)⟩,⟨(R u88 Z1028 88),Z4380,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1867,(R Z5439 u120 120),Z1867,Z1867⟩,⟨(R u101 Z2732 101),Z6737,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3689,Z7349,(R u1 Z415 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4588 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2136,(R Z5841 u114 114),Z2136,Z2136⟩,⟨(R u121 Z2930 121),(R (R Z6867 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z639 u5 5),Z3860,(R (R Z7690 u44 44) u108 108),(R Z639 u5 5)⟩,⟨Z1476,(R Z4948 u120 120),Z1476,Z1476⟩,⟨Z2356,(R Z6091 u6 6),Z2356,Z2356⟩,⟨(R u121 Z3142 121),(R Z6990 u6 6),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4184,(R (R Z7801 u44 44) u108 108),(R u16 Z784 16)⟩,⟨(R u27 Z1566 27),(R Z5138 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2544,Z6289,Z2544,Z2544⟩,⟨Z3269,Z7085,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,Z7246,(R u65 Z125 65)⟩,⟨Z1095,(R Z4448 u114 114),Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z5568 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6762,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R Z480 u2 2),Z3724,(R (R Z7378 u44 44) u108 108),(R Z480 u2 2)⟩,⟨Z1355,Z4648,Z1355,Z1355⟩,⟨(R Z2167 u108 108),Z5958,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2948 57),(R Z6887 u6 6),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z681,Z3886,Z7721,Z681⟩,⟨Z1507,(R (R Z5017 u36 36) u120 120),Z1507,Z1507⟩,⟨Z2394,Z6127,Z2394,Z2394⟩,⟨Z3181,(R (R (R Z7009 u6 6) u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z866 65),(R Z4230 u114 114),(R (R Z7827 u44 44) u108 108),(R u65 Z866 65)⟩,⟨(R u16 Z1618 16),Z5173,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2600,Z6540,Z2600,Z2600⟩,⟨Z3285,Z7127,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3577,Z7267,(R u72 Z184 72)⟩,⟨(R Z1146 u85 85),Z4502,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1986 101),(R Z5659 u120 120),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2830,(R (R Z6799 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z511,Z3763,Z7396,Z511⟩,⟨(R u91 Z1385 91),(R Z4684 u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),Z6021,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6914 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4100 u114 114),(R (R Z7750 u44 44) u108 108),(R Z719 u80 80)⟩,⟨Z1526,Z5079,Z1526,Z1526⟩,⟨Z2427,Z6156,Z2427,Z2427⟩,⟨Z3202,(R Z7028 u6 6),Z3202,Z3202⟩⟩,⟨⟨(R Z931 u114 114),Z4284,Z7846,(R Z931 u114 114)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5235,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,(R (R Z6636 u44 44) u108 108),Z2646,Z2646⟩,⟨(R Z3316 u120 120),(R (R Z7145 u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,Z7168,(R u65 Z27 65)⟩,⟨Z1009,Z4352,Z1009,Z1009⟩,⟨Z1817,Z5401,Z1817,Z1817⟩,⟨(R (R Z2696 u114 114) u120 120),(R Z6721 u6 6),(R (R Z2696 u114 114) u120 120),(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3641,Z7292,(R u72 Z380 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4548,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u57 Z2076 57),(R Z5771 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2873,(R (R Z6849 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R Z589 u44 44),Z3828,(R (R Z7549 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u91 Z1422 91),Z4732,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,(R (R (R Z6073 u6 6) u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3103 u108 108),(R Z6954 u6 6),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z768,Z4156,(R (R Z7780 u44 44) u108 108),Z768⟩,⟨Z1546,Z5115,Z1546,Z1546⟩,⟨Z2475,Z6231,Z2475,Z2475⟩,⟨Z3251,Z7052,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,Z7204,(R u65 Z70 65)⟩,⟨(R u88 Z1033 88),(R Z4400 u114 114),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1879 37),Z5447,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),Z6743,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z437 65),Z3694,Z7356,(R u65 Z437 65)⟩,⟨Z1319,(R Z4600 u114 114),Z1319,Z1319⟩,⟨(R Z2141 u44 44),Z5850,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2934 121),Z6871,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z647,Z3864,Z7695,Z647⟩,⟨(R Z1494 u85 85),(R Z4962 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2368,(R Z6100 u6 6),Z2368,Z2368⟩,⟨(R u121 Z3150 121),(R Z6995 u6 6),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4194,Z7810,(R u16 Z793 16)⟩,⟨(R u91 Z1580 91),(R Z5144 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2553,(R (R Z6373 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3273,Z7090,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z7251,(R u65 Z130 65)⟩,⟨Z1113,Z4468,Z1113,Z1113⟩,⟨Z1958,Z5595,Z1958,Z1958⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),Z6769,(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z488,Z3742,Z7383,Z488⟩,⟨(R u27 Z1363 27),(R Z4658 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2188,Z5974,Z2188,Z2188⟩,⟨(R u57 Z2952 57),(R (R (R Z6894 u6 6) u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z690,Z4051,Z7735,Z690⟩,⟨Z1511,(R (R Z5043 u114 114) u120 120),Z1511,Z1511⟩,⟨Z2404,Z6136,Z2404,Z2404⟩,⟨Z3187,(R (R (R Z7016 u6 6) u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z887,Z4244,(R (R Z7831 u44 44) u108 108),Z887⟩,⟨(R u88 Z1634 88),Z5177,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2618,Z6550,Z2618,Z2618⟩,⟨Z3294,Z7131,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3591,(R (R Z7273 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1162 21),Z4510,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1997 101),(R Z5696 u114 114),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2850,Z6829,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z531 27),Z3784,Z7522,(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),(R Z4692 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2287 37),(R Z6036 u6 6),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6921 u6 6),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z724,Z4114,Z7754,Z724⟩,⟨Z1530,Z5085,Z1530,Z1530⟩,⟨Z2434,Z6172,Z2434,Z2434⟩,⟨Z3206,(R Z7032 u6 6),Z3206,Z3206⟩⟩,⟨⟨(R Z935 u114 114),(R Z4300 u120 120),Z7852,(R Z935 u114 114)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z5261,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2651,(R (R Z6642 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3321,(R (R Z7152 u44 44) u108 108),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38139 ok38139)
