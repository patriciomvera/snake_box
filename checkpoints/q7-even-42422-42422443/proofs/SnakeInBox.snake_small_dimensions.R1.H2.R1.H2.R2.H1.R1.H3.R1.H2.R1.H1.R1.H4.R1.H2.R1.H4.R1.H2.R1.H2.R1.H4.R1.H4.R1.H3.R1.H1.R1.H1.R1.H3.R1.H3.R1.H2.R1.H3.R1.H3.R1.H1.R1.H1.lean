import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s24359 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109964250300446) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 6420223628153316507676) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695939) (lf 14899634270) (lf 1695939) (lf 1695939)) (lf 2007251)) (node (node (lf 95118293082253) (lf 1135014321366990912) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 9297969747952281223198) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967070931) (lf 5903651734897633214476) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658419772)) (node (node (lf 828750302635278472) (lf 1008893187614048286) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526441) (lf 8486340042399976734772) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313249) (lf 990869989521752078) (lf 70925010313249) (lf 70925010313249)) (lf 141304358904033)) (node (node (lf 122606352326807) (lf 7895909108658213191704) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564735) (lf 9298276029010826690656) (lf 1564735) (lf 1564735)) (node (lf 132506789388457) (lf 8191246171619522560036) (lf 132506789388457) (lf 132506789388457)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 1135014319756378152) (lf 11074084997) (lf 11074084997)) (node (lf 6912548903) (lf 7084360458003596869660) (lf 6912548903) (lf 6912548903)) (node (lf 1695887) (lf 135805256138832) (lf 1695887) (lf 1695887)) (lf 7852564533)) (node (node (lf 927837191354310790) (lf 138552693776508) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 417827) (lf 8265006128515753967656) (lf 417827) (lf 417827)) (node (lf 139103053766813) (lf 103363488743436) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527037)) (node (node (lf 1286173) (lf 1008905282241953844) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 963880283903017018) (lf 16845856923) (lf 16845856923)) (node (lf 1035953273856082082) (lf 8191093043734633545754) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 9482770506746634698944)) (node (node (lf 35736342749209) (lf 8486258962213521129496) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 806222408020246540) (lf 12819325087) (lf 12819325087)) (node (lf 68726792478765) (lf 129755660517446) (lf 68726792478765) (lf 68726792478765)) (lf 3539327))) (node (node (node (lf 1122313) (lf 1008913530592428078) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378424328) (lf 1026930676673052700) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16376307922) (lf 84671522357256) (lf 16376307922) (lf 16376307922)) (lf 2040055)) (node (node (lf 3557007385) (lf 1117018065000661092) (lf 3557007385) (lf 3557007385)) (node (lf 466983) (lf 8486529186987256873000) (lf 466983) (lf 466983)) (node (lf 140202833862875) (lf 8191345237617185357836) (lf 140202833862875) (lf 140202833862875)) (lf 141304358756543)) (node (node (lf 51131384602653) (lf 1135012668878323776) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221912093) (lf 1026930679088971840) (lf 35738221912093) (lf 35738221912093)) (node (lf 1099008067021611172) (lf 8707854079378573721626) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3391797)) (node (node (lf 123705863938193) (lf 900822190256504856) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197695649) (lf 846775145766289422) (lf 141300197695649) (lf 141300197695649)) (node (lf 138554573168812) (lf 8117459208518689669180) (lf 138554573168812) (lf 138554573168812)) (lf 131954482741360))) (node (node (node (lf 110512261243017) (lf 878307492936286266) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266259734690) (lf 8486529180390187106332) (lf 102266259734690) (lf 102266259734690)) (node (lf 6510272537) (lf 129751499767816) (lf 6510272537) (lf 6510272537)) (lf 8523849851)) (node (node (lf 14429642899) (lf 837753103238774808) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 9297996777246626889772) (lf 2023575) (lf 2023575)) (node (lf 9371950412022486253726) (lf 8117306060842591354894) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889590881)) (node (node (lf 846764701413228684) (lf 1080987065535823968) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139100906021021) (lf 1117015866312949856) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500754985) (lf 1153009474127659040) (lf 66527500754985) (lf 66527500754985)) (lf 3408193)) (node (node (lf 1859747) (lf 1117009266021957656) (lf 1859747) (lf 1859747)) (node (lf 8486466157489772093634) (lf 98417297195044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722695761) (lf 8707863122861712195676) (lf 62129722695761) (lf 62129722695761)) (lf 1135014318682636312)))) (node (node (node (node (lf 1106053) (lf 878296496611885096) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 8264898035527627112476) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 15839158380) (lf 1695823) (lf 1695823)) (lf 2056419)) (node (node (lf 94568470151309) (lf 123158725681248) (lf 94568470151309) (lf 94568470151309)) (node (lf 1062952877763625100) (lf 1117002669354844190) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16846119067) (lf 8117261023746805940236) (lf 16846119067) (lf 16846119067)) (lf 141304224768237)) (node (node (lf 3320675157441081655306) (lf 1144001176435408926) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 16711622825) (lf 8265006135112823734324) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 8191345238716696985614) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751841)) (node (node (lf 122606218076303) (lf 9297861658262689251352) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 9150621013826612281444) (lf 8523358271) (lf 8523358271)) (node (lf 136905372803273) (lf 9445732855025110859812) (lf 136905372803273) (lf 136905372803273)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 878307491996762156) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 8486313007608072929308) (lf 15503532199) (lf 15503532199)) (node (lf 61579094270030) (lf 1112518865902731368) (lf 61579094270030) (lf 61579094270030)) (lf 16712114357)) (node (node (lf 88520417976457) (lf 1080981571400237142) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466531) (lf 963880282695057448) (lf 1466531) (lf 1466531)) (node (lf 139103053717661) (lf 122055186694156) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345000124)) (node (node (lf 51129505521691) (lf 1144013271063314484) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026797) (lf 1135017069743407162) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 120956614574106) (lf 7315693605) (lf 7315693605)) (lf 3383707)) (node (node (lf 88521357631633) (lf 9297933715856727310360) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325151) (lf 16577036300) (lf 17114325151) (lf 17114325151)) (node (lf 68726792429613) (lf 15570108496) (lf 68726792429613) (lf 68726792429613)) (lf 107213659177000))) (node (node (node (lf 84122371432583) (lf 1135014320159031342) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168319113) (lf 963886878959517724) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376054855) (lf 8191047997842755108872) (lf 6376054855) (lf 6376054855)) (lf 2039929)) (node (node (lf 3489890322) (lf 1117019164512288870) (lf 3489890322) (lf 3489890322)) (node (lf 1564857) (lf 9150620980841263448104) (lf 1564857) (lf 1564857)) (node (lf 140202833862863) (lf 8560289126291302236172) (lf 140202833862863) (lf 140202833862863)) (lf 2105473)) (node (node (lf 51131384569869) (lf 125357748519012) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 9298167925027583557696) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257863) (lf 9445471644047699640352) (lf 15638257863) (lf 15638257863)) (lf 3408183)) (node (node (lf 123708011454617) (lf 8412553050711841521688) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231151776) (lf 1062947927880466446) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 17114734799) (lf 1062958370958999622) (lf 17114734799) (lf 17114734799)) (lf 878287699444989976))) (node (node (node (lf 7379454317793297612932) (lf 1035935129162006586) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12483674274) (lf 9150666010240467468316) (lf 12483674274) (lf 12483674274)) (node (lf 6443155480) (lf 990866690986868744) (lf 6443155480) (lf 6443155480)) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 810733704497758236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 6862999539014284247086) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 9530114062) (lf 70925010329693) (lf 70925010329693)) (lf 70926889394241)) (node (node (lf 990895282853224588) (lf 1117018061578109028) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557073053) (lf 1080990367828803686) (lf 106115557073053) (lf 106115557073053)) (node (lf 66528037642281) (lf 9445732852826087604256) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 55528894308389) (lf 8486511163792654336024) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 16577429564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1657395039200706664) (lf 878307490923020316)))) (node (node (node (node (lf 1204359) (lf 109964250382376) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 6641602571436743295004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989319) (lf 108863664291910) (lf 6375989319) (lf 6375989319)) (lf 1728691)) (node (node (lf 351306060709052422) (lf 136352865214584) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 11745419407) (lf 9150620975343705309214) (lf 11745419407) (lf 11745419407)) (node (lf 68176164135002) (lf 6936696424625011425292) (lf 68176164135002) (lf 68176164135002)) (lf 139105067180221)) (node (node (lf 120407060603027) (lf 837764098355052588) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751533025091634) (lf 1008916279774150708) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140752589668572) (lf 9445732842930482954254) (lf 140752589668572) (lf 140752589668572)) (lf 141304224555201)) (node (node (lf 8191075032088930599054) (lf 954849992621932568) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 806222407751811080) (lf 4228243487) (lf 4228243487)) (node (lf 9150666052579048063176) (lf 122058407919676) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391869))) (node (node (node (lf 10134560903) (lf 1026927928967725100) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 954865386053386268) (lf 15503515783) (lf 15503515783)) (node (lf 14295916691) (lf 630578719991365640) (lf 14295916691) (lf 14295916691)) (lf 16443547861)) (node (node (lf 87970662154376) (lf 1026943873429831776) (lf 87970662154376) (lf 87970662154376)) (node (lf 93091568025198314593337380) (lf 1080973873006903336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135028616763703452) (lf 8117414146134136815628) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2089087)) (node (node (lf 33537051025421) (lf 1008908580776837178) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 8412724206189379584058) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497681061) (lf 140747824168986) (lf 130307497681061) (lf 130307497681061)) (lf 3375401)) (node (node (lf 106113677910169) (lf 900818891721572376) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806492703664705601592) (lf 990890333708189708) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 558507933760782380) (lf 127558113624156) (lf 558507933760782380) (lf 558507933760782380)) (lf 107214867136570))) (node (node (node (lf 110511187370119) (lf 116561320247348) (lf 110511187370119) (lf 110511187370119)) (node (lf 828755251310133384) (lf 8265105201110486532124) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118211661586583) (lf 9445453616455050592264) (lf 118211661586583) (lf 118211661586583)) (lf 141303956283625)) (node (node (lf 5838675991) (lf 1135039060579942512) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 6862999537914772619308) (lf 1564851) (lf 1564851)) (node (lf 122610245099679) (lf 7305604285601620901902) (lf 122610245099679) (lf 122610245099679)) (lf 70927023841345)) (node (node (lf 121506840682651) (lf 138551888052348) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557187757) (lf 131955624050800) (lf 106115557187757) (lf 106115557187757)) (node (lf 15503777959) (lf 120957017227296) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 8265006124671624773784) (lf 9298023787849274884120) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 16577151002) (lf 1728707) (lf 1728707)) (node (lf 17114456239) (lf 1044956066809086032) (lf 17114456239) (lf 17114456239)) (lf 878307490654584856))) (node (node (node (lf 122891) (lf 109964250579008) (lf 122891) (lf 122891)) (node (lf 59926403915789) (lf 954855490582806558) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241869907) (lf 9445732839631948070920) (lf 6241869907) (lf 6241869907)) (lf 16846119099)) (node (node (lf 3825410057) (lf 116558702706716) (lf 3825410057) (lf 3825410057)) (node (lf 8120705081) (lf 116561655742510) (lf 8120705081) (lf 8120705081)) (node (lf 6510338081) (lf 129751902421006) (lf 6510338081) (lf 6510338081)) (lf 70926084087873)) (node (node (lf 52229017165839) (lf 1144050654458658936) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971869) (lf 1117010369560117334) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608659657) (lf 120957285662756) (lf 128108608659657) (lf 128108608659657)) (lf 3457381)) (node (node (lf 95119098552483) (lf 6641539521041959993372) (lf 95119098552483) (lf 95119098552483)) (node (lf 127556839325832) (lf 655411) (lf 127556839325832) (lf 127556839325832)) (lf 141303419347177) (lf 1008913529384468508)))) (node (node (node (node (lf 1597587) (lf 1026927928699289640) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 6862972507520915324956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695943) (lf 1044943973187911750) (lf 1695943) (lf 1695943)) (lf 8121131109)) (node (node (lf 96217938927759) (lf 123159530987616) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745419407) (lf 954865386858692648) (lf 11745419407) (lf 11745419407)) (node (lf 68176164134940) (lf 6936714439023520940044) (lf 68176164134940) (lf 68176164134940)) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 1135001673762045996) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001528627387) (lf 9150611980239078457396) (lf 138001528627387) (lf 138001528627387)) (node (lf 140752589652128) (lf 720660608143589402) (lf 140752589652128) (lf 140752589652128)) (lf 141303419248833)) (node (node (lf 8191210140077751713934) (lf 9150296712871999160344) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 16577003528) (lf 12953575599) (lf 12953575599)) (node (lf 9150666052578913616040) (lf 13288210502) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 1135014320024813612) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440740) (lf 9150422815860589019164) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8043744303020015894674) (lf 78074452492296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991351)) (node (node (lf 10403111059) (lf 1135030264486920288) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1117009267095699496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690001951) (lf 990868890010124300) (lf 53332690001951) (lf 53332690001951)) (lf 17249067259)) (node (node (lf 4093911069) (lf 109964048859200) (lf 4093911069) (lf 4093911069)) (node (lf 68723570860061) (lf 9150620990736868098106) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008067021611234) (lf 990876586591518746) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3522857)) (node (node (lf 123708011454623) (lf 8412526029114077249560) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 1112516660705427468) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104127590573) (lf 129757271130206) (lf 139104127590573) (lf 139104127590573)) (lf 117660831580246))) (node (node (node (lf 110511187370117) (lf 1080971125033140276) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936279962452104) (lf 8412724189696705167388) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1108003719927611542) (lf 9127460872) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284664)) (node (node (lf 10671562903) (lf 1144052856904466556) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 8855247897879028072492) (lf 1564823) (lf 1564823)) (node (lf 8265145767599913156766) (lf 720654011073822734) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023743073)) (node (node (lf 103914654638221) (lf 131955623592048) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399665309) (lf 1008923977697722454) (lf 103916399665309) (lf 103916399665309)) (node (lf 66527500755045) (lf 140748226822176) (lf 66527500755045) (lf 66527500755045)) (lf 3473723)) (node (node (lf 11208532131) (lf 1080973871933161496) (lf 11208532131) (lf 11208532131)) (node (lf 56080328089606) (lf 12013797408) (lf 56080328089606) (lf 56080328089606)) (node (lf 139654084542638) (lf 1062971565098647632) (lf 139654084542638) (lf 139654084542638)) (lf 1008913529116033048))) (node (node (node (lf 2952896522) (lf 1026927930309902400) (lf 2952896522) (lf 2952896522)) (node (lf 15906218149) (lf 7896017198347805163550) (lf 15906218149) (lf 15906218149)) (node (lf 14967087323) (lf 639588118269378572) (lf 14967087323) (lf 14967087323)) (lf 70926889492541)) (node (node (lf 101715631349897) (lf 1144000076923781148) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526453) (lf 7084387492795500675124) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 8117459183229922230286) (lf 8657838173) (lf 8657838173)) (lf 141304359002305)) (node (node (lf 88521357615247) (lf 6420169582758764707864) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697948) (lf 1135043459767304312) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835915977) (lf 140748495257636) (lf 136904835915977) (lf 136904835915977)) (lf 3457383)) (node (node (lf 125905692565667) (lf 8264852999531353325596) (lf 125905692565667) (lf 125905692565667)) (node (lf 745551) (lf 14764703795) (lf 745551) (lf 745551)) (lf 1007667) (lf 1135014318951071772))))) (node (node (node (node (node (lf 286727) (lf 1008913529518686238) (lf 286727) (lf 286727)) (node (lf 99517145063557) (lf 6641584557038233780252) (lf 99517145063557) (lf 99517145063557)) (node (lf 1794255) (lf 16577708126) (lf 1794255) (lf 1794255)) (lf 2007219)) (node (node (lf 774704907479523460) (lf 1144021520621748288) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130304812884133) (lf 963880282023968798) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846151899) (lf 84671790792716) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672658288700)) (node (node (lf 1269787) (lf 1026907586123563038) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 9150422829054728552500) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 999877188910710798) (lf 8657838161) (lf 8657838161)) (lf 141304358904001)) (node (node (lf 105014166282383) (lf 8412417942723020161048) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592315) (lf 9372063005305799114848) (lf 4362592315) (lf 4362592315)) (node (lf 136904835899593) (lf 9445624768634053771300) (lf 136904835899593) (lf 136904835899593)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 1144021519011135528) (lf 11074117765) (lf 11074117765)) (node (lf 6912598055) (lf 900818891990007836) (lf 6912598055) (lf 6912598055)) (node (lf 61579094270030) (lf 129754385449040) (lf 61579094270030) (lf 61579094270030)) (lf 16980582645)) (node (node (lf 79724190736521) (lf 139652205404286) (lf 79724190736521) (lf 79724190736521)) (node (lf 417811) (lf 9150449844055423057960) (lf 417811) (lf 417811)) (node (lf 139103322218709) (lf 108861046964236) (lf 139103322218709) (lf 139103322218709)) (lf 139104127525053)) (node (node (lf 2214830107) (lf 1080962876280012852) (lf 2214830107) (lf 2214830107)) (node (lf 9224227824150620029082) (lf 1008916280176803898) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 103364428267546) (lf 1876069) (lf 1876069)) (lf 9482770504547611443392)) (node (node (lf 53330676293663) (lf 9150341748868272947224) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325179) (lf 806229005090111500) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930661) (lf 140750776959046) (lf 68727060930661) (lf 68727060930661)) (lf 107212585435160))) (node (node (node (lf 21991843241990) (lf 1035935128356700206) (lf 21991843241990) (lf 21991843241990)) (node (lf 92919941079177) (lf 1080973872201596956) (lf 92919941079177) (lf 92919941079177)) (node (lf 134155184283858) (lf 7305604282303086018568) (lf 134155184283858) (lf 134155184283858)) (lf 2089207)) (node (node (lf 28589181566994) (lf 1135032463510175844) (lf 28589181566994) (lf 28589181566994)) (node (lf 516135) (lf 8855464068462118993960) (lf 516135) (lf 516135)) (node (lf 123710025195679) (lf 8560280119092047478796) (lf 123710025195679) (lf 123710025195679)) (lf 17114816735)) (node (node (lf 4093878285) (lf 1144019868133081152) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311917) (lf 1117002671636545600) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 8707908122574102265882) (lf 1892455) (lf 1892455)) (lf 3473717)) (node (node (lf 123708011454621) (lf 954865385784950808) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118368) (lf 98415820800014) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 138554371768492) (lf 8560280145480326545468) (lf 138554371768492) (lf 138554371768492)) (lf 136352529252472))) (node (node (node (lf 6198790635083801870468) (lf 109964250529850) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11678351522) (lf 8855464061865049227292) (lf 11678351522) (lf 11678351522)) (node (lf 8120885273) (lf 140746616209416) (lf 8120885273) (lf 8120885273)) (lf 8389615675)) (node (node (lf 10671546503) (lf 116558434271256) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 8265006130714777223212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 9445471634152094990350) (lf 1843297) (lf 1843297)) (lf 70926889590849)) (node (node (lf 990879889489084556) (lf 1117015862554853472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557138605) (lf 1035953272043389028) (lf 106115557138605) (lf 106115557138605)) (node (lf 66528037642341) (lf 8707854082677108604960) (lf 66528037642341) (lf 66528037642341)) (lf 3440961)) (node (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 1112516662316040228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 70926084186193) (lf 9445732885811436437596) (lf 70926084186193) (lf 70926084186193)) (lf 1144021517937393688)))) (node (node (node (node (lf 1204357) (lf 878300894658461736) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 8412471988117571960860) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465223) (lf 17181335680) (lf 5436465223) (lf 5436465223)) (lf 2056403)) (node (node (lf 94568470126724) (lf 125357748936804) (lf 94568470126724) (lf 94568470126724)) (node (lf 1433647) (lf 1135017067864358942) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 8559982881516640485388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224768221)) (node (node (lf 3320675158540593283082) (lf 109962438246440) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 16711622809) (lf 9298023803242437673012) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 8707854072781503954958) (lf 123710025212065) (lf 123710025212065)) (lf 141304224751809)) (node (node (lf 122606218043535) (lf 6198817661073102192664) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 9150666049822886068324) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803241) (lf 108864268189756) (lf 136905372803241) (lf 136905372803241)) (lf 3473785))) (node (node (node (lf 4764803079) (lf 109964250415148) (lf 4764803079) (lf 4764803079)) (node (lf 11745419427) (lf 8855247889082935050268) (lf 11745419427) (lf 11745419427)) (node (lf 61579094270030) (lf 6051162634893771505672) (lf 61579094270030) (lf 61579094270030)) (lf 16980549861)) (node (node (lf 79724123619464) (lf 1117010368419266646) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466515) (lf 1008916278968844328) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520916) (lf 127552744914956) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872513899808129212)) (node (node (lf 1946378253) (lf 864793392700719162) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026781) (lf 1026937275756085306) (lf 35738222026781) (lf 35738222026781)) (node (lf 107598678076773038304280612) (lf 122056126218266) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490077)) (node (node (lf 106113677910173) (lf 6862972505321892069400) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 891811141905858572) (lf 1581121) (lf 1581121)) (node (lf 558507933760831588) (lf 15838576720) (lf 558507933760831588) (lf 558507933760831588)) (lf 107213927612460))) (node (node (node (lf 92918464454791) (lf 878304193998700596) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160357) (lf 1008922875233304604) (lf 128105521160357) (lf 128105521160357)) (node (lf 6376054807) (lf 87970057289736) (lf 6376054807) (lf 6376054807)) (lf 8121131113)) (node (node (lf 3489890328) (lf 1135033563021803622) (lf 3489890328) (lf 3489890328)) (node (lf 1515687) (lf 9150666016837537234984) (lf 1515687) (lf 1515687)) (node (lf 123710025097375) (lf 9445732841830971326476) (lf 123710025097375) (lf 123710025097375)) (lf 70927023841401)) (node (node (lf 85837127663781805736280076) (lf 126457260146790) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810909) (lf 9371954901322555981888) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 103364830920736) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 123708011454609) (lf 8486340027006813945880) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620231119008) (lf 1153057303823384590) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17114734767) (lf 8560280150977884684358) (lf 17114734767) (lf 17114734767)) (lf 878294296514854936))) (node (node (node (lf 7379454317793767399558) (lf 1116999922454822970) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 9298239962830412316700) (lf 1417261) (lf 1417261)) (node (lf 8053850136) (lf 999873890375827464) (lf 8053850136) (lf 8053850136)) (lf 16980598971)) (node (node (lf 1253401) (lf 837755302262030364) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 8486313017503677579310) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051105) (lf 120955809267726) (lf 53332690051105) (lf 53332690051105)) (lf 70926621089889)) (node (node (lf 1302559) (lf 1117024658647875696) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 1117019164847833190) (lf 139101174472877) (lf 139101174472877)) (node (lf 540493534982881380) (lf 103365099356196) (lf 540493534982881380) (lf 540493534982881380)) (lf 3408215)) (node (node (lf 55528894341157) (lf 9298167903037351002136) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147913) (lf 13288128563) (lf 128106595147913) (lf 128106595147913)) (lf 16175177961) (lf 109964250284060)))) (node (node (node (node (lf 1335431) (lf 116561320149032) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 6862963500321660567580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302181903) (lf 135802974240838) (lf 5302181903) (lf 5302181903)) (lf 9224480056518695862450)) (node (node (lf 351306061715726346) (lf 138551888470140) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 1433767) (lf 6641611585233067819048) (lf 1433767) (lf 1433767)) (node (lf 52782799994908) (lf 720652911562194956) (lf 52782799994908) (lf 52782799994908)) (lf 141304224719085)) (node (node (lf 120407194820755) (lf 864785696119324716) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665754) (lf 1080973873812209716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958095008) (lf 8707908115977032499214) (lf 123709958095008) (lf 123709958095008)) (lf 141303956250849)) (node (node (lf 8191210140627843104918) (lf 8264852997332330070040) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 806229004821676040) (lf 8523341871) (lf 8523341871)) (node (lf 9150666052579048063144) (lf 127555966140476) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1035935128222482476) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 8264979100320919928860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698602707) (lf 8117197971152999383048) (lf 14698602707) (lf 14698602707)) (lf 16443547829)) (node (node (lf 1204243) (lf 1035951072684589152) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1117002670025932840) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232471708) (lf 891789697402585100) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 14093889002893577470014)) (node (node (lf 51129237069837) (lf 1026922979286351930) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 8486511182484352008250) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081112293) (lf 8117414153830718210074) (lf 134706081112293) (lf 134706081112293)) (lf 3408169)) (node (node (lf 123705863954585) (lf 954862087250018328) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241696) (lf 1112510063635562508) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091621) (lf 129757136912476) (lf 139104396091621) (lf 139104396091621)) (lf 107215269789760))) (node (node (node (lf 92918464454789) (lf 963877534721294388) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468516) (lf 8486466129995403804700) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976533143) (lf 8117306057544056471560) (lf 122609976533143) (lf 122609976533143)) (lf 141303956283577)) (node (node (lf 2080563207) (lf 1144046259834699888) (lf 2080563207) (lf 2080563207)) (node (lf 1466535) (lf 7084360466799689891884) (lf 1466535) (lf 1466535)) (node (lf 140202699612319) (lf 693632413309550606) (lf 140202699612319) (lf 140202699612319)) (lf 70927023808625)) (node (node (lf 103914386186381) (lf 139651399680126) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 136353670561912) (lf 106115557187741) (lf 106115557187741)) (node (lf 9076843046387410583718) (lf 122056528871456) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359035)) (node (node (lf 8265006124671624773776) (lf 116561655562264) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1859779) (lf 846775146571595802) (lf 1859779) (lf 1859779)) (node (lf 139654084739278) (lf 1062970465587003472) (lf 139654084739278) (lf 139654084739278)) (lf 109964250251288))) (node (node (node (lf 221195) (lf 116561320345664) (lf 221195) (lf 221195)) (node (lf 59927477723149) (lf 8264898036627138740254) (lf 59927477723149) (lf 59927477723149)) (node (lf 8255152219) (lf 5903597691702104670220) (lf 8255152219) (lf 8255152219)) (lf 1144052860663316666)) (node (node (lf 204809) (lf 1008892088102420508) (lf 204809) (lf 204809)) (node (lf 3825541145) (lf 963880283097710638) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329681) (lf 140747018862606) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002361)) (node (node (lf 52228882915343) (lf 1144052853481914492) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 1117015867118256224) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608659625) (lf 122056797306916) (lf 128108608659625) (lf 128108608659625)) (lf 3539301)) (node (node (lf 99517145063587) (lf 6862900449926877265948) (lf 99517145063587) (lf 99517145063587)) (node (lf 127556839325832) (lf 1466448) (lf 127556839325832) (lf 127556839325832)) (lf 140753663525096) (lf 1026927927893983260)))) (node (node (node (node (lf 1597603) (lf 1035935127954047016) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 7895990175650529263644) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893165199) (lf 1112516664597741638) (lf 13893165199) (lf 13893165199)) (lf 8121131061)) (node (node (lf 927828394321764486) (lf 125358554243172) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819226767) (lf 8264979106917989695528) (lf 12819226767) (lf 12819226767)) (node (lf 139103322218715) (lf 7305649320498383061004) (lf 139103322218715) (lf 139103322218715)) (lf 141304224653501)) (node (node (lf 981886983952629915) (lf 837768496401563700) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107355) (lf 9150620987438333214772) (lf 12685107355) (lf 12685107355)) (node (lf 6913040483) (lf 8117288053041151606810) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171700960)) (node (node (lf 1318945) (lf 9297870665461944008728) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 98415418146824) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 120959567364166) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1144021519279570988) (lf 13355835527) (lf 13355835527)) (node (lf 10920940888539839889416) (lf 9297996768450533867548) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 134155184283858) (lf 639585919246123016) (lf 134155184283858) (lf 134155184283858)) (lf 1040503)) (node (node (lf 14161207443) (lf 1144037463741677664) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925874) (lf 1135023665605214248) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825498701855) (lf 999876089399083020) (lf 69825498701855) (lf 69825498701855)) (lf 141304358985951)) (node (node (lf 6241394717) (lf 1008911879311720512) (lf 6241394717) (lf 6241394717)) (node (lf 35738221977645) (lf 116561655889984) (lf 35738221977645) (lf 35738221977645)) (node (lf 1062977070778040484) (lf 999883785980477466) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3440943)) (node (node (lf 106113677893785) (lf 8486313005409049673752) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744801) (lf 1062947927746248716) (lf 141300197744801) (lf 141300197744801)) (node (lf 138554573168868) (lf 140752387571806) (lf 138554573168868) (lf 138554573168868)) (lf 123158389719136))) (node (node (node (lf 92919001391241) (lf 1116999922052169780) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745468579) (lf 8486511165991677591580) (lf 11745468579) (lf 11745468579)) (node (lf 1108007568553853078) (lf 120955406614536) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1121531563521933496)) (node (node (lf 10268893319) (lf 702645114417414168) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 9297969755648862617644) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161194654) (lf 8117288046444081840142) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023743041)) (node (node (lf 121506840682637) (lf 138552693358716) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021045) (lf 1026938376207237206) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273498665) (lf 8117414157129253093408) (lf 57731273498665) (lf 57731273498665)) (lf 3506491)) (node (node (lf 1351843) (lf 1117002668952191000) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 1112516662047604768) (lf 127008023060679) (lf 127008023060679)) (node (lf 139653413453998) (lf 1153043558988234832) (lf 139653413453998) (lf 139653413453998)) (lf 1026927927625547800))) (node (node (node (lf 24191134965770) (lf 1035935129564659776) (lf 24191134965770) (lf 24191134965770)) (node (lf 12684992653) (lf 8264952079822667284510) (lf 12684992653) (lf 12684992653)) (node (lf 14832853203) (lf 8117206980551277395980) (lf 14832853203) (lf 14832853203)) (lf 70926889361469)) (node (node (lf 828750302635278472) (lf 810734804009386014) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 900822192135553076) (lf 12416622761) (lf 12416622761)) (node (lf 6510321697) (lf 8191246159524894654478) (lf 6510321697) (lf 6510321697)) (lf 141304358969585)) (node (node (lf 105014166282395) (lf 6641530511643681980440) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401632412) (lf 9150621006130030886998) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835915945) (lf 8117414159328276348964) (lf 136904835915945) (lf 136904835915945)) (lf 3539303)) (node (node (lf 125906229436579) (lf 8412426952121298173980) (lf 125906229436579) (lf 125906229436579)) (node (lf 876623) (lf 14765416540) (lf 876623) (lf 876623)) (lf 2023669) (lf 1144021518205829148))))) (node (node (node (node (node (lf 286739) (lf 1116999920575774750) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 6862945485923151052828) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794243) (lf 15570722920) (lf 1794243) (lf 1794243)) (lf 2056439)) (node (node (lf 85771571798148) (lf 14228717763) (lf 85771571798148) (lf 85771571798148)) (node (lf 130303739076749) (lf 1008916278297755678) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967070875) (lf 6936669403027247153164) (lf 14967070875) (lf 14967070875)) (lf 114852675792889672121417788)) (node (node (lf 32437673631771) (lf 1116979578671136798) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 9297996781644673400884) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 1044913185855504398) (lf 6510223393) (lf 6510223393)) (lf 141304358772929)) (node (node (lf 122606352326799) (lf 8486204919017992585240) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592303) (lf 9372081019704308629600) (lf 4362592303) (lf 4362592303)) (node (lf 136904835899561) (lf 990882084149657636) (lf 136904835899561) (lf 136904835899561)) (lf 3408249))) (node (node (node (lf 90169349832837) (lf 878300894926897196) (lf 90169349832837) (lf 90169349832837)) (node (lf 11342766243) (lf 7896017197248293535772) (lf 11342766243) (lf 11342766243)) (node (lf 6443114574) (lf 1112516666074136668) (lf 6443114574) (lf 6443114574)) (lf 16712114405)) (node (node (lf 88520417992845) (lf 1008923977362178134) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482931) (lf 9371810772940340330536) (lf 1482931) (lf 1482931)) (node (lf 123709890928797) (lf 9395896332) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513900345131228)) (node (node (lf 18143888236557) (lf 1116991673299042356) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548349) (lf 1026930678686318650) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 108861986488346) (lf 7315726437) (lf 7315726437)) (lf 9482761497348356702400)) (node (node (lf 53330676293657) (lf 8412490000317058220056) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 1112477078286237708) (lf 12819226783) (lf 12819226783)) (node (lf 62129722662957) (lf 14764703824) (lf 62129722662957) (lf 62129722662957)) (lf 107212853870620))) (node (node (node (lf 1610686470) (lf 1080971124630487086) (lf 1610686470) (lf 1610686470)) (node (lf 128104447402149) (lf 1117002669220626460) (lf 128104447402149) (lf 128104447402149)) (node (lf 16376365269) (lf 693629114774667272) (lf 16376365269) (lf 16376365269)) (lf 2023655)) (node (node (lf 1879244818) (lf 1144039662764933220) (lf 1879244818) (lf 1879244818)) (node (lf 93696104730989123072213014) (lf 9150611973642008690728) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 8707854071681992327180) (lf 140202833862871) (lf 140202833862871)) (lf 17114587327)) (node (node (lf 6241361933) (lf 14228717712) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311901) (lf 8855446067257749012544) (lf 68723839311901) (lf 68723839311901)) (node (lf 13208400238713586335782) (lf 90170691190816) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3522869)) (node (node (lf 106113677861009) (lf 7896044216647034552344) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231151800) (lf 135799216144398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114734823) (lf 990900775847329862) (lf 17114734823) (lf 17114734823)) (lf 138551552508028))) (node (node (node (lf 7379382255801213173892) (lf 963877535123947578) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12483674284) (lf 9150611967044938924060) (lf 12483674284) (lf 12483674284)) (node (lf 8120967193) (lf 8117459179931387346952) (lf 8120967193) (lf 8120967193)) (lf 8523833403)) (node (node (lf 14429708439) (lf 711654512695427100) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 9298023798844391161900) (lf 1515577) (lf 1515577)) (node (lf 6510338141) (lf 103363622961166) (lf 6510338141) (lf 6510338141)) (lf 70926889525345)) (node (node (lf 990895282853224602) (lf 1135030261064368224) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557138589) (lf 1080989268317175908) (lf 106115557138589) (lf 106115557138589)) (node (lf 62129454227497) (lf 9445723845626832846880) (lf 62129454227497) (lf 62129454227497)) (lf 3473729)) (node (node (lf 29140078370853) (lf 8412679151501408124952) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 12616958003) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 70926084153425) (lf 9445777921807710224476) (lf 70926084153425) (lf 70926084153425)) (lf 878294296783290396)))) (node (node (node (node (lf 1335429) (lf 878304193193394216) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 8486258964412544385052) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1112510066856788028) (lf 6376005711) (lf 6376005711)) (lf 1859795)) (node (node (lf 1171471) (lf 126457260564582) (lf 1171471) (lf 1171471)) (node (lf 166030416928806) (lf 1117009266424610846) (lf 166030416928806) (lf 166030416928806)) (node (lf 1810525) (lf 9445426597056309575692) (lf 1810525) (lf 1810525)) (lf 141304224768189)) (node (node (lf 102815008792731) (lf 1008898685172187176) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 116561655791668) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490593) (lf 9445723835731228196878) (lf 141302345490593) (lf 141302345490593)) (lf 141304224686305)) (node (node (lf 122608365592719) (lf 6641539518842936737816) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 9150666050922397696102) (lf 4228341791) (lf 4228341791)) (node (lf 132506789159081) (lf 12617121852) (lf 132506789159081) (lf 132506789159081)) (lf 3539321))) (node (node (node (lf 4764852231) (lf 116561320181804) (lf 4764852231) (lf 4764852231)) (node (lf 15503515811) (lf 9297969746852769595420) (lf 15503515811) (lf 15503515811)) (node (lf 7516979281) (lf 76974940848136) (lf 7516979281) (lf 7516979281)) (lf 16980549845)) (node (node (lf 87970662170764) (lf 1135024766928781398) (lf 87970662170764) (lf 87970662170764)) (node (lf 1482805) (lf 1026930677478359080) (lf 1482805) (lf 1482805)) (node (lf 1008927827197329564) (lf 129751768203276) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9335178535360133824700)) (node (node (lf 4093878299) (lf 109963646206010) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311931) (lf 1117009268303659066) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132963) (lf 127553684439066) (lf 130307766132963) (lf 130307766132963)) (lf 3440927)) (node (node (lf 123705863954589) (lf 6862999526919656341528) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 98415686582284) (lf 70922862567457) (lf 70922862567457)) (node (lf 504463088763568172) (lf 17180917840) (lf 504463088763568172) (lf 504463088763568172)) (lf 107214061830190))) (node (node (node (lf 110510650499207) (lf 878307492533633076) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447385737) (lf 1080980469271363612) (lf 128104447385737) (lf 128104447385737)) (node (lf 103367511432038389123694614) (lf 720650712538939400) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8658034793)) (node (node (lf 1237015) (lf 1144040762276560998) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 9298275998224501112872) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 8707908114877520871436) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841393)) (node (node (lf 88521223397517) (lf 131954818285680) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570745373) (lf 9372062987713613070400) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007367) (lf 108862389141536) (lf 15504007367) (lf 15504007367)) (lf 3473719)) (node (node (lf 7084274890716363292816) (lf 9150422813661565763608) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1153027620096901280) (lf 10335182874) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 17114652879) (lf 8560289158177139441734) (lf 17114652879) (lf 17114652879)) (lf 878300893584719896))) (node (node (node (lf 7379454317793767399556) (lf 1135014320964337722) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538124849165) (lf 9298275991627431346204) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794139) (lf 8191345235418162102280) (lf 1794139) (lf 1794139)) (lf 17114816731)) (node (node (lf 2214797321) (lf 864776900026302492) (lf 2214797321) (lf 2214797321)) (node (lf 4362543145) (lf 8264979110216524578862) (lf 4362543145) (lf 4362543145)) (node (lf 6510338129) (lf 122055320911886) (lf 6510338129) (lf 6510338129)) (lf 70926621089857)) (node (node (lf 18144022454287) (lf 1144046256412147824) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 1117024662405972080) (lf 139101174472861) (lf 139101174472861)) (node (lf 504460889471877160) (lf 108862657576996) (lf 504460889471877160) (lf 504460889471877160)) (lf 3514795)) (node (node (lf 450384154677518370) (lf 9150611964845915668504) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 15570903238) (lf 13289021510) (lf 15570903238) (lf 15570903238)) (lf 17248952557) (lf 116561320050716)))) (node (node (node (node (lf 1597575) (lf 963877533915988008) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 7084324429206577840156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989263) (lf 1112510067527876678) (lf 6375989263) (lf 6375989263)) (lf 2007157)) (node (node (lf 87420906365063) (lf 139651400097918) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564847) (lf 6862999535715749363752) (lf 1564847) (lf 1564847)) (node (lf 558499136593936412) (lf 8117288045344570212364) (lf 558499136593936412) (lf 558499136593936412)) (lf 141304224719069)) (node (node (lf 120409073901723) (lf 109962706681900) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341499) (lf 1026937275353432116) (lf 12819341499) (lf 12819341499)) (node (lf 1153045214564941984) (lf 87971265249306) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141303956250817)) (node (node (lf 8191210140627843104910) (lf 8412426949922274918424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 9127223304) (lf 8523341855) (lf 8523341855)) (node (lf 8855486620552901755048) (lf 129754989428796) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473789))) (node (node (node (lf 13355786375) (lf 1080971124496269356) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 8486340029205837201436) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134419) (lf 8190984947447971807240) (lf 14430134419) (lf 14430134419)) (lf 16443416757)) (node (node (lf 188435) (lf 1080987068958376032) (lf 188435) (lf 188435)) (node (lf 134702859460773) (lf 963886879764824104) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 8191246158425383026700) (lf 1826911) (lf 1826911)) (lf 115457138711704186634616894)) (node (node (lf 51131384569883) (lf 1116994971833925690) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 9298167921729048674362) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307766132901) (lf 891797393983979546) (lf 130307766132901) (lf 130307766132901)) (lf 3424553)) (node (node (lf 106113677910161) (lf 7896017195049270280216) (lf 106113677910161) (lf 106113677910161)) (node (lf 11806492703664705568800) (lf 999897532962947084) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132507057823917) (lf 140752253354076) (lf 132507057823917) (lf 132507057823917)) (lf 13423370384))) (node (node (node (lf 110510650499205) (lf 1008913530995081268) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 9150548916650155622428) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1108007568553951430) (lf 103363220307976) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315284712)) (node (node (lf 5838725143) (lf 1135043458626453624) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 8264952087519248678956) (lf 1466519) (lf 1466519)) (node (lf 140202699579551) (lf 8191048001141289992206) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808609)) (node (node (lf 121506572230797) (lf 123159530569824) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472891) (lf 138552693817468) (lf 139101174472891) (lf 139101174472891)) (node (lf 1908841) (lf 127554087092256) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 8265006124671624741008) (lf 963880281621315608) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 1112511164086730778) (lf 1630279) (lf 1630279)) (node (lf 139654084739246) (lf 1153042459476590672) (lf 139654084739246) (lf 139654084739246)) (lf 116561320017944))) (node (node (node (lf 1155085) (lf 963877535526600768) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 9150341752166807830558) (lf 12684992677) (lf 12684992677)) (node (lf 6241869851) (lf 6051171644292049518604) (lf 6241869851) (lf 6241869851)) (lf 2072701)) (node (node (lf 2214797321) (lf 1116978479159509020) (lf 2214797321) (lf 2214797321)) (node (lf 8120639529) (lf 1008916279371497518) (lf 8120639529) (lf 8120639529)) (node (lf 53332689952801) (lf 8117414147233648443406) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002353)) (node (node (lf 86441664369572614550798358) (lf 5829873772398985314328) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7084401006900703232156) (lf 1135032464651026532) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132506789404873) (lf 127554355527716) (lf 132506789404873) (lf 132506789404873)) (lf 3359079)) (node (node (lf 125905424130211) (lf 900806797361922076) (lf 125905424130211) (lf 125905424130211)) (node (lf 127556839325832) (lf 974928) (lf 127556839325832) (lf 127556839325832)) (lf 1007733) (lf 1080971123422527516)))) (node (node (node (node (lf 873787397950718084) (lf 1080971124227833896) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 8264925057125391384604) (lf 1368103) (lf 1368103)) (node (lf 1827023) (lf 1062958375723958342) (lf 1827023) (lf 1827023)) (lf 8389566565)) (node (node (lf 927837190414786694) (lf 131955624009840) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 434227) (lf 9150422822457658785832) (lf 434227) (lf 434227)) (node (lf 139103053766869) (lf 738667310071709708) (lf 139103053766869) (lf 139103053766869)) (lf 141304224522429)) (node (node (lf 981886983818403986) (lf 864790094165835828) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845873339) (lf 8265006138411358617658) (lf 16845873339) (lf 16845873339)) (node (lf 15504023779) (lf 90170288537626) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171700928)) (node (node (lf 18144022470681) (lf 6641584554839210524696) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 999897532694511624) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930667) (lf 122059079008326) (lf 68727060930667) (lf 68727060930667)) (lf 3408255))) (node (node (node (lf 13355901063) (lf 878307492130979886) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826474012186542088) (lf 8265006121918684200988) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14765695186) (lf 8117206978352254140424) (lf 14765695186) (lf 14765695186)) (lf 974951)) (node (node (lf 14161240211) (lf 1035953271707844708) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 8486511172588747358248) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364418591) (lf 1044912086343876620) (lf 69825364418591) (lf 69825364418591)) (lf 17249067231)) (node (node (lf 33537319477261) (lf 1080969473349779520) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977629) (lf 963880284305670208) (lf 35738221977629) (lf 35738221977629)) (node (lf 1099005867797004452) (lf 1044919782925271066) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457327)) (node (node (lf 123705863938201) (lf 9150395792063801491480) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171361) (lf 9529876494) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135039063399366828) (lf 129757942218856) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 125357412974692))) (node (node (node (lf 110511187435657) (lf 1135014320561684532) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550791341) (lf 9150593952646429409308) (lf 12550791341) (lf 12550791341)) (node (lf 9076798001593970114710) (lf 122054918258696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315186360)) (node (node (lf 14429659287) (lf 774702708455473176) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 7084387488397454164012) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161129118) (lf 90169483231246) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023611969)) (node (node (lf 121508719763613) (lf 1008923973939626070) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 1117010368754810966) (lf 103916399599773) (lf 103916399599773)) (node (lf 66528037642343) (lf 891800692518862880) (lf 66528037642343) (lf 66528037642343)) (lf 3522875)) (node (node (lf 15235063971) (lf 963886878691082264) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 1153057305031344160) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 1062977062656868432) (lf 1974385) (lf 1974385)) (lf 1080971123154092056))) (node (node (node (lf 86321394720901) (lf 1080971125838446656) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906349229) (lf 8412526032412612132894) (lf 15906349229) (lf 15906349229)) (node (lf 16846135515) (lf 8559928838321111941132) (lf 16846135515) (lf 16846135515)) (lf 68726792364093)) (node (node (lf 101165808427158) (lf 837756401773658142) (lf 101165808427158) (lf 101165808427158)) (node (lf 12416622745) (lf 954865387663999028) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313297) (lf 8560181040999756775438) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969569)) (node (node (lf 122606352326811) (lf 6862891440528599253016) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298010295745849426076) (lf 9150666047623862812768) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136905372803301) (lf 891802891542118436) (lf 136905372803301) (lf 136905372803301)) (lf 3441009)) (node (node (lf 99517413531813) (lf 9150296715071022415900) (lf 99517413531813) (lf 99517413531813)) (node (lf 876635) (lf 16577691740) (lf 876635) (lf 876635)) (lf 2056437) (lf 878300893987373086))))) (node (node (node (node (node (lf 18692905713670) (lf 1144021518340046878) (lf 18692905713670) (lf 18692905713670)) (node (lf 125905424130181) (lf 900812294920142876) (lf 125905424130181) (lf 125905424130181)) (node (lf 14631420098) (lf 16577790056) (lf 14631420098) (lf 14631420098)) (lf 2023635)) (node (node (lf 94567664820356) (lf 117661167542358) (lf 94567664820356) (lf 94567664820356)) (node (lf 130304812884109) (lf 1026930676807270430) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569883) (lf 693631313797922828) (lf 14698569883) (lf 14698569883)) (lf 114852675792886373586534460)) (node (node (lf 3320549056651515281418) (lf 1134993977180651550) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 12416524441) (lf 900825490670485556) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 1062927584633421838) (lf 70925010214945) (lf 70925010214945)) (lf 141304224751857)) (node (node (lf 122608365609119) (lf 9150287705672744402968) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592287) (lf 8855473108646722584676) (lf 4362592287) (lf 4362592287)) (node (lf 128108474212521) (lf 999889283538616356) (lf 128108474212521) (lf 128108474212521)) (lf 3424633))) (node (node (node (lf 1105927) (lf 878304193461829676) (lf 1105927) (lf 1105927)) (node (lf 11745435815) (lf 8264952078723155656732) (lf 11745435815) (lf 11745435815)) (node (lf 7516856398) (lf 1153057309192093790) (lf 7516856398) (lf 7516856398)) (lf 16712114389)) (node (node (lf 88520417992841) (lf 1026938375871692886) (lf 88520417992841) (lf 88520417992841)) (node (lf 1532083) (lf 116561655693352) (lf 1532083) (lf 1532083)) (node (lf 139103322218653) (lf 120955675049996) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513900345131196)) (node (node (lf 33537319477275) (lf 1135006071808557108) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026805) (lf 1117002671233892410) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 10335420442) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 432363708182921240) (lf 8855211858086892765208) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 17114325167) (lf 12013633548) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930605) (lf 14898937936) (lf 68727060930605) (lf 68727060930605)) (lf 107212988088350))) (node (node (node (lf 2684428294) (lf 1116999921649516590) (lf 2684428294) (lf 2684428294)) (node (lf 128104447402121) (lf 1135017067730141212) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 8117261021547782684680) (lf 1761367) (lf 1761367)) (lf 2023639)) (node (node (lf 3489857554) (lf 1080990367493259366) (lf 3489857554) (lf 3489857554)) (node (lf 1515699) (lf 8855473075661373751336) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 9445723834631716569100) (lf 123710025162911) (lf 123710025162911)) (lf 9445881521099733975230)) (node (node (lf 6241624093) (lf 123158725263456) (lf 6241624093) (lf 6241624093)) (node (lf 33538661785629) (lf 9150593972437638709312) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257891) (lf 6936714450018637217824) (lf 15638257891) (lf 15638257891)) (lf 3359031)) (node (node (lf 123705863905425) (lf 8264979098121896673304) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595545760) (lf 999897533097164814) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175128751) (lf 1044943972181082182) (lf 16175128751) (lf 16175128751)) (lf 139651064135806))) (node (node (node (lf 7379454313395251101828) (lf 1008913531397734458) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12483657890) (lf 9150620974244193681436) (lf 12483657890) (lf 12483657890)) (node (lf 8053850198) (lf 9445624753240890982408) (lf 8053850198) (lf 8053850198)) (lf 17114833147)) (node (node (lf 14429642887) (lf 774704907478728732) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 116561655726124) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051153) (lf 108861181181966) (lf 53332690051153) (lf 53332690051153)) (lf 70926889525313)) (node (node (lf 990895282651873420) (lf 1144037460319125600) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472885) (lf 1117018065336205412) (lf 139101174472885) (lf 139101174472885)) (node (lf 66527500738601) (lf 8707863089876363362336) (lf 66527500738601) (lf 66527500738601)) (lf 3522881)) (node (node (lf 55528357437477) (lf 9298122867041077215256) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 12617932860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132188991568) (lf 8707908159957497610334) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 878300893853155356)))) (node (node (node (node (lf 1597573) (lf 878307491728326696) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 9150341751067296202780) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465167) (lf 999902483382517820) (lf 5436465167) (lf 5436465167)) (lf 1859763)) (node (node (lf 351297264616030214) (lf 131954818703472) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 1360121175480778766) (lf 8486511167091189219358) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 68725987057693) (lf 87970325725196) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180253)) (node (node (lf 120407194837147) (lf 810742500590780460) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 963880283500363828) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 8560289127390813863950) (lf 141302345474209) (lf 141302345474209)) (lf 141304224686273)) (node (node (lf 7010483411371519295630) (lf 6862900447727854010392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 806221308240166920) (lf 8523341883) (lf 8523341883)) (node (lf 136904835670185) (lf 120958896275516) (lf 136904835670185) (lf 136904835670185)) (lf 3375485))) (node (node (node (lf 9597689991) (lf 1008913530458210348) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 7084387479601361141788) (lf 15503581351) (lf 15503581351)) (node (lf 14430150867) (lf 7305541231908302716936) (lf 14430150867) (lf 14430150867)) (lf 16980549813)) (node (node (lf 87970662170760) (lf 1144031966183538774) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094074917) (lf 1035937876733116456) (lf 4094074917) (lf 4094074917)) (node (lf 1135030266232520860) (lf 140746884644876) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872510601273245884)) (node (node (lf 6241361947) (lf 116560715972666) (lf 6241361947) (lf 6241361947)) (node (lf 33539064504365) (lf 8265105217603160948794) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474425509) (lf 129752707727386) (lf 128108474425509) (lf 128108474425509)) (lf 3490079)) (node (node (lf 88521357598865) (lf 7084360455804573614104) (lf 88521357598865) (lf 88521357598865)) (node (lf 11806208975238779568160) (lf 135799081926668) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 558506284292014124) (lf 122060555403356) (lf 558506284292014124) (lf 558506284292014124)) (lf 107214464483380))) (node (node (node (lf 92919001325703) (lf 109964250480692) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 1135023664799907868) (lf 128105521160329) (lf 128105521160329)) (node (lf 122609976631495) (lf 8117288043145546956808) (lf 122609976631495) (lf 122609976631495)) (lf 113643749955258445950943288)) (node (node (lf 2080579607) (lf 1117024662070427760) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 9372080988917983051816) (lf 2023609) (lf 2023609)) (node (lf 140202699612375) (lf 84671925010446) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841377)) (node (node (lf 103914654638235) (lf 136352864796792) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557187765) (lf 123159531028576) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007335) (lf 10738073632) (lf 15504007335) (lf 15504007335)) (lf 3506487)) (node (node (lf 8264866511433774596240) (lf 9297996766251510611992) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630403) (lf 12013748250) (lf 1630403) (lf 1630403)) (node (lf 17114652847) (lf 999920069864292432) (lf 17114652847) (lf 17114652847)) (lf 878304192119652376))) (node (node (node (lf 106507) (lf 1144021520219095098) (lf 106507) (lf 106507)) (node (lf 59927477723173) (lf 9372062967922403770396) (lf 59927477723173) (lf 59927477723173)) (node (lf 6376104027) (lf 8707863076682223829000) (lf 6376104027) (lf 6376104027)) (lf 17114816699)) (node (node (lf 270361) (lf 109961632940060) (lf 270361) (lf 270361)) (node (lf 4362543129) (lf 9150422825756193669166) (lf 4362543129) (lf 4362543129)) (node (lf 8657838175) (lf 127552879132686) (lf 8657838175) (lf 8657838175)) (lf 70926620958785)) (node (node (lf 52229017165851) (lf 1135043455203901560) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971885) (lf 1008923978503028822) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835916005) (lf 11006509092) (lf 136904835916005) (lf 136904835916005)) (lf 3391845)) (node (node (lf 450388552992464930) (lf 9150620972045170425880) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 13490503816) (lf 16577511494) (lf 13490503816) (lf 13490503816)) (lf 17248952553) (lf 963877533110681628)))) (node (node (node (node (lf 1335443) (lf 1008913530189774888) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 9297933718055750565916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966972615) (lf 1112511167039520838) (lf 14966972615) (lf 14966972615)) (lf 8389599349)) (node (node (lf 96216999387271) (lf 117661972848726) (lf 96216999387271) (lf 96216999387271)) (node (lf 1433743) (lf 9150395800859894513704) (lf 1433743) (lf 1433743)) (node (lf 68175962783772) (lf 90169349013516) (lf 68175962783772) (lf 68175962783772)) (lf 141304224719037)) (node (node (lf 837756402579759250) (lf 116559776448556) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105016045559963) (lf 9298167918430513791028) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668512) (lf 6936696432321592819738) (lf 140752589668512) (lf 140752589668512)) (lf 141303956119745)) (node (node (lf 8191210140627843072142) (lf 8486213926217247342616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 12013600776) (lf 12953575611) (lf 12953575611)) (node (lf 9150666052579047833768) (lf 140750105870396) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 1116999921515298860) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 8855274910680699322396) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698569875) (lf 8559919828922833928200) (lf 14698569875) (lf 14698569875)) (lf 9298276040562678857908)) (node (node (lf 221203) (lf 1117015865977405536) (lf 221203) (lf 221203)) (node (lf 846777897163571364) (lf 1008922876038610984) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825498701911) (lf 8560181039900245147660) (lf 69825498701911) (lf 69825498701911)) (lf 14093889002893308837950)) (node (node (lf 2214830093) (lf 1135009370343440442) (lf 2214830093) (lf 2214830093)) (node (lf 68723570860077) (lf 9150611983537613340730) (lf 68723570860077) (lf 68723570860077)) (node (lf 134706081079461) (lf 8560181047596826542106) (lf 134706081079461) (lf 134706081079461)) (lf 3457321)) (node (node (lf 123705863954577) (lf 8264952076524132401176) (lf 123705863954577) (lf 123705863954577)) (node (lf 11806492703664571351072) (lf 1044933529236733964) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 139104396091565) (lf 127558247841886) (lf 139104396091565) (lf 139104396091565)) (lf 14228676752))) (node (node (node (lf 92919001325701) (lf 1026927929504596020) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962468488) (lf 9298122869240100470812) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1108007568553951382) (lf 108860778528776) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445854497302812360888)) (node (node (lf 10268893331) (lf 1144050657881211000) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 8412526040109193527340) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194702) (lf 87970459942926) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023808577)) (node (node (lf 121508719730843) (lf 125358553825380) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399665325) (lf 139652205445246) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454243941) (lf 129753110380576) (lf 62129454243941) (lf 62129454243941)) (lf 3440955)) (node (node (lf 8265006124671490523280) (lf 1008916277895102488) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 47284235067398) (lf 10737836064) (lf 47284235067398) (lf 47284235067398)) (node (lf 131956832059566) (lf 1044957166320730192) (lf 131956832059566) (lf 131956832059566)) (lf 963877532842246168))) (node (node (node (lf 1879154698) (lf 1008913531800387648) (lf 1879154698) (lf 1879154698)) (node (lf 11611185293) (lf 6862999530218191224862) (lf 11611185293) (lf 11611185293)) (node (lf 6376087579) (lf 78074720927756) (lf 6376087579) (lf 6376087579)) (lf 70926889492573)) (node (node (lf 88520954929289) (lf 1134992877669023772) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 8486511175887282241582) (lf 8120639513) (lf 8120639513)) (node (lf 6510321745) (lf 8560136005003482988558) (lf 6510321745) (lf 6510321745)) (lf 141304359002337)) (node (node (lf 88521357615255) (lf 6198808653873847435288) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697964) (lf 1135033564162654310) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 132506789404841) (lf 129753378816036) (lf 132506789404841) (lf 132506789404841)) (lf 3408231)) (node (node (lf 99517413499043) (lf 7895918118056491204636) (lf 99517413499043) (lf 99517413499043)) (node (lf 15570903176) (lf 2023504) (lf 15570903176) (lf 15570903176)) (lf 1007715) (lf 1116999920441557020)))) (node (node (node (node (lf 9463472261) (lf 1116999921246863400) (lf 9463472261) (lf 9463472261)) (node (lf 3154452519) (lf 6862999529118679597084) (lf 3154452519) (lf 3154452519)) (node (lf 14966972559) (lf 120958292295760) (lf 14966972559) (lf 14966972559)) (lf 8389566517)) (node (node (lf 927837191354318991) (lf 136353670520952) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 483379) (lf 900825489865179176) (lf 483379) (lf 483379)) (node (lf 121510733455517) (lf 8191093036038052151308) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527069)) (node (node (lf 981886983952621714) (lf 109963243552820) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 138001528610971) (lf 9298023806540972556346) (lf 138001528610971) (lf 138001528610971)) (node (lf 15504007331) (lf 738675006653104154) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171569856)) (node (node (lf 35736342749213) (lf 6862945483724127797272) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 1062947927477813256) (lf 12819325103) (lf 12819325103)) (node (lf 62129722712109) (lf 127556637229126) (lf 62129722712109) (lf 62129722712109)) (lf 3473791))) (node (node (node (lf 13356032135) (lf 109964250431534) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 1008916278163537948) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 134155184283858) (lf 9445372551661757775880) (lf 134155184283858) (lf 134155184283858)) (lf 974935)) (node (node (lf 945853788618670227) (lf 1080989267981631588) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098981675319574692) (lf 9298167911833444024360) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 3542202753600629358622) (lf 1152998479011381260) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 17249067199)) (node (node (lf 51129505521677) (lf 1116998270368809024) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311925) (lf 1008916280579457088) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008066820260004) (lf 1153006175592775706) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375413)) (node (node (lf 106113677893777) (lf 7084387477402337886232) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197728417) (lf 12013649934) (lf 141300197728417) (lf 141300197728417)) (node (lf 131957302001836) (lf 140753327095916) (lf 131957302001836) (lf 131957302001836)) (lf 126456924602470))) (node (node (node (lf 110512261177481) (lf 1144021519816441908) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550774947) (lf 9298167905236374257692) (lf 12550774947) (lf 12550774947)) (node (lf 8120967255) (lf 127552476479496) (lf 8120967255) (lf 8120967255)) (lf 2056315)) (node (node (lf 10671546515) (lf 810731505474502680) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 8264979109117012951084) (lf 2023591) (lf 2023591)) (node (lf 9371954918370892693662) (lf 738668409583337486) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889590897)) (node (node (lf 121508719730829) (lf 1144031962760986710) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021037) (lf 1135024767264325718) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454243881) (lf 990879885126402080) (lf 62129454243881) (lf 62129454243881)) (lf 3375425)) (node (node (lf 1368227) (lf 1008922874964869144) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 12013830180) (lf 127008023044231) (lf 127008023044231)) (node (lf 70926084186217) (lf 8560289170271767347292) (lf 70926084186217) (lf 70926084186217)) (lf 1116999920173121560))) (node (node (node (lf 95117487743109) (lf 1116999922857476160) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218125) (lf 9150395795362336374814) (lf 15906218125) (lf 15906218125)) (node (lf 14832853147) (lf 8707502790911056789516) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658419804)) (node (node (lf 101165338640520) (lf 963857191340261406) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622837) (lf 8264979113515059462196) (lf 16711622837) (lf 16711622837)) (node (lf 53332555735073) (lf 8707754993589701623822) (lf 53332555735073) (lf 53332555735073)) (lf 141304358969537)) (node (node (lf 88521357582479) (lf 7084252369413516525592) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808193998979228) (lf 9372026976508780085344) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132506789388489) (lf 8117459195324550135844) (lf 132506789388489) (lf 132506789388489)) (lf 3457393)) (node (node (lf 95119098552453) (lf 9297870667660967264284) (lf 95119098552453) (lf 95119098552453)) (node (lf 58280156708874) (lf 14898937907) (lf 58280156708874) (lf 58280156708874)) (lf 2007267) (lf 878307491057238046))))))
set_option maxRecDepth 524288 in
private def p24359 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x847554f3b82f2108475b42f3843e0bca79cc27100f13cde33582669c0f00c47034f3580de01da798c0a91e61381e01982e285e7011c02282f31c0d1cee162874b0f121cec1464f339c7208e2798c15b1e5f007c0424f2d81e60112036c4f3085101ae035800900d93cae33e84948437092c171421384360034109429980720a6404e4f2988f6184a77acf251de937f66fe8eee9e4f11fc0aa86af0236002c008808b04ba0282127c24f05c5357e15780c88ea30b143b487509a33357c09a81411a31357e6af81271a71345e68b8c91190a04a46584d179a2e049409f8d329a2f356c0998d169e4b0f442034f2380563bea790c2691e3f0a9c6fe4f1d90ee220c36a887e959f004404d4acd8cda1b1a55fcacd157e1b545674f03859203fa640c6bf1e050c8e15383a1064504f6640813d024e05046444f1b852e37ea640cf1b029204d46404f1b992a04c468d4f19854e0c8a78bc29704c511663238458965304145944f1584ee3c4e0ed82669d773b0475d4f1183a6073c18183c49e1700247854f0f8022047a786c01304293c2e00982109dd30a5c774472f8eda1cba784c0b701da0312783c4fb09253c160b280849e070a6c2ec4f01888e11a277fc2d907853bf60148efb81ea011277cc0ef01893bd677a8612935f26bc19989be9def076c10b4ef587a6101a779c1e100393bc601780a301393bbe14b85d89cbf11e472f4e718c8e39c2776c2970bb53bae01380449dd309a400980a09dcf120c2034ee5890a046a771c1e104d11a5e28686969dc30c3c1324edf878a0e5c14a82689dbb008407c824900d93b3e0118ece9db70f4c3094ed988f2101a76bc2771c6d3b560ed82109da705340424ed186060f0a767c27701153b3601780a31d2d3aa61348ea904c93b2e134801b080d3b260528297013d3b1e282842c9d8b027c761c0a1005e02c2760c4790d7a142426e4ebf852e38da75dc50b1d753af6283842c9d77056c23c84dd095a12bc361862d0d4d3ae601780a301353ade01780a701353ad6281842c9d67121408c4eb1814a056c0424eaf8c8e190c2704ead8c8e190c26b4eab83b60072754c1db05111a5e35e84dc8d1b1a3434b86129d4f17bc2a485d29d4b09d4751c1db04293a861dd83c105c53a7e15582a900393a767468dfa9d370a5c0504e998e4a172c38f4e97852e027274ac4251d270fe42494e9187ce3a4427684f71bc53a461f38dd509ca376a1f3c4ef0a0613e46e74225879e37fc17183e507ce089420b801d086a115a747c06f026e01da746c17f03060b8a26fc2211bd1136e26f840309b53a2e2e484069d13038422b466f8c860e8c33746c78c861b1a743c6610c761b343594e85854a0bf415d4e83991e04cc6a84e81859a0b240cc4e5f8a1612ba712c6411c49197632083050b1219723ccce5f0f31383e3208e0e9cff0e7438183ca9cfb04fc6944313853e04141894e7b853e0c4a73cc75f0f371e6c3cc4e7788ee05cc0834e7585b20f2a739c1bf079138962c78e249ce310bc22c47678ece1da43cb47538f361d4a737c5771cdb08a42a94e6b8a5a184a734c6410b0a195a722c6411c891cb614f838d020a18e417b80cf0e59399e32083090c46162c32b4e65874e175a728c62b1ca1398e1808e29873a0f12703c239058a381c398472d82ea0b14714872c8e8b051c64447278e4e1d12730c2a506ce0be431782ba9cbf1e6c3c147378f021cda72ec5b70d55396e3b187878f121e1a15fc2a5057d39662bf85f29caf348c0958ca09cab1cdc3c0878a9ca70a9417c82ba9ca316cc35341958e821e120c8c19105b20652727c12f1901393631786a89c971c9c3b34cc182563302724c39d07951de63c087789c8f190431482ff0cad1d1e28e85528e831e4c3a0466f8cde1b1a394c7290e8e0b1239ac7890e691dd63cd87749c8b188c32b477f8f021dfa721c6670c25390631982bc9c7f0a9c321866f0c250ae615282b8857b0a9415e4e3d871638ee3318311853e0c4271cc7750f361cc271bc1db04c538d606b80fe9c6710bc22046af88fe046215bc2a5056d1aae35785fd0d552ade32380dd085e115a4f0c6410c4a2782552c62d0d592a8e1c283b50a830b14703875e8a77190455b43cd8a7617fc2a043c9879a0b241e44aa1954a2a8436a8aa296ff2d2c5bf86ed170538c631885389c5f0c1c12b4e2d850a008c0434e2b860a1972714c7890e950f961e783e49c4f1904712c3090cb9111632384070866133c336845705b21b1a21ec43d0c02111239ec7810e79096615580df1bfd095612a82cb04b12786184865a93bf277c4f04ab98616197255bc30b0cb52ad655c8ab708be2ad24efc9df1c47117c4ee4e218c4a19522d6c5250b59387e17c83c69c3b08d40234e1b84fe16fa70cc4810c25385e13f85c09c2b12142034e13844a094a03cc06f00f1384601580469c1f188c32c4e0d801a382e13f8086812301c40484e0986060f2a703c79b0e8d381601680909c0709340334e0181ee0b8a6ffc64504520b8a6fec3a30cde0c8a6fdc421014137e60fa8207003937de1c381a307692e3618181c502012b2e5658b8d0aca2b22565c5570ab62b2a6fac5570a3614aa6f9c2e7053a07ac19d82b09be3037422b4b7b8c7a18fc5bd4def87060e145774ded807a0fa26f5c2e7064e0ec26f4c51b0a8907c60f881ff0039) (q (ReplayFast.packedGroup 6 0x364c0b9812d13e928ae23f8b65145628dc2f08ce896cb28dc2f08d26945711e45158d8d0bc228de2928b64945704b47e58b7314d628ac1998a3696e717846d34b7184d23b8c1548f2896df173c2e3871a93bf0744201849d0d2a1c2c37c870f0ba6417c3c8c9df0f222dc42308b728f231e442318b6e96cf2f247028c1c8457101400b8013001a03a41154aad955a2d9c5b2856716d92d9e2b2856916cd2ab65588ab30ac62ab21f9c55507e6095c5ae8b5b0ace2aa282fc64508f611e422b82d51e52153422a505d8c8e11fc23c80e503320c8c82dc2d1074a3b8c794505988fa11fc201829720ae0c8c7548269001a3ac282bc1d1204a3ba282ac16b09b1414e7a28106a0a304ec7f4504f88ea04a4783504d84e601e2825c02d07b14126206903ca08f038c06c8064a08b12140be84d8a08704240648333092d410633e84969ef311d47bc503f84fe099a179c0291ea2023c02380450722033c179503d89da109281dc11d2073005c133503780560f5a81ac4f7084904ce0998f34a067108477850318442156c11e502f842208542be8e46a05b0b742a9422b803a3a7c11582e2a05719a420350298ab21e22813c009002608620c1c29b0306027a7a1c3eb1e8540961cb8f18a04700ec20d809ca043198435943b38da20e241d94387870e0eca5b1c5fb0c0e11022d6c5ad15662abc2ac8aac8b5b16b42b3856116c516b65b5855b16cd0fee2d683fb084d407e2078426a03b199c363501b88f23fea80cc7370e851cce6fa87550e65405e0998475092540563208592a02704ac79a5011883e061404d500f881e1092806c4ff0849402e2058d8aa01312140cb4fff883e101a0f6c6331ffd000e0f68003008d401e3358f18a00b147430950038ea21e32800c02d0826023a7ffc20b05713efe1e78fbe9ffb0f3c7fdc41d080d3fe613f82629fef0bac3274ff5816e3be27f9c0c5000201127f8c0b71fc13ae620f81891d713fbe3b786809fdb0c84339424f848e093a7f5c13f1e693e9e0ed8fa68317062c0c682e29fd313ac7bf4fe79e523f9621084069fc707ec00e4fe182de11dc0834037806e00e41714f339e66137a7efc47502da041a7eec013042d3cf61e78f3c9fb700fc1714fd9882a05c40474f43806a3d0a46dc0ed11b5384611a8e109e8710647a14fd784c600340454fd5803e02a40424fd3850a008c0454fd184fe022a7e7c0b702560312290c1e10a413ec63148fb09f9b18a415d4fcb882a05cc0494eb7830a107c75b4fc9814e108414c8e8d1d6d3f1e0538fc5805e3f0e2108e969f83143c2574fbf88fe3cf27dec0b7025637a27ddc1e10a793ee610882150a6e0aea063c6990b8102ce00b80b304220ab40634fb787b20a2c2a185d69f6b00ac7964fa9884217ac29a8fa89f670a5c1344f55883217ac7aa4fb185fe19627d7c01704293eb60148f2c9f570bfc15d4fa98a5e3e6a7d3c27904293e9613580789f473ca42034fa1890e184a7cfc2971e813e763bb87550a553e6e2dd8f258d3e1a3c7948f250c253e6613c85be9f2f007c7cac0a91c153e4e2108eb89f231a4c3094f8f8d3216ea7c6c09d03520282735c5331cd53e2e37986a89f131de43a64f87813600dc171442f885e115a7c2c5eb0b7d3e0e17d82ba9f03048479a4f7f88de124a700c0f91c013df622980e89ee311bc7b84f7b873e3c6276cc3cf1db13de605b812f020d0c8e33883229eef0b8c7bac0df01c600722d0c5a1092d3dce2a483e09d93108476440438052010a70ac41d1c29010e07980429ee313942494f6f806a00727b6c0b7020d3aee20e8eba9ed7008c13b80829ed3051479a452f83ba14ba7b3c54307b13d963ae87a09ec715342904f61890a1a5a7afc6bd0e413d760a2807a821311d405b81089eb71af42e94f598052023a7abc41907c514be29785470a413d562a485d69ea700a40224f51805202427a7c7670d053d3620d803b01413d2e02e83e28a97152c1194f49805a3d1e22483d69e8b00040474f438a920f92777c02d07ad3b0620d803b01353a6e01a83cf1d553a1e01d841b1d3539de2108ee8888b17242224e2389ee10b26f5c40b084d1cb60ce872c990310846404697883a1a5a6f4c0731ced137e31e84de8f2718d4220479188ca388a3c4c63d1bd1151631e8544889b18fc226464f8c72193a35ac63b0d691ade31d86b68d6718ec359410b80e6042a084c0730211041e0398106812701c404942b1853a0ac2047c071011d1e061c18dea80f701bc03d476d88423bba3b4c41d1d811d763b4875c8e731da439c474b8f121d2a395c76d0e551dc63c087708edf1e4c3c847558f261dba3a7c7930ea90b163a782c48e9b1d34162474b8e960b123a4c7490589381620980711c09197638a865c87270e4c7434e6d8c8a39b2737c6451cdd3a2621a8e889cd30c2473447478c8a1d1a731c7031cc52ae63208ab89c4319047104e2b8c8238aa1f4c3cf07d10f861e783e09bdb0f3c6f6443987a210e232dc6410cb5195e32086568cab190432a40bf855602fa32cc6410cb10aee15282ba8aa719142a94df38c4237ca1f1c3cf07c514861e985209be3191c6f844558c8e115222ec64708b9115e323845688b7191c22d429988420a62733c7071ccd3d0613c8e3693c316144f04b7b8c722dea79fc06f025601ea79ec419080d3ca623e8f289d57) (ReplayFast.packedGroup 6 0x37c740800d03fe2904134819905260b54170825304a23f5402981d7077e0a2434c90810a5a296479440df9d02101419183a106a2097c13a819903ae0b7407180df04a2014c00e420d845611fc23c8405041a0f5c1e083a104be3dd40cc43c187ae083411589a50d2a0f0425949a588fe11e420289f503320b8407180df16e2096c00e43c1845608341eb849d130611fc23c84030c6a296431383791dee420438f87250d7e17bc2e28199051203947988ded0781260e23f8479080a06d41df83bb010a066417080e301be00740ed825b05122dc452c908087af0834115847f08f2100c1bd832304ce099400982a903c20a540cc82e101ca3ca434a84b30c4e2dbc6f68e99036a018c1f789d486f711fc23c8405077e1a741bf837b09660a9431a83a103320b8407180df1de63ca2106c47908fe08ac740800d041a099c19183bf0d3a0dfc0eb84b30c6a269451f82bc841b260c115847908fe0034520819901ca08341df869d03ae12cc23d80ab00aa110431389d4841b260c10689db045611e423f800d1482066407282e105aa100c19189d704d23e3c2e782891bda14840108f290d2a12cc31383d6930708344ed822b08f211fc0068a41033203942018f3100fe09ec0eb832313ae1be437f826916de37b41ebc59307830fc44ea420d845611e423f800d1482066407282e105aa3a042368403041a296479489830a3a0f042f7852d0bae0a2c12e8a6305123cc41eb4a63877e1a7415e8378878311e4115847f001a29040cc82e105aa2964794851d080603944c1826b0782298c2eb828b20ce09fc6454a63841a17b41e64a598d2a18c425949db845611e423f800d1482066407282e105aa0f0420189db0bb2174c1458a59093a1a54794854704d6298c03f807918f9298e0eb870b0f21296620185d308f211fc74084b30e36189c60e8f28945725444a689490b4628aa520c3a5074209a24edc5ef08f211fc1158e8113ae0efc34e84b30e3e189c32d49d78bde17b4006822b08fe11e42018323148209a40eb82950b8e1c540cc8ded07da27564ea8a4713ae117c4ed4a4788c611845b049d596b227542328b5c878311e423f822b1d0210142018555078212cc34c869d0d2a0c8c82e89f503320b5416e82e101c6037c79481e1130600741338a4714b215541f64a598aaa100c520865b03ae1be438785d30a3a2ab2523c1ff04a5290603f8289147f008405549f585b6416a4efc21f15452696767807f057a099c1bf832287830f0483649838a9a37b21e0c49d045611fc23c8405080617fc31886270c6a42044c18323134a06d41e083bb03320b7407280e3134e3aa45b780e505ba15546f683ed0b5a094c12b8021208d269e2aa84031d9e3cc412983f707c6154c2d649a588fe0c8c840855508f21c7c39286bf0b8a172c0cc82691d520b3416e81db1e62094c1fb85ac930715541df837f06f21c7c39281d704f609d41d0825f0b8a02ac0cc8031059a0b7406f801d04a601542d6422b83a20efc4ef84b320e218c43138635210208ac2ee85ef03a2269c4fa847f08fa409423c8a3f1b1a04b451b89830a4a341c0b98dd89307269452c8465130528fe23c8427081e103467649f588fe11e44fa8d3b203e33524fac47f13da349a4d3c1d108fe11f481284791352269c69e89ed881a109a4d4cd0f203e375a4d3c9a7135205cc0968d8d09da29ec4ecc0c1132526a60968cf6934f0f6c0b98d0519ee13b45138a330666297a1edc9fd13f211944ba422b93be12cc8388631210218d431386030bf6074423f847d077e40941dd83c108f611e438d822b0b9e09a475480170026076c0ef8f3105c6094407484550a920f6c55689a9134e350c6f38ddd09da28fa4d3caad134d26a65218b13018227624d3cd2d134e168c5208a87020a2c924d3ca8b1652291a4d2ca6513da030458c422b93be12cc8388631210218d431381d108fe11f41df90250782100c2eb828b052608ac7678f3104a2164c1fb89f50806175c1458b728457074423f847d077e40941e083bb13be41c42fd84b30c62189c31a90810456076c133826b0806175c145847920d508ae20185d70516074423f847d204a073c23d84790512099c009822b08aa0f940558f4300be2d944d28b651e6a32ac2928a6320fe282a4d2c9a51cae09cc0968c82934b26940608ad715b6168c56c49a59352269c2d189a4945728ac6a150818bda16ea7fbc61b1fed1df63c3877c941328242328976a0ff15a42af8a67163627be06089eea0e71d4c3c749a188ca26825b5c5690abe2daa837cc8320de31da645c07920e6381465b4c7d991631f47e58cc8a0fb103c673507b880641e632286430ba541de0459075801a099a79fcf3f195541ce03c8c7ca0e3277c259906d88f61102835d06b20da01e4837cfcb195141b603c8c82a0d701e463b43d787ae02dc83543d787ae41ae6928e05199d0f5e83583d720da38140968ce4a0db04b46c543d787ae362c6af8d6c87af0f5c016802b18710f5e2058e05020e0f5c21284b919d941ae6d38fcb19d141a623f8d2d1a4a34747088c40a0cf08341e6506588061bfc831c7150ba528fe51f8a85020a2c8a830c44920bf13b45ac4d138af2196a60ec5470cb52dce23f847916cb34bc6dc8fcb19e128de4ff89f1066627ca515cde71f96344a4fac47f08f228ac6968cef1b6e))) (q (ReplayFast.packedGroup 6 0x3b3c46e825f14c600341348b6f07d23cc41498251036218c41f78ad907832a0c83488ef020a24b20d7c05300722d7424f80251d9e11fc23e837b11ba097c531907704fe3cc423c8ab71652100c0cd86c90e4a1c7c74c85dd0bde190c35f85c504d23b8c12a83cd16f6004c00681df134e0fa474e808505c60fdc0d780cd150626a4542844915e62c845548b3d161e0a7c17489de84bf0efc5ad402586f62d74594803900a60f041df87250e3e3a642f685ef0c861afc2e283f5004a3ca44d2852104c609d41e64025893e11ec23f84050c6a0dfc13a825f004a03dc7008e07017e08cc02b801c804b00945c980fe87eb127c1bc863502fd0f061bd8b5d00722ca4029847d08fe298c1e085ed155609e4545907b0c622dc44d2844b13ae00945c943c180a600e423f847d14c62d640e2840303623ba423c8b5d156e2ca423d8ea905160a4c5b783f5078241ec2258ea11bda11041f786310b2238bc5568a2a87eb18d41fa43c18bde00e423f847d14c63aa45b7805316b207140d883bb16ba0dec5948ea905260f045b18e0087833aa41498e2f07ee276c201847908f611fc22086311d520a2c7748d2d1e7e09ac57a83c086f72d7424f803900a611ec23e847f08f2100c1678303060e03e417e8df10e4a1c7c74c85ed0bde17141fb83e1174617fc71885ad15120dec5318ea886f711e41bd8fa506fd2a2602982fd06062d7424f8a8916b709ec1bf4a8996ba127c767847900a600e418187250bde03e41fb840308f637c438f85c507c20c1c2f682cf1d322e8c2ff8e310b5a177417e847d08fe298c134800d010a3ac40d789a915062a142248b5b15522c3c82f81e91add2a1667e81731a6d2a0e5428a8908be2a0a5d1c47b0882194c5ce4b5d8966056c5ae4b9d88fe100c5b88f1f0bb52e4e2028b9181b6035c00e4b73a0f63ca25b2c29505123c641334b619ef6099a5aec6530072014c23e847f0966298c0dd8b598e4a3a642f68ea89653180c153817f052e0a2c02980eb08f22ca45ac8f5317852d6658c9049178d2ca630182a9054e099c135817f052e0a2c23d847f08f22ca479884410ca62d645b08fcb16b22e845ae8bc096c32d645da8c0f16bb04c403d4b5997462f4c59fc14300f52ca65ce8b911f962e4a592c40f01212c662078f50962716b42e38aac95b317bc2cc4ad7858e0b5407f49d785260a54171465382ba1a7425941ab8a7209e429e4039807211ec0d5815d0d3a110425941ab8072014c185865b0c82269423e847f080a06ac0ad8f3101fe38d416a82d901b2036c7948f19003a151c83b906500fe074a0d5c30b0cb617bc32089a508fe100c0d5856f0bae174c78f8267052e09ac2f784030ade174c37985d7051611ec22089d7096506ae15d89a50ca63ca415582a705aa099c07f81ab05122a2e34c90808ca7151c290403980a60c2c23e847f08f2100c34a86270ca218a431284b3210204840ae815b00722b62225c293052a38020d5c095009e112a04ac4051d55014e0d58095080611fc23e805302ba056c01c812108f22b5c54586510ca618a456c4b118bc2109a56ccad9162232a464180b71bd12c4603d826b03fe2bd60ed8e370432084c149802104ad2b6663b8ce5209a33c2545c1ab080611fc23e805302ba056c01c84a1024211e45318a8b1d512b5e23c847f080611f4029815d02b600e425080950c4a06ac5318ea905163e048374a639e3e409438f41ab812a100c23f847d00a605740ad80390942048423c85ed210218cc31285370e4a06fc0d58f3518ee32a46418a6302e623ea555c5ed0b81298e65082af192d0256029849f14c60252545c28b1e6a41ba543c52d1e51298e32386410f2129062c18790947f038400e49db9296242c2b0894e812b02540bf805302b605744d2826704d60a2c201847f08fa00e44ebc12108fe11e403d906e934b0aa40f08f288897076c010821687eb394c15d82ff1d3105fe1158b70812b11fc23e805302ba128478f8f19204a1c8438f82c90bde196a01cc2971f1a0024009803b005e00e41318269054e3c7c78c8dfd0bb60b242f685ef0e8e0a242a98257042e17fc15d405388fa11fc2018053052e08ac04a905920ae1a64840832314b22dc204ac053040611ec23f840503360efc34e827504f6075c0e884b3014e02540bf83f50c6a0de405f802504be00721fac27b04ea0a5c115826b08f611e420186c916e20a9c1ab8f2908ae260c4d2825507ea01e41bd89d7089632cc65d8c9d089208d4554444b93b62754276905f0cb62bd45558b11167e18fc22582e5053a277a4edcc9f1c2232d24ebcc35185e418461849a5880617bc2a385d6930715341f443d780f20dee1fa8cc9196e112482f8cbc8457100c106c6450c86176a101c29708f611fc201826304ca004c15481e1013a37ec0da83230d3a0dfc25986351e5238fc320871e80a711fc23c822b1d02083402983d706460efc34e837f06f612cc10188dd8c6a0af21ebc053041a11e423f822b1d02099c1329077001a0aa40ed81df03c20a2c14a837b04a606642f782e1056e3ca434a86510b823a640da83c111ce2374060890e878341bc0ffc0df01c709cc1388d6a81bf36541368d7680a7083423c847f04563a0406f8053134a1a5452c84b31306420431a862706f23a643928ea904d217bc7678e1280a711e423f822b041a) (q (ReplayFast.packedGroup 6 0x3c00d82109fe7107c0504ff18566084a7f0c5fd0c1214f27c3cfdf07d13a367468f869fbf191c07282e29fbb191480a4fbb84ce2a7c7dd4fdb8d46057472f4fcb81b203f26a1c1291fbd06be30e8d4282ff06bc0bf4fb7881640327c6c1291fc116861fe85a0832b0bac0ca4cf78dbe33da7a4c4131e91009628780249efb00f47be4f0384f23c0a18ac27d06293dee2ab8d6a95b3008456c4ed3814a3b4a617c389185d3d86209904a935309d44d449838832260a689c6271a25194e2878652830710840c14e8982fa3d82084c12f0211137e2ad84de976b0d945da48dd85fa2372734c0dd1ce12fae3238e888547189473440079ef6001c5f583cf20363cf423f82a317993dee7b48bf89ee717ac2e042a385460a7c5ff817308ee042a4b9c97112861b8c4b94f65881e27d25ebc4171db10a867478bd680e31a8c2e14007854201c4151802d000d3d6618d8f51a072045a732ce650ba510a627e84289e8f00ac0224f3f88fe055c2584f2b82fa12140a78118862b0c541324f0d850e021a781c021049a076c29a82149def103c81a4ef38a0a069a777c1190806026a70ec1211c393bae20584249dd310342124edb8936101a755c40d09ce10926fec40d1bf93a761e88eda9d33048c7fa4e8182463fc273cc2850b85395e1fc84249c6b03b409d8ff293bf11e4285841d13bd38a601584109c3b03cc7f94e139e523cf2191c1150645384613582629bfb13d42124ded881e40326f4c40f16212d865b0826299170e3c33283111eca1aca0cacc8b032a3fda208c4111e8d379e06e80fc8ba317442034ddd8cc61a0a68bc61d0cc6168c3404cc5825604bc662413d827a345a6ebc6351d0935ae11187889a870d0c2d486809a7b18642b38d3785ea193a687c0e503311ade73c86b69a0b1d4c71d4cf78c2e15a43274239843e08e266ac58b1c4d322e30d82b0857318bc15c4c7d8e160c147074c35894e1462617c6d10d6b198435a43b78dce0eda614c79b0d6530762bc85d2981f1a0c3b7878497c71a742574bd385f618cc10282bc978318a45e04bc7816e03225e0c2ff0cb52ee617f862905712ed631a8e5297471a8c2e04b9d879e0f442254b958f7600725c9c6f31c1d2dce18286ff1c512dc60339047049d2dbe313853a96d70da41e44b65852e40ca5b1c16d01252d7601082b30492084256ec01f01522b725adc27b046d2d660af8280968717746f54b4180ca16340314b3d84d63afa594c48109ad0a060118280964309ec04542818502022a589c5dd203d0ade17e82b6834f03bc0d34b0f806a019a57ac6291d092bce0048f0c83ab00d41f240eb81d6138c0ea4af182aa3cba572c2fb056d2b8613d8add82b2020a56dc2751c6d2b6612181d904212b4e14189a895a314dc2988612956f02840db809c956b0a7c1c6875095670bf407f4aaf86d61aaa554c421007615341f24aa3863609924efc41313bd2a7e13c8f129513406c542cacd080d2a0e0168fb70121298e10a821303ba0ad43094a2b850e0222083c4750252041a275c14109d611bc7954a1584f6021a4fac5030849277e0168eef011e111c82a49db805238724d4c1db0636099a1ecc02b07b1269e29a85bc934b02943b2c1851d8117fe34d85bc8b5b00f47ed44d981b213622c8c5e5085910ae281842a8a9f3bdc144452f881e3d62250c1251e69127e01d841b07c5127620c8f728897037422c43f580123f721f9c40f07810f5e20583c18a0a10921c0c58d04a90dee194891c8683104c777428d82863cd212fc14304da01ea12dc4a30c5a1a9211bc15f011508ae31c82f7019e1d2a101c1d9080a0084019801c835f0d041a3833515f1025604a817f14220c9c50a417f812a0cac1988ad281b72dac559855d155d02565098ad1067a2b7203fc2af17bd014e06f8cac807300e45728adb064e2b8201cc03915ba0ccc5694039865a0cfc56840259652009434a825f007217bc2978b728073009434a849d1652014c2018039038a1be4387907b0ba61764794854d08960fc44a2403980a6009434e869502fe097c03f84a1093a2ca401c847b08fa11fc23c840303361b240e9809501560a5c1018ee904562e74050826b1e323ca42a7851d0a9a036c16483811c5e11741f88af107ae06bc1f98ab5046e096a0bfc47f08f20c8c4fa817f052e0dea04ac0f7009202fc04a425f804a1a7434a807f09421a6423e847f08f20a2410183c1134a0b8416782db20f606642f780250d320f3403f86950d3a128401c805308fa11fc144820304be074c1e081df134a094c115828d1626017405543c196ca098a146cbb918523ce45f1425f8d2a1a7423e847f0e1e409483d89a504cd096e31f8ab51506087c17680d5172a2a8a11bc21f046e0ed4146873d0ec906be5a18b410ace2a7a03fcf31004a1a74029847d08fe01fc78c82d91e0501fe01284a11d9e3cc434a8b290072014c23f847902fe0a4c14b829506f601fc32285cf0b8e3ca439185470a9a071475080dd07e20f0203fc47908fe014c012869502fe0a5c14a837b094241dc12d828b1d9e1a647988b2908f6100c0d78f290a420f342f785d30df2074c03f825f187231047e58c5c86f703640cc425f81d610145c980bf1dd600720d7c2e1059e03fa012c47b16ba11040128b5d093e014c0d781c5010a002423c8ab7080600e423f847d06f6) (ReplayFast.packedGroup 6 0x2bfc19e833f067628cc59a909315bd426e0408168a12f0a94193832d06560ca456a8a27162e424e040869902d1422e002801f1c1541ae2998fa2a0cb18cc3094a878a662a1a280c2fd0a014106284843ca02b20940f4883080d70adc0354ef5990e34ce74c8c9296db04ac6994b698d1e1a7c77a406d8bca01b259ec05916792ac62ee842681bf1a8c06f42a189fe0a8206dc0db16da2da42b08ab0a013402408e4f458bca365a083c16d1e8a041a075cf79016e3bec0b580eb01892f1e1568bc699b73da466d4f819f0212ba808c31b023d3cde79b8b609f9312042704fc58c0e10ea7adc39d0bb12a0e209841d15050c2e1858fca9eb3129421e4f479ed23612793ce0f0cb2189c2584411854a1042787c7091f613bc63198e849ddf16b422983e89da713f477d4ec98286365a75ec2a5054e0dd2758c14509313a5e2f1901e8b6314a42d84dcf8c82190c3914b3d9d3e3802587c17d029e0c6c772459787d62c3a071c5990b2e147429f40df88fe055c2574005800a038c59e8dcf052e037c8098d2e81c7001459e807904d6038c1388f3502560a5c5518d1c8167002c0594e038bc63ad26e9c4851e1d373e03c8004967b001459e80789a7711bc8204d358c5614fa5afc7990d6516760ae84b288230be41714135854e0aa413440df84d62a8c06f40c38042380a002c13501860014210859d014a061414b8ef1202a408c6228d3b1c5234d20c2ceef1da504d6002859d014a3af4002859d1d9200140c28b5f0b3a3ac405280c3082211d457081351b1910466e782971f86408c01384111b892e6623a8135826a41025afc0050b3a030c7648eb12106374a2cec0c3194913b65708d8c8893107c0c280a08857172c2e78592818700142158b5f1732029475e80a51da63a5c793840d09da030c23789ed092219f42ce8f5915c2348a061ceb10082030c07984688187108422384490186366a793ceb11da602946d78d2b09ee11d4248867d15c236425ccc041014a2e6400490111b7203cc2768469088e11246d0841b21212e660528ed31d6234bc6d984f708ea2e642494f0189ee04bc74a4eef8012002c0528179029a3bba77dc475025e124a5afc00516be10aa743c45909c12e6657081351b292d7e0528efb1d7a02940c1829908423a1c5cc8b971d1a0b347698eb118b63f0c009803b18ae0fbc14b8ae1202a09a462a8c5d08b63c6433e84490cd62d7a77dc0a51f8a3182763c6470c86136a75ec0091f853a5e052829720293a1e0528fc4849f093c700806a88570014215840b081a328c7438ca888570014656842b207a32a2215c42b206a329a215ce97195e178c2154e97830a1da2743c1851d0d1db61bf825d06f116be31982ba8a03375c15d862f09650f6601780a71f9207be01080f917c904a61138252800b3b1c1ec8e9718b236ac6a78ebd1ade14a40028da5025209bc27581410cfa369c2d785b107fa177424a85010eda1af46d641299b1a04a4076d05b1a4d00166d58d6f0a523bec6d38e811a4e416c6c6826f01da0abc09c800503dd3bee20f8e991a4e06247934ebd9a9e316475e8e351b493af66a78ebd18b1030e01d9090800b00140614ebd96b2422c6c64e9787b23b1c6188c9301623bec21080271d2d0f6676383d91d7a3b668248d529d7b424c1ec90971d7a35347148d529d7b41941e044679bfa36ba1ecd09308423c041ec803b1d7a0a5c7a681891a2a424422384c709aa3b646a884f71c4611d423384910bba178c32486750e36356275ec03b08424244223850521190f662108ebd1a9a102c1ec85431bd617742f18f5b1ab13af675e8f470782102c6d18769031241aa75ec5e31d793d1e71a80ed1e8e366a84cc5e107f5424e6259093212f00ec21090910a0a425a849d0931895425e2239084a12b04ec24c509387ae315a780cc611aae108407a85051e46368401d8f0121230f8c1f4854907ed423e1fb83e4a1173cb409c908aa11b03d4234508b80023be2751c02304ee3a8a7cec6c30ce5146e28d8f9d0a8942263bc878a9ddb108432186451dd93b1e7638b651949421e2788449210b03bc234508382d63de283fc7dd20ef233c838c463115141be19f8194a0d73a6469240b981720072834ce550c9d419e15282a9042d4196205840d1b393b1e5b28ec6a0c3092412182e29d8f3b1c651840b0782323a766cdfd19513b1e20d8ecd195a3b1c647505f9e8632aa763cf4319561784763418d831a3c2614d8f4c9ab7106c6ad412982523c227b6c1231ed93f5e0af827b1fad41760ef854a848b076c82e421b848a086a82ec31b04ea098282dc27b0636054c83b4f5980e63d6282ccbeb1d35415e01780211d3d346e0958137028a346a7f1c20f1fc53ebe0058faea0ab0a9415482189e1f06247878dfaa0970f3c1f887b49ab71914323803b07d131c60a281431ab5314627384fd18e1313e62884fd189d35a627384fd1ad1411e32283e89f430fb40334f5988ee0ffa6f1c47508de34ea5dec2ab054e0472150c4f50a0e378a003cfa5000e0a845de4acf82a205e456786ae97ff076c5b04be58492018a150cbe505422fc25e6c4891f410a861508bcd0d46057472f8bff081a2fe65fc8426979b2f341504bf98bba2e8a5f2c28d17c92f365e6814f02f23d625e6cbcd02662fe281cc14900f540ce0a48f34a02b107c0c2809e9feb)))) (q (q (ReplayFast.packedGroup 6 0x29e6f68db51c7634c46bc8cf3014e10845674d799bda36d47988caf1b5a38ec698840f1bda36d403c84251e6a138c0a18d7901be365a71dcded1b6a3cc48098cae9bdb37b47b78dba9bdb38ec6d684f71bda3bec69881851d73403c6794ded9ab2425c6d68ded09fe33cc77d8eb91a61425e6ac8e3518c53dbe71d8f71025e051c698905b1b2d38ee7b48cae9b7f32bc7478d589af336fc7b782711b2e26a46bc429b853637ea510c6e7065a0ec43b38d168d0f41cc73d46858ace07a451042b985f60ae22fac6850bea1a1a516c38d1c750cde0fe8bb8866b0cd41978349068e28ea19ac335143e0d345824335866e0cd45164af986920cdc57c509383960f0a845c32906860cec58241ff83fe3282224c03b20461124058505d8a5235d2278c6d709e1068617781a09ec70a4c82e4d6989fe35a267bc5311ec513261c784c898470bd467b442f81ca10ba112c135184501de2d6822480e701cc03b4a63a0ce298a837c4f7092541ae70a8d90a0af12e46c84f67805a1af420e8f670ba540f620e85d29d1b103c81e41838532060c746451f852e062428f50059f4a26ba296c52d20d53d8e0ee8f62813f108404f4fff84fe021c203800d0646099a7fec2850b7d3fce2e98e6515993f06138807a813f3f0c14b8013002a101c04f832304d13ece2059034885f131c2174f1384ea3c4a7b7c2731b7d3d7e1a982669d8b002c008806689e31b2c36a8b48834f13c40d34ebd82d64002749c4e51df534ee0b98f7895e3028c5784c858d323f02605c14d1fa930060a38d3a97db00140554bd9890a3ff25e7c287046d2f261458b18977b13fc77d4bbb887a23c25d3c087001a2d825cfc50d1ebd2d9e2408483083a1af42f68aab0b7e174c3499004969b0f3c1f687b4960f0a1c56fc69b155528be00f8f0c9457054c140451f805e3fca116c22d0a3e154a510c6e320dd06860d08386847b0ac480c823c82ff1844301843a812b02540bf8a2b143e0ca45104a2b86760cbc51749d193a228ac5a386db170528f66c683c11a9528ae36c86f11699274637686eb0da62d2a4dfccb1025e32124a0c6cb128126ce16e82cb01fd199604e83a50135132633283108983132426084069363008410a82fb20c2381c05c49af8d322aaa070c43501c202fa4bfc6270cb101f616982c7124601f429a8256927705647e949298dda065203ec2a9054a01f209ac929026901f671682851fa601f410c4929820224964708fa5174d248e15482a500460a1410840578506015a490c159145504d64918b9f000a24845dd80fb026a2d9a491c005179202462078029026a0242490c8fb00f124761538a9e80af0a9c15286a302ba0df2027c057009e007247ec4211d8923ee13588e091d713fc749900c91c709f447048df854e3c521d6c2a705523eca09ac28b0269040615482a7207d03ee00f8054811f0a2c134405585520aac1e78f6e809b23f45ec804d172e015471a8bfa809b01545ec8603058e184416a843f01fa03bc3ea89d3009a238a02ac0fb17b20b4416385090796302c077805501f62f6416382d501fa0a9c152808f17ce04041bc815715bd04062538ad515bd023e15382a5075a26bc4df89d10662129c4bf405581f62f6416382d5054a01540478b970a2e237c080851901ea02bc23c87cd1ffd023e02a8c0b05a20b1c1e580fb054a2474490805505a20b1c1e58bd9054a23ac58388fb05520a94155801f014600745df8049136223ec15482ab003e007420780270342023a490c0fb09c6248402683cf1dd62fb2490c05518160b4416383cb01f60a9448ec91d054a1ebc30182c70cb2145c28c892508f21b5c37689291d16248a02ac05511fb300420683c117b123ee152884e80ab23ec07d850917b2180c163861105aa0a9421d8b0d10a201345cb810101ea26ca026c04d00aa3a7a46fcbd9058e0b541528b97020203d446f48fb97b20b1c16a82a501fa03bc46f40fb81f623ae5d38e8f17b1238615482a704cd236e090832b84d601ea07dc8db17ce0b4416383c306562f6415382a501f62fec27f893112420c9c49d40fb86560b4416388db07862f9c5ec813911d60aa416a82a7054a0aac0aa88fb123624c449587b100fe068c0d2802311fa238400e818f005e03ea47dc32b05a20b1c46d83c317ce2f6409c88eb02aa0b541528a3d124224740d181a511f6237c0c7908b01f528f6197807f064e09dc48948eb854e0a9447588e9064e23b246dc32b17b20b1c16a8a3d02be2b547978bcf172e03ec09188da947b2f645fd84ff0656180c308844312a90cae5ec832b17f628f45de8e35172d350e143808a977b028c5df840f201a2fea571c0b71a8528f61958bfb1ed22e9a195c32b17b228f4056800501be2b7e74c8bce947b2f64282832b05a20b1c0af8ad5147a11e4257869d079609ec75e4a3d979e2f640918a3c95ab11fc5de4a3d98022f6416882d5179e064c0b789f886572f642828be705a20b1c1e182a7054a424c1958b09163a21dc198832f147a415c571432b854e0a941958aff10ce0cf419d8a3320ae2b7a195c2a5064e0cac1948ad5144e215482bc081051202b482b80b0a1272f9c16882c707862f6415382a52126302c1d68b09163a0cc41978a3d15c6020403c8ba6a1270a9c152909716122c74198832f066628f457190931691425e15382a5212e) (q (ReplayFast.packedGroup 6 0x105c1f8405980b211a40088363122d01665598a6b120e11a4208868700220d8c1b2806100b2020c6d98ca704e23a946b8490788d200441b28367040524161df80fc882329ac008836506ce12cc46e834f1e250856121821484c33b1c320864709722f54613841104c124060e280fc91e330b46558235192d080e10188f08d0f00441b383630b8516be097812b198d104620885af020a23cc37088f68b5f24dc370893088232404370890684c323d449a81051209004600884110b5e089c13082b68b5f398417e8fcd0b5d0c4e1c683128b5f0bf420882d7078607146eb895b05fa104416b83c30392375c0e28955137e0bf420882d7078a1b241e181b10022375c24785af151a2cb41c681050672198c73d875d0f2e0aec30a89f48b5f26fc24782fd08220b5c1e286c9078606c40088dd70c2e1a1c49785670b5e0ce406145af9bae0bf42d78b2a925f071449746b589760e5435a492f8d92123c30b8d370f0a1dbc49789f586723772343ca7115320e3408283390cc61a1c6ee49bf88220bf416b83c3038a06ec6eb88f08fd71fac00e454b937e152c53249bf937e282c2ac8a0c937f15842b38a60851b168c14685e88a0315a469b44118a02375c20883c9038a06ec47848f98dc21b3c537426183e607f41304411854a104416d8ea10e89239647988e5097623e2280c2fd13ea14020eec1dd0c2514060908411073626fc0088501022e257e00b82688a03048428082b71e2a1a5a101c20312b524260a38d8c91ff050c0614765867228f225cc7650972242425b88fe897312e425d895e88230bf420849bf85fa0e64208c9bf0821159617e856494d70bf44fa4a4f8dc229aa51ec6e11b2d27d60e480fc842b076410a49bf8bf60aea4aec40509591a5e34b895d028a2db24aec697137d1d964b3895d097a240224fc643073a10420c7c49f031d11a602e8b8c8783148c23483c08e8b0bf407e4697828604b43a245658576180405f454b94ce156c507449fa012045a23cc01b04d111a62b3856310390f0640f88cf0aca2302008c011056d08ce5608acb17162b0c5c44231891e2262101c48f12a9004617e839700220f0a0ffc66b1e821ab2008c1c503620e5c17e82bb0bf610442fe81ff04ba06ec10481fd204a076c1198203002208c408c84030bad08ce0e281b1072e07240dd8f1103b61c0c10180110462046420185da840703fc119854b0aa23e820ffc39705fa0aec2fe85fb204a18cc0ed82a503fe00644d880fe83ff06c40dd82fd05760e5c2fd84110bfa409408c820301fd03d633e8147149d030e6c68697018603d471d8d8a81eb03d41e08d4b0eca030c75c8c54818736341e08d4b147a11e465080c30a16127a061c3c11a9628f475b8ce5081e11e465080c31b2a40d46c78cf313ea365a061c3c11a9628f475b8ce5081e030c5888d9281870f046a58a3d08f2328407a80c307d636346c5900b206a01e46c7826b0a163cd42349013024207fc6918021049a3b540be8501039d030e6c683c11a9628f475b8ce508f2328407a840f01862fa481a8d8f0a1633cc4a385031b2d2fa623c80f51b69030e1e08d4b147a3adc6728479194203d45f48be7049a3b740618ec51c0e061c79a90131dee048469186af1b1d36d614481ff122928f66c68697a092364223cc3c11a963cc46c7847919ca3adc0c28db51b2111e66c6840f0782352c79890351b1d0f0623c83c11b1d11e623c8d8c88d703bc23544799dee3394002819b01ea11e46f68d8b1d1e0f3c760841b1ffe328223cc4ff08f21a5c650447989fe03d400f808502423a5207ac0f508f2328451e8d8c97af13fc34bc13f1d2903d607a8ca108f311e424f40f59b1a38ec6c58c5517ae11e46c7869701ea352a5ebcc5508f2363c6c683ef206a13dc77b840919ca029401d90911a96111c846469788f2363c0528ef719c911e66c6847919421a5c51ec0a90146352c1f98ce48d2f315423c8ca10782352c0528eb8878336345eb83c088f336345eb9049147a364479a842508f204ac2818d231b2e05f434b4bd7881610346c58bd71b213d4e0aa8fd0893f3da46c7446997d22f9c7b48d8f1e6a04840958d2308fe12bc642869f0d1e365c74e8eeb09e641aa07ac0f509f611a42238f53093e3392209c4131ecd3ae67d68ce49c773ed462a4ded98aa3c8c6a54dbf9cca40726ddc279153e076c2df85c10a6e14c479b866b1d3a184c24384069b6b3a4c69146558caa388431185ba9b5b007c05180869b47103c80083410972109215cc1fd05711ade35b83b49af3128c21e4d598c32158c3274cf388f21a647c040eb825e03aa657c4a706da1aaa631c61b1fee2f667f78784970f19c45b04b499ae236c411a8c5a95e32c5c1938b488c1b1834304848a958f0364562c4cd03252b0e2af8ac495832b045788ac30ab22b1a578c5670ac22e1a560c5690aba158c5604acf8af639b21efcbeb003a0f7c073845a851b1dfc3cf41a783d235d2083c2d705920942079c40f020d037e1cd83c4813f0294490809e818b05c40d340a7814e318c0628fad19e503160538c631bda36d45678d5901e636b400280c5195e3f3c14690491a62365c6dd850b01bd03160c280a5124234c46cb80b7025a0312567cdad014e318c7918e992092368c6988bd91b75029e0538dbf1ab236b46f68db50a0a3a646988af11d71) (ReplayFast.packedGroup 6 0x117c4de4175871a0a7c31e80cf058a1cbc0ba8105144a1184513472d871a0a7c31e872d019e1d44162874b0ef61cbc3ab854502ea17dc08283110666297c536845f14ad1cb61c6829f0c7a1cb406a8751058a1d2c3bd872f0eae15140ba85f7020a0c4419989888e5b279431889dc81a7088431e84df0ef62ad406780d301aa26d426f877b0e7207a4796903086631cb43b28a090662030a396ca03133a2a5c3968a928ecb283c06089a28e5b088c39643db87b629d4539846513150f6e1ed87650eee266406089fc8eef1ddc4ec89f88eef1ddc4fd8e5113fe28dc51e47778662365c3708465132a39444cd476594fe29ec53e89f11ca21d9454043db89be1ddc3a083db131a29fc2328a7a87b718840f482b106620f6a4cbc5c50d8e12d42e58b3313422a444cb8465151d26864dd8abd13422b224ddc9bb13d227bc53349e9945227a44c283311b2e140c6c64a299452119452d4a298e5a087c2328af693772bac58d8a291376087c3964b3393962ce42328b32972f19bc78f8eb3090a00647454b8f85f20d8c1e24b8d898a23ba5c5c57f07d92e262e9822f0bb12e16116855307a600725c1c5eb0ba5031609b80c496db149482e4a11866628425a5c42120f23a747f34b2d957e3f92566c27d0b8104ae1418070813b04ac04e8acd18812cae2878be2962b3214543c5f1150d2b36499812b1a4d24ce09581371a2a2b340148b15199e103c0a180c3156e04dc0958d15209224cc2138f650bba34c434e8b25877e2e7a58acbd11a5e01e413883d91a392a1e5438f8e959b2adc09b812b1a2a050c0618fdb209234aa55bc12b156d2b2e13e8ba287c3191c32283e0813b04ac693812b013a2ade0a28d288b3b2e0c5c286e31695027603c8137025634540a18121005209ac565827101863eb466784211dda0a5c13180130036078455b809d1bf634bc0da86a3080e0dfc2ce86351e512b2e68e8ebf1c6e2f246674ac3859a0b240cb4ac185920b340d6810d03252afe201852c95731a6c13e8aaa926f09dc0ed89371d452ace17c8301042d2aa614383fd0b812a8613c85c2953318c44394a8d8d121a4c74e43fd8d221a8474e4291828e19f424b83fd0b55077e0ef829104c529c613f8421052e098c132801300360284191840694df02944904475816e11d48214a6b85ae0b2412b4a659f4a2e8a530c38d1cf605d4397875a949f0e6c0cb4a4386ba170a51fce570921283614b844894170fdc55449f58d7a36424dfc433099e122a4b4cf370b812596331831292b70c04113825092af113c1f449558c5e0aea49bcf830431249600280ae87bf007c1ef45518cca064a01fc03f0aa20f92063c5f1018d245e13f8dac8b6319f42d84905972203f22c8c4fd0b2123ee348861291bf0e5c3888355078d0e1e379901c833f067c1c34745860a195a3a1c3050e2e25fa308c39d1599183e1d28f768ab7187c19f82b08a53070484d44b986c60ada17fc6291f550266086809903210af631482ff0579039e0738a3e80232e4400844b3957214ec3118720849f1dc43a1424786c2401a019c247006600c4127424780ca019c1238e008863129421d441b894610ea154c46f09ce125203fc2ab1d3500a6492802911be2f7a014c92511c2078c3078603020209ec6048be70a7e14a4014804d17e500a601481e30c0618441528f31088601fc58a402985520a9c5cb8bf3026a166c0028029177d023e47d808e87f700ec20d908e875b156c0d3409195422afc36886e30dd22e0a047c3ad0202089404883fb180900a6014808e87f717741fd8bf288531b8c6cb43ad875a024403c8bad176e2e846f48134812317742f585ef0852024411288df11c209ec0538bdf17ce19e42d84091875a024403c8bac812301e45d08091171d023e0478b24885317bc2f585dd086200140538bbf17e6103c0268f3108522fea218c5dd1e862fcc03c8deb1755098626a83a901ca1b1c305845c84070e440678728822f133c566405992c62594365896680232acc535805900220d941a7836705fa1d140e281b107720efc7208bd3041e080c1308051022d0986259863308820f442188fe2840710f415282fd00220d3c1b2874503620ee402c8e4103f6083c4828a6b038a0efc1b18add04c22f4c1b380a704062ff46538e0700ce12e452589170afe36c432688f4897304ac6948ee502362b3425c42618c8e2e74703801d17d63b940704117854a019c76280331c0e045c24f8260926b29145038569148524ce0958d2a925f0f442578442922f245c53686e514d1245e3758a4e920719cc74e40e381c60f32480c399079523be1ce86c691bb0e7437f83ca8247346c03a8c8902463252208c66d1c310166559801106c6016446e863508220bf4152821501fa0ee47e28e00842b008410a405985fa016407e40758276393a02cc07500220d941b381c904060162041c12f19050166008807500b210441b18365069e329c83a808280b30bf448080588d0f00140564075838a1d1202cca6b00220d8c48b801106ca0d9c101890500b21044343801106ca0d9c4a388ef12a201d40d889030b52255a481c4110d0e04dc6b1407586c60d941a78325120616a47a88075120d240e4b4893312061b8430b8663062641cc4fa4907998a350225cc4b91b5d2416314801105fa241432c42338c8a3f741198c2488d3))) (q (ReplayFast.packedGroup 6 0x1ddc14d86c90d361a6437c86f30ba2173c2e681ff080e121c0b38697148a02545118935032917460f180db0f9e174424381671e3e1a5c5228095032a288a3e7c0db03c607fc2eb84210156247c496894f122a0cbc0ca429b8cce00243b2866f11de0b5c16483a90536154c72280ab01b6247c496894f127224544a6832f12511dde004841907c61d9e2198f3c8ecb4074007864308223fea3a7c2ed1e9e152a2fbc6670c461bcc3534083956e020c6534567860239fa295c1e70b5218742b38d3d0f161e143b8876f0a5617dc0d7420385e2356472d82028e930e64397c1c51da11cb60ed827516b91b1e63885c9028e3252361c66b0d5918f66a884f71a9d17e642486e3108d17262e48137027632c22e4cc71192102e68348240806300c405c42b18c3e079415890190471093e158824f1be9152e37383b0876f169c1db87670be914866828782899f10b46c643a1810202b207fc4a91549013e1838b91009e03fa086c10d0742091a15cc36f05710f6e0dd8ed087170c041e14203870a0ec20c7c2f906c60f0a0bac221047d034e3ba84de806f0e7406982c5077a05d43818611099e063c25a836906d6397c24281cb0336080c30d8325171e00dc054838b07b614844c9899b091e15142d786e1133225fc4c84521820a151429089e3091e279a290c1050a8a035426a866313d602742a543db81820f6c04e8521020a15142a5cc8d09fa321a290c46114f10f6e53d8b17020a033c290438b873a1c0c0ba85cb0c22133c16281cb0c36034c1b4838b143a25e42308a1a87170e7438181750b8a184426782c50396186c06983690716296c4c2846114a50e2e101838b01a60da438181750c22133c1ce85c50c7a0b141de81cb031e0a7c30d836b064a088c2a583db1312260406a85c9073a1c0c30d80d306d22e3c4bd82eb0d8617e21edc3db14a2292c231897f14b90f6e230846507b629243138a54806f034c16283bd031e172c01b827b01551b0e17582e9130e162c4bb463d8c7a18fc52946218b5a0fa22fcce2b130d17263a4874f1459152e4fc89f708c225d201bc39d0c86023c2e480368a8b0274644414b813a052a290c66314c113560828a60806f00dc05043db88ca118432c8a5482eb034c1a88174858b034c13d82c487031f943f381e90fe50b160c785cb0e59063e069836906a21c0c1ce81b507960b34162818f149e00642698e8a858b172c0da839d0e060f2c166861b01a60dac1b48351058a1b1c26984cd09aa374c74584af07021fbc3e484610fe10e06091828700090cc631081e904790b162e583808407172c1628203036a0e7438183cb059a186c069836906a20cc41c0c66d0d86064c4af811c86631b1c26684d50662271c22f89c48663118c2328b2e858b034c1ce8703040606d41e58305171e0d44581861b139a0da4198420381a60da41a8839d0e062e3c10182c507020cc45814381858a0e7438180d306a22e3c1c0862715fa034c1b48351018228c21c0c703060a1962162c70301a60d441ce861b0406273432e89c084070e74381861b01a60dac1b48351064a2e3c2e585c507b6072c10189ad12fa273c4d589cb138e0bac370822313820e044cf854b0ac21512101c32505ee080c1c082c487b70e74381861b0a4217142e586c701a60dac1b48351064a2e3c1e582e506021cbc1018b8d0982118c43242038c72080c54a8a77143e2c145748b0115fe033c30b821f072215842a586e10bf2400c32742038c720a740608a3b146a27cc5198a0514320f6c2b086e104061e0c7fb472f8b8a26b43e7897d139e26ac4e5899f043e158426089c70a961b842a2c5f71fee42242a2472d91fa02b230dc1c51c1114860698351073a1c0c5c7852105d60bdc4d645218e0614840e586c30a2d152e232861b1395148606983510e0614842a58b230703017c2c68381050617ca2a5c5fd0c16119422089c28a43034c1b48351073a1c0c5c785210a9611942e289ca8a43197c069836b06d20d44192839d0e062e3c39685210c3711944cf89ad139e158430d86e1091e303c327472d81a60da41a8839d0e062e3c2a5caff146603044e3452188ca25f2198c0c11471034e38180d31ce60f240da8b9706610f6e110822314010cc633681758b96172476540d3873a1c0c5c78e631ce60f240e281b5172e072c5b98997073a1c0c5c78e631ce60f240e281b5172e172c36383c505ca072c5b980d302ea16d47288e59164e2bec16289c712fa1cbc4e742c588ca2c8a0bac175058a29dc4f980c1131d0b16110863d058a2cdc58189cd15de137c14e80cf06610b161628aff08ca26b2162c2210c7a0a7416280cf08ca2cc457684df06630e447c442c5844218f44e489ab0f9e137c1c88e8b0ef6133c3a880d5138905d64cf8a9b08ca2a72069c39d0e062e3c7318e73079207140da8b970b96171436384b5078a0b940e58b730c86023c1ed8331058a16d40698e9d1d16148420840d38d8e2e5c2e585b71cbe066c1ed8ee504d216d42db82210b8a12d400d8e8b04fe1a5c267854b01a61cb40ba42c58e060e745c78b731cc639cc1e481cb038a0f1417285cb0d8e12d40da8b9707b60b14198472f8dc20d2c6cb417582ea26e2162c221083a12d41ce8703078a0b940cd8b73171e190c0478ee31d523b2c75d84cf082217cc557855501a61cb40ba89b5136e) (q (ReplayFast.packedGroup 6 0x2702377c6ef123e22d2377c6f10dde233a4f3c9e711761b5c45b49e78dde1b7446b49e591a61b7445a49e3879e16241f6484987a20f3c42449dd86e6006c39d49d98c6614fa4eac6270875274e1e986250a7d1fe6053840507a21fe425886e30fee273e3138440939b233c46986cb11a1272e3168440925f1014313892e8f9f006c007862b0f9d264e00d899293930d9c70f49c7880227161cc8f5a9063168c41849c3907220dc36f88348483003c12049c18b9609a24dec7f90fee1b843f849bb899a19ba4dcc6970f491a3e45f85a911a10f061e0868e936f029c00d826304ce24042e58355060a26d64da89b711761b2c45c49b78daa1b8446c49b591aa235c36788b693670d3c13342c1879e0fba120c08b037e021a11dc241058208ea42bd01503ca079c42b49ad935a236436e88b8935b1ba436888ba9333266446a86ef117126ae1e985c10b760a0c4c049a38036003c29a8216934338fc133441b8c5a106a4cfc8d70da223524cec58b0b0a16ea4c9c35506d6099a3e5c4630f95207640e89931041207640e830110f9266e0e087c293331b8c37488b6932f1f7c37187d0932b006c76f49938dbe207a424c4c508a9158e46485631179157e2af8849119d264632186671d39156e173855a931f10042b383011202176a2b0c561112126361a78a9e93170f3c02f83f09313006c4c3c5cb04c520f644888930d9622522fcc5f9107925ee4bd8820930b0f4c00d800f205e2606312853c84230a8c10848498ac22072422c845108e1b7c424497d858e180c32b497992f2232a4bdc80f0dc6207a4bcc8c90dc621ea4bbc87111221b8c449492d925a234c46786d710f925d640e81e910b1257e49488d1119e1b8c43e495392a622dc45c86df1169254e4a988d10dd623524a9c6e50dc2233a496c92d0db61bb446b4935926a1b6c37388d8926b234c36888d0925b220c369887e925324a444086df10fd24a637686e711a9247e37688b6922b1f0c36f87c4921739b43df48fd86022402436c89110cb117c44347f38fa6119444847e787a20f3c3e1846508be1e8c22587b88fcb06241aec40506b9157e2ae855f103d1f3e31782168eef37548288dda8ecb003c0438b6b01091cee1b082668d8f0d4c04546b7909a0ccc43046af887a21ca347c8bf103215a44604329865220a4197884c86530ca419388248cd321fc3e8846310e9196e007808706d2021232ac00f1641174604e8f348b930f3c02085c88b9b0f3c2e4c3ef0f69132e1e783ec8967220442e832710d911d609684748937226444f83d1079e119422f87d50896225a20fc43d0f6d03c63f4886106722202022c41f1dcd00ae0158e0520023d8402380450722033c11080f10e7508260fb8209003911a61668e7488b7321c0978cb88813006c133435d803204641ae811e86430c6c13e903a85c30c8454f41ab8a6214dc29a81ab0b810aae15580bd15a1001e29a85cd000d01b6206806c840f179405341ff976642545d240078b66081c00382e10b72102438480db11c207fa09cc6c702721722204c007040e14d42dc85b311c207fc32a80da83ff07fc7a0422f97121d1c2e941ff8a6a08bc2048746800f0b842718007004614d433a846903fe116c7748dde83ff166c234813503fd11a617080230a6a19d42348cbd09c63ac2234c0070a6a3742170c007004614d41708469197a3da46e8446985c2001c01185350b3604d40ff867508b6330c6ef840d1e6a050c6e184250d3613cc6f2445b9ed233242738a3e881316cc79e907b08b507fe0ff85b3081240f222dc7771e7a19a456844398e161d12170c007041e14d42dc85b3087a0b8432a8c7d0d3610e46c68ae7161a0cec59d44398b6607fc003843d05c231f431585350cb60b9432a86c909661a6c21c8007004610f410785b915ce2c3459d89d30676030479a8cb088732d3c5ab8b3b09fe139c1c486b685c3001c10385b305c11026322800f083a101c81583dd89022b42179c48315a10b8621e8aa716a215a45a9400b92160f744a640078b7216cc10385d108d2001c06d86450a6218ac29a88e11e52003c203841d05c216cc10385d108d2001c06d86450016008429885350b7218ac4708f291e7a154c4d989d4800f003c80d80070c8a003c29885b90c560bcc20383e591c23ca2179c41908d2002c3b285d10d321a8c0ff8021004614d422d849a800f11a400587650ba207fc29a85b307ca174c20480210046078c24d800718be10e467e8c1905e510e621c802b148e011224dcc37199238a465b445b9e6a02ac764894712a61b544a743e58ba2002420c83e48873102481b43dd8ad2253a170c3dd205a116a005c4a7001e3b6c351800d001616e417084cb0d5e3cda170c6a3001a16e479b84a3094e126c3b285d10016046417081b712890b862dc849b094e38dc08e839f0232128c170819701ca10e2170c4a709361a3c2dc8ad5023a04645688e37073e0b840cb47658d1e14c42dc862b0b6623845a545d18a6a173601083f688d31a6429a85b30ca907fe2dc88e103fe008400785310a6a16e431585b308d2173420185d10cde3eea2e8c6430d3636ea2e6cf3d07e111a6321841108d2101a0ffc5b911c217343338643041e081c29885350b7218ac2d981ff15a1173629885b90c561b1435e88e10ec90a6e21e843883ff0084011800f03c6) (ReplayFast.packedGroup 6 0x25e41c882230e9a1de48148a9910f1070e05080a710fe1b8443b81c31eb221ca0e1c30f0142029c43f86e1036224a40dcc379099d06c6050857d10e503c61e884a50709034e06980a101e2033443940d381e2034c0e180cd03923ec40a5c8510fd9034e07880cf080a0f4420083cf01a60b64168839d07360e5c31f83b9117621bc40384dd0c52117442f88af0666415a069c0f1060a0f140a580d301e20d44067801b04d219741d040d381e2098406784050036099c0d9835301a6084425787fb117620ec42f88c5091e07ac6b8414b81e20c141e28405003606c41338353095e006c4d985c10482029c067814b01e200641be82110cde274c4978f2b11321b9441a87f5117e08c42d48906836303c418283c506d224bc05388990dca22720a5c8d30dca22ea078c0a703621b8406780a10372220c43b80f10cde131443a8463038e1f42078c0a703621b8405081b910ee03c40db87b281e302840dc80a703621b8443b819b01e207043d940f18032101408f80a10ffe218433187e901e20c4c082875b0e56052c24686ae8373029c0d886e1019e101400d800f002a006425e8121037226d44a98b95073a00dc0da861b105e200c08c87d9069a110c433829f071a25943ab822b0b8a172c4598223108106e605386e1097a048436f8405003206e40e581c902321f043d387c70f460ce422187b08673029c36f87c1053e198c19c838d06261d5c11585c50b961efc11187ac897b12f40e181cb0f4912f600d800f002a00643f881bf1729110e0698f1e83670e5c17c84428363033c050801b10fe235c1ce81b105f22e3c4d983c48363028443f885b09aa06c43ef80c10fee06fc3e141b1814e254c45b80a110fe033c46b839d080a003c00c8303038a06c40dd83c5100a04643fb84af010a123c069886b020a1512069c01b06a2261a067c0a1014e1ac40d989b501a61b2c43f80cf097a13560e587c2897b029c36584d5072e216c1e483cb06a60c0c25e87f689ab029c365885b0cc218ec202801b003221ac1c783c908120da43fb811d09aa207c180890104d11356199829d079e0ba43718847043e13541e5839b100a0c4c08287571a2a1d2c0ce80d50fbe227c73488aa8dc7240426ac303097b03043ef40cf8366028405380d30d9621fc35889b500360be4067890104d20b9e17c8397069e0f1a067c2f9014e1b2c0cd81b90392070c40287df0fee033c173886b072e110e1a783c485cf19841e883cf0672135425a84bd08aa22aa069c8a10d62029c0d982e7139a023c050888101a618d431f89b505f2110c1e5463f880a0b6c1cb89028afb0f443c9444383961f12069c1b3014e1ac417389cd01a6110c2c6883c8887029c0d986b10885034e0d980a70d62034c221c4cb1079034e41081b311aa217417580a70d620b9c4e683cf0886230c0f4883d0aea232c1f7804101a640c2221c1b3014e1ac417389cd0afe20f21d6c2d70596072c1e542e78da61b3446a41b3814e06cc06688a10d9a22720d9c1b3051f197411cc0cd110906ce05080a711021b3443e81ad93c621c2050c0a701421ac4368899f126a278c44940a18756029c05088d90366257c46a828f118608e42ac81ac8473028446c80a703660eac46a82f1051e230c4bb895f07a20f3c2e582e70bf21dec39c83ed114216343c9897b10ba07a411c42e792be172c2e285f91ad625e2147c0a7075606cc4bb81b3014e0eac4af83cf171506ce05081b31126160c26541b38142230c44984cb1c4a15542bc88211f62232c176822110ba07a479940d381a61cc2066c3d1139d0286053828f014226b42e588b481430a3c06680a103660b9c4f183a18b962252173c0a70dce2272147c0cd01420a3c0d988850802132c4f185790bad0a3e05386e9135a22d466a83a105ce22c4130c261051d0e8605388b50b122222173c523102e006c0078e470b8a085c42a83ad116506ce1e8862703661fe421d428f854615f44c242618b6a27920d9c3d1094a27520cbc3d3079e223473788108143029c37183ab002a10043fb895f1332267c0cb85cb014206cc41b899b07421f0a0d9c01b1c2106b62e28978832f029c4cf89990756257c37183cf035a26ec13085c50b9621ac455897916f617e46f7829f0cc60cb411182e7014e0eac4af8999133e13341d485c512f2088c0d980d90206065c73d808d0eb21cf414742e78fbe0bbc068874b0eae38f20d9c3a903662b1a066c0cd1f62029c37182e7113e0ebe1e883858c6a110a173c121080a0f444f840cd868a048405386e3075610141e983d1079e27ec25784b111a2257c4cf885b13e60a7417380c1132e39a445584410c7e18c42e588c10bf20e141d7897b1cde0c1c4bc8223019a1ca43a8873f0ef6156c2938788819b033406a80fd036620121d7c3850c7e0b9c14e81e9043e156c39f87410e521d8406680d5075e20140cd83a9158927ee05386e713f610f444e89e3110927ee371843d113d214642880c10fa927e64e088830db221f24fbc2c71e4d234620283d1139e12c245ac8b511a21bc445c48b58dce1ba445a49e793ce3c7213dc27b1e3d27ce2028019023a26ec08c499f933e1b8c36b88d893e31e4c25841c7838e1eca4f7c6430cce023c74e49eb8c5a27a61e8843a93cb0f4c312857d0a7127064f286f10db622ea108c01b001e084410c491f8036))))) (q (q (q (ReplayFast.packedGroup 6 0x94c2aa895b0f8a00dc36483ad001e005403a85bb0b8226742c387c300ca12e43d78085064a0d4463186630f6102161cc800f002a0194208840500320f0c1ed825d023a32144dc4075844e0c04129895b0732003c00a8075010a196c20881210786019425e858f0fcd01d62aa80370d9201d4144832506c60d443d787b10c3e198c3408c630f1e1f0c3a986ff09921f1a03ac2250aaa00dc1e9801b07a210043d5826700a60c741a787af00ea1f0c83c838480eb00dc36483491fee36543c283bf1aae0d4c18d876f0f4a17d409f8074835f1f1401b86c9075a0f4c1e781e3035e0b1410082050f821f0c3d587af069206542aa855d121506be3e2803705860eb42dd82250812146c0d780d50b9e1c72290c6410c861c720d7c1e3006e1b241e983d10f821e8c3d987bd0f7e0bbc30e8df50ee61d543b887270f0a1e542ad8d590f5e1f0c31481fd0c82184c3d5865f035d146e16187c5044e0eb41e983cf0a42146c2a94521806e006c0078015080200642e986ff0e0a0e42204c4090a3709342e6440988121ed228bc7b3006e1b2412e83a08423084445444dd8f7a168c3e044d591821f6c23188a68997132c4638559117d132e2b185570aba23021e3c1230f490b0e1d6840105861762162c58505890b0e3e2803705861c1437f83c6898f11d469342c38f8a0eb420087b3098e00dc36483d308020f3c3e1861705e2175c11485530aaa15cc327877d0585131e06a85d685bb0b3416e8256898b1f5444b84611131123e38a870308b3039421cc4590872229423288aa88b31f643ef845f0fad039620283d108020f3c22a845901ca137222ec3d1079e039422e447987a20f3c22a42f785ee0bbc43f44438c3e185c42d443988c6118445b43ad875a2d32208c00f010a196c1ed4409879e01841f843c78036003c00a801907210eb62c687b48623198c1c1832d06210e863e187b105e2193c1c1832d0a410e463f38b948143028401b8880819f00dc06788d8858b0f4c16286250402170429c435786ae20e4418883486af1a3c2d385a511850b0e2aa87c1006e1b243de85a30bd108ee20085d6843f308c2b487830f36087c2e4835c843f00dc36482c3043e40843e341e78aaa1ea400780150082019c2c185790f7a1efc30e85a30476079c0f487ab0f5e0d5c0f18bb886af0d8c1ab87b30f620bb41c18a2084771ccc11d421f843e08843d685cf0f7d0e361e986150c3a185c29f88c086bb0bd41ae43858ca2184a19cc33f065a212a189c2ed06261d8c181833910d60d7611f8e5518450c0e176830286730bb416182210a960cb443443138f0e1cd4611823f04422322181c383065a152a146c555006e1b242b7888b051a1aca173c383065a0ec2172c80b067e203a162c3d31301062616a818885630e7431f429d89c627e2127c15d165502660d4809884671904119423d8c861042118c34315f108ae38c83ac84471b3c35a41e581ae15920e1c711195d06c63118438807f106401f40378cea00da0cec2a5136101460288b3c83130b347774105827623aa06ac3d3079e2b3a069c7c5006f041405381b1006e254c06a80d3136e0f22082c0d5014e06c401b89b512a6034c202801916d60b141e489bd095e1d941a8811d024500de0e180d501a604141818037079e0fbc02e80cf1cfe1f1a082c0d501a6033c0ce87e307920414173835310be03043fd4105819e034c06a8189033a1f8c20483c902d62dac1a8835d0ff60414437419d831205ac0e180d501a60f240ce8b6b058a0d441ae87a30f6204143d2419d9312070a0c4c1c301aa034c0ce818913e60f242e5835308f106260ce81b101aa034c06788d70fc6201c1cd83cb0312079456141898312145a0cec1b101aa034c067819d11ae1f8c403839b08d2064c0f2c4c708c622ba0cec1c301aa110c48f4105833a041468a41c3806e0f3c1f780a703ca1b7c0e187dd006e01743e041c383ca029c06781b10386212436f90708423118c3ee41e581aa029c06781b103860e7406981e5108a0f2c165830104460f4c1e785550abe154c46441e58362233c06a80a7019e070c1ce864301a60f241e582c703ca010448a80b1015e2aa400241e58362035405380cf03860e7406983cb05f2216c30f85cf11920284180881d04420c0c3ef855f05ca0f24192823d03ca084201bc1b1006e2242111c1b101aa029c06781c3073a034c1e582f910b60c0c3ef80a10602207417283c9064a0ac4108c9c316d607ae06087f6806f029c01b86df111d070e46b86df11a500de0d880d501a6029c01b8567107900de0d880d501a6070c40885c51122223417a85610f6a00dc73f83c90b9620ac17c8325107e0ac442741c3836220f405341b181aa034c06783050362278c73f88948363035418280d30362271c1e341b181aa0c1406980cf064a06c42658e250af2160c7d886590c2a23740e141c790ae206440581eb1011070e4698823119a231442f85a305d207a412741b1819e225406a830501a623720d6c21f0442210a06ac0d5014206c4426861f035a21f443884cb1c4a160c2aa8579101e21e443d81e90442168c28d40d5814e0284069887f0dc221dc28b80a1014e21fc370887703622134175829d019e220c26284cd10ea1ffc06a88610666070a06ac0d5014221fc31c80a712be033c44183d307a238fc2e585c50bf2) (q (ReplayFast.packedGroup 6 0x1bb4369889310e2225431581cb073a264416383ca81c703c444788110c921b240e188710e221c1444988950c2e308c33087830f0a1e6c3b78393107e0e640298893039603c444782810d02166c2d386871056065c13b80e28503224c02981cb01e2006c007801500320c94397909300d20be405780b1109e00141a585c101021faa0e1c81101e2070c4498239851222120e1c3ab0c92223c1e983d10cea308c38e878d1c960c0c4318e3f032f18c444240f181e220440cb83a71122070c38c870d0e0221c444988950cc208e42c0838d0501070e0788811074e224404780a7006e224c0e188710dae22544c8862d11090e9e3898cd4871b00dc364861707a60f443ce876f110a18c421d8e31091a166c33f42818712198401b86c90d6508e61c4866105e200dc364888b16be0e9a0e1c70d07a60f3c73780530396263a078c23911220bd400d800f002a006407881c3112600dc38c870110e2225414087eb110a0b9e1e8863108610a061c48661006e1b2430b83d3068a0ec43b187610f0e1dbc32786810aaa22142cd8e308387014c047870d0c5616cc20480a71322225436b88710396070c3438281079103c611c8891111622140788289112503c617a801b001e005400c80370d921c643808d3d10e222543c686850712392c42783b101e20d143f540538f6e0b9c02942538fee0cf442d41e78aaa0f4c1e786030c56094c0f340d38c4626441638b92810b0a94317861280a7034c3d9841f00a6021425487b6810b107c02984050f4a12b4316838d014e1a7434584c90f5e0cf4014808489970cec41344c980a6107c34586950d3a0f4c1e882a50c2612f616789548977199c3118f8a897303944f584c489671e0420dcc290ebd1046361826688130f4c2d9853e87b71bbc43b887f0dd621f21e3c3731cb90e361c687ba853b0a744e08876876f0dcc39d43ad8c5a188c24d43a78c32156432743a18c82190c4f3439197a2300c7498bfc871b034c3d980530de21b743e089ef0f8d021600d8019001e00545ca8053080a0f4c1e884011322184c3e38ead010a36421c2c6970fd9034e1c280530f6e18b4007801b002a00644f484a3172a034c1c682c91329034e00d8019001e00540698052871b0e1402987b70c5a029c1e282c7060a26443e186d50f8d0e164c9805286730b3c16d83c28637188c4c842e780a60a261e8841a83d318b44c841e787a60f4414483c10c8a01943158e42810b07a404240d38e221c2c1c8405380a6003c00a85cd00c6019c0f380d30b122dbc3db40d381a61f0a10fc3cf0be20fb2069c0d300a6173400d8019001e00545ca8063173a117c3dc40d380a6003c00a85cd01a6019c0f383cf0e322e2c1f685550aea014c3d487c50c2e034c36485cd00820bd469b878b0f1a1cdc725823f044206b443d88bd05ce14ac434825d106507a625a84b708ba1ee20f3c21f03d22f0402987c50f82079c2e642e59142168c44e4075841601d2161c1c91c1107a60f4821f80a61ea43e287c1043e1f0a15bc2e510410a262af881b118e15a44644251867212ca0f4c05303d20944312800f002a019c03185830a7509460f4904b0b061ed20f4c0530036003c10b85bb03d209446bb41e980a61ea43d781e90f79094626e87c4810b12ec3d34065801e00542008019079e2e245c285d280a70eb43e2805300ca021412842539cda132a128c0530f8a0eb415b408584021372032c0530b361f1401b82c3044e0eb4007806512b60944184838d0e3a173c0428385010d02161d687c504a6014c2cd808480cb094c029859b0f8a0eb4032808585120ada032c0530b361f1416183ad001e0054043825d07420b141e68587071a1554032808507321042129c0530b361f141d683d304a6180c29f84dc84a70c6c161895b0cb61f1401b83bf044e0c04129839900a6166c1d6840507a6003c00a840100320e8429f85730b0e18c42fd8b710ba61c14255901102c60f1a1d0c7c5075a1374029431b80a61f141d6831b058a137218dc3a10f8a00dc1d682c30e3a173c029859b071a0c6a1d0c2c3075a1f14029825d056f1f042d387aa80eb0f4c4ec4053875a014c2dd85c1056e01d417d81ec80eb0b0c1d680530b8209743e283ad00a616ec162844300ea0b0c01b871d0b9e0c6a15bc3ad159a014a0d7c3d307a20a94832405380a6003c50a805300ea06bc17d82c3056e1db21c2c25d06371f043e187bf0aba021215bc121056d0c462668ac0856f3cd465641af80a60c9411283ad0f8a00dc03a8521035e1b24161822705160f4c00d800f07a20f3c12982b7010e1f043d987ab04ce0c7418d8da1195a36ac6978613000a102c3288cf10f862d8c09982f1076d0ade029832500ea06bc3e280370d920b0c1d6825d0f821ecc3d8866306221d743cb8d170d021ef4162838c80a706bc161822700a60adc12940539b2a01d40d787c50586003c17d833904ba021c029836390520cfc41242b79b2a089403a81af0f8a0b0c1c2825d06c60adc5dc833986721ada15bc2c3044e06bc12883ad0f8a00dc03a85210e3a0e9c17186bd00320f4400a83cf08aa03a403082b7067221c2042c0370d9202121b1c2c3044e06bc1c282510aaa08941d687c5006e01d4290800f002a0e945b8858f06c50e16007808700a61eaa1b1c38d0a2d02161d087b280eb0b0c11381af0602) (ReplayFast.packedGroup 6 0x119444c425b8406199c202825b0c4617dc4c886a506e627da12dc0a7040603043218667010a019402982e900ba017c177836b06e60f6c16a825b10a10bbe3218667010a014c00d800f0d4e1aac316862b0b26153c2e7808104d225744f98f1e85d727cc790420380ca014c1e7820300be0fba16ac7f50fee1bb43f4420380ca0f3c10181e905aa0b1c73882c5172605fc251843885d30b0403242c580a60ac61e7828c8407019402983cf04060a3602e83ee840703041e9801b07a2080c29985b913410a064ba88be8407190c33380850406071c2db83d308020a040148f9a8503190c3338085038e09dc2db864300a6101400c8373010214a40b38169035206fc25d811f07b60a9c54680a68407190c33380850182268c2cd867507a610041018a8d1e4a029c6b78d71047313f451f42239e8e3272101c13517c1030600d80c10dea172c13181e78b6e17ca060c6430cce02140328053079e0fc402e898b03ce00a40f48e9d0f9e03041e08d750472080c11142398182190c33380851d3a1f3c0f383c11aea071c0f486930d3e0ff4053823904ef21441c0423980a602042948169037e0f6a111c1c704d6014c428807907020204666420396da226a0f3c6230de625f44c841e3803626820e2c05303872a34343410383862204081884c8387070c42e833b1071070e1a18362836f2204426834b0fd1069668c8d8c82a7054c6a141a386a21b1a0d0c2db05a22a320cfc2d10561065e20283d108020f3c743419387b61c8c053412985d20cc2042c3d307a20212081c2ad06920d8a078c5cf04c5039630b82f117b2193a071c1c1186903560408686818318ac4c840658182222403280d5020621c409488950dba0e2407880a7064a1c1c44980e506860cfc3d0882b109e392c19b80e310220bb41da4129811e1bec18d80a0820722443f98889079e2214734886481e31b740538707112603943d08e4b110a03c41d9819b03460694400830b0fa503c617682ef10221f4c2c58b6e81cb30bc11184b5096e200422e888681ab0304444806510e2223c37880a701aa1c843918623112a0e246e783d307a200a434686130cbe19ac34588630966213c57a84b881c7069457a87d281ab0354014806501822224438888f0de2029c3928dcf07a60f4435c86130c4e221206ac02900ca21c40608889111e1bc405386f311220bc400d800f002a00644c8862b0c5e079c445884f1fee1e143c687411c9637cc41580d510c6097441f82031bee0cf4400810d0fd503567fb878d1c961e02032c0c11112019407180e5111e00a406a40e5811e0eb44c840e380ca0304444889501c61c3c05386d518fa2242071c89500ca03044448053111e1b64053870b1122039407182d10e5e11943e940e580a6003c1b6836b0d360efc045868681c7019444a80c11112038c44786d9014e1c2c1e983d10802039483c868c81cb014c3a487f281c710042ec40d58df2264405386230dd62242032c0d5112600dc03283d1079e1af422a40d5912600dc03286ff01820352032c893006e030444480e500ca21b4200906280cb225444480e5110e12dc202840109ae224c01b805301aa1c5444780650ade222c2dd85a31bb2118428287d3038a359a06ac86d1111030607880e301aa2244060810305d6213c2be88848207224444788950da6029c0e180530036003c00a8019020621c40e587110602224c30b86610c9e1e0c3c287530f361dbc1c9883f07320f0c19286830d02169c415835106d2218c3f5838f025e39ea081c891111e225436980a7075608e438e40c181e2223c07180d51122070c00d800f002a00640cb86c90dee1c1444988710c2e0bc432787830f1a1d4c725819f02520b3416482fb060e213c3e9833f0342030440087eb099a0c440c988630206198c1c18e7a833f014c00d800f002a00640e081b70fd620041a2819e83870f4c1e785550aba39b444641a7844e175a094c0d5112203c444780e3032e1c1443882f10dee224c30b86c9110a04a42aa864f0f161dfc0e1888b0b46069a0e1c0d5112203c444780e3032e1bdc44986170e0a21c417886c90aaa193c3c2876f0f061d4c27183d307a218c471f88630cc60cb46ee83831df639ea094c8930c2e223c1e983cf1cda22342ae864f0f061e2c3ba87710252222c3188e310a7a08042e04129879e0f4c736888d0b463dec6fa883f03c604a20d3c88f0aaa17a20cbc053014e1bb443881cb0602392206ac0d5112a1bf401b80d311250356071830901aa224c3848e0e81ab03c407180d5111e22342718675006e1b3433082c50e2e222c43885a30c3a155c1c490210f3a1e7c3b7877f0d0219fc2f383451d29038e07880e31122065c44980370dfa01940718891032e224c01b871710e21bf444a83890cc22044078888f05da1b240d3841b0a95069e078888f1022065c44980e3112200dc38b88710dfa225433083890ca2069c427832506862ee4415820b051a16520d3c0370d920f4430f833f0e9e123421d8884832f038c44880f1111e014c00d8709014e034c44a86db10e2072c182890111be09a2071c81101e2223c029801b001e19242b480e30b32222c0cb88930386029c37686d310e222540e5839d1392213c10b81a683871bdc0324197911603c444785690dbe308c2d1878b0efe17a2071c0e301e2223c02980a7006e))) (q (ReplayFast.packedGroup 6 0x13602e80cf009a101406684af0879033602e804d02c218c42dd80cf020e047c01b80cd0e360e7400d817f00a606fc7af8053079e1cbc0718e71087105fe02981bf001e0da4040838b0a9d0586026812987a21102066c0cd0099047e026805d0802047c46a8305051e01944bf8d130dfe174a08fc05d019e22e41e883cf025222b4225811e8253033c02e845f1171047e23287e0820f10145da84af075d034e3e58814819f01342be805d009a1d0c03283cf00a60fb41f7804100be047c16280cf006e110c364870501a6217c42c87cd1016216c330850108c61e0c429879b085e1acc1ca87fc81a70174026874300ca0f3c02983ed07de010402f811f019e034c1628129020e1f7a094c0370d920f3c02983ed0aaa0fbc02f82c507a23fdc0ca87850ede110421e8631091a142423c84d50502168c2fa40d380ba01343a18065079e014c1f683ef0082017c08f80cf058a072c192834b0692038c73880d300a601743fb883705ce02042dd868681a710f425280d30f91033e1e782c50e860f4446a87e108c622b442484552082033a08fc55500a6072c38c822b0aea15fc23483c9006e033c46588c3093e0c94410822102522172083c3d1088210f431a84a503d6216a026c05d009a0e74083811f0e0a0b0c4248037029722b446a84630fc1047e083849a823b1f742d187da820f013402e86ff006e2282078c05d114101361e7806507da0134029805d039603c40838687023e047404087ec823b033c38c811c823f0134032805301e2072c16287d501de355a08ec8a1113a169c4164107880a017409084b101e2013402981cb001e1a1c0458513020e063c16c839b032d041e03282c510a103c6026805300ba033c03282c50e32072c2dd85c10a66067c0c7814b00ba14cc0cf8053080a0f441b48081023e0ce40b08fed1cd5013603280530562017420284ab009a126a071c2cd1dfd013602e80cf079e0b04071804d0ca20fb2026c05d019e0b0438a805300be03c400783050c82101400d819f0786041c08e8687042e05fc3398e9d044a01341ab8be106d209da0bfc00f0345041e4d585830b75038e0678053080a006405480e281e3190420282a50c523a74339834f05fd038e1df81bf036a04641c240c18b06019205cc01b001e085c2a781c703d23262042c05f04ad017633a84050036003c2008065018202140d0805d014e279c14e83a11cce162413081c3011e391c0f38217038e07a42f98b6907fa35ec11c8d8c80bb0214060806500a60b0402e80b90d3212e205cc0650182021407881a10326014c160805f020e003c311811d20ce038c34580b8823b0f4c2c18538820f021406081a101e2064c0e1806500a60b0402f811d020e006c5dc826704b605fa0e1c2a70cd6038a08ec9dd020d03c6083801b076e019408380530036087c08e80f1038602040a68f36823b0194042805300ba1c1c08e41a1820e0db402981bf07920ce40e281a1023e2a320e2c053020e06fc1b683c90e1602140608065124a014c02e845883872494029411f858e0f0a083c08507a2041c4e5895c823b030422c410780ca014c1e7828d010a030425c40f197da014a069c4630fdd02e602e84b8810b041c05c8f0f01a60dbc31782bf1d9e101400c810701723c3c069836f0c5e0a2415d82cf010a19ac08e80f10d160e12083c0f101723c3c06982a500a607040408107059e0712083c05301723c3c0698081094e0dbc0e080f10e1a0ae415283cf03da0f040e182331fba2f6c6108fb7183503c605c8f0f01a60dbc4aa80a701723c3c14480c105f203c2069c065018202e406981070032003c1448e61011618bc202892d014e047c15d82cf010a19ac345811d0709047e05c801901a601940078e610182041c49680a701160a942718675080a0f4c1e8835b0d3a1a3408e811f0a1a0e4208fc1231e6a07fa083c2891cc21c344f180f1014d03fe029858d1315034e06980b90c5e129c1b8801b08220a9425e8a8c817301941e783ef01fe129c02981c100ca0b14202840100320f3c020805f07da27ac28c85130aaa1b2438687110e12041c0b285291fea080c08f8eaf054e19ac5468e9d04b618540e387d5113e204c17b80b884070194029805f01fe129c0e083cf07da146438681070a523fd4388812109c619d41e9816b021a07a46c6804d040618ac29f8499181a2a32101c1e91fea071c7798d46820f0f4c1e883730d363fd412d8fdd038e1a340268be081ff01941628d79029503c6451889f0dae21ca071c6410c463a72069c0e300a50306078800f01fe190c33380850036030403280d30b0e0864029805f040600140618bed015e041c045814d0482091c0f4c32910c2132c42540f180ca034c029805f01fe080c029800f000a2fb405781590115034e06980ff0c86199c04282031fea096c0f480c1003603c42c9425b87a634d20f4c98901ff080c06086430cce02140328405003603fc047858d0dea15fc2e581e902fe096c16a86ab05d612b216ac6430cce02140bf865484b7003c3218667010a247c1af854e82ff014c00783730102153a07fc2d5040605fc33380ff04b61bcc37b849a85ab05fc12d86f30dee0b54316849a84a7094c43f42d58dee080c333840507a21ab422084ac82ff096c37986f70c86019402983d307a20f3c346869d07de01740bf87d5113e) (q (ReplayFast.packedGroup 6 0x87e054801f043e08945b28220844b382c7468de084434124684421f81523bec23a80eb09ce3a441df8d90842f10f420583d507de085c0948221014a251210bc21f081608941108e8d042d089604f8004844340d461e421f9f66311a10bcc6f18da085c77d8b0718a108766d1812918b9085e6c884751891084613f8e0d12d108262f08db284070f540f440e5883a03920ffc005187107c66d18dae83db02a4570415788fe055a038c27d00e1055e0ab832081970abc06540cf8bd6033c210907883d7141c27a8d8883d30f5c068c0d11a99067e20e819e801f003c1044031801e00c2022c00f0089013e007804e83cf003c7ba41e3801e183a008c00f0021039e00780e68397003c48241c7801e0f7a0e2c00f1fc9070e00784c0833b003c0ce41b9801e14b2028c00f00a106de0078fe2835f003c7d141ad801e2a220d1c00f1d3d0686007902a833f003c7734197801e38520cac00f0889064e0078df8831f003c20340f1801e07c200ec00f00390356007827d157210847f28297062a0994131831d03c208b430985db090201d2017c00f005e10847f282971e360c8c134822d0bae176c2f683a909a601d2068c0d101aa03c40bf8f391896351479a89a9126505fe82680c2823f35a46b240d59aae03c408f80d502eb1a8c0b0cfa51bd617742e0411f82c203c46ab800f01863e7c66b8f350262047c68a40f181e2323a0b0c0f1191e35140afc25f018501ae572806a82a3003c80d414b9c7205d2078c0f119ae35340948da31aa504a62058ab11505047e70a8e8d1aa5047627e900e821f05cc8004107970e099a081c00f1f263f940878f2e81e3040c0788004820703440518c4a81ff10dc56840f1852e38347fc40cf801e3f942f584212036033c55f85470b763e3c6df8b8281cb1af411740e384d626bc05340db991e03567b48d5081a73aac6a940d19f6a3532067c00f08422cb47cd40cd8c02122a060c2290ae61d1a05cc00519d9028636886d712dd02661a5834712310206007901b0cdd01ee76180ac80eb003c5424065955a1d1c06d405d9ed230aa029c053024a39f2029ce831a29013604e807a806f36ac79c8d6e803736dc11a8d7280330efc392401584de030a007c00f00a60ba402f8064801f019402982b1006e017400780a100ea1c8400c804d0036194400a85bb0a420f441e782251d3a1aec22a8081098901d602e80370142006c37e8401009a003c60e80648033020403a80188103013402e80370142006c328812880eb017400782e48037003c00a805d006e028403287250e3a0b1442484d5001e017401b80a10e3a0054032872510920b1400d8075023a168c83b4075801e013400a85930a86017401b80a10e4a138c03a8eeb001e017400a85bb000a3d846834075801e017401b80a10e4a138c00a85bb079e3724002900f19fd006e007805d006e028438e80650e4a2124162814a8033005444d400f809a003c2c48064801f0f3c03283ed07a20f3c007801908aa019416287d5113e118c44b4019896a003c02e80370142155424d8701002a017401b80a10d922284439889b113e228c30e82f10c9e1e64617400f887a01941e7805307de0104162805d006e02842f885750aaa03fc2ee801507a2006438f84e30a1e1294284868708aa1354094800f011618d45ad801b00ba00dc05086c904ba133c15b8253036e34f417681ad0f161cdc11f401b806e017407181b88033014c02e8037014217c407f840500360f4438084af02423cd422085fd0c6a006434380d502be05545b04019802a00dc0ae815102b63c7c05c4015809a00542bf8064802b013400a80190182017401b80a100ca1c9446782c51092084200ac3d3002a18c41e880191c7e01342aa805d006e02841e78065058a0fbc2c385830ae20104392884900ea020418980d3103d020601b866880eb01740a54019809a017401b80a101821c7200ac05d006e0284290804d07a60f4403285870b0615c4392871d058a21245bd80150c6606bc71f865f003203c403a887f103e233c3ef88ab10d6232417680d1053e0c0c1c182210a8101d603a859b009a017403285870aaa00dc05086c90102203c406832d01c9020630b80750b36082c319805d009a155401b80a10d9234dc3c2876f0d020c9415f401987a6017401b80a1009a01942c1871d07a2005431981e2802b01740328037014201342c187250e3a0b142b88587061a020411d80150132097408180cc802b017401b80a10a42013403285870b061c9438e82c510920c3404083a3054e00642aa8015079e13341f780e900820b8c83f821d1142227c1ae8812819b01940678d8c8133017442480370142148402984010bae033404c876c819b0a9c03282c5002a006407489d6810301740328037014201342c1872500a6038c066810701023632083c0e300ba00dc050804d00ca160c3928053019e02061bb83790102070434340cf80ba00dc050804d0b061c94271871d00ba00dc0508425081a27d2066c0e300ba019401b80a1009a160c38e852107a2166c06680cf1b19038e01b805d04a1033602e85c1009a019401b80a10b061c9438e852100a60a1c1bc81c111b602b40668f3f1dea166c02e804d006e02841e880cf826a1ae473540cd80a607040b187e50a2501361e783ed00c900de026811f006e019406782c5091d) (ReplayFast.packedGroup 6 0x41e4080827f01ab067c7358f84808b0354022802d194a33a40efc2971fae29c2040c421052e176c2eb85ed010206b41d48e76805f033c210802f052e09f455c8071062a077c0d687470bb50356022802d194a05446d380d5044238a462c40d5805a054406a8da6814709fc051896902b602bc7064221803e3d4a087c2871745028e13f8fd1001a08fa022c02d17ee011401480a3021e35bc1ec8ce904423d246d34221805a011401480a317ee043c6b783d919d2277c015410f814600b4022802b04be36347ed8fc702ae369c67480d5821e349a051c02d1d1e353a04fc25f1b1901160168fb518b100ae0168da51ed200b46d28045013e00b45fa8bf10056316204fc0d5013e00b400f80a3044204846a18908844300b41308de30441098620e818f08da088613f85eb0b8205d633a8496814700b400f81531b1a051c0cb8c0b1a9e3fa46d3409f81aa01142f5802d0146321c69d809e81470354051802d032e32ec5d78bad02ea36340a38f7082eb09f40ba8f85090e12247354175829e0c82051c02d01aa01142f58c9302763fa404fca83197501160168da5014608840ba802d19d2035404f802d025217ac2109079038a2e6c6228c4d016e3e34635804504d1088605180d5005a098400f8f950bd608845e18bc519b2334c05b8f8d1a0610740cf818f04d312041314261805a028c63c8c8704c23adc7498cba84c300b469940a3805a028c0ba819704c2061461d8e291a0509860cb826084c739ac70d4261805a353c0168f2304c1028e0168263014633640cb90511a05028e01680a31926147c8288cba84c73cec6058c7881ab03540168da484c3414463540d5805a098462c8da901aa276c6b78f69025205d40118fd3047205342638d8c84c300b406a8f6902ea007c1308d8d08ea349c60581971a9e41446d342618472054c6a78ae31a4d03567b480d484bb08e40578f0c8453053411442459a023fac66c423d9fc2183424586010a79070e0e18074843b199c37b86a8842f1bdc80e40d581aa085a066c1a1019a1aa210bc02d19d1035600280d502e905860b08c5881ab035453841ff803a07c621b80be81ab0f5414380d482eb00b465241619b5208d46b74137838a01141ee40d5838a108414b88e114e23bb478b80d51546004c11686010bfa122c78d84d30bb504a671a8d4e816709cc061402d9f6a02cc016821c816700b40ff802d02c23e7c61c406f847a136a016c12902ea04840168161042e01bc2058b1100f209ac13980c3026e093404e8deb0b3e0ffc800834108da3bac0b584610166046209bc0290042301c04e81db048a1cb401889d6825305d4016859b042e0f5409b80d1209204a405c41759e6a085a016c02d02ea37ac2ee8e8d150636e20bac02d048d020e4d485d0805b0584781802d010636f40168175010637ac2f280a703e2368c6dc4175805a091c041c175042d00b601682171ed236ca016c2171e6a0584016808302862b4c061421787ae085a0f4c28303d1085e016821704ba0f540688e8d13be32a210bc2170b3600b40028c76842f09740168217026a05845d48c77038a3ea423e847b195637ac56885e51516029a12ec02d194e3bdc7da802d07aa03440b0840b206a2ecc5d88c7b07b230ca120c27d154507c675e876883d317b42ff416182c207a401681f084073ad405341e982c20f540f4802d04063ed461642039d6e412465441f19bd631dc2ee8da3150632a20b0c40b02c207c410181759e6a05d447f4203a06a35c20f8c1611aee001466e8deb0bba178c05384131b4635ca0b0c24103e2102c0b090351f6a316a0f8c3d51e6a07c409b80d083e30904101807904da030c205903502ea07c412dc1291e69080e10182410816058412d8fb31d6e087a12dd03519d505860b086a302bd09061ea8e8f01a23ce42058241206a36ca120cf39048e3a344ef8db8842f001463f41299266050c58780c282071a2438e402d8252040c016847f032e07148248cec83db0414068412d803e07b2081c129005a0f540f481851f6633aa051c0a3020504a61ea81e91f5a00b4605821c805b04a4096802d0b3600146674129805a085c1208f31188238a40948d2a848300b410b83d501a237f4129412d825a0f541208f2301a1090601682411a5d04b610b802d025a080a129c1511a5504b67988c40805b0f5c016821707aa0344798812d0b363ed40ff402d84a600b47964253842e0f540688f31043909466fe8cec825b0f5c1ea80d104a609441298217025a030c0ad8deb0bba179477580a709c61a741df87210e4a0af41bc827b06fd04b60968253842e056c7988fd31f6a3182128c3d501a209440618253048e085c351828714de3dcc6774253842e3cc401682411e5a3182128c3d5025a0342123c00519e104b609680b70482357c6bb4241842e056c10b827f1fa200345a1823f974625a211dc41d020e063a11cc1591a8508ce1b08a4283bb067c20e85c3031e0dc4350848103ba0862110c01f0441085e1ea821703d108860518f0d1e09085e7d982170b360014675840b084e17745418220842f3ecc6d982171fa605641428deb0bba08a2115c0a91c5908a60ed8968842f3ed410b422584fe25a2110cfb3043f41246d74217842e007c054821f1f66382c6a0421f8152087c75b8fb3016e04a46858ce112423f5467a81211abd)))) (q (q (ReplayFast.packedGroup 6 0x2017ceab1b6d006e1038db08007000c11a801b1bfa3552000c02f000232740158d7d00a63efc04e8053005e00ac0008d7d193a3efc0398d1e80a700040178222800300bc14f802f194a00042f580811596014a040c02f013d01765e68f3c808f243c4888327122500060178ca500ba00bc0128053186232e465e8527046a010c63c803b052e3f0c6fd8449016205ac0bc8003008e378c643826b0002042a029c0ef005f00ac0298d6d00a6325c017805d9f7e1742029c02500ba014c616406d816204c202ec02f00a6009402e815118b9014e017805300da00ac152406d805e166c09a8419010202d4029802f004a23c4655806d0a4e038c00140b580a600bc0a88ca880a74124029802f005605446ce4053805e017401784190b3604d402980818bd615245c18e650bd641e40c78a870359014e017805302a236dc4ed8cec80a700bc029805d881a01e41358bf9051d014e01781510b3604d4067801b02a236dc2938003051e020455c8543024d00be012802f00a601746294053805e35c40178f6900a63eb463a40539d5600bc0158f69193600945068c9e805f00940298c5b2092014c01780b513b636c45e48f54816b014c05a40d38a06343205acdaf016a33aa065cadf0a21014e7b48053194d02d60128a0d005d014e7558053005e00945068ca880a73bdc63b402f805e00ac6cd402f9ed2034a012c025122e00bc74780ca805f02d401780250196014c12f8c8702a232ec0b78f3d08da3db205ac0b500a603be7b48da4816b014c2cd802b005e032c64e8f43197a32e409d8fe90169032e02980251f8e353a017c053004a00ac608802f00a600ac0128cb31b8a3f1c7f58d5c80a7009448b80cb01de03cc0cd8f351bfa014c092825281e700940798eb702a2036a098c551013503ce0798024824f149c103856c81e73f1c76c40ef819603bc0798151194e413c64140f39d9a03be0128fc7191d034e0158ca28197009428f80cb004a097c2338feb1d99032e012825f0a3e3cec069402581e6049c0128fbf0262349c0a88e811b4d024e79a8ca4804b049c6d28093003e049c01280cb01de04846a181a481df03cc79e846d1e0e04c2065c131024e024c0a98d8d028203cc79e846d1e0d024e09881270126032c65c84a11a71032e0988feb012604c4093904f190d024e0938da50262049c0798f4301263fac65e40938262049c04980ef01963cd464e40ef890a049c090814106423632065c093096a04c4015859b016b3c1c238847309f6126407780cb0169024e09380250126091463c40938262049c0ab813f028232ec6c68171082a090404941579e6a04c40938156816b13ec77c908508d602d4226864d0c963fbc3b541579fd232ea098c127004a353a093c025024e04c40a8825119ad04c6012812719ae04c46758bbd199d04c60cb8250824f05cc07981571f7e04c40a8801f179e3cf4236840f018637f4695816d024e414a0b9c02502ae054476c415f850e057c6a140d381a635420afcf3d083208f42df85c303420d84245843307d2171c132413181e600940af8fbf026205cc66b84a1199d04c60af815102e603cc0af8fbf026207ac7a18dfd1b6d07ae1378203053a049413e81eb201d0a766fe8d20826305cc079815f1f7e3d0c0128d151aaa04c4137ca650bda0ae2098c2031a8e04c479a4203a00a0aba0b9c15f02a200947668c8e82bf055c0af817317ae33aa0b9c15f02ae041463d415f82ae009466d8c7282af0fcc0128ef71aa103ce14f802b19ce0094068802b01e6007c7e8815f02a205546ce8e811a4903ce012802b02e6103c068802b01e640340ab8d9a82e705cc1538ca282e701e465140f381a200ac07981511bfa36720a9c01f02a503ce6cd80f31a49057e77b8d9a804b3e5c012829d1e8600d41018fbf04de3f6c0af8ca502e6337c68f8fbd1b0d05ce7df8f43083236a467485271fb600d40538d271b4e193420a84ef08ee05cc25f844707d2150c15b856a84df0094652826d813e35ba101c203004a2ae4652826d014e369427c9017161e349a136cda51b4e11bc27281450925080e0128d8d194a080c8198d84840709b481c8da4804b0a747a1803504de00941018fdb02be33bc10389ed19d9080e0128203058201e2101cc77004b0a741378f43006a00940af82b104060ade2ee8a6485630ac40afc6a302ba3f6c7df8a8b0bda143c1df8a590e421c9429e853b0d7e260c68781d082173b840854025853a106413780251e860ac415c815f1ae90ac615c8caa804b00940c742af856e01e2137c2af057a0ac4137829c858704cc696426f9e863bdc6d8840f084e081c137821e84830a2c12042c1851e3372158c2af05620af67b48cea8573081c80f42b7881e09b47a2842685633bdc03c828f1ae10abe63b8ef7194d0a9e1478d6c854b41240a88cb4853b00ac6cc829d0056328c0158d6d00f209ac1478ce716262e8a14ec29d053f00ac6cc429d8056366c0158ef719cd0a3e13680c2851b1d1c2ea4289881a103c67d428189d23dfa13ec32b135d09ee20e8b67031d09de70380bb003909be2f6869b164909a61418ff084c31a44245425f88fe071211fcccf19d611d4061414b8296137a108c0eb1df60efc27e80a6834709fc108814d011101f60118e2d124601f402581a2808b1ae438d402b808a00aa110c5eb083a) (q (ReplayFast.packedGroup 6 0x379c07880551d4103c60a080f300020084097830700c200d47ab8de7027e17b42de8b9f17d603c20a0c0f30bda10640978e2f060e29ac1698090825f000407990810d263a1409740f3824a000484080d3004200d40a08062808f03cc02340d3824a10f4069412f84f2084a01fc09f04b1003601f800c824f166c09a8bad1ed2307a092c12f024e000409280210283092409fc955018d04ee00781111e79049e0938419024a0004097813180be047e08f81d4825f049400080211f4d04a60008021018d049e00082790b7904960008f9f0155047e2e38f40814325cc0508941127d037e0e780df03ad047620c8109011e073408e81b3022e184a08ec419089e12041f485c509c104666c68d970a06043208bc4831f39045647b88f911e5043e28881d2821b16742788b810da22d1a084c647208d041e047841920460a642e38f86820736c47ae8caa8203040c7c8871c81e703cc197837a81e7246c19d892a81c7038c5788b3481c7038c19f83331639038e57f832d1611035649e893f0da6250a069c3f71289033e39286b91f21031e0ed82790431028e6d882c31955024616e809104ad027e1d483a50bb102466ff81a6811309e40004081997e3da46ea4043979a046201cc335142e2844509402f93a22dfc5be86d7168900960a18147198d004e009803904622c2c1978b1e80373cd46658eab198d004e1d5908b007100367ef85ad1ead000e150811e8003000c0158d9900023cf400681510026038c13f80c6802700040068419004a034c0128001001a3efc79e802f0002077c006c0011e7a1064012800d0bd615245c18e6500260a1c5838f8501c6045c0e18533013e120424e843f15ae2902009c001001a0404009400d804a000c62c800100360a1c001802502c20204044825d001a099c18780431a0204246694089810200ec000801b160e0a1c001802502c2095479e8f17052e3c6c00681e104ca05ac6a1815f021a08cc1a984d3098614f431280911baa3de469f40818002416c00d40538252369200dc00300a600940b0804319d1000e0018001003617ac087859b026a033c01280a30056022400180010036166c09a80cf02a20a246ce81550b3604d45f78dfd01a22c5404080a6803702240158d6d011200940158c570056022400d80f28113000c0a8859b026a106479e80890bd6038c83c81b91515022601280010006106404480d3850e08dc0878009001a3fe4045c5c7211d022600080030036009479e8fbf005f11f413f8107174e0034057815b1fa1006e00081df0007166c09a80010056000c00d8287005e35fc0458d75013e0222045cb070b22360a017c00100362c1c143859b026a3cf4017809f01c500be01780031aea000400d8b071ae2081c2c88427081e338a017c0031ae20004001801b14de35d45838207005e10b200dc02b0006006c6b640899d56360200dc0031ae2000479e801b032e11b413f823b001a022c090906e805f13f427f8d4880270224009401b800635c40018eab1ae5000e00080250056000c583802f032e006c0698c6518ce3b4c62140d3803600042cd813500060a1c017809f032e2c1c012802b04aa0fc46cd8e3501a229bc0ac8115046a081c80f8a07025e334200dc01b004a316c01280010b3604d40018287005e027c00d8b0701a6317c1038427085a103c27e8c3e81a700940008003005e166c09a801b050e027c20e818f0902067c5838d5b14de0fec069854d0c261a842e085dd0859034e27f8c4e8037166c09a8003005e0004143801b013f10740c784810bd641e406a401b8002000c583811d0036049404f89db01a610b2092c01b1d6a379208ec001005e065c0018b07022a081c7114115814e3b4c696409f804a0004001802f083a063c240819f050e166c09a803b1ab60fec2a686130d4217042e38f4d09a20fdc7ab408189e61092017c09f0002000c5838f3d01c600bc00d810b14de0202085cdaf1bfa3542017c00100062c1c79e80e3014e13f421685e5005d038e20c85eb0a923fca001c003004a00ac62b800101c610740c784810442014c001802b01e7339c4ed8d9e81c7000c04fc02b1b3600ac04f40b59b823aac6c8409f9d563672001c02500a6000c62d80739dee30e2009cf3d083215240398b8300263c7c81f40899e7a121c24484190bd641e4131400380023cf42cd8135004a000c029809f033e120413f822104762e9c0448255001a3f440e081a91d8e09ec05a843d07ee2a9a066c503014d02260578165011102d65a48235014e0474677409f8006000479e8419013e17b42f580cd047a09fc2e1409f8006000479e809f00e6004c112409f8006000479e823d1c3501ce20c854917060fa433689be8007000c2f68f3d00a6177424280730103407c6754073885a109c27384fd081e3442029ca710001000e0008073000618ac70b40038006000479e841920f2166c09a848700e6014c0908485004a2f3428e8e650ba601d470b85b90df208740458089001202bc4c182bf1be2074408a80950185000e0008f3d0912106483c859b026a121c0398e6b0a4612140c280810c56170413580028103009479e8489083241e42cd8135090e01cc7358a0b179901ce70d800080a7106483c8f3d090e1224236859b026a009402985bf0b8239ac3158bcd0a3a175c1458a0b02ea2c64675405384fe) (ReplayFast.packedGroup 6 0xc00780130002238c20c8035021200c2017c69101fd004e000800f05062b7c29b8003007a195c01785110002004c1418adf00a604fc000828315be3a440fa8205002616cc192805d06fa06fc01f40138506004c2e0405380020a0c4c680f0805f0004007828315be14440178001001e0a0c00185b300a6019e10281f506ee017679e867101fd014e000800f05062b7c0018537007a195c010803519ee14dc01c8051087a06dc0878beb01ee1e42028c2831da900be0078001050617043488adf00063a4429b803d0cae2b74053802f1e7a03fc337846d03f60dd40908050807b388401dc24905660ef407c830c8013114c26c40038002003c1418cf7000600ec2df85c3011e1a84348803d0832002201ec0010506170c34886a10b7e023c67b82cf007a184a027c359022d011683c85bd0d4223ea01dc3f70002003c001803b024e10641f08030801300f430982df0212095c0048ea4807b120479e403b8002008c03e825d1ab604da018cf3d09020bca012ce471c4e084a009c355153d000e007800105062b7c28880310002003c1418adf00063f4c011823902420db42e085dd0026006e1f380248027006c2168012803710b4029804e800700c4000800f05062b7c20c81270006170c348836711de011410940038002003c09380310506106400180070b660d9c04040038002003c093803d00620a0c56f84190b82000c01d801b08d201b200dcd5b007610641de8183036a022c7a640038002003c1418adf006214dc3a2803d0156006c0c8805d1e7a184402c81230005011618080448007045447280031bb5016609188f2807f259c49880591915006e0558001001e0a0c56f80310a6e1d1401e84190772017403a801b022a00fc02c405d8062003c0008353153d00c60188001001e0a0c06540519e6a124c65340318002003c01880231f3e0972018c001001e0a0c01e803115be006a01ec0011352003a018c001001e0a0c01885bf0b86023c3488f3d0916181c21983f71eae0024813803d15e60acc535807680630004007828315be01447cf85b30002001c141825d0062391c1518ed4806302ac06a901d14d6028c1f3803080a300040078f9f0002014449d80ab07ee25444a386e9127101460578e2d02c6048c47b88f30dd223b2027cc6b050231a201fc03f013a116a01fc03f09fa13cc6608544808b29ac16e82571bfe089c2ed401b803600fe2d785451ed23232018c96112c615a4486400f801e0004716803101523f4c79e816502223a6a018c001001e0a1479e8fd3006205340748f14806300040188537001e3f4c7168cf700fa02bc6ad805d02c900c6007800100460a1420c8e790b7e06842f68e4d018d009600180138eee3582007c001001e14dc0098021007e01a401880010a6e00d401281ef0576008467b803902ce16d42f6841901e607d40228061023d011606f823b0a2100960008cf70a6e008401c81670b6616d42f684190792011477880f300c207542e28024808b0f2401a802100c6081428c8099013500c620c800f000214dc009803f006a04240278e53138a035c0f783c5006203dc0e48045040223848304045804214dc034803500ce106401a810900a2011456c4031800200d401084190212018c10081f511c2418401881670d2e2eea027c00f002600fc027810680d314ec01a89e100c5013e03480f70002008401a808903ea01847ab804f086a040405f4089800214dc01a81ef057600840444069800200d40108419021214dc67b8063040207d447080690042073404f81e720c1041e01f816902722eea080c419006a0424083404583f216e402280ff883200d4084802100aa007407f8f3c807f004c0078101007d043e0db81f11e79040600080350a6e0aec166820b03f606dc0808419006a0424000810785c20aaa080c0bf0c162d8205ec0bd05561ae4080403f80260004010800f007e041c20c8130820f16d476a8000807f004c0008021007e016c044c2791da900fe00980010042003c29b8cf7007e01a601c8166807f000420c80350212022447080f30492017c0c981d51eae01a421a803f17d603845688485063e046a079c00101e3008476a4069883200d4084802100d23d5c0fa80e720c1035e01083c31da22f9204dc13f023100e620c80350212015402e40138002003c29b8cf70136023c2da85b301ae01740b386970026394c79e80e90072030a06bc419059e0b7c08482bb04ae3c2a009c00f013616cc2da85ed000214dc00982ff057607ec1078ef1059a0b2407880ab01ae075c0e68f3d09860662078c03b03fe0712009c00f013616cc2da80011e7a03a400980c281d319c45ff40d7827a03cc47b88ed085223d2069c45101d102060488ed48037006c040409981a60264493834d121d034e47488e7069223da04dc001024e106483c8dba812329ac18080908023106404d8665020d003e069800101e20494094800f006a04bc4aa85c2801f000401a812f004207f40fb800f1e7a018c00881e501ae044c09d8197021e03f2012c0a1004904fe01a84190b8a06541f4412f8042092417e8062825304a406940d581aa04bc37686db12e104be4b586d712d900966cb8025025e23b447b81fd067e23a2097cd97004a03ce47688f70686239a078c419000217b483c80f30282008401a812f060e090c0308f5701ba))) (q (q (ReplayFast.packedGroup 6 0x46009859b0056000c012801b00121be434d85ed000210846409079045e174c116801100420f6455983c28023000c009859b0056009400d80090df217b42108001045e3ff40d8869907e2009c008400f8b3600945f78016801716e4007800a8013000400985ed1f32166c0158003004a006c009869b0d3217b433a80010b7203940048e2d1fa6048401780c1006200e401e800f0456012c01d8192807b3f4c71685ed084202942eb803b012e064a01dc5310bda02f40b2400f9fa6003c716403193c200be0008003002617b400d80070b721a6c018802f07da00a201ccc13182e0aa460a402f8002002401580030036004c2f6869901ca3f4c09086751b8e37341548dca801f08a4057400980023e7c001802f0182000410280130bda03942cd802b004a006c2dc86890d361a64007800913c2002c00b86bf0e4617541cf8047012a0704056400b8156002a017c00307da00ac001801b0cea004c34c80010bda039434d8009005e001c2dc80290063006c00980010d36001c2dc82ff1da900be6e38dcd196e372c23784e702921252014c065059600a2013c0911559002e1f885b3001a009c060800a805307647dc4017802e2b42013c94d129e15744a54025826a304200ec2d7073a0e64146401b800209e45558012802f008412481f504ee4182009c0011f3e00ac0018d991b3e0ae46734011996e3da46e5400f982630547558c16801b371c6e58eab1b99002605a8d8c800700040018009123a10642a48b830cce17ac73290790a6a33dc00681890d7a086c2c98fb10c460fd44ab8612801b17ac20c85491cca2e0c83c85351eaa33dc80e8217070e1be421580cf0496086c22886208013000c2f5800104f2269a001c0010012008402a8419001200d40848001000633dc7928f3d08fa11ec5688aa08013000c0a8800300020024007800d058e0b4404783c305062e8a006c0010006004400080030012003c20c800d059e2404106400d87920034095400f8052000c000800f002317b454586990355003e0008003002600440008fbf001e0032009c0090006000467b812b0d462d6429b80b11c26106432086431ab60424050802717ba309c7ec8bca80130004004801184f200040018fbf0256003c67b84190b7e170c0478f24801f0b6c0074009800209e40008537000633dc00482db05a2384a004c009000214dc0018fbf19ee003c1f28f3c801f181478c8a9e801b14dc67b8e128013000400180570a6e33dc20c83f707c206ba001c00f0006004c00b800d000207a428c80210506415420c8035021233dc00486c5007e0044309844f1651004614186a10b85002600081e90a32002412480210506415410a8419006a042467b82e30b861a84348803d0c25002600080210506415410a8419006a042467b826904263ebc15a80110036018c07e8fcb08a601bc004401b883200d408480ad031a062c1718f7d08a63d2a008c28320aa07747e9400d802e0004007801303d2003400888fd1e81004614182131cc2170a006c001001e003400982c905b200c40f48017002210f4028401185b21d9c22b400d80620004007801303d2005c00d8515000600841419055083200d40848cf7003a0924830800d20b20f8c1f48061004a1a8434886130176034c14d84870b7e00440c8400d800200841419055083200d40849061049233dc02f81d51eae003422880450b8e01ec5158e7904c23cf200ec0310002003c00981e9002e006c28a800300420a0c82a8215083200d40848cf704d2084c7d782e3056a0074517806301b203741f4802506e2010c02c40258072029a00ec001001e0a0c0018013042a106401a81090042415413482e3003a03747a5401d8002000c009800f00420a0c82a843d042a106401a810904d20b8c01881e9002e14543c880130002003c14180030042106401a810908a2298c34885c2802f00040018021001e0a0c0099055042a07a420c8035021233dc00e843d004a00ec029804f1c020b8c017818108a63df41f180171f5e02ec0428219008a39841b2811c809f10643628187007e184c2278fc8807f1a4418c8116805f00841419055042a106401a810919ee3804171818108a63df41f180171f5e02ec10c805f0c260734348804e803b00040078003002600841419055042a07a420c8035021200bc00e83b91c024184288803f006a00840f9836501ce079c1f1805f039d0076000800f002607a4288801c80a70ad43508636803b000467b800f0006106401a8109002600bc00e8021050641540a78053056a07cc5e6819d062e05ec08d4053829e0084141905504320dfc1ba80170d420c5c021817720c10076018802f0002000c0108419006a00fc0f9801d01c20f8c030843d0f2100fe00080030042004c06340398b7a1714086403180060004010800f002607a472380c6805f00040018021001e3a94009c0030026000420c8035021201fc0184013802600040018537001e0a0c56f8325083214540178745003600e412481f511fa0f2c1cb839d073627142ed8f090b6600fc1218249006a38b40e3808507c500fe056803e805f003c0018039000207d401780010506019a01cc001001e0a0c001801315be388401c40518a2a03f43c8403d81763a6a01cc00119ee14dc01080390e5a0a0c56f8515006a01440fd810f01ce10f40e587908027) (ReplayFast.packedGroup 6 0xc6a740118006349a007c0031b3100360018c588017000c652400999d2000e0008009000600141f98cf08007002400180071aad0026004800f13da002c0018f43001200b46ce400b8012003c4f68010801300340058003000e0022006c00d02a2002c00280031e8600b41f98cf8801b002c00180071e860342005c00502a2002c0828151000a36c46f48cea8017000c0038d510026335c6aa840f004900267a181ec8007000c00581510011002e8248c5c8013000c62d8001000a01cc001c0010006029c7018fad048d000e36480010006002c558800c800705440018001000a00246a88efd19d500260028ef7020a335a001c009043e0024001802d1b3626947d68cea80130024000800b20690026000903507f2103c12384f71c4612442ee85e30cea19f4053802f173d000e0048003194e3aac65440038006002400a810a8013000c0048197003100565eb80da8017103c20680b88007000c004cca71dee008c63b40038006029c7b48001000a36cc74b8cea8007000400280090006005a004c00b0d9200342ee80050012388c6754009881e2c44004400b9b663bdc1234009801200aa001cbed000a143400183bf004e002c70e801b03a5002e675803b18ed000e061800b1b6632b40a48002801700540ed84170d7a002c13590991d4e040a00ac41717da1af475383cd07ee005200dc16b0a5d006668d8f348027123427f863c801f17742f1800c80131b242f7800c800f3f1c00380090bba003c00f80a91e62006400985f104563c3405380cd1faa021c06183c7003600d41f58597168201ac2bb858b037a06ec0ea810d01c6105c337401b803a108a009c00f0152004c00d401d881641f200dc0071e86030c0078f31000e155400480410bde029c355801b087a2d545c585750b1216345ba8b7716f22aec17a814a803719e433d8db28033003c054801f000e382c054801f15c2030c6d58f311b4a00242f786ab0051003e000800e802f00b400b400f801e001c00485dd1e8600b480f8ce6801f003c6528019010635ba00ccca51b5609c4018400f800200242ee801d004200242ee817f006d001e00080070036006400485dd025a0082003c01b0032001c7988c77195637a465640078036002400c85dd001e008405480068043407c63b400f8036030c00485dd084e103c66e8247001e33aa00dc019194a007c0548e0b003232946d4812d01863cc46d280090bba36ac292829080330024010801b007200cc00c89a9162633ac01dc133199d00e6004803300123da400c8da48037006c06180090002177403c8273006f407c678401b8002006a010c02100121774000901f19ba3ce41234021801200cc077826d007200da00cc1db0042023c56d872d04ea172c149829502ba143c34e83bf0e3e0dfc320862903c6006201cc50f02ba01c4127865314b241b2003cf151dae3dac1cf814d1e3217f43048539000d00ce00085f28047000400240098002002200bcce7081e005a004c0230066091c7b280088067008c70180088047008c00f80a915c2008c7988dab00121b246c686ab1e623694014cb990052349a011c00519d236ac0048ca5003a008c2ef8da91e8636647a483411b4e111c20e803304d609c46b78b0f0042093404e8d27178e3b52019cf5d009a36942859044804700746528dab00121b240118da502ba00c413582711ade26a43968021013a349c52680b712fe29a43268da9049a3b5415680c8806301e46524023828a3f046b780210cee3d742d085ab0a461494752824d1b510076652801b9b5636340598b3e8027007c5704009814e007405480090036007460580231e62004c0548eb719d6333c108823e8047006c286801d0152007c01880fb006a105c0848023003a3cc4009840f006636c4104842680670074798801b087a02a400989591d1200cc2f08f011a5d00ce7808d2c80630074798801b0152302c2098d9b1a4a11d4075802f877e030a00ec001003900ae81a8db0803b004c00d801d04b632b200ec01300363adc016825b18ee328c00e901e8027006c00980a70a1a3cc46d280a9005605641df802703a6420c693402b9b1a3cc46d28c0b098d00a60a6843d01e9008e1f585970066075436083bb0af61c8a009c01b014e32942868093028a36940a18d8d0ca6004c01186271c66411404e402782fa053c0e9401b8002003200bc02d206a366a006c017001a41246d54017801a006c00b9049004e36946a78fbf1d32349a013d0491a9e421c6cc4017801a005c00d8eab1a9e13ac6c6904f01d9006e00680172092006a012c5e10845006e00d801f015213b47988c011b4900762f0905e802f00348248017001a32946a78005018a33a200bc017003731640028fad19d1005e00d80a7001a32941df800519d203bc34e815d0026007403c826b002e0dfa011c403049d00767a48d9880370034824817f194900660e981d10a760124700805b1ec5005e7a18bc0802b2db44a440138a1e1a7400c400d9b4e00346dc80119b6e37a405c400f802a16c2006cda7001a33b40078fad18b9003e0168f431b39003604680b88017065c11d40099242068a003c023126d000e27b8e948003000413c8001000614d47c240038002004c2f68f990056000c00883ed0026006c00481b10d121a6c34c85ed000216e400380e5003a002c00780290019)) (q (ReplayFast.packedGroup 1 0xc7a48e99001e3efc0084003802e3a3c005800309f6006c84a867d0031006e77d80108033416c0614003800636aa00bc0031b4900560018da68027) (ReplayFast.packedGroup 0 0x200140048fad0006001c0064003802600040018151002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24359 : (runProg 6 (evenMask 217) (s24359,get4 s24359 0) p24359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h10 h24 h34 h36 h38 h44 h74 h85 h88 h98 h102 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s24359 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4216 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,Z5074,Z922,Z922⟩,⟨(R u101 Z1894 101),(R (R Z6474 u24 24) u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z287,Z4548,Z287,Z287⟩,⟨Z1138,Z5245,Z1138,Z1138⟩,⟨(R u101 Z2313 101),Z6917,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3180⟩,⟨⟨(R Z616 u108 108),(R Z4777 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1425 91),Z5593,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2451,(R Z7146 u104 104),Z2451,Z2451⟩,Z3298⟩,⟨⟨Z757,Z4913,Z757,Z757⟩,⟨Z1553,Z5850,Z1553,Z1553⟩,⟨Z2686,Z7534,Z2686,Z2686⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4308,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z945 27),Z5116,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u119 (R u101 Z2000 101) 119),(R Z6616 u104 104),(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z352 u69 69),(R Z4616 u42 42),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5366,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2365,(R (R Z6971 u24 24) u88 88),Z2365,Z2365⟩,Z3202⟩,⟨⟨Z671,(R Z4831 u8 8),Z671,Z671⟩,⟨(R u85 Z1493 85),(R Z5664 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2537 u117 117),Z7315,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3314⟩,⟨⟨Z783,Z4947,Z783,Z783⟩,⟨(R u91 Z1591 91),Z6030,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2762,(R (R Z7657 u24 24) u88 88),Z2762,Z2762⟩,Z3886⟩⟩,⟨⟨⟨Z141,Z4396,Z141,Z141⟩,⟨(R Z1015 u24 24),(R Z5151 u36 36),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6767 u24 24) u88 88),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 Z471 10),Z4684,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1364 27),Z5403,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2411,Z7022,Z2411,Z2411⟩,Z3247⟩,⟨⟨Z687,(R Z4857 u8 8),Z687,Z687⟩,⟨Z1514,(R Z5711 u36 36),Z1514,Z1514⟩,⟨(R Z2593 u98 98),Z7385,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3564⟩,⟨⟨Z818,(R Z4992 u36 36),Z818,Z818⟩,⟨Z1651,Z6126,Z1651,Z1651⟩,⟨(R (R Z2803 u102 102) u117 117),Z7699,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,(R Z4036 u8 8)⟩⟩,⟨⟨⟨Z187,Z4472,Z187,Z187⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5178,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 Z2230 44),(R (R Z6826 u24 24) u88 88),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z554 91),(R Z4739 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z5452,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2434,Z7089,Z2434,Z2434⟩,Z3276⟩,⟨⟨(R Z718 u74 74),(R Z4885 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1536,(R Z5771 u36 36),Z1536,Z1536⟩,⟨Z2656,(R Z7467 u104 104),Z2656,Z2656⟩,Z3615⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5026 u42 42),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1812,(R Z6370 u104 104),Z1812,Z1812⟩,⟨Z2871,Z7834,Z2871,Z2871⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4256,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5081,Z926,Z926⟩,⟨Z1958,(R (R Z6482 u24 24) u88 88),Z1958,Z1958⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4564 u36 36),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R Z1147 u88 88),(R Z5274 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z2322 101),Z6926,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3186⟩,⟨⟨(R Z643 u141 141),(R Z4783 u8 8),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u91 Z1429 91),Z5601,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,Z7158,Z2464,Z2464⟩,Z3302⟩,⟨⟨Z765,Z4919,Z765,Z765⟩,⟨(R u27 Z1560 27),Z5854,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2690,Z7560,Z2690,Z2690⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4328,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z5122,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6692,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,(R u121 Z2976 121)⟩,⟨⟨Z390,Z4636,Z390,Z390⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5374 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2374,(R (R Z6977 u24 24) u88 88),Z2374,Z2374⟩,Z3207⟩,⟨⟨Z675,(R Z4837 u8 8),Z675,Z675⟩,⟨Z1502,(R Z5670 u36 36),Z1502,Z1502⟩,⟨(R u34 Z2560 34),(R (R Z7337 u24 24) u88 88),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3341⟩,⟨⟨Z805,Z4964,Z805,Z805⟩,⟨(R u91 Z1598 91),(R (R Z6056 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2771,(R (R (R Z7663 u24 24) u88 88) u104 104),Z2771,Z2771⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z172,Z4416,Z172,Z172⟩,⟨Z1029,(R Z5157 u42 42),Z1029,Z1029⟩,⟨(R u44 Z2175 44),Z6774,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3052⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z4700,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1379 91),Z5409,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2416,Z7027,Z2416,Z2416⟩,Z3264⟩,⟨⟨Z691,(R (R Z4862 u8 8) u36 36),Z691,Z691⟩,⟨Z1518,Z5736,Z1518,Z1518⟩,⟨(R u119 Z2626 119),Z7410,(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3574⟩,⟨⟨Z822,Z4996,Z822,Z822⟩,⟨(R Z1656 u88 88),Z6158,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u119 Z2840 119),(R Z7773 u104 104),(R u119 Z2840 119),(R u119 Z2840 119)⟩,Z4052⟩⟩,⟨⟨⟨Z191,Z4496,Z191,Z191⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5187,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R Z6857 u104 104),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,(R u121 Z3137 121)⟩,⟨⟨Z560,(R Z4755 u8 8),Z560,Z560⟩,⟨(R u27 Z1396 27),Z5509,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2438,Z2438⟩,Z3280⟩,⟨⟨(R Z723 u74 74),(R Z4891 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1540,(R Z5779 u36 36),Z1540,Z1540⟩,⟨Z2665,Z7482,Z2665,Z2665⟩,Z3620⟩,⟨⟨Z898,Z5037,Z898,Z898⟩,⟨Z1817,(R (R Z6452 u24 24) u88 88),Z1817,Z1817⟩,(R (R Z2881 u24 24) u55 55),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4276 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z5089,Z930,Z930⟩,⟨(R u37 Z1969 37),(R Z6570 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z323 u8 8) u135 135),(R Z4580 u36 36),(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R u85 Z1186 85),Z5304,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6935,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,Z3193⟩,⟨⟨Z651,(R Z4801 u8 8),Z651,Z651⟩,⟨(R Z1469 u21 21),(R Z5610 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7166,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3306⟩,⟨⟨Z772,(R Z4928 u42 42),Z772,Z772⟩,⟨(R u27 Z1570 27),Z5958,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2694,(R (R Z7638 u24 24) u88 88),Z2694,Z2694⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4348,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z982 91),(R Z5129 u42 42),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2100 121),(R Z6723 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4652,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1329,(R Z5378 u36 36),Z1329,Z1329⟩,⟨(R Z2380 u102 102),Z6986,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3211⟩,⟨⟨Z679,(R Z4842 u8 8),Z679,Z679⟩,⟨Z1506,Z5687,Z1506,Z1506⟩,⟨Z2574,(R (R Z7342 u24 24) u88 88),Z2574,Z2574⟩,Z3508⟩,⟨⟨Z809,(R Z4981 u36 36),Z809,Z809⟩,⟨(R Z1628 u24 24),Z6078,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2779 u38 38) u182 182),(R (R Z7674 u24 24) u88 88),(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z176,(R Z4436 u42 42),Z176,Z176⟩,⟨(R Z1036 u88 88),Z5165,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2211,Z6792,Z2211,Z2211⟩,Z3089⟩,⟨⟨(R u27 Z522 27),Z4716,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),Z5431,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2421,Z7059,Z2421,Z2421⟩,Z3268⟩,⟨⟨Z701,(R (R Z4866 u8 8) u36 36),Z701,Z701⟩,⟨Z1528,(R (R Z5757 u36 36) u42 42),Z1528,Z1528⟩,⟨(R u119 Z2639 119),(R (R Z7428 u24 24) u88 88),(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3579⟩,⟨⟨Z826,Z5010,Z826,Z826⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6248 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u119 Z2852 119),(R Z7804 u104 104),(R u119 Z2852 119),(R u119 Z2852 119)⟩,Z4080⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4516 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1114,(R Z5199 u42 42),Z1114,Z1114⟩,⟨(R u37 Z2281 37),Z6877,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 Z579 10),(R (R Z4759 u8 8) u42 42),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u27 Z1401 27),(R (R Z5542 u36 36) u42 42),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2442 44),(R (R Z7115 u24 24) u88 88),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3284⟩,⟨⟨Z733,(R Z4902 u8 8),Z733,Z733⟩,⟨Z1545,(R Z5793 u42 42),Z1545,Z1545⟩,⟨Z2676,(R (R Z7506 u24 24) u88 88),Z2676,Z2676⟩,Z3780⟩,⟨⟨Z910,Z5060,Z910,Z910⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R (R Z6461 u24 24) u88 88) u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2896,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z5103,Z934,Z934⟩,⟨(R u119 (R u101 Z1996 101) 119),Z6587,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,(R u57 Z2948 57)⟩,⟨⟨Z334,(R Z4596 u42 42),Z334,Z334⟩,⟨(R u119 Z1193 119),(R Z5354 u42 42),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6948,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,Z3198⟩,⟨⟨(R Z666 u69 69),(R Z4811 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1477,Z5640,Z1477,Z1477⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7299 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3310⟩,⟨⟨Z776,Z4934,Z776,Z776⟩,⟨(R u91 Z1584 91),(R (R Z5984 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2699,(R (R (R Z7652 u24 24) u88 88) u104 104),Z2699,Z2699⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1011 u24 24),Z5135,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2112,(R (R Z6736 u24 24) u88 88),Z2112,Z2112⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z443 65),Z4668,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1355,(R Z5387 u42 42),Z1355,Z1355⟩,⟨Z2389,(R Z7010 u104 104),Z2389,Z2389⟩,(R u119 Z3239 119)⟩,⟨⟨(R u10 Z683 10),(R (R Z4849 u8 8) u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1510,Z5699,Z1510,Z1510⟩,⟨(R Z2588 u98 98),(R Z7371 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3515⟩,⟨⟨Z813,Z4985,Z813,Z813⟩,⟨Z1635,Z6088,Z1635,Z1635⟩,⟨Z2797,(R (R Z7679 u24 24) u88 88),Z2797,Z2797⟩,(R Z4020 u8 8)⟩⟩,⟨⟨⟨Z182,Z4456,Z182,Z182⟩,⟨(R Z1041 u88 88),Z5172,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2220 u108 108),(R (R (R Z6821 u24 24) u88 88) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z544 91),Z4732,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z5439,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2430,(R Z7074 u104 104),Z2430,Z2430⟩,Z3272⟩,⟨⟨Z711,(R (R Z4872 u8 8) u42 42),Z711,Z711⟩,⟨Z1532,(R Z5761 u36 36),Z1532,Z1532⟩,⟨Z2649,(R (R Z7433 u24 24) u88 88),Z2649,Z2649⟩,Z3594⟩,⟨⟨(R u65 Z859 65),(R Z5017 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R Z6302 u24 24) u88 88),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u119 (R Z2856 u117 117) 119),(R Z7809 u104 104),(R u119 (R Z2856 u117 117) 119),(R u119 (R Z2856 u117 117) 119)⟩,Z4096⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z4532,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1128 85),Z5239,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z2304 101),(R Z6893 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3173⟩,⟨⟨Z608,(R Z4767 u8 8),Z608,Z608⟩,⟨(R u91 Z1421 91),Z5587,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),Z7139,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3294⟩,⟨⟨Z752,Z4907,Z752,Z752⟩,⟨Z1549,(R Z5814 u42 42),Z1549,Z1549⟩,⟨Z2681,(R (R Z7511 u24 24) u88 88),Z2681,Z2681⟩,Z3789⟩,⟨⟨Z916,Z5066,Z916,Z916⟩,⟨(R u37 Z1879 37),(R (R Z6469 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2925 57),Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4228,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z923,Z5075,Z923,Z923⟩,⟨(R u101 Z1895 101),(R (R Z6476 u24 24) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z294 u69 69),Z4552,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1139,(R Z5269 u36 36),Z1139,Z1139⟩,⟨(R u101 Z2316 101),(R (R Z6920 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3181⟩,⟨⟨Z618,(R Z4778 u8 8),Z618,Z618⟩,⟨(R u91 Z1426 91),Z5595,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2452 44),(R Z7147 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3299⟩,⟨⟨Z758,Z4915,Z758,Z758⟩,⟨(R u27 Z1554 27),Z5851,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2687,Z7538,Z2687,Z2687⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4312,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z954 27),(R Z5117 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),(R Z6618 u104 104),(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,(R u121 Z2973 121)⟩,⟨⟨Z380,(R Z4620 u42 42),Z380,Z380⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5370,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2367,(R (R Z6973 u24 24) u88 88),Z2367,Z2367⟩,Z3204⟩,⟨⟨(R u10 Z672 10),(R Z4834 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1496,(R Z5665 u36 36),Z1496,Z1496⟩,⟨Z2541,(R (R Z7332 u24 24) u88 88),Z2541,Z2541⟩,Z3315⟩,⟨⟨Z787,Z4949,Z787,Z787⟩,⟨(R u91 Z1592 91),Z6038,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2764,(R (R Z7659 u24 24) u88 88),Z2764,Z2764⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4404,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1018,(R Z5153 u36 36),Z1018,Z1018⟩,⟨(R (R Z2168 u74 74) u98 98),Z6770,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z4688,(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u27 Z1371 27),Z5404,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2412,Z7023,Z2412,Z2412⟩,(R u119 Z3251 119)⟩,⟨⟨(R u10 Z688 10),(R Z4858 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1515,(R Z5714 u36 36),Z1515,Z1515⟩,⟨Z2594,Z7392,Z2594,Z2594⟩,Z3568⟩,⟨⟨Z819,(R Z4993 u42 42),Z819,Z819⟩,⟨(R Z1653 u88 88),(R Z6138 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7719,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,(R Z4040 u8 8)⟩⟩,⟨⟨⟨Z188,(R Z4476 u36 36),Z188,Z188⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5179,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u44 Z2233 44),(R (R Z6828 u24 24) u88 88),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z555 91),(R (R Z4742 u8 8) u42 42),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),Z5457,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,Z7094,Z2435,Z2435⟩,Z3277⟩,⟨⟨(R Z719 u74 74),(R Z4886 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1537,(R Z5774 u36 36),Z1537,Z1537⟩,⟨Z2658,Z7476,Z2658,Z2658⟩,Z3616⟩,⟨⟨Z883,Z5029,Z883,Z883⟩,⟨Z1813,Z6388,Z1813,Z1813⟩,⟨Z2873,Z7836,Z2873,Z2873⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4264,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z5082,Z927,Z927⟩,⟨(R u37 Z1959 37),(R (R Z6490 u24 24) u88 88),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4568 u36 36),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1148,(R Z5275 u36 36),Z1148,Z1148⟩,⟨Z2325,Z6928,Z2325,Z2325⟩,Z3187⟩,⟨⟨(R Z644 u141 141),(R (R Z4789 u8 8) u36 36),(R Z644 u141 141),(R Z644 u141 141)⟩,⟨(R u91 Z1430 91),Z5606,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2465,Z7160,Z2465,Z2465⟩,Z3303⟩,⟨⟨Z768,Z4921,Z768,Z768⟩,⟨(R u27 Z1564 27),Z5857,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2691,(R (R Z7634 u24 24) u88 88),Z2691,Z2691⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4332 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z973 91),Z5123,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6717,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4640,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5375 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2376 u102 102),(R (R Z6978 u24 24) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3208⟩,⟨⟨(R u10 Z676 10),(R Z4838 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1503,(R Z5674 u42 42),Z1503,Z1503⟩,⟨Z2563,(R (R Z7338 u24 24) u88 88),Z2563,Z2563⟩,Z3456⟩,⟨⟨Z806,Z4967,Z806,Z806⟩,⟨Z1606,Z6066,Z1606,Z1606⟩,⟨(R (R Z2774 u38 38) u182 182),(R (R (R Z7664 u24 24) u88 88) u104 104),(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z173,Z4424,Z173,Z173⟩,⟨Z1030,(R Z5158 u42 42),Z1030,Z1030⟩,⟨(R u44 Z2177 44),(R (R Z6781 u24 24) u88 88),(R u44 Z2177 44),(R u44 Z2177 44)⟩,(R u44 Z3066 44)⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z4704,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1380 91),Z5412,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2417,Z7030,Z2417,Z2417⟩,Z3265⟩,⟨⟨Z695,(R (R Z4863 u8 8) u36 36),Z695,Z695⟩,⟨Z1519,Z5737,Z1519,Z1519⟩,⟨(R u119 Z2627 119),(R (R Z7423 u24 24) u88 88),(R u119 Z2627 119),(R u119 Z2627 119)⟩,Z3575⟩,⟨⟨Z823,Z4997,Z823,Z823⟩,⟨(R Z1657 u88 88),Z6168,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u119 Z2841 119),Z7783,(R u119 Z2841 119),(R u119 Z2841 119)⟩,Z4060⟩⟩,⟨⟨⟨Z192,Z4504,Z192,Z192⟩,⟨Z1095,Z5188,Z1095,Z1095⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R Z6858 u104 104),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,(R u121 Z3138 121)⟩,⟨⟨Z565,(R Z4756 u8 8),Z565,Z565⟩,⟨(R u27 Z1398 27),Z5516,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2439,(R (R Z7112 u24 24) u88 88),Z2439,Z2439⟩,Z3281⟩,⟨⟨Z724,(R Z4898 u8 8),Z724,Z724⟩,⟨Z1541,(R Z5780 u36 36),Z1541,Z1541⟩,⟨(R (R Z2668 u36 36) u180 180),(R (R Z7501 u24 24) u88 88),(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩,Z3718⟩,⟨⟨Z901,Z5040,Z901,Z901⟩,⟨Z1854,(R (R Z6457 u24 24) u88 88),Z1854,Z1854⟩,(R u119 Z2886 119),(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4280 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z5090,Z931,Z931⟩,⟨(R u37 Z1971 37),(R Z6572 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z324 u8 8) u135 135),(R Z4584 u36 36),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5327,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R Z6938 u104 104),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,Z3195⟩,⟨⟨Z657,(R Z4802 u8 8),Z657,Z657⟩,⟨Z1470,(R Z5613 u36 36),Z1470,Z1470⟩,⟨(R (R Z2483 u104 104) u108 108),Z7167,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3307⟩,⟨⟨Z773,Z4930,Z773,Z773⟩,⟨(R u27 Z1571 27),Z5966,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2695,(R (R Z7639 u24 24) u88 88),Z2695,Z2695⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4352,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,Z5131,Z985,Z985⟩,⟨(R u121 Z2102 121),Z6725,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z406,Z4656,Z406,Z406⟩,⟨Z1344,(R Z5379 u36 36),Z1344,Z1344⟩,⟨(R Z2381 u102 102),(R Z7001 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3233 u55 55)⟩,⟨⟨Z680,(R Z4843 u8 8),Z680,Z680⟩,⟨Z1507,Z5688,Z1507,Z1507⟩,⟨Z2578,Z7347,Z2578,Z2578⟩,Z3509⟩,⟨⟨Z810,(R Z4982 u42 42),Z810,Z810⟩,⟨Z1629,Z6080,Z1629,Z1629⟩,⟨Z2790,(R (R Z7675 u24 24) u88 88),Z2790,Z2790⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z179,Z4440,Z179,Z179⟩,⟨(R Z1037 u88 88),Z5167,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2214,Z6800,Z2214,Z2214⟩,Z3091⟩,⟨⟨(R u27 Z529 27),Z4720,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1384 91),Z5432,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2424,(R Z7060 u104 104),Z2424,Z2424⟩,Z3269⟩,⟨⟨Z705,(R (R Z4867 u8 8) u36 36),Z705,Z705⟩,⟨Z1529,(R (R Z5758 u36 36) u42 42),Z1529,Z1529⟩,⟨Z2644,(R (R Z7429 u24 24) u88 88),Z2644,Z2644⟩,Z3589⟩,⟨⟨Z827,(R (R Z5012 u36 36) u42 42),Z827,Z827⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6250,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u119 (R Z2853 u117 117) 119),(R Z7805 u104 104),(R u119 (R Z2853 u117 117) 119),(R u119 (R Z2853 u117 117) 119)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4520 u42 42),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1115,Z5201,Z1115,Z1115⟩,⟨(R u37 Z2284 37),Z6886,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4761 u8 8),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1402 27),(R Z5543 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2443,(R (R Z7117 u24 24) u88 88),Z2443,Z2443⟩,Z3291⟩,⟨⟨Z739,(R Z4903 u8 8),Z739,Z739⟩,⟨Z1546,(R Z5799 u42 42),Z1546,Z1546⟩,⟨Z2677,(R (R Z7507 u24 24) u88 88),Z2677,Z2677⟩,Z3783⟩,⟨⟨Z911,Z5061,Z911,Z911⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R (R Z6462 u24 24) u88 88) u104 104),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R (R Z2911 u88 88) u104 104),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4296,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z5107,Z935,Z935⟩,⟨(R u101 Z1997 101),Z6588,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z348 u69 69),(R Z4600 u42 42),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u119 Z1194 119),Z5356,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2358,Z6950,Z2358,Z2358⟩,Z3199⟩,⟨⟨(R Z668 u69 69),(R Z4826 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1481 85),Z5644,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u57 Z2490 57),Z7301,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3311⟩,⟨⟨Z777,Z4935,Z777,Z777⟩,⟨(R u91 Z1585 91),(R Z5998 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,(R (R Z7654 u24 24) u88 88),Z2753,Z2753⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4368,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1012 u24 24),Z5136,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6740 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z447 65),Z4672,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1356 u74 74),(R Z5388 u42 42),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2392,(R Z7011 u104 104),Z2392,Z2392⟩,Z3240⟩,⟨⟨(R u10 Z684 10),(R Z4852 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1511,(R (R Z5708 u36 36) u42 42),Z1511,Z1511⟩,⟨(R Z2590 u98 98),(R Z7372 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3539⟩,⟨⟨Z815,Z4986,Z815,Z815⟩,⟨Z1642,Z6090,Z1642,Z1642⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7681 u24 24) u88 88),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,(R Z4024 u8 8)⟩⟩,⟨⟨⟨Z184,Z4460,Z184,Z184⟩,⟨(R u85 Z1069 85),Z5173,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z2221 u108 108),(R (R Z6823 u24 24) u88 88),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z546 91),(R Z4733 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),Z5441,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2431,Z7076,Z2431,Z2431⟩,Z3273⟩,⟨⟨Z712,(R (R Z4874 u8 8) u42 42),Z712,Z712⟩,⟨Z1533,(R Z5762 u36 36),Z1533,Z1533⟩,⟨Z2651,Z7438,Z2651,Z2651⟩,Z3595⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5018 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1799,Z6336,Z1799,Z1799⟩,⟨(R u119 (R Z2858 u117 117) 119),(R Z7811 u104 104),(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩,Z4100⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z4536,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u85 Z1129 85),Z5240,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z2307 101),Z6895,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3174⟩,⟨⟨(R Z612 u74 74),(R Z4771 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1422 91),(R Z5588 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2448 44),Z7140,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3295⟩,⟨⟨Z753,Z4908,Z753,Z753⟩,⟨Z1550,Z5829,Z1550,Z1550⟩,⟨Z2682,Z7516,Z2682,Z2682⟩,Z3792⟩,⟨⟨Z918,Z5067,Z918,Z918⟩,⟨(R u37 Z1880 37),(R (R Z6470 u24 24) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2930 121),Z4188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4244,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z5076,Z924,Z924⟩,⟨(R u101 Z1898 101),(R (R Z6478 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z4556 u36 36) u42 42),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1140,(R Z5270 u36 36),Z1140,Z1140⟩,⟨(R u101 Z2317 101),Z6921,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3182⟩,⟨⟨Z621,(R Z4781 u8 8),Z621,Z621⟩,⟨(R u91 Z1427 91),Z5596,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2453 44),(R Z7148 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3300⟩,⟨⟨Z759,Z4916,Z759,Z759⟩,⟨(R u27 Z1558 27),Z5852,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2688,(R Z7540 u104 104),Z2688,Z2688⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4320,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u91 Z964 91),Z5119,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6660,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,(R u121 Z2974 121)⟩,⟨⟨Z381,Z4624,Z381,Z381⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5372,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2368,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2368,Z2368⟩,Z3205⟩,⟨⟨Z673,(R Z4835 u8 8),Z673,Z673⟩,⟨Z1500,(R Z5666 u36 36),Z1500,Z1500⟩,⟨(R u34 Z2553 34),(R (R Z7334 u24 24) u88 88),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3316⟩,⟨⟨Z796,Z4960,Z796,Z796⟩,⟨(R u91 Z1596 91),Z6044,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2766,(R (R (R Z7661 u24 24) u88 88) u104 104),Z2766,Z2766⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4408,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1019,(R Z5154 u36 36),Z1019,Z1019⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z6771 u104 104),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z4692,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1377 27),Z5405,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,Z7024,Z2414,Z2414⟩,(R u119 Z3257 119)⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4859 u8 8) u36 36) u42 42),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1516,Z5734,Z1516,Z1516⟩,⟨(R Z2616 u55 55),(R (R Z7399 u24 24) u88 88),(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3570⟩,⟨⟨Z820,Z4994,Z820,Z820⟩,⟨(R Z1654 u88 88),(R Z6140 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u119 Z2837 119),(R Z7770 u104 104),(R u119 Z2837 119),(R u119 Z2837 119)⟩,(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z189,Z4484,Z189,Z189⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5180,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u44 Z2242 44),Z6850,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z557 91),(R Z4751 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨(R u44 Z2436 44),(R (R Z7107 u24 24) u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3278⟩,⟨⟨(R Z720 u74 74),(R Z4887 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1538,(R Z5775 u36 36),Z1538,Z1538⟩,⟨Z2660,Z7478,Z2660,Z2660⟩,Z3617⟩,⟨⟨Z894,Z5030,Z894,Z894⟩,⟨Z1814,(R (R Z6449 u24 24) u88 88),Z1814,Z1814⟩,⟨Z2876,Z7839,Z2876,Z2876⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4268,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z5083,Z928,Z928⟩,⟨(R u37 Z1960 37),Z6512,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z300,(R Z4572 u36 36),Z300,Z300⟩,⟨(R (R (R Z1170 u21 21) u24 24) u55 55),(R Z5282 u42 42),(R (R (R Z1170 u21 21) u24 24) u55 55),(R (R (R Z1170 u21 21) u24 24) u55 55)⟩,⟨Z2329,Z6931,Z2329,Z2329⟩,Z3188⟩,⟨⟨Z647,(R Z4792 u8 8),Z647,Z647⟩,⟨Z1446,(R (R Z5608 u36 36) u42 42),Z1446,Z1446⟩,⟨Z2471,Z7162,Z2471,Z2471⟩,Z3304⟩,⟨⟨Z770,Z4924,Z770,Z770⟩,⟨(R u27 Z1565 27),Z5863,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2692,(R (R (R Z7635 u24 24) u88 88) u104 104),Z2692,Z2692⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4336 u42 42),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z977 91),Z5125,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R Z6719 u24 24) u88 88),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4644,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1307,(R Z5376 u36 36),Z1307,Z1307⟩,⟨(R Z2377 u102 102),(R (R Z6979 u24 24) u88 88),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3209⟩,⟨⟨(R u10 Z677 10),(R (R Z4839 u8 8) u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1504,(R Z5677 u42 42),Z1504,Z1504⟩,⟨Z2568,(R (R Z7339 u24 24) u88 88),Z2568,Z2568⟩,Z3463⟩,⟨⟨Z807,Z4979,Z807,Z807⟩,⟨Z1622,(R Z6070 u104 104),Z1622,Z1622⟩,⟨(R (R Z2776 u38 38) u182 182),(R (R (R Z7666 u24 24) u88 88) u104 104),(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z174,Z4428,Z174,Z174⟩,⟨Z1031,(R Z5161 u42 42),Z1031,Z1031⟩,⟨Z2196,(R Z6785 u104 104),Z2196,Z2196⟩,(R u44 Z3069 44)⟩,⟨⟨Z512,Z4708,Z512,Z512⟩,⟨(R u91 Z1381 91),Z5415,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z7031,Z2418,Z2418⟩,Z3266⟩,⟨⟨Z699,(R (R Z4864 u8 8) u36 36),Z699,Z699⟩,⟨Z1520,Z5751,Z1520,Z1520⟩,⟨(R u119 Z2632 119),(R (R Z7425 u24 24) u88 88),(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3577⟩,⟨⟨Z824,Z4999,Z824,Z824⟩,⟨(R Z1658 u88 88),(R (R Z6245 u24 24) u88 88),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u119 Z2849 119),Z7787,(R u119 Z2849 119),(R u119 Z2849 119)⟩,Z4072⟩⟩,⟨⟨⟨Z193,Z4508,Z193,Z193⟩,⟨Z1112,Z5190,Z1112,Z1112⟩,⟨Z2276,Z6869,Z2276,Z2276⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z576 10),(R Z4757 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1399 27),Z5525,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2440 44),(R (R Z7113 u24 24) u88 88),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3282⟩,⟨⟨Z726,(R Z4900 u8 8),Z726,Z726⟩,⟨Z1542,(R Z5783 u36 36),Z1542,Z1542⟩,⟨(R (R Z2670 u36 36) u180 180),(R (R Z7503 u24 24) u88 88),(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,Z3763⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5044,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6458 u24 24) u88 88),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u119 Z2887 119),(R Z4156 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4284,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,Z5091,Z932,Z932⟩,⟨(R u37 Z1973 37),Z6580,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2946⟩,⟨⟨Z331,(R Z4588 u36 36),Z331,Z331⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5340,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6940,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3196⟩,⟨⟨Z660,(R (R Z4803 u8 8) u36 36),Z660,Z660⟩,⟨(R u85 Z1475 85),(R Z5619 u42 42),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2485 u104 104),(R (R Z7295 u24 24) u88 88),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3308⟩,⟨⟨Z774,Z4931,Z774,Z774⟩,⟨(R u27 Z1572 27),(R (R Z5981 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2696,(R (R Z7640 u24 24) u88 88),Z2696,Z2696⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4356,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,Z5133,Z1005,Z1005⟩,⟨(R u121 Z2106 121),Z6726,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4660,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1351,(R Z5382 u42 42),Z1351,Z1351⟩,⟨Z2382,Z7004,Z2382,Z2382⟩,Z3234⟩,⟨⟨Z681,(R Z4846 u8 8),Z681,Z681⟩,⟨Z1508,Z5691,Z1508,Z1508⟩,⟨Z2580,(R Z7362 u104 104),Z2580,Z2580⟩,Z3510⟩,⟨⟨Z811,Z4983,Z811,Z811⟩,⟨(R Z1631 u24 24),Z6082,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2792,(R (R Z7677 u24 24) u88 88),Z2792,Z2792⟩,(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨Z180,Z4444,Z180,Z180⟩,⟨(R Z1038 u88 88),Z5169,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2217 u108 108),(R (R Z6818 u24 24) u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u27 Z531 27),Z4724,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z5436,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2427,Z7063,Z2427,Z2427⟩,Z3270⟩,⟨⟨Z706,(R (R Z4869 u8 8) u42 42),Z706,Z706⟩,⟨Z1530,(R (R Z5759 u36 36) u42 42),Z1530,Z1530⟩,⟨Z2647,(R (R Z7430 u24 24) u88 88),Z2647,Z2647⟩,Z3591⟩,⟨⟨Z828,(R Z5013 u36 36),Z828,Z828⟩,⟨Z1765,Z6276,Z1765,Z1765⟩,⟨(R u119 (R Z2854 u117 117) 119),(R Z7807 u104 104),(R u119 (R Z2854 u117 117) 119),(R u119 (R Z2854 u117 117) 119)⟩,(R Z4088 u42 42)⟩⟩,⟨⟨⟨Z247,Z4524,Z247,Z247⟩,⟨(R u85 Z1126 85),Z5205,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z2285 37),Z6887,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3158⟩,⟨⟨(R u44 Z583 44),(R Z4765 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1403 27),(R Z5544 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2444,Z7122,Z2444,Z2444⟩,Z3292⟩,⟨⟨Z747,Z4904,Z747,Z747⟩,⟨Z1547,(R Z5805 u42 42),Z1547,Z1547⟩,⟨Z2679,(R (R Z7508 u24 24) u88 88),Z2679,Z2679⟩,Z3784⟩,⟨⟨Z913,(R Z5063 u36 36),Z913,Z913⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z6463 u24 24) u88 88) u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u57 Z2915 57),Z4176⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4300,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z936,Z5108,Z936,Z936⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6590,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z349 u69 69),(R Z4608 u42 42),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5360,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2361,(R Z6951 u104 104),Z2361,Z2361⟩,Z3200⟩,⟨⟨(R Z669 u69 69),(R Z4827 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1482 85),Z5656,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2516 121),(R (R Z7308 u24 24) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3312⟩,⟨⟨Z778,Z4939,Z778,Z778⟩,⟨(R u91 Z1586 91),Z6010,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2755,(R (R Z7655 u24 24) u88 88),Z2755,Z2755⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4380,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1013,Z5141,Z1013,Z1013⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6742,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z450 65),Z4676,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1357 u74 74),Z5398,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2401,(R Z7012 u104 104),Z2401,Z2401⟩,(R u119 Z3245 119)⟩,⟨⟨Z685,(R Z4855 u8 8),Z685,Z685⟩,⟨Z1512,(R Z5709 u36 36),Z1512,Z1512⟩,⟨(R Z2591 u98 98),(R Z7373 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3540⟩,⟨⟨Z816,Z4988,Z816,Z816⟩,⟨Z1644,(R (R Z6121 u24 24) u88 88),Z1644,Z1644⟩,⟨(R Z2801 u117 117),(R (R Z7682 u24 24) u88 88),(R Z2801 u117 117),(R Z2801 u117 117)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z185,Z4464,Z185,Z185⟩,⟨(R u85 Z1070 85),Z5175,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2222,(R (R Z6824 u24 24) u88 88),Z2222,Z2222⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z548 91),(R Z4736 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z5443,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2432,(R (R Z7083 u24 24) u88 88),Z2432,Z2432⟩,Z3274⟩,⟨⟨Z713,(R Z4876 u8 8),Z713,Z713⟩,⟨Z1534,(R Z5765 u36 36),Z1534,Z1534⟩,⟨Z2652,(R Z7453 u104 104),Z2652,Z2652⟩,Z3596⟩,⟨⟨(R u65 Z866 65),(R Z5021 u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1808,Z6348,Z1808,Z1808⟩,⟨Z2859,(R Z7812 u104 104),Z2859,Z2859⟩,Z4108⟩⟩,⟨⟨⟨Z284,Z4540,Z284,Z284⟩,⟨(R u85 Z1130 85),Z5241,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z2310 101),Z6897,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3178⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4772 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1423 91),(R Z5589 u42 42),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2449,Z7141,Z2449,Z2449⟩,Z3296⟩,⟨⟨Z754,Z4909,Z754,Z754⟩,⟨Z1551,Z5847,Z1551,Z1551⟩,⟨Z2684,(R Z7531 u104 104),Z2684,Z2684⟩,Z3828⟩,⟨⟨Z920,Z5070,Z920,Z920⟩,⟨(R u37 Z1885 37),(R (R Z6472 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2931 121),Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z4252,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z925,(R Z5078 u36 36),Z925,Z925⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R (R Z6480 u24 24) u88 88),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4560 u36 36),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1141,(R Z5271 u36 36),Z1141,Z1141⟩,⟨(R u101 Z2320 101),(R Z6924 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3184⟩,⟨⟨(R Z640 u141 141),(R Z4782 u8 8),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u91 Z1428 91),(R Z5598 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,(R Z7149 u104 104),Z2455,Z2455⟩,Z3301⟩,⟨⟨Z760,Z4918,Z760,Z760⟩,⟨(R u27 Z1559 27),Z5853,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2689,(R Z7541 u104 104),Z2689,Z2689⟩,Z3860⟩⟩,⟨⟨⟨Z88,Z4324,Z88,Z88⟩,⟨(R u91 Z967 91),Z5120,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6688,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,(R u121 Z2975 121)⟩,⟨⟨Z384,Z4628,Z384,Z384⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5373 u36 36) u42 42),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2371,(R (R Z6976 u24 24) u88 88),Z2371,Z2371⟩,Z3206⟩,⟨⟨Z674,(R Z4836 u8 8),Z674,Z674⟩,⟨Z1501,(R Z5669 u36 36),Z1501,Z1501⟩,⟨(R u34 Z2557 34),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3339⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z4962,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u91 Z1597 91),(R (R Z6054 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2768,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2768,Z2768⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4412,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1025,(R Z5155 u36 36),Z1025,Z1025⟩,⟨Z2170,Z6773,Z2170,Z2170⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z4696,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1378 91),Z5408,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,Z7026,Z2415,Z2415⟩,Z3260⟩,⟨⟨(R u10 Z690 10),(R (R Z4861 u8 8) u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1517,Z5735,Z1517,Z1517⟩,⟨(R u119 Z2621 119),Z7400,(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3572⟩,⟨⟨Z821,Z4995,Z821,Z821⟩,⟨Z1655,Z6150,Z1655,Z1655⟩,⟨(R u119 Z2839 119),(R Z7772 u104 104),(R u119 Z2839 119),(R u119 Z2839 119)⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z190,Z4488,Z190,Z190⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5184,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z6855,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z558 91),(R Z4753 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R (R Z5464 u36 36) u42 42),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2437,(R (R Z7109 u24 24) u88 88),Z2437,Z2437⟩,Z3279⟩,⟨⟨(R Z722 u74 74),(R Z4888 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1539,(R Z5776 u36 36),Z1539,Z1539⟩,⟨Z2662,Z7480,Z2662,Z2662⟩,Z3619⟩,⟨⟨Z896,Z5034,Z896,Z896⟩,⟨Z1815,(R (R Z6450 u24 24) u88 88),Z1815,Z1815⟩,⟨(R Z2880 u55 55),Z7843,(R Z2880 u55 55),(R Z2880 u55 55)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4272,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z5085,Z929,Z929⟩,⟨(R u37 Z1962 37),Z6514,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z322 u8 8) u135 135),(R Z4576 u36 36),(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R (R Z1173 u24 24) u55 55),Z5293,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z2345,(R (R Z6934 u24 24) u88 88),Z2345,Z2345⟩,Z3192⟩,⟨⟨Z648,(R Z4800 u8 8),Z648,Z648⟩,⟨Z1447,(R Z5609 u36 36),Z1447,Z1447⟩,⟨Z2477,Z7163,Z2477,Z2477⟩,Z3305⟩,⟨⟨Z771,Z4925,Z771,Z771⟩,⟨(R u27 Z1566 27),Z5954,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2693,(R (R Z7637 u24 24) u88 88),Z2693,Z2693⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4344,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),Z5127,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2093 121),Z6722,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4648,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u10 Z1324 10),(R Z5377 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2379 u102 102),(R (R Z6981 u24 24) u88 88),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3210⟩,⟨⟨(R u10 Z678 10),(R (R Z4840 u8 8) u42 42),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1505,Z5680,Z1505,Z1505⟩,⟨Z2571,(R (R Z7340 u24 24) u88 88),Z2571,Z2571⟩,Z3465⟩,⟨⟨Z808,Z4980,Z808,Z808⟩,⟨(R Z1627 u24 24),(R Z6072 u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2778 u38 38) u182 182),(R (R Z7673 u24 24) u88 88),(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z175,(R Z4432 u36 36),Z175,Z175⟩,⟨Z1035,(R Z5163 u42 42),Z1035,Z1035⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,Z3074⟩,⟨⟨(R u27 Z518 27),Z4712,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z5417,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2420,(R (R Z7056 u24 24) u88 88),Z2420,Z2420⟩,Z3267⟩,⟨⟨Z700,(R (R Z4865 u8 8) u36 36),Z700,Z700⟩,⟨Z1527,(R (R Z5754 u36 36) u42 42),Z1527,Z1527⟩,⟨(R u119 Z2633 119),(R (R (R Z7426 u24 24) u88 88) u104 104),(R u119 Z2633 119),(R u119 Z2633 119)⟩,Z3578⟩,⟨⟨Z825,Z5000,Z825,Z825⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6246 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u119 Z2850 119),(R Z7803 u104 104),(R u119 Z2850 119),(R u119 Z2850 119)⟩,Z4076⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4512,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1113,Z5191,Z1113,Z1113⟩,⟨(R u37 Z2278 37),Z6875,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4758 u8 8) u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1400 27),Z5529,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2441 44),(R (R Z7114 u24 24) u88 88),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3283⟩,⟨⟨Z728,(R Z4901 u8 8),Z728,Z728⟩,⟨Z1544,(R Z5789 u42 42),Z1544,Z1544⟩,⟨Z2675,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2675,Z2675⟩,Z3776⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z5048,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z6460 u24 24) u88 88),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u119 Z2890 119),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4288,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z5100,Z933,Z933⟩,⟨(R u101 Z1995 101),Z6584,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z332,(R Z4592 u42 42),Z332,Z332⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5349,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R Z6947 u24 24) u88 88),(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,Z3197⟩,⟨⟨(R Z665 u69 69),(R (R Z4804 u8 8) u42 42),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1476,Z5636,Z1476,Z1476⟩,⟨(R (R Z2486 u104 104) u108 108),Z7296,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3309⟩,⟨⟨Z775,Z4932,Z775,Z775⟩,⟨(R u91 Z1580 91),(R (R Z5982 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2698,(R (R Z7642 u24 24) u88 88),Z2698,Z2698⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4360,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,Z5134,Z1009,Z1009⟩,⟨(R u121 Z2109 121),Z6727,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2998⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4664,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1354 u74 74),(R Z5383 u42 42),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2388,Z7005,Z2388,Z2388⟩,(R Z3236 u55 55)⟩,⟨⟨(R u10 Z682 10),(R Z4847 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1509,Z5695,Z1509,Z1509⟩,⟨Z2585,Z7366,Z2585,Z2585⟩,Z3512⟩,⟨⟨Z812,Z4984,Z812,Z812⟩,⟨(R Z1632 u24 24),Z6086,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2794,(R (R Z7678 u24 24) u88 88),Z2794,Z2794⟩,(R (R Z4016 u8 8) u42 42)⟩⟩,⟨⟨⟨Z181,Z4448,Z181,Z181⟩,⟨(R Z1040 u88 88),Z5170,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2219 u108 108),(R (R Z6820 u24 24) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3100⟩,⟨⟨(R u91 Z541 91),Z4728,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),Z5437,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2429,(R (R Z7070 u24 24) u88 88),Z2429,Z2429⟩,Z3271⟩,⟨⟨Z707,(R (R Z4870 u8 8) u42 42),Z707,Z707⟩,⟨Z1531,(R (R Z5760 u36 36) u42 42),Z1531,Z1531⟩,⟨Z2648,(R (R Z7431 u24 24) u88 88),Z2648,Z2648⟩,Z3593⟩,⟨⟨Z829,(R Z5014 u36 36),Z829,Z829⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R Z6301 u24 24) u88 88),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R u119 (R Z2855 u117 117) 119),(R Z7808 u104 104),(R u119 (R Z2855 u117 117) 119),(R u119 (R Z2855 u117 117) 119)⟩,Z4092⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z4528,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1127 85),Z5235,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z2291 37),(R (R Z6889 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3172⟩,⟨⟨Z596,(R Z4766 u8 8),Z596,Z596⟩,⟨(R u27 Z1404 27),Z5567,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2446 44),Z7124,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3293⟩,⟨⟨Z751,Z4905,Z751,Z751⟩,⟨Z1548,(R Z5809 u42 42),Z1548,Z1548⟩,⟨Z2680,(R (R Z7509 u24 24) u88 88),Z2680,Z2680⟩,Z3786⟩,⟨⟨Z914,Z5065,Z914,Z914⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z6464 u24 24) u88 88) u104 104),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R u57 Z2923 57),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4304,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),Z5115,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1999 101),(R Z6606 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z350 u69 69),(R Z4612 u42 42),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5363 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2362,Z6954,Z2362,Z2362⟩,Z3201⟩,⟨⟨(R Z670 u69 69),(R (R Z4828 u8 8) u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1489,Z5661,Z1489,Z1489⟩,⟨(R u121 Z2529 121),(R Z7312 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3313⟩,⟨⟨Z780,Z4940,Z780,Z780⟩,⟨(R u91 Z1590 91),Z6018,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2757,(R (R Z7656 u24 24) u88 88),Z2757,Z2757⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4384 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u24 24),(R Z5150 u36 36),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6747,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z455 u74 74),Z4680,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1358 u74 74),Z5401,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2404 u175 175),(R Z7015 u104 104),(R Z2404 u175 175),(R Z2404 u175 175)⟩,(R u119 Z3246 119)⟩,⟨⟨Z686,(R Z4856 u8 8),Z686,Z686⟩,⟨Z1513,(R Z5710 u36 36),Z1513,Z1513⟩,⟨(R Z2592 u98 98),(R Z7376 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3563⟩,⟨⟨Z817,Z4991,Z817,Z817⟩,⟨Z1648,(R (R Z6122 u24 24) u88 88),Z1648,Z1648⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z7686 u24 24) u88 88),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z186,Z4468,Z186,Z186⟩,⟨(R u85 Z1073 85),Z5176,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u44 Z2229 44),(R (R Z6825 u24 24) u88 88),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3105⟩,⟨⟨(R u91 Z550 91),(R Z4738 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z5447,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2433,(R Z7087 u104 104),Z2433,Z2433⟩,Z3275⟩,⟨⟨Z717,(R Z4882 u8 8),Z717,Z717⟩,⟨Z1535,(R Z5766 u36 36),Z1535,Z1535⟩,⟨Z2654,(R Z7462 u104 104),Z2654,Z2654⟩,Z3614⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5022 u42 42),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1811,(R (R Z6354 u24 24) u88 88),Z1811,Z1811⟩,⟨Z2870,Z7833,Z2870,Z2870⟩,Z4112⟩⟩,⟨⟨⟨Z285,Z4544,Z285,Z285⟩,⟨(R u85 Z1131 85),Z5244,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2311 101),Z6898,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3179⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4776 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1424 91),Z5591,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2450,Z7142,Z2450,Z2450⟩,Z3297⟩,⟨⟨Z755,Z4910,Z755,Z755⟩,⟨Z1552,Z5849,Z1552,Z1552⟩,⟨Z2685,Z7533,Z2685,Z2685⟩,Z3829⟩,⟨⟨Z921,Z5071,Z921,Z921⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R Z6473 u24 24) u88 88),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,(R u121 Z2932 121),Z4212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24359 ok24359)
