import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30183 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178833) (lf 90119) (lf 90119)) (node (lf 6778429481) (lf 8264916056523206393896) (lf 6778429481) (lf 6778429481)) (node (lf 745551) (lf 130849870561360) (lf 745551) (lf 745551)) (node (lf 140203773485287) (lf 9445732842930482954254) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 25840603750407) (lf 3178881) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304007577741) (lf 1135039062526099552) (lf 130304007577741) (lf 130304007577741)) (node (lf 135254830145746) (lf 693629114103578632) (lf 135254830145746) (lf 135254830145746)) (node (lf 2040055) (lf 1044919782925189146) (lf 2040055) (lf 2040055))) (node (node (lf 84626873552489231146975240) (lf 963877535526600768) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1098979476296319124) (lf 98415820800014) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 70925010329693) (lf 8190993956846249820172) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841401) (lf 1071953475719970864) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 990879889489035404) (lf 138550948364346) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389042205) (lf 96765009772592) (lf 8389042205) (lf 8389042205)) (node (lf 128108608659625) (lf 9445732841830971326476) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326229) (lf 1071986461069115472) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3178845) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 1026930677746794540) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 15972810803) (lf 15906611405) (lf 15906611405)) (node (lf 132507057856689) (lf 792714902975676436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 105015240155279) (lf 98415418064904) (lf 105015240155279) (lf 105015240155279)) (node (lf 16846151899) (lf 9445453616455050592264) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 8560289133987883630618) (lf 8389615675) (lf 8389615675))) (node (node (lf 828746454143238280) (lf 1117015865977405536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466519) (lf 135799618797588) (lf 1466519) (lf 1466519)) (node (lf 1153045214564941984) (lf 6493947545257412608012) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358969537) (lf 8560289146082511536176) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122606352326811) (lf 17047289982) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575611) (lf 1112518862144634928) (lf 12953575611) (lf 12953575611)) (node (lf 1925227) (lf 6493947546356924235790) (lf 1925227) (lf 1925227)) (node (lf 3293473) (lf 140753327095916) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 128105521225897) (lf 131954818580532) (lf 128105521225897) (lf 128105521225897)) (node (lf 14966972559) (lf 5239505895649074839560) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 990873288056635412) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 878296496611885096) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369121227842879528) (lf 1071931486091722760) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 139103322218709) (lf 1152996279988043784) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492573) (lf 10738073632) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18143888236565) (lf 123155503644696) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639529) (lf 98416626024474) (lf 8120639529) (lf 8120639529)) (node (lf 958565) (lf 9445453618654073847820) (lf 958565) (lf 958565)) (node (lf 3195139) (lf 17180917830) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 6641539521041959993372) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575969) (lf 127550328717363) (lf 8657575969) (lf 8657575969)) (node (lf 1639378441399517284) (lf 8191147080333092323342) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3326257))) (node (node (node (lf 900812294652502150) (lf 3375481) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128655344107682) (lf 9371981922920320254016) (lf 128655344107682) (lf 128655344107682)) (node (lf 6241820755) (lf 8190993954647226564616) (lf 6241820755) (lf 6241820755)) (node (lf 16980582645) (lf 8781650059574266019860) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893331) (lf 1026927929101942830) (lf 10268893331) (lf 10268893331)) (node (lf 1080969475564863656) (lf 9395658764) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 69825364451359) (lf 8781641045777941495816) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153060609606910172) (lf 8781641058972081029152) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1946329101) (lf 16107503656) (lf 1946329101) (lf 1946329101)) (node (lf 12819325083) (lf 98417028759584) (lf 12819325083) (lf 12819325083)) (node (lf 131407277777123) (lf 999876089399083020) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195149) (lf 14898937936) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454621) (lf 9298023790048298139676) (lf 123708011454621) (lf 123708011454621)) (node (lf 1728707) (lf 120952453726259) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1062927584633421838) (lf 1957999) (lf 1957999)) (lf 3547567)))) (node (node (node (node (lf 1161947396767301638) (lf 3293521) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 1315106070263562274) (lf 1035937876733116456) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 1486246157188972554) (lf 140746079264848) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 9372026984762366017710) (lf 693635711844433940) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95668115988614) (lf 13087506460) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026184060967) (lf 135805524607027) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794139) (lf 8559982879317617229832) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 10335420442) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598984) (lf 131954483134528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466967) (lf 12013649934) (lf 466967) (lf 466967)) (node (lf 70925010329633) (lf 9445372553860781031436) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023808577) (lf 1044931877553176624) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18144022421519) (lf 125357211287616) (lf 18144022421519) (lf 18144022421519)) (node (lf 11658900736126495391772) (lf 96765009854512) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 136905372803301) (lf 8781713105571002810380) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424537) (lf 127558113624156) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 1080980470344876076) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 1112511168515915868) (lf 1695823) (lf 1695823)) (node (lf 1085498367919587504) (lf 8191147083631627206676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 1966275) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 135798813491208) (lf 16040452263) (lf 16040452263)) (node (lf 1810525) (lf 8117360100739585015816) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 8781713113267584204826) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590831888008332066826) (lf 131956697751652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1368215) (lf 990873288056397844) (lf 1368215) (lf 1368215)) (node (lf 6913040483) (lf 8117261023746805940236) (lf 6913040483) (lf 6913040483)) (node (lf 141304224686305) (lf 655430) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 122606352326799) (lf 16107995236) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 1153018270220443696) (lf 12819325103) (lf 12819325103)) (node (lf 7449960547) (lf 8191048001141289992206) (lf 7449960547) (lf 7449960547)) (node (lf 3227941) (lf 8707908158857985982556) (lf 3227941) (lf 3227941)))) (node (node (node (lf 145137145552902) (lf 3309933) (lf 145137145552902) (lf 145137145552902)) (node (lf 1044936280432255142) (lf 1135039059573309492) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 184724396580942) (lf 630578719991365640) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023603) (lf 1071938082557263892) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309074) (lf 109964250382376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783081) (lf 666609718650896396) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298167940976811344076) (lf 1044909887320621064) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389501021) (lf 1062937480238071840) (lf 8389501021) (lf 8389501021))) (node (node (lf 15944730714125) (lf 13423050780) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 16577151002) (lf 12416622745) (lf 12416622745)) (node (lf 1099008067021611234) (lf 8191147079233580695564) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3326211) (lf 1071977664975962182) (lf 3326211) (lf 3326211))) (node (node (lf 53328528777241) (lf 7822194192156302082076) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744817) (lf 130849266253875) (lf 141300197744817) (lf 141300197744817)) (node (lf 1639378441399468076) (lf 78070694854670) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3473719))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 3288702989) (lf 1144037464077221984) (lf 3288702989) (lf 3288702989)) (node (lf 7852433429) (lf 5682263782215928414216) (lf 7852433429) (lf 7852433429)) (node (lf 16980549861) (lf 720660607472500762) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 109964250480692) (lf 10671546515) (lf 10671546515)) (node (lf 417827) (lf 990890333708189708) (lf 417827) (lf 417827)) (node (lf 140202833862871) (lf 8781650052977196253192) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 8781650066171335786528) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521223397525) (lf 125355869110316) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362559517) (lf 12013797408) (lf 4362559517) (lf 4362559517)) (node (lf 1108013067185963174) (lf 1152998479011381260) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3326221) (lf 17180917840) (lf 3326221) (lf 3326221))) (node (node (lf 8265006124671624773784) (lf 1080980469271134236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 2654308) (lf 122052099571763) (lf 2654308) (lf 2654308)) (node (lf 69826438291503) (lf 122055320911886) (lf 69826438291503) (lf 69826438291503)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 8412670153098246389800) (lf 3154452519) (lf 3154452519)) (node (lf 1925325) (lf 14898937907) (lf 1925325) (lf 1925325)) (node (lf 9372022478413690945710) (lf 720657308937617428) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 927837191354310790) (lf 13087653934) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 61026049777679) (lf 1112466082901360648) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241869851) (lf 720650711867850760) (lf 6241869851) (lf 6241869851)) (node (lf 141303956283625) (lf 1062934181703188506) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88520954929289) (lf 125357748936804) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123072213014) (lf 1044933529370951694) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010214945) (lf 666609715362562060) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889394241) (lf 122057602613296) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 52228882915351) (lf 138551351017536) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592315) (lf 11812134960) (lf 4362592315) (lf 4362592315)) (node (lf 136905372803273) (lf 666610815545278478) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195163) (lf 127558247841886) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 7046897705) (lf 8486529189186280128556) (lf 7046897705) (lf 7046897705)) (node (lf 5436465167) (lf 1071977669606621276) (lf 5436465167) (lf 5436465167)) (node (lf 958547) (lf 81369229738004) (lf 958547) (lf 958547))) (node (node (lf 10182836931263069331474) (lf 878287699444989976) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 131403384938639) (lf 990890333439754248) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492374438441861204) (lf 8781442887394336833544) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816747) (lf 8707655924293503942688) (lf 17114816747) (lf 17114816747))) (node (node (lf 102815008792731) (lf 136355549569144) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 1044916484390150164) (lf 4362543157) (lf 4362543157)) (node (lf 8634112179769926238370) (lf 720652910891106316) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956119745) (lf 129749620490310) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 122606218076303) (lf 16913399932) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 16576544838) (lf 17114325167) (lf 17114325167)) (node (lf 16846266603) (lf 720654011073822734) (lf 16846266603) (lf 16846266603)) (node (lf 3457321) (lf 8781713150650979549278) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936280432255112) (lf 1080989267377553466) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 22549364817) (lf 8781280757807751200776) (lf 22549364817) (lf 22549364817)) (node (lf 1859763) (lf 127553281785876) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 1112477078286237708) (lf 132503030833321) (lf 132503030833321)) (node (lf 9298154428528259072156) (lf 120955406614536) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 122056528871456) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237069837) (lf 102265185058846) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 1062947928685772826) (lf 16711688377) (lf 16711688377)) (node (lf 134156258181349) (lf 990868890010042380) (lf 134156258181349) (lf 134156258181349)) (node (lf 3424519) (lf 1071978764487606342) (lf 3424519) (lf 3424519))) (node (node (lf 10625756967207516225564) (lf 900815593455075356) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695649) (lf 140746078863411) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091565) (lf 1044913185855422478) (lf 139104396091565) (lf 139104396091565)) (lf 3440955))) (node (node (node (lf 1206988891270258698) (lf 3219847) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926672416781) (lf 1135032463845720164) (lf 59926672416781) (lf 59926672416781)) (node (lf 134155184283858) (lf 81372987424776) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547829) (lf 792718201510559770) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 1144021519816441908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 1071955127001006092) (lf 1466531) (lf 1466531)) (node (lf 9371954918371161194702) (lf 8781713103371979554824) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887615) (lf 9445777888822361391136) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121506572230805) (lf 16107552814) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389091381) (lf 1044923081459916832) (lf 8389091381) (lf 8389091381)) (node (lf 66527500755045) (lf 129751768203276) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260687) (lf 1071977664975962192) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 8264916051025648255006) (lf 1335331) (lf 1335331)) (node (lf 1468220762757849094) (lf 127550328799283) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 13503584176538181550126) (lf 140747018862606) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 8412526040109193527340) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 15570231400) (lf 1794243) (lf 1794243)) (node (lf 141303419363561) (lf 8560009907512451268628) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 693629112828510216) (lf 11879702695) (lf 11879702695)) (node (lf 14832853203) (lf 8191075019440519381000) (lf 14832853203) (lf 14832853203)) (node (lf 1121531563521933496) (lf 122056126218266) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715631349897) (lf 1026937276360065108) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515671) (lf 1112477078823108628) (lf 1515671) (lf 1515671)) (node (lf 141302345490593) (lf 8191020978444014092300) (lf 141302345490593) (lf 141302345490593)) (node (lf 14167680482238152835136) (lf 140749300564016) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 86441664369572614550798358) (lf 15302459492) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 999895880608145456) (lf 8523341883) (lf 8523341883)) (node (lf 9150666052579048063144) (lf 8559955861018387841038) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440927) (lf 129757942218856) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 900822192135553076) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 1112518865902731368) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1062930883168223252) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235091) (lf 1026927927893983260) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941189365801) (lf 1112516660436992008) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441811996) (lf 999873890375745544) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9372081034554964132026) (lf 999887084515278880) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 981886983952629915) (lf 1144050657881211000) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543145) (lf 1153002877057654804) (lf 4362543145) (lf 4362543145)) (node (lf 7315726437) (lf 8191075021639542636556) (lf 7315726437) (lf 7315726437)) (node (lf 9482770506746634698944) (lf 14898937926) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8191075032088930599054) (lf 1080949682676662296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862583857) (lf 120958292295750) (lf 70922862583857) (lf 70922862583857)) (node (lf 1958123) (lf 792711604440793102) (lf 1958123) (lf 1958123)) (lf 3211569))) (node (node (node (lf 756688309476966532) (lf 3391859) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12550791331) (lf 9298122889031309770816) (lf 12550791331) (lf 12550791331)) (node (lf 14430150867) (lf 6493893499862860808200) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 8560280123490093989908) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080563219) (lf 1008913530458210348) (lf 2080563219) (lf 2080563219)) (node (lf 8855301943827497320616) (lf 135799081844748) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 69825498701911) (lf 130851011411976) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527069) (lf 140748226822176) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129505521685) (lf 94569274638376) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 792721498770374688) (lf 1531963) (lf 1531963)) (node (lf 61029808365639) (lf 1071933684510670860) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260681) (lf 1071986461069115462) (lf 3260681) (lf 3260681))) (node (node (lf 106113677910169) (lf 900822190524940316) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231119008) (lf 655411) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8855504637150434525356) (lf 9530114062) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309885))) (node (node (node (lf 112161729912964) (lf 3359103) (lf 112161729912964) (lf 112161729912964)) (node (lf 7315234829) (lf 138554572865660) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283796) (lf 8707529810309797806088) (lf 134155184283796) (lf 134155184283796)) (node (lf 991351) (lf 84667764621338) (lf 991351) (lf 991351))) (node (node (lf 18143619751945) (lf 1135014320964337722) (lf 18143619751945) (lf 18143619751945)) (node (lf 434197) (lf 806241099852414990) (lf 434197) (lf 434197)) (node (lf 9371954918370892693662) (lf 6493893502061884063756) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099733975230) (lf 11811733552) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 121506840682637) (lf 138550545711156) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140533) (lf 1112518861070893088) (lf 8389140533) (lf 8389140533)) (node (lf 1621353597059760168) (lf 8560280119092047478796) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3522835) (lf 1071978764487606352) (lf 3522835) (lf 3522835))) (node (node (lf 6778331171) (lf 1080969474288910366) (lf 6778331171) (lf 6778331171)) (node (lf 1646728) (lf 129750358917200) (lf 1646728) (lf 1646728)) (node (lf 140203907735783) (lf 8781641049076476379150) (lf 140203907735783) (lf 140203907735783)) (lf 3195211))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 6778429485) (lf 8412490009113151242280) (lf 6778429485) (lf 6778429485)) (node (lf 876623) (lf 135805658841168) (lf 876623) (lf 876623)) (node (lf 140203773485231) (lf 8707908115977032499214) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593097067773902854) (lf 3211649) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 129754184654988) (lf 1144046261780856928) (lf 129754184654988) (lf 129754184654988)) (node (lf 1108007568553951382) (lf 693629114774667272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089207) (lf 1062934181703106586) (lf 2089207) (lf 2089207))) (node (node (lf 10330320810210796666888) (lf 1008913531800387648) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1098979476296319124) (lf 78073312182286) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690051105) (lf 8559928838321111941132) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841377) (lf 11811815472) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1302559) (lf 13423345728) (lf 1302559) (lf 1302559)) (node (lf 8388976669) (lf 135801497763888) (lf 8388976669) (lf 8388976669)) (node (lf 132506789404873) (lf 8707908114877520871436) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227927) (lf 1153051255569743952) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 3195229) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 1035937877001551916) (lf 3288670247) (lf 3288670247)) (node (lf 14832738445) (lf 15973376110) (lf 14832738445) (lf 14832738445)) (node (lf 141303419347121) (lf 792714903646765076) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (node (lf 131404458762415) (lf 135798813409288) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967070875) (lf 792708305905909768) (lf 14967070875) (lf 14967070875)) (node (lf 8523833435) (lf 8707863086577828479002) (lf 8523833435) (lf 8523833435))) (node (node (lf 828750302635262088) (lf 1135030264486920288) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564839) (lf 9932529684) (lf 1564839) (lf 1564839)) (node (lf 140752589668512) (lf 693631313126834188) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358904001) (lf 8707863098672456384560) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88521357582479) (lf 16107864148) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575599) (lf 1071953475719815216) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 693632412638461966) (lf 7449976939) (lf 7449976939)) (node (lf 3326241) (lf 140753461313646) (lf 3326241) (lf 3326241)))) (node (node (node (lf 747680011046158471) (lf 3195245) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 128104984289417) (lf 1135017069340753972) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714383) (lf 5903588682303826657288) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 999880487445594132) (lf 2056439) (lf 2056439))) (node (node (lf 117110136348821) (lf 878297596123529256) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369129474381430828) (lf 1152996279987888136) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709890928797) (lf 9127460872) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067565) (lf 990879885126402080) (lf 8658067565) (lf 8658067565))) (node (node (lf 18143888236557) (lf 16107372568) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639513) (lf 84667764465690) (lf 8120639513) (lf 8120639513)) (node (lf 130307766132963) (lf 792710504929165324) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227907) (lf 999920069864292422) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1080950782456741916) (lf 1318945) (lf 1318945)) (node (lf 70922862469153) (lf 127555362160710) (lf 70922862469153) (lf 70922862469153)) (node (lf 1639370194860933164) (lf 8560081961807954444302) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359031))) (node (node (node (lf 900812294652502148) (lf 3408249) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128655344124066) (lf 1135039060378615872) (lf 128655344124066) (lf 128655344124066)) (node (lf 5704933397) (lf 8559928836122088685576) (lf 5704933397) (lf 5704933397)) (node (lf 16712114405) (lf 8781695095570539806740) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671562903) (lf 1116999921649516590) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 12013633548) (lf 1466419) (lf 1466419)) (node (lf 69825364418591) (lf 9445723832432693313544) (lf 69825364418591) (lf 69825364418591)) (node (lf 1139548161054703836) (lf 9445723845626832846880) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237020685) (lf 98967589650476) (lf 51129237020685) (lf 51129237020685)) (node (lf 16845856923) (lf 87968916832288) (lf 16845856923) (lf 16845856923)) (node (lf 131407277777063) (lf 1044912086343876620) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244301) (lf 15570108496) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454617) (lf 9371810766343270563868) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 120958292295760) (lf 1859779) (lf 1859779)) (node (lf 69826438324327) (lf 1071934784022380558) (lf 69826438324327) (lf 69826438324327)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 1315106070263595042) (lf 131954818482216) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 1695949) (lf 140754065293392) (lf 1695949) (lf 1695949)) (node (lf 8855513644349823500462) (lf 8559982885914686996500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113260302033030) (lf 13087522846) (lf 113260302033030) (lf 113260302033030)) (node (lf 34637904994319) (lf 630578718045208584) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376104027) (lf 8707556831907562078216) (lf 6376104027) (lf 6376104027)) (node (lf 113643749955258445950943288) (lf 990876586591518746) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345582600) (lf 1116999922857476160) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516147) (lf 9530433550) (lf 516147) (lf 516147)) (node (lf 70925010313297) (lf 5682263784414951669772) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023611969) (lf 1062946276331094064) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 52229017165847) (lf 126456722931776) (lf 52229017165847) (lf 52229017165847)) (node (lf 11658900736126495326236) (lf 135801497845808) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 132506789388489) (lf 5682263785514463297550) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490073) (lf 129757136912476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3211615) (lf 1006706695) (lf 1006706695)) (node (lf 3288670217) (lf 8265105209906579554348) (lf 3288670217) (lf 3288670217)) (node (lf 5436465223) (lf 1044956066809086003) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837104) (lf 8560081965106489327636) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 46730922074131) (lf 16644595832) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226767) (lf 9127223304) (lf 12819226767) (lf 12819226767)) (node (lf 68725718605909) (lf 8191147077034557440008) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 792721500716531744) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957989897477251082) (lf 1135032463510175844) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023575) (lf 990890334245060628) (lf 2023575) (lf 2023575)) (node (lf 7181492323) (lf 8191048000041778364428) (lf 7181492323) (lf 7181492323)) (node (lf 141304224686273) (lf 120952453726278) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 122608365609119) (lf 138553766936676) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 5369282611) (lf 12819325087) (lf 12819325087)) (node (lf 8255299691) (lf 8559982882616152113166) (lf 8255299691) (lf 8255299691)) (node (lf 3260709) (lf 8781713149551467921500) (lf 3260709) (lf 3260709)))) (node (node (node (lf 145138219294726) (lf 3342701) (lf 145138219294726) (lf 145138219294726)) (node (lf 1044931881915957384) (lf 1144046258828066868) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 22549241934) (lf 76974940848136) (lf 22549241934) (lf 22549241934)) (node (lf 2056419) (lf 1153002877057892372) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 1026927928699289640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 806229005090111500) (lf 132503030849705) (lf 132503030849705)) (node (lf 8265136760400524181660) (lf 1062924286098538504) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658419804) (lf 1071944679627030560) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378261) (lf 16107405340) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 990876586591281178) (lf 16711622837) (lf 16711622837)) (node (lf 129757943210210) (lf 8560081960708442816524) (lf 129757943210210) (lf 129757943210210)) (node (lf 3514795) (lf 1153042459476590662) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293657) (lf 8264916049926136627228) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744801) (lf 130853897093190) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104396091627) (lf 9530032142) (lf 139104396091627) (lf 139104396091627)) (lf 3506487))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 7315267629) (lf 1035953272043389028) (lf 7315267629) (lf 7315267629)) (node (lf 12544308438262509879316) (lf 5903624711100845686792) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549845) (lf 720660608143589402) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 1026927929504596020) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 999897532962947084) (lf 417811) (lf 417811)) (node (lf 123710025162911) (lf 9445732839631948070920) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 9445732852826087604256) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521223397517) (lf 16107536428) (lf 88521223397517) (lf 88521223397517)) (node (lf 8389140539) (lf 16577200160) (lf 8389140539) (lf 8389140539)) (node (lf 1108016365787996326) (lf 120955675049996) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3162383) (lf 999920069864292432) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453079196) (lf 6641602572536254922782) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 21744091220) (lf 122057803939920) (lf 21744091220) (lf 21744091220)) (node (lf 13503584176538450182222) (lf 127552879132686) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 900815594528817196) (lf 6912548903) (lf 6912548903)) (node (lf 1695939) (lf 14899142750) (lf 1695939) (lf 1695939)) (node (lf 132507192107241) (lf 720657309608706068) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (node (lf 61027123585039) (lf 806222407751811080) (lf 61027123585039) (lf 61027123585039)) (node (lf 8255168603) (lf 720650712538939400) (lf 8255168603) (lf 8255168603)) (node (lf 141303956185273) (lf 1071941381092147226) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88520954912905) (lf 16107765955) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515699) (lf 693635709898276884) (lf 1515699) (lf 1515699)) (node (lf 12987084341976450695200) (lf 666609716033650700) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926620958785) (lf 127555160834096) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 52228882915343) (lf 139650862661696) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592287) (lf 16577331248) (lf 4362592287) (lf 4362592287)) (node (lf 136905372803241) (lf 81373390077966) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277083) (lf 129757271130206) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764852231) (lf 3359079) (lf 4764852231) (lf 4764852231)) (node (lf 7046766601) (lf 9150611975841031946284) (lf 7046766601) (lf 7046766601)) (node (lf 6375989319) (lf 1153042459476590643) (lf 6375989319) (lf 6375989319)) (node (lf 958515) (lf 9932685332) (lf 958515) (lf 958515))) (node (node (lf 10182981046451145187346) (lf 878300893853155356) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 131404458745999) (lf 999897532694511624) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839366271999406669852) (lf 74772159971336) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816731) (lf 87966299504672) (lf 17114816731) (lf 17114816731))) (node (node (lf 120409073901723) (lf 138554572824700) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639465) (lf 1062947928283119636) (lf 3825639465) (lf 3825639465)) (node (lf 1876069) (lf 720652911562194956) (lf 1876069) (lf 1876069)) (node (lf 141303419248833) (lf 130849266335814) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 122606218043535) (lf 17047617662) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 573491) (lf 17114325151) (lf 17114325151)) (node (lf 1941739) (lf 87970459942926) (lf 1941739) (lf 1941739)) (node (lf 3522857) (lf 9445804944504986124382) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261111943) (lf 3309935) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745468579) (lf 1135039059975962682) (lf 11745468579) (lf 11745468579)) (node (lf 5839167571) (lf 5460875831733246869512) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 129752305074196) (lf 1728691) (lf 1728691))) (node (node (lf 1677910035) (lf 878300894926897196) (lf 1677910035) (lf 1677910035)) (node (lf 132504104607917) (lf 806241099718197260) (lf 132504104607917) (lf 132504104607917)) (node (lf 9298167940976408625308) (lf 122054918258696) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719085) (lf 127554087092256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6241361947) (lf 105563719991326) (lf 6241361947) (lf 6241361947)) (node (lf 12416524441) (lf 1071941381091909658) (lf 12416524441) (lf 12416524441)) (node (lf 1892455) (lf 999876089399001100) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 1153043558988234822) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516209176) (lf 7084360458003596869660) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197630113) (lf 140749501890630) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127590573) (lf 1062927584633339918) (lf 139104127590573) (lf 139104127590573)) (lf 3178813))) (node (node (node (lf 1206988891270258698) (lf 3391869) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 368653) (lf 1117019164847833190) (lf 368653) (lf 368653)) (node (lf 120960574963860) (lf 8117233999950018412552) (lf 120960574963860) (lf 120960574963860)) (node (lf 16443416757) (lf 792718202181648410) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 878307492936286266) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 1071933685114978316) (lf 1466515) (lf 1466515)) (node (lf 8265145767599913156766) (lf 9445795890026731372552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358756543) (lf 8781713116566119088160) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 121506572230797) (lf 105565196386356) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389091357) (lf 1044923082466983968) (lf 8389091357) (lf 8389091357)) (node (lf 57731273498665) (lf 130851279847436) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326223) (lf 1153042459476590672) (lf 3326223) (lf 3326223))) (node (node (lf 1368227) (lf 9150359766565317345310) (lf 1368227) (lf 1368227)) (node (lf 1468229558850871302) (lf 127555362160720) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132507192090855) (lf 8191345238716696985614) (lf 132507192090855) (lf 132507192090855)) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 8265006130714777223212) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 16577790056) (lf 1925315) (lf 1925315)) (node (lf 132507192074417) (lf 8707583860102396117012) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5570256915) (lf 1638595) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 806229004821676040) (lf 12819243183) (lf 12819243183)) (node (lf 16846135515) (lf 8560009900915381501960) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315186360) (lf 129752707727386) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6789122479188201341064) (lf 1144030866671910996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023609) (lf 792714901700608020) (lf 2023609) (lf 2023609)) (node (lf 141302345474209) (lf 8559955859918876213260) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002361) (lf 8191345257408394657840) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 86441664369572614550765582) (lf 15436677222) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 1112511165563125808) (lf 4228243487) (lf 4228243487)) (node (lf 8855486620552901755048) (lf 8707529813608332689422) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178785) (lf 130857453863016) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134560903) (lf 3506535) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289447) (lf 1080966177230372916) (lf 128104984289447) (lf 128104984289447)) (node (lf 6375989263) (lf 1112519965414375528) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 1071938082557181972) (lf 2056437) (lf 2056437))) (node (node (lf 99516339658901) (lf 1144021518205829148) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 1062947927477813256) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103053766869) (lf 1044909887320539144) (lf 139103053766869) (lf 139103053766869)) (node (lf 2072701) (lf 1062937480237989920) (lf 2072701) (lf 2072701))) (node (node (lf 981886983818403986) (lf 1144052856904466556) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543129) (lf 720660606197432346) (lf 4362543129) (lf 4362543129)) (node (lf 860261) (lf 8560009903114404757516) (lf 860261) (lf 860261)) (node (lf 9482770504547611443392) (lf 15570108486) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 8191210140627843104918) (lf 6346391613663047041048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362543153) (lf 135804450734150) (lf 4362543153) (lf 4362543153)) (node (lf 1925347) (lf 792711605111881742) (lf 1925347) (lf 1925347)) (lf 3244337))) (node (node (node (lf 900803497552822404) (lf 3506547) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102266259734690) (lf 1080987068756918336) (lf 102266259734690) (lf 102266259734690)) (node (lf 14430134419) (lf 639585919246123016) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 8707854076080038838292) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838659603) (lf 1026927928967725100) (lf 5838659603) (lf 5838659603)) (node (lf 1080961229026328744) (lf 98415686582284) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332690001951) (lf 8191345235418162102280) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 8191345248612301635616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214830093) (lf 105564391079976) (lf 2214830093) (lf 2214830093)) (node (lf 4228341787) (lf 1112485875721568288) (lf 4228341787) (lf 4228341787)) (node (lf 108203214782563847118798886) (lf 1152998479011299340) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293449) (lf 1153051255569743942) (lf 3293449) (lf 3293449))) (node (node (lf 123705863954585) (lf 7896071240443822080028) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231053472) (lf 1466448) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9298240007368015970476) (lf 990869989521752078) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3326269))) (node (node (node (lf 112161730035853) (lf 3383707) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879686285) (lf 1080987070099095636) (lf 11879686285) (lf 11879686285)) (node (lf 1761367) (lf 8781316786604770230280) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 10335338522) (lf 1040503) (lf 1040503))) (node (node (lf 31338296188949) (lf 1144021520219095098) (lf 31338296188949) (lf 31338296188949)) (node (lf 958517) (lf 98415820718094) (lf 958517) (lf 958517)) (node (lf 9371950412022486253726) (lf 639588117598289932) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881518900173848766) (lf 990888681219342384) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 121506572181645) (lf 139650057355316) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140509) (lf 1153009474127421472) (lf 8389140509) (lf 8389140509)) (node (lf 132506789404901) (lf 8781641047976964751372) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195157) (lf 1153043558988234832) (lf 3195157) (lf 3195157))) (node (node (lf 6778363939) (lf 9371954882630858309662) (lf 6778363939) (lf 6778363939)) (node (lf 15570903176) (lf 135805524607056) (lf 15570903176) (lf 15570903176)) (node (lf 132507192058031) (lf 8560289127390813863950) (lf 132507192058031) (lf 132507192058031)) (lf 3244363))))) (node (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 1315079681447624738) (lf 9371810772940340330536) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 647179) (lf 140746078945331) (lf 647179) (lf 647179)) (node (lf 140203773452463) (lf 6493947549655459119124) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105863866925062) (lf 3309953) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 1135039062794535012) (lf 1433647) (lf 1433647)) (node (lf 135254360342678) (lf 8117261021547782684680) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023655) (lf 1071941381092065306) (lf 2023655) (lf 2023655))) (node (node (lf 10330428900450345598996) (lf 1026927930309902400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 134152566751380) (lf 135799216144398) (lf 134152566751380) (lf 134152566751380)) (node (lf 70925010329681) (lf 8707502790911056789516) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841345) (lf 990888681219424304) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 18144022454287) (lf 117660629778496) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658630516849915559964) (lf 96762392371248) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 132506789404841) (lf 8781695091172493295628) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375385) (lf 1153052355081388112) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 1117002670294368300) (lf 2751782921) (lf 2751782921)) (node (lf 15906480269) (lf 17180917879) (lf 15906480269) (lf 15906480269)) (node (lf 141303419314353) (lf 96766955749396) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221903) (lf 98415418146824) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569883) (lf 792708306576998408) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 8781650062872800903194) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269787) (lf 1144037463741677664) (lf 1269787) (lf 1269787)) (node (lf 1564823) (lf 12013699092) (lf 1564823) (lf 1564823)) (node (lf 140752589652128) (lf 693631313797922828) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224751857) (lf 8781650074967428808752) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 122606352326807) (lf 16107962464) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575583) (lf 1071955129416925232) (lf 12953575583) (lf 12953575583)) (node (lf 7315742819) (lf 693632413309550606) (lf 7315742819) (lf 7315742819)) (node (lf 3178789) (lf 8560289170271767347292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 1080980470881746996) (lf 128105521160329) (lf 128105521160329)) (node (lf 130856783569038) (lf 6493884492663606050824) (lf 130856783569038) (lf 130856783569038)) (node (lf 2023651) (lf 1044916484390387732) (lf 2023651) (lf 2023651))) (node (node (lf 6641530511650192507012) (lf 878300894658461736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369129474381414440) (lf 806222408020246540) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 139103322218653) (lf 990866690986868744) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067549) (lf 999887084515360800) (lf 8658067549) (lf 8658067549))) (node (node (lf 2214830107) (lf 92369446043676) (lf 2214830107) (lf 2214830107)) (node (lf 12953526453) (lf 135800021450778) (lf 12953526453) (lf 12953526453)) (node (lf 134706081112293) (lf 792710505600253964) (lf 134706081112293) (lf 134706081112293)) (node (lf 3252619) (lf 1044956066809086022) (lf 3252619) (lf 3252619))) (node (node (lf 53328528793625) (lf 9371657643955939688476) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268019740704) (lf 129754385449030) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1639378441399517228) (lf 8707655914397899292686) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3408183))) (node (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1026937276695609428) (lf 1417261) (lf 1417261)) (node (lf 7852499029) (lf 8707502788712033533960) (lf 7852499029) (lf 7852499029)) (node (lf 16712114389) (lf 9445777882225291624468) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 1135014320159031342) (lf 10268893319) (lf 10268893319)) (node (lf 434227) (lf 9396215820) (lf 434227) (lf 434227)) (node (lf 105784551419033653416149022) (lf 8560289124092278980616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153060609204256988) (lf 8560289137286418513952) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6241361941) (lf 105564659515436) (lf 6241361941) (lf 6241361941)) (node (lf 1126004372998078618) (lf 135800424103968) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108016365787996386) (lf 1062926485121794060) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3260685) (lf 15838576720) (lf 3260685) (lf 3260685))) (node (node (lf 864779649745649816) (lf 1117002669220626460) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 21744091220) (lf 120954265763920) (lf 21744091220) (lf 21744091220)) (node (lf 61030076833839) (lf 1152999578523009038) (lf 61030076833839) (lf 61030076833839)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 1315106070263595048) (lf 1117002670025932840) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 1679555) (lf 14764703795) (lf 1679555) (lf 1679555)) (node (lf 9372026984762365821102) (lf 8707556838504631844884) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113261375774854) (lf 13087604776) (lf 113261375774854) (lf 113261375774854)) (node (lf 61027123601455) (lf 806221308240166920) (lf 61027123601455) (lf 61027123601455)) (node (lf 6241869907) (lf 8781343808202534502408) (lf 6241869907) (lf 6241869907)) (node (lf 13872528070710259515448) (lf 999883785980477466) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88520954929301) (lf 1135014321366990912) (lf 88520954929301) (lf 88520954929301)) (node (lf 417831) (lf 16577052686) (lf 417831) (lf 417831)) (node (lf 53332555735073) (lf 5903624713299868942348) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590881) (lf 1071953475720052784) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 34636831121423) (lf 16107700288) (lf 34636831121423) (lf 34636831121423)) (node (lf 11658900732827557789724) (lf 11811577904) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 136904835899593) (lf 6493920524759159963662) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522841) (lf 130856648556636) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 7046832169) (lf 9371909854331165917228) (lf 7046832169) (lf 7046832169)) (node (lf 6376005711) (lf 1062970470351863900) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011731804336) (lf 8707655917696434176020) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 46732801155093) (lf 16913031292) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 12013600776) (lf 16040583343) (lf 16040583343)) (node (lf 68725987057749) (lf 8560081958509419560968) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 96767761055776) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957988797898440714) (lf 1117019164512288870) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 999880487445356564) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 8559982881516640485388) (lf 15504023779) (lf 15504023779)) (node (lf 141304224555201) (lf 122052099571782) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 87421577519247) (lf 138553901154406) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 12013142086) (lf 17114325179) (lf 17114325179)) (node (lf 16040960235) (lf 8707556835206096961550) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 8707908159957497610334) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188972293469052934) (lf 3162479) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1044936279962468488) (lf 1080969476167958586) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184724396580942) (lf 8559919828922833928200) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056403) (lf 120956211920916) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957683957892) (lf 131954482937896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 720652909616037900) (lf 132504104607919) (lf 132504104607919)) (node (lf 9298167940976811344028) (lf 1071931485487497224) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768237) (lf 1153009474127659040) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51129237069845) (lf 94568603549726) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 990890334647713818) (lf 12953526441) (lf 12953526441)) (node (lf 134155989721314) (lf 76971183226892) (lf 134155989721314) (lf 134155989721314)) (node (lf 3547567) (lf 1044957166320730182) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796184) (lf 8486276978811053899804) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115288670369) (lf 130849870561350) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104396091621) (lf 990869989521670158) (lf 139104396091621) (lf 139104396091621)) (lf 3522871))) (node (node (node (lf 147336437276682) (lf 3539321) (lf 147336437276682) (lf 147336437276682)) (node (lf 3288702989) (lf 131956697792612) (lf 3288702989) (lf 3288702989)) (node (lf 121510330785941) (lf 6493920521460625080328) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 87971265249306) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546503) (lf 131954483036212) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 1044912086343639052) (lf 1482931) (lf 1482931)) (node (lf 140202833862815) (lf 8781695088973470040072) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711701987074490430) (lf 8707908125872637149216) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121506840682651) (lf 136350985551916) (lf 121506840682651) (lf 121506840682651)) (node (lf 3959857197) (lf 990879885126164512) (lf 3959857197) (lf 3959857197)) (node (lf 1108016365720846502) (lf 122055186694156) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 1044956066809086032) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079192) (lf 7822194193255813709854) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630687948871) (lf 122053777408080) (lf 56630687948871) (lf 56630687948871)) (node (lf 13503516619794991923246) (lf 129751902421006) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 900818893063749676) (lf 6912598055) (lf 6912598055)) (node (lf 1794255) (lf 16577708126) (lf 1794255) (lf 1794255)) (node (lf 141303419363565) (lf 87970862596116) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (node (lf 11142328850567662002214) (lf 666607515064238088) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376087579) (lf 87970057289736) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 1153006175592775706) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349909) (lf 136352865214584) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564857) (lf 806229005626982420) (lf 1564857) (lf 1564857)) (node (lf 141302345490653) (lf 81373255860236) (lf 141302345490653) (lf 141302345490653)) (node (lf 14167680482238421467200) (lf 129754184122416) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 52228882882575) (lf 14228717652) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523358271) (lf 990888681219186736) (lf 8523358271) (lf 8523358271)) (node (lf 132506789159081) (lf 8117234003248553295886) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326235) (lf 130856782774366) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764917767) (lf 3408231) (lf 4764917767) (lf 4764917767)) (node (lf 57727649128457) (lf 1144046258291195948) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1153042462899437660) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 999880487445512212) (lf 1007667) (lf 1007667))) (node (node (lf 10182981059645284720658) (lf 878307490923020316) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 8781505959783715618958) (lf 1044909887320383496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12839492374438441861148) (lf 9127378952) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816699) (lf 10737991712) (lf 17114816699) (lf 17114816699))) (node (node (lf 837756402579759250) (lf 139654084452478) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639449) (lf 1112518860265586708) (lf 3825639449) (lf 3825639449)) (node (lf 827491) (lf 87970325725196) (lf 827491) (lf 827491)) (node (lf 9482770506747171700960) (lf 140746078945350) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 122608365592719) (lf 139654889193596) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 1466438) (lf 1581121) (lf 1581121)) (node (lf 16040943843) (lf 8560009904213916385294) (lf 16040943843) (lf 16040943843)) (lf 3440943))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550791341) (lf 1008916280579457088) (lf 12550791341) (lf 12550791341)) (node (lf 5704933395) (lf 5682236760618164142088) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 130851816718356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080579607) (lf 878307491996762156) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607913) (lf 98415686500364) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826911) (lf 127552476479496) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 129753110380576) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143888187405) (lf 125354929586206) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 1071955127940530202) (lf 16711622825) (lf 16711622825)) (node (lf 61029942616135) (lf 1044912086343794700) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211529) (lf 1062977062656868422) (lf 3211529) (lf 3211529))) (node (node (lf 88521357631641) (lf 900818891990007836) (lf 88521357631641) (lf 88521357631641)) (node (lf 869299194036617376) (lf 140746079264838) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9298240007368016167116) (lf 1071934784022298638) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195197))) (node (node (node (lf 94568470126724) (lf 3416479) (lf 94568470126724) (lf 94568470126724)) (node (lf 892973) (lf 1144040762612105318) (lf 892973) (lf 892973)) (node (lf 134154714497172) (lf 8191020976244990836744) (lf 134154714497172) (lf 134154714497172)) (node (lf 9298276040562678857908) (lf 96767358402586) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18143619768341) (lf 963877535123947578) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 1153057303689166860) (lf 1482805) (lf 1482805)) (node (lf 9371954918371161194654) (lf 5460875833932270125068) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106334) (lf 9445795903220870905888) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521223348365) (lf 13423247412) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362510381) (lf 1062937480237834272) (lf 4362510381) (lf 4362510381)) (node (lf 66527500754985) (lf 140746884644876) (lf 66527500754985) (lf 66527500754985)) (node (lf 3358995) (lf 1044957166320730192) (lf 3358995) (lf 3358995))) (node (node (lf 1859747) (lf 9371720695450234617886) (lf 1859747) (lf 1859747)) (node (lf 12027736550504854511622) (lf 129749620490291) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140203907735787) (lf 8560280120191559106574) (lf 140203907735787) (lf 140203907735787)) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 1080969475228434476) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 15839158380) (lf 1925339) (lf 1925339)) (node (lf 141303419363505) (lf 8781370836397368541204) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 82814444134824463330082835) (lf 14228676692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702671) (lf 720650710592782344) (lf 11879702671) (lf 11879702671)) (node (lf 14832853147) (lf 8707583853505326350344) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 130852219371546) (lf 2056315) (lf 2056315))) (node (node (lf 720660063086346376) (lf 1135024766928781398) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564851) (lf 98416223371284) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 8781316788803793485836) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002353) (lf 8560280138883256778800) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88521357615255) (lf 1966280) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 1044933531652653104) (lf 8523341871) (lf 8523341871)) (node (lf 9150634525732254580904) (lf 8781316789903305113614) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211553) (lf 140753058660456) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208302727) (lf 3539303) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 1080969475765305396) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449731087) (lf 1153057309863182440) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 1153002877057810452) (lf 2007267) (lf 2007267))) (node (node (lf 117108525703317) (lf 878307491057238046) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681343016) (lf 1071931485487259656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510733455517) (lf 1062924286098456584) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067579) (lf 1071944679626948640) (lf 8658067579) (lf 8658067579))) (node (node (lf 981886983952621714) (lf 86871619387416) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120705081) (lf 792718200235491354) (lf 8120705081) (lf 8120705081)) (node (lf 7852630117) (lf 8707583855704349605900) (lf 7852630117) (lf 7852630117)) (node (lf 9482761497348356702400) (lf 15838576710) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8191210140627843104910) (lf 6346436649659320827928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362477601) (lf 122052099489843) (lf 4362477601) (lf 4362477601)) (node (lf 2056427) (lf 96766553096206) (lf 2056427) (lf 2056427)) (lf 3260721))) (node (node (node (lf 900812293645844612) (lf 3539315) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128654538801314) (lf 9371954901322555981888) (lf 128654538801314) (lf 128654538801314)) (node (lf 8043744303020015894674) (lf 78074452492296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 8560289130689348747284) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 878300895061114926) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564880044) (lf 76973800554508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825498701855) (lf 8560280116893024223240) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609606975724) (lf 8560280130087163756576) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129505521677) (lf 13423149096) (lf 51129505521677) (lf 51129505521677)) (node (lf 8254873627) (lf 87965628260384) (lf 8254873627) (lf 8254873627)) (node (lf 108203214755541699262988326) (lf 9395896332) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326217) (lf 1153052355081388102) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454623) (lf 8486367050803601473564) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933327044768) (lf 974928) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9298226494919463764140) (lf 999877188910710798) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3350935))) (node (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906250925) (lf 9150621006130030886998) (lf 15906250925) (lf 15906250925)) (node (lf 52232641372183) (lf 9445399573259522048008) (lf 52232641372183) (lf 52232641372183)) (node (lf 974951) (lf 990876586591436826) (lf 974951) (lf 974951))) (node (node (lf 31337759285257) (lf 109964250579008) (lf 31337759285257) (lf 31337759285257)) (node (lf 101167217918100) (lf 135799216062478) (lf 101167217918100) (lf 101167217918100)) (node (lf 1843297) (lf 639588118269378572) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 999895880608301104) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 720662262378037388) (lf 105565599039546) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3557138461) (lf 96761721282608) (lf 3557138461) (lf 3557138461)) (node (lf 136904835916005) (lf 8560289126291302236172) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227925) (lf 1062977062656868432) (lf 3227925) (lf 3227925))) (node (node (lf 3557138473) (lf 9298185920734395400222) (lf 3557138473) (lf 3557138473)) (node (lf 15570903176) (lf 130849266335795) (lf 15570903176) (lf 15570903176)) (node (lf 140203907735759) (lf 8707863079980758712334) (lf 140203907735759) (lf 140203907735759)) (lf 3293515))))) (node (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (node (lf 1315106069726691362) (lf 1026930677478359080) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 876635) (lf 140749501890640) (lf 876635) (lf 876635)) (node (lf 9372026984762366017742) (lf 693635711173345300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9961593105864873598986) (lf 13087473688) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189316623) (lf 135800423866400) (lf 26941189316623) (lf 26941189316623)) (node (lf 135254830145686) (lf 8191047997842755108872) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023639) (lf 1153006175592693786) (lf 2023639) (lf 2023639))) (node (node (lf 10330428896601853558792) (lf 1035935129564659776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 466995) (lf 9529876494) (lf 466995) (lf 466995)) (node (lf 53332689952801) (lf 8781289767206029213708) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808609) (lf 999895880608383024) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52229017165851) (lf 123158187999296) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900736126495391788) (lf 98418102501424) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 136904835915977) (lf 9445777877827245113356) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408153) (lf 122060555403356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 81373256810629) (lf 3342685) (lf 81373256810629) (lf 81373256810629)) (node (lf 26940786663433) (lf 1144024268058640428) (lf 26940786663433) (lf 26940786663433)) (node (lf 129757137707148) (lf 999920075568562268) (lf 129757137707148) (lf 129757137707148)) (node (lf 1153054011731837160) (lf 8117360107336654782484) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161240211) (lf 1966091) (lf 14161240211) (lf 14161240211)) (node (lf 11745419407) (lf 74774777298952) (lf 11745419407) (lf 11745419407)) (node (lf 16846119067) (lf 96766150443016) (lf 16846119067) (lf 16846119067)) (node (lf 8255266875) (lf 8707908122574102265882) (lf 8255266875) (lf 8255266875))) (node (node (lf 85231410240267290920763402) (lf 1035953271707844708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023615) (lf 16577101844) (lf 2023615) (lf 2023615)) (node (lf 1859683) (lf 84671790792716) (lf 1859683) (lf 1859683)) (node (lf 141304224751809) (lf 8707908134668730171440) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 105014166282383) (lf 139653010145376) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 1112519961656279088) (lf 17114341567) (lf 17114341567)) (node (lf 8255283307) (lf 84671925010446) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 9445732885811436437596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188972293469052934) (lf 3260781) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 828759099802173576) (lf 1080989266974900276) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 184724396580942) (lf 630578719320277000) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023635) (lf 1062930883168305172) (lf 2023635) (lf 2023635))) (node (node (lf 7822122132367603810436) (lf 878307491728326696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 806225706555179020) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103053717661) (lf 999873890375827464) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566573) (lf 1044923081460154400) (lf 8389566573) (lf 8389566573))) (node (node (lf 51129505521691) (lf 105563585773596) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 12013748250) (lf 12416622761) (lf 12416622761)) (node (lf 1099008067021611234) (lf 96766418878476) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3318163) (lf 1062970465587003462) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293663) (lf 900812294920142876) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 135805524607046) (lf 106115691323553) (lf 106115691323553)) (node (lf 13429788191944845590572) (lf 8781442890692871716878) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424567))) (node (node (node (lf 122891) (lf 3449251) (lf 122891) (lf 122891)) (node (lf 401453) (lf 131955624050772) (lf 401453) (lf 401453)) (node (lf 6241820693) (lf 8781289765007005958152) (lf 6241820693) (lf 6241820693)) (node (lf 16712114357) (lf 8781713109969049321492) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 878307492533633076) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 16577036300) (lf 483379) (lf 483379)) (node (lf 105785658228184424664121374) (lf 8707863076682223829000) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 8707863089876363362336) (lf 2089087) (lf 2089087))) (node (node (lf 6241361933) (lf 116559775957036) (lf 6241361933) (lf 6241361933)) (node (lf 4362559541) (lf 10737836064) (lf 4362559541) (lf 4362559541)) (node (lf 9076870068535266394278) (lf 1071933684510752780) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293453) (lf 15972810832) (lf 3293453) (lf 3293453))) (node (node (lf 1008894837821505688) (lf 1135017067730141212) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 2654292) (lf 135804450734160) (lf 2654292) (lf 2654292)) (node (lf 69826438324271) (lf 120955809267726) (lf 69826438324271) (lf 69826438324271)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1135017068535447592) (lf 1368103) (lf 1368103)) (node (lf 1794253) (lf 14765416540) (lf 1794253) (lf 1794253)) (node (lf 9372026984762097385646) (lf 8781343814799604269076) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113261375897743) (lf 13087637548) (lf 113261375897743) (lf 113261375897743)) (node (lf 61026184060943) (lf 630578722608611336) (lf 61026184060943) (lf 61026184060943)) (node (lf 8255152219) (lf 6493974564656153624584) (lf 8255152219) (lf 8255152219)) (node (lf 13872496543863466164280) (lf 1044919782925271066) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 84122774184073) (lf 1144021520621748288) (lf 84122774184073) (lf 84122774184073)) (node (lf 417815) (lf 990890333842407438) (lf 417815) (lf 417815)) (node (lf 70925010313249) (lf 6493920523659648335884) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590849) (lf 120958090969136) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 52229017165839) (lf 136352327729216) (lf 52229017165839) (lf 52229017165839)) (node (lf 11658900736126092673052) (lf 12013928496) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 128108474212521) (lf 666610814874189838) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162395) (lf 140752253354076) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (node (lf 3825541129) (lf 9371954890327439704108) (lf 3825541129) (lf 3825541129)) (node (lf 7449747535) (lf 1062970466325332060) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011597586608) (lf 8781442893991406600212) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 46732801187861) (lf 17047249022) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452239) (lf 990866690986631176) (lf 16040452239) (lf 16040452239)) (node (lf 53332555767837) (lf 8707655911099364409352) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 8191147090228696973344) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957989897410068490) (lf 1135033563021803622) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 999897533499818004) (lf 1515577) (lf 1515577)) (node (lf 15504007331) (lf 6493974566855176880140) (lf 15504007331) (lf 15504007331)) (node (lf 141303956250817) (lf 127550328799302) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 105014032031887) (lf 16644964472) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 7986610246) (lf 12819226783) (lf 12819226783)) (node (lf 15906726115) (lf 720654010402734094) (lf 15906726115) (lf 15906726115)) (node (lf 3424553) (lf 9445777922907221852254) (lf 3424553) (lf 3424553)))) (node (node (node (lf 145138219417609) (lf 3211631) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118009301034123400) (lf 1135017069743407162) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 184724396580942) (lf 8707493781512778776584) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056371) (lf 122055723565076) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309060) (lf 1116999921246863400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 720652914179440652) (lf 106114751766697) (lf 106114751766697)) (node (lf 9298167940976811278492) (lf 1152996279988125704) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768221) (lf 120957017227296) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1946378253) (lf 98966650126366) (lf 1946378253) (lf 1946378253)) (node (lf 12953526425) (lf 999883785980239898) (lf 12953526425) (lf 12953526425)) (node (lf 134156258156770) (lf 9395814412) (lf 134156258156770) (lf 134156258156770)) (node (lf 3383707) (lf 1062971565098647622) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164884652056) (lf 9371720694350722990108) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197695665) (lf 135805658841158) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507057823917) (lf 999877188910628878) (lf 132507057823917) (lf 132507057823917)) (lf 3391803))) (node (node (node (lf 147337511018506) (lf 3187075) (lf 147337511018506) (lf 147337511018506)) (node (lf 7315267629) (lf 1117018065336205412) (lf 7315267629) (lf 7315267629)) (node (lf 134705007206549) (lf 666607517010395144) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 8117288053041151606810) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 1135014320561684532) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 1044912087350706188) (lf 1532083) (lf 1532083)) (node (lf 140202699612319) (lf 9445777875628221857800) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887647) (lf 8781695102167609573408) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86322065875085) (lf 13423198254) (lf 86322065875085) (lf 86322065875085)) (node (lf 3959857181) (lf 1112511164489383968) (lf 3959857181) (lf 3959857181)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841)) (node (lf 3244303) (lf 1062970465587003472) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453062808) (lf 7895981169550786134046) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1468229559387799623) (lf 135804584968272) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13503584176538449985582) (lf 130851414065166) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 7822230229749414133804) (lf 11745435815) (lf 11745435815)) (node (lf 1925327) (lf 15570108467) (lf 1925327) (lf 1925327)) (node (lf 132507192107185) (lf 8117288049742616723476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1812111379) (lf 12885426187) (lf 1812111379) (lf 1812111379)) (node (lf 11142328850567594819598) (lf 806225706286743560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14967087323) (lf 8117288043145546956808) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 120956614574106) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 138551888470140) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515687) (lf 720657307662549012) (lf 1515687) (lf 1515687)) (node (lf 123710025212065) (lf 8117234002149041668108) (lf 123710025212065) (lf 123710025212065)) (node (lf 14167680482238421270592) (lf 130853695766576) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 52231030431759) (lf 15034024032) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228341807) (lf 990890336124108848) (lf 4228341807) (lf 4228341807)) (node (lf 136904835670185) (lf 8191020979543525720078) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408159) (lf 140752387571806) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79187223900077411688054791) (lf 3424615) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 89464347826477860678582280) (lf 1144024268192858158) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302181903) (lf 1071978769118249054) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 1044916484390305812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981059645553156114) (lf 954870333855924252) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1450033) (lf 1044933528968298504) (lf 1450033) (lf 1450033)) (node (lf 12839492372788973043740) (lf 990866690986786824) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846119099) (lf 990879885126320160) (lf 16846119099) (lf 16846119099))) (node (node (lf 981871590655615122) (lf 1135043458626453624) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639541) (lf 1071955127537877012) (lf 8120639541) (lf 8120639541)) (node (lf 7315726437) (lf 8117288045344570212364) (lf 7315726437) (lf 7315726437)) (node (lf 9482770506747171569856) (lf 14764703814) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 7010483411371519295630) (lf 6641530511643681980440) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592305) (lf 120952453644339) (lf 4362592305) (lf 4362592305)) (node (lf 16846282987) (lf 8781370833098833657870) (lf 16846282987) (lf 16846282987)) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 3359091) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550774947) (lf 131954818678848) (lf 12550774947) (lf 12550774947)) (node (lf 6107619411) (lf 5903597689503081414664) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 140747421515796) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 109962705862667) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912544936) (lf 76973800472588) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332690034719) (lf 129751499767816) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224653533) (lf 130852622024736) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214830101) (lf 16107421726) (lf 2214830101) (lf 2214830101)) (node (lf 16711622809) (lf 1153006175592538138) (lf 16711622809) (lf 16711622809)) (node (lf 57731273252903) (lf 1062926485121712140) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227913) (lf 1153049056546455622) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910173) (lf 1080962877084827676) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119024) (lf 140754065293382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9298240007368016167084) (lf 1152999578522927118) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277117))) (node (node (node (lf 112160656171140) (lf 3441021) (lf 112160656171140) (lf 112160656171140)) (node (lf 7315234829) (lf 136355549610104) (lf 7315234829) (lf 7315234829)) (node (lf 1098999269653364884) (lf 8559955857719852957704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 8191147086930162090010) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 131954483085370) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639445) (lf 806225706689396750) (lf 3825639445) (lf 3825639445)) (node (lf 9371954918371161129118) (lf 5903597691702104670220) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099734106302) (lf 96762392526896) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 121506840682645) (lf 16107601972) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362510365) (lf 1062937480976498720) (lf 4362510365) (lf 4362510365)) (node (lf 66527500738601) (lf 8191345237617185357836) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391763) (lf 1062971565098647632) (lf 3391763) (lf 3391763))) (node (node (lf 3557105699) (lf 8265006123018195828766) (lf 3557105699) (lf 3557105699)) (node (lf 1900745) (lf 129754385449040) (lf 1900745) (lf 1900745)) (node (lf 132507192090799) (lf 8707854072781503954958) (lf 132507192090799) (lf 132507192090799)) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3539287) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 9371810775139363586092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398220994) (lf 16577822828) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 141303419347177) (lf 9445453623052120358932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 74771488727048) (lf 16040468655) (lf 16040468655)) (node (lf 14967070931) (lf 8781370829800298774536) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 8191345245313766752282) (lf 8523849851) (lf 8523849851))) (node (node (lf 828750302635278484) (lf 131956429316192) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466535) (lf 81369229582356) (lf 1466535) (lf 1466535)) (node (lf 123709958095008) (lf 5903651734897633214476) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304359002305) (lf 8707854091473201627184) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88521357615247) (lf 16644636792) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 1062947930162167856) (lf 8523341855) (lf 8523341855)) (node (lf 9150666052578913616040) (lf 9445399576558056931342) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277089) (lf 130857722298476) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 9371810779537410097204) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040845519) (lf 1112519965682810988) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 9932767252) (lf 2007251) (lf 2007251))) (node (node (lf 117108257235077) (lf 1135014319085289502) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681343016) (lf 1071955126732570632) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103053766813) (lf 1071931485487415304) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615709) (lf 1153009474127577120) (lf 8389615709) (lf 8389615709))) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 84667093377050) (lf 3825541145) (lf 3825541145)) (node (lf 893029) (lf 8781370831999322030092) (lf 893029) (lf 893029)) (node (lf 3162371) (lf 15972810822) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843072142) (lf 9371720692151699734552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8657575985) (lf 122057803939910) (lf 8657575985) (lf 8657575985)) (node (lf 1941613) (lf 8117360104038119899150) (lf 1941613) (lf 1941613)) (lf 3309873))) (node (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124076) (lf 9298194946625347829824) (lf 128655344124076) (lf 128655344124076)) (node (lf 1744981) (lf 8117206978352254140424) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 8707863083279293595668) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517438318590189256710) (lf 878307492130979886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080969475564880040) (lf 135799081926668) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 52232909938719) (lf 8707854069482969071624) (lf 52232909938719) (lf 52232909938719)) (node (lf 1153060609606975708) (lf 8707854082677108604960) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6241394717) (lf 125355600674856) (lf 6241394717) (lf 6241394717)) (node (lf 11585104751532957909018) (lf 87966299349024) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214782563847118569510) (lf 990868890010124300) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178765) (lf 14764703824) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893785) (lf 1080969474154692636) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027619828400288) (lf 2023504) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9298240007367613317292) (lf 1044913185855504398) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3522881))) (node (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 1117024664016584800) (lf 15906218125) (lf 15906218125)) (node (lf 12618104422856248672278) (lf 6493947543058389352456) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 999883785980395546) (lf 974935) (lf 974935))) (node (node (lf 31338296188937) (lf 954870336271843392) (lf 31338296188937) (lf 31338296188937)) (node (lf 134152768102578) (lf 78070694699022) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332690051153) (lf 78074720927756) (lf 53332690051153) (lf 53332690051153)) (node (lf 2105473) (lf 1044931877553094704) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489084556) (lf 13423296570) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389042221) (lf 98418102419504) (lf 8389042221) (lf 8389042221)) (node (lf 128108608659657) (lf 8781650055176219508748) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277077) (lf 1153049056546455632) (lf 3277077) (lf 3277077))) (node (node (lf 6778363945) (lf 900814494748737576) (lf 6778363945) (lf 6778363945)) (node (lf 15570903176) (lf 130853897093200) (lf 15570903176) (lf 15570903176)) (node (lf 140203907735727) (lf 8781650056275731136526) (lf 140203907735727) (lf 140203907735727)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p30183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a420185c521a2211442f87e7055e183430c90051aa944062149101220a44448818f4f21a2354a888cf5b21a2356a882cf5921a23562880d0df0016022a871c431085e099c87e842d0852100c20090f121c6440465e91070b8a444465b50e3a1423ad413390fd0806100488290e30b8a211c4288825222643e47a551138806099c87185c5222610a488a86ef09ee107488b50e39e8e14348715117877a10a42008843108e21c442887b9104a0b0c1628285046a183430c8f4521f3143487c511584ce100c27e90e30b8a43de421887121ed438e8718f46a22710bc20184011eb23d242e291118a1a057c884c8471ffe12d2882ceb5077a10bc13390fd221210a42018423092e44147ae8f5b0b8a210c43887b905860a14887c091002e44362dc841ea20b10a41de8403220a1bbc7ac910b8b8a210c43887b921e944262148eb9077a435c43887b921f5441e65c8cbf1982440e24b86ef22053ae6216842f085210142018ebf1d723af486086ef1d6e441624b91038a2a13da880cdaf21e2324287ec43121fa372a87fc4311b9543f62018f3d0b8a210c43887b908520efc87dc2c3050a023a87cc15f096943de4018450a1eb08ac16250f381421b82878c039011543be1c590ed86b243ae2dc8262a1d3056c03850e3885a3d3c871813f02a605947418e3921cf0284872c4a3026d438e20084b5104a21444038450a1c313144c850db8806436c7a750df884605e403b50dd88063aec86dc26f0b8943662fa862aa1af1d8442184030b8a01bc6ab50d58456114416290d3a1322022868c403216d433e343868309f5433620284fd099a432e22f8596a193103c20590c78d0e1a0c2784567863e19442b345798af20fa2862c5111f1d430e152808ca1833aec85a8d30a17f06a40d88e688f2721443c95019825604b406c9019033542f637784f6a17708b480750b9909220b43b3806ca16f42a403750b58d9209e40b390b38b8a42c67e38070a15f0f2c1e8832ca15b1034855c2f305e2007a854cfc70b89429e1158204a14b42347dd50a39f0e143476850a1885a3ce2806c2352019427e35d85c4a13b1cf42ff8736a1370abc0465099905a1efa84bc80b104e112420084b2a12b0034849c42500f93fee2108ffaa12301940aa806ca11f017402d8353023d42360d181a70659422e1098fb4a113143422844f9905a212227ac4f9082a13d22fec417083a13ca2fac5fd0bea107a81dc683075a40ea37cc6830df1421e35786dc86030bb405d834906011dae3b5886f0ea5421618c83150381420e28b84ce8fff1ffc20450818fca200a83fc06f20fb1124823c7690fba202a23cc68108f11d5e42f87568d371a041a885910d3521e68238878a0f721c44214fe38d023f8a83cc3a70e460f7283bc87b10f141d634083550d2941ce24a8193025141c604b8128a0df417c037506d8eda1f9643887e4a0d740941f450698252419e7e5875e8b2f418403644798b2e11e2832c0ef20c71164242506187ce417e3b487dd0fd941763f9885f0edd416e414886f100141662c282190ad1415e2a18654a0ab0ec43055053869a0e9c16a83d6a0a30304265504f8cf2196c7e0868f102b411c40a5019862240643cc504d84221ec2825c6830d521bd2407c875101d412617683450cda0c023e1c3110d1e1f0c823c87b10c11ec61a086790f6141162e8855090cb219c432486b8cd21b7a3a5c74b10d50c16176830490ab1aa436e47b1846e1a3c3d8885510d106f61768345060106e60dc83250379410e3b087df90e21e723a6c74d0fbd1e264338788a083206c41cc855107140fe340866706961a5242bc78502091d3e3a788570c6d40f62968568a0771ad437c50398e9e1f0c18847af90ce1eba419c87b106540de0828fd586223f543c2478b8c9e0cb23a5c74b0f1540d617786830d6a195217fc2ed05fd0c0e1768302a06721ec40a50318d521bda817c3e7016640463f486e590a21dfa370c49d026d0bf617682fc8aa31b9431d86e08a9719ac37143df8d024042091c54b0c7a154208ec123063204721edc3df062a0f6a816c1a12057028409b50298cde151a813c353049d20fe0ba8747804a01da2bcc7eb0af21d1c41f5025908a408e42f87e6a0430c8c1eb501f884600940bd8076a03b0d4434d501b8f6a406643387c688f30d5434d447388e618fc23c50178c7619342384251843215aa125c24b062e094280ac3550d31404e0608474a0230d5c34c500f84d24036037900b858240263b088710f71401e14f860aa00b14dc1f4500380de1d163b187450fce0fa2800c7651fff21444124ffd8a7e0fa27fdc5b3083d3fe62d6841e9fef09fc2ec4ff5822603127f9c3e904163fc63f587ad905a1eb27f7c49f0ca93fb60198feb851e02127f4c4a3083d01be032806e9fcf08ac7f2c02d00953f8e3308696810b019c0424fe1845a14ec1034fdf853a02327eec015001e3f6e121805c9fb311fc31b88171faf21d442c47ef90de1fba7eac87b0f853f4e01980849fa31d7c7e7c86f0ed53f36088832c9f9721bc3c74fc98f2221c43b64fc7909220b43b34fc58ec61ea642f87a89f8714e42e14fc188a611fa7dfc68504320cb27dec3ad0d6a0d927ddc44301210f161c981c707893ee63418605043b08742b64fb781ce120a11dc24104760cb253ec67d0cfe29f27dac5290ab5) (ReplayFast.packedGroup 6 0x375c85e8183034201bc6d1875f029e42e44378fc30f1e374483886191b1e348e0bb894a9793157c361842f0a2e43242078429035243c4045808f09ee13cc5e68013008200fc1d88bc9027e053c0b081e7026e44947034bcd9ab642f46ac4bc9885210bc26a855f0d8606a488390db080a01c43b3882d0f7e43d486d840500e21d8443887550ebe21bc3c787690fba202c2148517081e06a427b855f0d86135420886bb07760dac1db8bcd012200540148bc922062f4c22890cd02da3ef41314bc99792089c0254bcd880a01c43af886f0f1e1da43ee880b0ece20b43df84d5050a0b0411382af179310bc218840f038610142008bc9179a4064742845102da43320bed1551e523cf4218842f092e348c2af86bb08521b0c0be8afd1baa2b666eb8515106f440c37784c920ca13c20bec4311b5e10bc24b90db0abe1aec2148405106e05f41de87890ece1d8441688710f7e1e7416182851c22023a0bec49715b2356c6ac851522061bbc26784c9036206cc27890d702f938460c181d109fa432c2644837885e125c2148eb91a623afc75e90bf106e1454377875f09e221bc8714d23a1b6157c21484030822348c218843d08763cc46a68eb31e663cb43618789077a3cd43b386ef105a21243df8fc30586452c7974d23a1b6100c69190a11e6235348a48eb29a47436c20284031b5e348c8a68f309a4736bc20890db08521014200842f1a46374c6ab8f5900e21bb43af8183036221bc741878f055e04ac0468359002a098a6d7ce111b5e056c67d4d238abe1b0c217841121b610a420284031a4636bc67d8dd51bae0ef403886ef0ece20b442487bf1f860b0c6e8914b850a453a691c42f21b60adc214840322961bb40c181b11a4645128a5c4050806452c6ac5155a1423ca28a9d1511e6610e47965151885e10b47a8514f8c3218328a6cd4d2297451c03851498f12451e3b3882d1092451629f85c290ab125c881885509ed450e11a804aa28303cc063513f894604e289ec1f504c542f628c90bca2773d3c85a8f42a27310142018d5b1eb642d47a54c47880a100c6238cbd216a32da89bc6ef0c1944d61f18654a2671e3c838512d82d644b403b47d590e21f52898c501096944be20290b0a25b103c09b5071880a1004838512b90de1e3c640cc81025544a6089805aa2330a141da82c29a4710144249119105a348c3b38070a24f10142018f591ab242d47a45125822a0cb43298484a247002c84d455f8abe3ca2890c41d04c5446e73c8e3121e63caa87cc45f096d43de251813c9cd306c48794e119c2206c488d8e69029e34c2708c13f1c2234c488d8157094640ac6884e11827e056c0b3814f02c23adc73490f31c2143a642887d6a1b709bc1368d569cff1f743b4455f8abe43fa41bc405029e01c23c4c40521d1157e2af8183085a10bc20287890352067c7a890db1cfe2104437878f21ee20dc6a950f7885210142008c810256054c0a58f43203e38d2640c359055e16e4131801501191ef63778497084605ec28a84cb21ae13c23c4d0a10abe060c133840303621e243de8eb5190205147418e870b8a144487b479f90a21e7a640c3bd0806442c1de8f5b0a2207443d089ad905a1efc87a478984ce157c0c181b1135a43e41de8c81028a1e22640c42908063a0c64085c50072210c0468871050a447e3dc82c28f1310a420187890b8a437465e511d90de1eda3c4c3bd085e10c420284011082210c423886f10e221443c7879d0f721f5c0958129039a0b0c162838f06b6025c04c821106660a5c08387890f69446e0ad81451a45446620284011082445e437878f02560abc88ac359222316e4141825ea1f326b42148c9121bb00e484d4837829e42e23dec9ad0dde1ef486e83bd04ce10a420190f90b8a3d1c88088370f7244164388822a1f316e488b50dd8abe060c202840121ba42fc75b88411086054c43788710f1e1d540948003154708ac02547bd8abe06c45518267030626b43778429080a100c20090f90b8a437474183bd028a44043dc87bd10e221443c887d50f3e04a41c781cd0126025c17a80f31c7205ec01280c4a2030b0c1628285046a3d5430c90fd8b72183287cc4230dde10a424b851509e22104421886f10e21ee487183bd21e9438e3c78687092e06cc0c18429080a100485f82af17aa04bc0958097027e384426590d788da12125eac359179f16e4131801d083d2a8e13389ad0852101486b88710f722a8c75d8d57077a056c1618071050a1d9c046882d002a1f648774aa38852100c2e290d1108e34c46918851077a05143eb82af011a26d600a90ee935b10bc79f455f8862157c6e54837880243e22afc42f04ce43f4216842921c643c42af8cb9197e2a8c66085190dde13dc27a849f011600fc242455fa1c610bc21684290abe2f3c7a886ed855e023a2afc42f085a099c87e9101056e10a42018f5d1eb62f542a885c51086023c4d88871050a18bc2fd85ff0f7215bc4d689b505860b04109855f072a1bb441b886710fd2f3e217826721c610a428c91050116023c020803f050a0abc202840308022f3c7ac8bcb215e17140f681eb1082210c42280f3027e05d40b5886f10e2217c71d8e850f1e1ee43be809701620b0c1b3812ca20b10bc21490d7220a21c4377875509ee10748889113855e024430680290c32012c11a8f54a223)) (q (ReplayFast.packedGroup 6 0x3aec7a186ef220613c40d881b30d0e1ef45ea4f4b855e2f3a5eacf47077a0b0c1428bd49e8f05140ab8e0897ab10a45ea838a9e870ef421482c3058a0a1465f822b19993aee21a842b08522d947659103030606c40d98e6b0f7a384c0a5907090cb100c13788370b8a2124416876702fa10dc2158eb710ca33f43c48db09d6f10cc2158d610f123b12432c17d04de100c41b85c5109220b43b38eb7108621c43dc842b056e10a443291030d9e06d40d88ebb077a1e241618adb050a0d948884f35880a10043c48d25028a41c4094838f039a344c04982f501e6032275dcd331cd6053c8974eb7886a10ac76587891acd219675b817c906f05f421a8437086610ac21486bb10ca108c41b88650d7605f475d8eb89e6704fc0a284cf093a3a3275dc42304de10d42158429092e2f2426784c91d9604fc0bd8173077a3924749809708be10d42158ebb1b5e333275dc42921e232fc0c1828520e20b0c88e878e9b5f03e481748658d7605f421a8437086610ac21488651b5e20de5828ddd1bc6125c41b4daf82fa219435d8435085636bc75cc43308563d826d7c42917923d9a432c6bb04de10d421b8433085610a420284111d72377467e8de31b621bbc0ad807110ca1d9c6ef882d0c321efc6d74eb98d7610cc2158f611d6f09bc21a842b056e10a42018eb71ace381c30c8bb11ac53ade1378403228e01ba703c6ef1c0d3a1e071908e9cfb44144014e3d908621c44014e078e721cd41a883d5036a0acc27b841d0c1936be39c91190c1932f614282c29793440c0d98bc8979b0a0c50e477b90e21dea5ddc32507a92ec67e1853720d52196202840321623f0a417c0b71033217c3be47a190ca20ba3acc78f10de1f8a2afc867103105f6794855f085210c4217842d02fa2f343d087591c0e1aec0d4808f0116010401f8bbb0d922f1c5e28f5917623d6a5ddc1a917722eec7a48f4b176342bc15985190dde1cdc0f6835706591e867a186c91e9d1d662af843102fa2f34703842f04ce10a45d881830eb23aec7a38f591eb60ef4286815f0dde0abc5d78cbf0f4232f441687bf220132fe01c808c9763157c218817d179a381c2178267085243c43ac8ebb1e8e3d647ad8cbd077a1bbc5d88f550c3210a45ebc2af21f92ec611a82c521a642223acc6c91e6d05f6216843102fa157c35d842908461d640bc8ad922a6373c57ed12321bd2b6624b90828eb31d6485047a383a6202c3bfc7dd0f451d660be8423085e10c42af86bb0852125c3ac8dd315fa37543618ad88eb310bc133817d0abe1aec3ac8183036206cc3bf86c31d763a0c2888145175e1e74438879120e2407c71c477f892e108c15b842917622f241ed8ebf17a62f5c74383bd028a1dfc71e817b09a222d4237846d188f16d420f477fa0e21e3c43787b70f360b140e6822101e603e43bf8cc09793125c28a86ef099213c434390628b6b16dc2da86549763125c2118f5d1d7a3a1428a83bd028a133c0bd8e3b20e21e3c43787b70f360b140e6822101e603e465f877f8072008402c47598abe1aec0be842f04ce1d643618f59092e1dfa3acc4970eb21dfe2118429055e443a3acc429085e10b48789107092e108c7ae8ebd0a2a0ef426784c9027e05ec0b9845f1c763a1407c809701661df43bf885f10a21eec3ac82c3050a0244014804882fb157c21484050806436c0be8bc91b5e10c4217842d17622f348938e07227239f40d486ef1c2243c420e8c4700de1d8443887551d6e42d48894eb788520abc048860d005218648a18f449cfb1014201913a9c2306a485e4e078d861b147a34daf9e621b247954bb18abe05f45e490db056e10a42028401086210bc8938bb1077a056c3c487670ebe1d84416886f10e21efc3c7879d05860a145e690a1011e060c0d88baf0a1a39f488a812a979b374c3648dcc9793355c3648d509763101420190c11d6d2ebe1de81d082fb436c2af817d175e2f348a990a11e623534796843b1b921b0c79a851b179210745d84bc98d76101420084cf099204fc0bb816d08be2f22691c263002a02425e6d0db0d76101420084970a2e133c264813f02ee05b422f8bcd1a9a2f267188bc91cf12f3624b90db08521014218842f179a374c67d8dd51b46363c36180711bae1d7c85e886f030644ca5e6c42f21b610142008bcd0d86355c71c8e83179301c404b875f0ec621bc42f878f0efa2f225e6c4290352125c2028401179a01c43af876310de217c3c7877d1b5e440c71e8d231d0d36be20284011c763a14691c097179304b41b880b6975f05f486d855f08222ebc8a990a11e62353479686c308763cd46e4851b17631b0c79a8bad17621aec214840300de1d9c41688491f863cbc30c82af0c1a182c37885630d260c6401f90a48d2742bc19686930e792ebe207817d21b6157c214840317923cc46a686c31e6a2ebc6e4843d00de3ccc3b3875f217a20b44378183034221243c78e791f86053c8388f2f1c6218646914baf975a145c86484d5085201fc0d490f10116023c6598041007e0a1403790af0ece1d7c3b181eb105a21bc42f813f0f7e1e3c3be8baf1756103c0e184a90d76101420082c305820eec1b583b706f2089c80c8e7902da133488d813708be024c05b4bc9885210c42178bc91ba63d640d486ec979310bc218840f21b6157c214840508061b0c5e48cfb1baa) (ReplayFast.packedGroup 6 0x17dc0c181b11cd6054c64047158716180e1ac8601855e16e469145f782fa10ac21484371b6210d43768eca87db0e5c0be84330856101420183ed0beb3dac6b090b51eed0fb61cb817d086e10ac202840307da33f46ed90b51bc10fb60be842b086e0e5c1f683bd086a10a456e817d08560e5c21b83ed0bee0ef421a8403080209bc2fa8183036205fc30086c90b8a21044218847109221bc4388851105a1e3c3ce87d7104a1d9c87c8f348c032f945f08d5f106e3a2a2fac17d085610d41cb85f508521bb22fbc15b02be357a2fac40508063dc485a8d6687db10142018ec91d8642d46994397872e1804291817d08563d940be8437085637640be83970bea18043e984fd08560fb40a285f703623a222fbc157028a04fc13783bd092e05f421a842b0852100c86784eb0be61b0c2e28843108e21c442887b911061f5c38b86e709f617dc7a386e1014e029424245f788461ef417a8715070d17ce72590f31d2913ae74990f31c910fb60be83970bea180415b83db0fa60ef424b8423086a10ac21486030bee13ac3c488b513be276c20f83ed0be627723c4c423085610a42628f690d86298c4868a59083e0fb42f98a5e8bef0ef424b82b707b6108c8678789116a277c20f90d90bee16dc27d8091007e121431f84590dba13423c4c3bd0f123da23e9c42b1d811ef601282c3050a0244009803f21ae0332300c17d072e10cc21585151ec117d627e843708560adc300851507b617d467e8de11b6237940ad83bd128e1e2636190e08beb13f43008515085610a443283bd0f7a3594136815b0bea1e223dec42b086a13f4300851510ca0ef421b82b70852100c13787bd030606c45e686c30b8a210c4248871105a1e743b38789175e051469247bd87b6023c3de813f02b605140ab8d2521e6344a3dec2af0c073e1431586c313be13145314601886e10cc21584291ac23ddc6ee8ec504e2056c1de8eb70beb1d9c3b0882d10e21efc3ce82c303a20a140c1808e872f05f421a8437086610ac15b842908061ef41ed8397084617d46ee8de31bc236c46f2849704de0ef436185c51082211c43788510f1e1f5c30181830c0204fc0a28157099e132c6d28d910cd6028436e86af02751806219842b086e377424b84351bc62c04582842308520e2c1ac87d30c0236923e9c433085610dc6ee8497086a378c211842920e236442dc817b116a107a301c497084613dc301838b027e133c265866b10a9180e21183590b722f3c20f85ff121117d61cb8423056e0f6c219842b0852100c2fa8f7b1eee3b1436183bf04de17144208843108e21bc43888510f1e1ee43eb8f430306180c09f814502ae3ccc7468e43093a0284265813b0cd6421a301c433086a10ac7bc8429080a10041c5838f05ea180c24e8e8d20e204a47218093004a05ec06684bb13c1180e1ac84231e9518060b989e1116a04ec265841f014e19ac2da45f5872e0adc1ed842b0bea3b241de8267085610d47c08497084610a420284010c02060c0d88e91028a180c35d8715071604ac7e587d28e2b0d647a54603828a10ac21a8f81084610a426784c902f6117c72380971b5e4374665460189ee023c2ff86031212107a2fac497072e108c15b83db0852100c13785f5077a1c542e28843108a211c438885f10a21ee43f387d721f606c4300842b16c52f2621a842b1d2641c47244b63877a108c15b8429131a18ac5ea817b13c222d4265841f0cd616dc36e4715884610d421584290d761b0c26784c91f0a04fc0bd817308be392c74a80971b5e437466745f584de125c1cb82b707b610d4215842908063b3476586c3077e17144208843108a211c437887110be21443c787b911061f9c3eb85f5030606c4735842b16c6108c16282c3052e180609f84cb08be0f9a2fac497084643c427b8c930dce1c54344849709ee0b141618221046a0a147638091002e107c2fa860114c616643348854872f10dc215840317920e5c67e8de11b62379413886c321521e225e4c4330856100c6b08f7b1eee09c436190a91d6d0e5e21a8437085610a424b8865077a0e5c56ecbf517f2359413687890ece20b43df82c3050a023c0c181b1106e3a421cbc3bd086a10dc215840304de2f240c181b1179a1b0c2e288411086211c424886f10e22144416878f0f721f5c3b38789058a0b0c56e8d25028a0a5e1088435086e1014200838b071e0b9c19983970252026414b4bcd9ad2302460288371d292f2613783bd056e10d421584290806023c27b828517921b0c2e2884310e2447a5e4c3db1f0a17fc5e6486588063b247668d3304de1b0c2e28849105a1d9c432813f029e05847358e691c25219620280708f7b05f421a8437086610ac21487bd17ea2fdc7bb8bf91bc23e0476484972206060c0da81b11d2220dc6b2842317921b3c1b28f4a906f05141de8405080209b43c487670ebe1d84416886f10e21efc3c7879d05860b14094812b039a08441cb8099067e0a5e188901b052d1ef60be8435086e10cc2158429080609bc41b85c51082211c43788510f1e1f5c43284231d722c145808ddd1bc636c424b86ef22060ef4278818301de1ef46c8815720e20e2c6d2835902e604ec267801b014e1b546234eb99d763ae27a1c3bd21e243d46634ebb8846100c13785c5108e21443eb884310e21ee4420886f0f1e10d42158429092e))) (q (q (ReplayFast.packedGroup 6 0x1a1c24242278caa16d41f1841e82fb0ef4161407182fa10dc2158dd9052e05f421a8433085610a40388405044e06a40cf8f791d1a2bf40a98f6a880b0a5c038817d086a10cc2158429080a100c2008227030606a40cf8f791eee3a3457e82671ed61b242e2912b1081089e0be8435085610a404782af1ecd01c614b817d086610ac2758227030606a40cf8e8d04ce35840a782b7080a100403891170ebd0ede2dc825e844f05f414b84eb086610ac21490f1044e04fc2f983b71892053c0b08c8321e631ba2f9c5f31ed6059c6b045f3827e17cc6af815302ca34948738d128be704fc0a7816102ce1e221dbc3b7027e17cc6b0814f02c23a348798e428be71c5421491030c0617ca38ac13f1aca053c0b08e9121e6391a301c26708061b0c88545f58fba1f022f9c13f1ad2053c0b085f2876f0dec1df8267085217d41db860321a2059c7b746039abe35a40a98e11094634922facd6121a23dda1dbc429220635a48688f82844f10a414b90f102fa10ac27582670866101420182271892331c66583b7216a33121dbc42921e210142019103199e1b0c8594227844e05f4215829704ce10cc1db85f51ed635847bb86c921a117d60be8297044e0edc21584eb04ce10a420285f517ee2fec7b78d6500e21d9c41687bf0fb20b0c1428091002a010401f90ef0d8a3e0c85787688beb05f414b8227076e13ac1338429080617d4215826708521b0c364876917c63dcc1e58e11094612841b28600876f10ac2758267086610a420283b71ac22fac5f78f7721a201c435d86c30ece3dec416851b0f7e0b0c1628285046a02447ba8041007e186485787390de21a4a1dbc42b09d6099c214840522060edc6b28071135a1d9a1dbc2670852100c1db85f58b8a210c423887110a21ee43eb82c3050a26d404843b78856099c20286c31ad201c43b088710eaa3f9a113c429052e43c40be842b09d6099c20284030e2a089c6248cc5216a332a113c17d052e13ac2158267085243c438a8433080a100c2fa817d052e13ac2158267085243c438a83b707760efc1da81c3086e10cc20284010ed21df45fa8bf91aca3e0c708807109461d7c3b08e9110de21c4301878f0eaa40641138fe48efb0a5c0be842b0852100c2e2884510be1f9c8688d690a321bbc70884a10f7a1b8c330877d0e751ef639c877d8c3240146b147698856101435d877d0d9235947c185190dde01c439c87610c3221c43b48f7c8efb10ac2028d5f1ee6146437780710e721d8430c88711eda1da63aa83ec8e2b0efc219842b08521c546639103199d1c561db83bb077e0ed4219842b080a1c546b08f771ef6434428d80710d760dac3af87610ec621bc438885f0f1e1d543be87691d1a05b424e84cd0dc207a422f8093014203cc0598e428ed310ac2198bed17d200b40e18437080a100480c812d044e025c02387bd1c851c5601683b707760efc0e18437086610ac21484050802145c24b91031f0635a46048c0521a201c435d836b0ed21d7c3b087dd10de21c43f6878f0eaa0f9c025845f044e133480c816d1d2913ae21a8433085610142018f811ace3de40d490b51ee21c5409f814f02c213aa38ac403085610d47c0826f1ace10a42198f79035243c4666806f0ece20b43b1885f0efa1d8443887550ebe21bc3c787bf21a2101485a8f7121ea10cc21a842b1ef2145c0168bfd1802070c21b840508020ed41dd836b076e0de438a9019025a089c04b80471c921ef6079817703d11c56749816d0dc207a4275809301e602c22fbd1090b890fb611a8fe4872f216431b429782fa10d421b8433085610a42018401072e0fb42fb8f6b1ef23ddc6ee8ec50d92057c13783bd0b8a2104421884710de21c4428878f0f3a1ee43eb8825071e0e2c25b82f508be180c0c18297106e21247214297886610ac21b82971bb917de0be85f708563d922fbc3ed072e05f421a84370856100c200826f0bee0ef438a81830f7a376c6f186c902be17144208843108e21bc43888510f1e1e743eb8825071e0e2c25b84b505ea117c2878de50dde1f4c41b8d91109302b40e64837804a05bc05080cc8fa70d6421a84370856378c5828183085210142008da5025241c40498d91004a16e406587d301c60ebc0db47bd8e2a10ac0d887bd028a057c74547bd8e2a06c40c1826f0856100c3de88370b8a2104421884710de21c4428878f0f721f5c14bc3bd085610a416182c5050a32fc1158aa7052e320a41bc3bd04de0adc214840508021aec36186c91ee63a2c377884902561e3c43787b70f3620dc7b686191c0e13f40e84837885220da424cbe706b20abc2dc87d2906f0b0c1628285046a32fc66247bd877a09bc21a842b080a100c2008f711d261b242e288411086211c437887110a21e3c3ce87d7104a2f24094838f096e009404982f508be032c07981cc8e2b0ef41378435086e10ac214840308021ef438a8b051bb6378c36485c51086211c43888510f721f5c412838b096a0d6427e850f1bca1bbc27b841d197a1f4e308860d04c618640fa81f30ad11ef609f814502ae057c3c4ce8b21ce390238ac429077a09bc21a842b08061c5421490f1077a09bc2018f71199a1b2488547158f12171442388510fae1c523c4c6c908563d7a2fbc26f072e05f421a8437085610a4202840308023b0c6d88ecb0d921714420886f0f1e) (ReplayFast.packedGroup 6 0x416621a9058a22f35dc30544a7894e0d8c09d51158442012a889c27d0bb1436e21d90daa21f0d2c34b40cf87e641746f240c985ea033c00680c8a217126c24e848490a301bc428804aa21316cc13e825ca20f08cc8329103988e012a880ce07054a0ac40d381a3211a08ec1e682de909310842ea86d90da226d44248654a1f7067c7aa50138292404a87ac85100d943be1348fe721cf214403750e382c6119c2cb50e18fca1d5c831d06300dd436e0c98082a1b3109401090d784fe01e2867c44321e1433613e82430c420b6a84dc4432135432e7e88de4a1871d8403950c18472016285fc421217b1b5c2ea50b988ce0f9a854d0a90ba942d63af8072a1670eb435a86fca0af151482b50b18816105c2ec50af90721de2854c6bb096d42962d686170bb141ce83985daa14318842a64f5d887a3d72847c5ad0c261762845c6af0bb941ce3109072a10f12440965083891612ca7e6c1191f9941ce2a685dca0d739fc036408180ca0a1412f825d06b207c4040875f00d902067e5873f0102049a82cc53b20b141a63f787e2a0cb14ec1f450639fca07fc1f4505987d215543f187ef07e50ea61d48484a0a71d84036503d8cd61b7a818c7ef0ea540be37784f0a04b025c0a68128a03b1adc1b2501b81d203b400f50199f9e020a80ac7930ee2020a809c09702513fa623a84d09faf1b042e44fd384f63ef400780749f83004c02d4fbd84f62b72376c4430dd93ede21f8fe89f6b0a140424f85988e0fa27c1c34905fd3e065e780589efb09ec03a4f5d80563faa7adc29f05bd20d61cb88349eab05a481544f584860b7a1fac61109ea154c23d83f49e9712440954f4382c601ca79ac5c5080e12d2442c16911093cce007825c9d97128c42e4ebb88ce0faa75cc55307e93ade24887829d3f124404b812c9d2b15541f94e6f83e6087a600c3c7180139ae373847b09e91df6089877c9cd3125465e4e118056020a08ac10d022a0cb2703c2a50886023a5ebc02b0109251e20b825c910b0284063487b851e379243ac19310b621ce0018082847f168c14785ee847308e411f832c90e31d7c7e7808490df110c30045b58c8616d22cbc0650b2d219e2158bd490bf10ac225476988861da242ec43f2179216e0349072909b19f484548318ce6404a416c67d1f69157633e855c8ab719f42ad435f85ce0d7a23fc67f08fd20a633f8fc08d1b19e4346468b8cf21a2a347c6790d1d1bae33d86ea825f01a4097412780d2049a096c069025904ae034812a825301a4094408780ce021a041c067010501b6032806c80e7019403947c182d21f0240ec7dd128d1f862218bd68fbb10ac8a847518fc21d423d9c7e10f651e363f0878c8eef219c3bb403790ce00da3a4c7dd0e911f6e3ee87da8f2b1f743ca47818fba1e023b9c7dd0ee51f1e43887c6801321c400447a790e21e9a408c83110391ff64188810872f21d41cb474190ea1d023fdc87510e51f3e43a87ce813b21ec04e47f9905a22123ecc82d0fb1037e42f80de8e87217c3a147f390be1fca3c1c86f0f051cfe437873e8fef21bc42647cb90de20a231bc85d0c6d1f2642d863688131fec20447c78ff210223e2c7fd08111e0e3fb840886231f2c18847798f920c423bbc7c706211dd63e2831081bf1e0c06f409d8eea02723a8c77901391d063bb809c806f1d4401b40098e8200223a4c74900111d0e3a180088e7f1cfc0044de5886e019c7e9469b8e5e1a6a6f0c68520b136be34190309aef1a1481e4d2b8e46414a694c6812039348e340901484a31a1412846f58d061bd237ec6830df91bde34186f688bb0f8422e46998d021a6234ac6810d291bee34186fa8d2f1a0434b45698d0a15a210ec685043915b6342856c8acb1a142b2456b8d0a15aa298c3e30a6119263438fb689031a1c24044838d0e120a243c687090d0ac622182b08acf19242b34a7d8cf229f268fc45f099532f60328149012e41a40394c818032095c09d4c478fca1d524dac49b1369214e41688529813110c8614c0588462f8a5e4c113179130061e68bce97fb09dc29f900297df1abc1304bcf80762f3a5f4c5530b352f9e2118be582f22f8e13d807a97ab01940314bcf807a0cb25e4cbc9018d2f3618887c710ce1ed414a4bc9802601625ddc3e9204a170a5b1c42302f22c1601080768ebb1f743ae406380c6112a57ec16d0dc1018e401876100d90186030800b00c52b762dc829f04b92a9e36484b494bf0c4431b8fd70f890ac602082b10119296633486e293c30f541a2834f018927761a380c493b706b419649b5893219524d6cfbd17ad251e8a98433086a3de2432c2450659216617c80b68f9b0c443f087cc8f2321c43c848239046054c0af8e6a90473b0c0a28e8a8b7716ec89e47df8fbe208a42ac5330aa60fe42cd48518eaa1d86438876090930f8420f484385de3ef2412c903121e1c1c48547e7904a21443f447d788ce364a3e9c7d31aee054c69547d3829e059c74f47c1833e43ca359c6b30df11efe141896a8f7b0c54090478f85560cb23c4c0390efb008c02c47698de20acc3064405874a10140df4715869e2eec08d436585de0eac1b245f78bee056c0a2815f1a51180e1578fba8bef17dc0b381531a3d17de69b814f1cdd17ce20184010d9217da2dac64b0b6e15a430844eb8a1e12d2242c2ef06c9101618c83d4852f)) (q (ReplayFast.packedGroup 6 0x112426d8dc0a5474a840a592a3253237246dd91d118b54a8e7838f2d23a2331a950cc6f1c624744711529f9d023a3c9218daaa53b107420a87210e5e181a94dc5610d312a1604b8a5182964a62523ca8514a20dc45235299a2a23f267e4885a8b7743ac2dd82f113694a5e30285fb0e694a566f28b1d177e449c5a0529385060982948cded1f26394c8aa8e9aa51f2d8c946cf991e2633548e88f3a94db282c536857714ed4a2e7a78e8322a2374a944c49b093a103c20c8415055e4904943901d222243ac00790dea50f07a45358600a50b168c2178782a507060c279528182c6498c93fd001096549f690588030fca42e293dc491096949e6245842d0f8d49de3b187612046200c1f3844908be13f426644d380660fca266c4cd081e134a2d8c2c30b621ee2838c14120e149d607680e300b549ce01091aaa4e31ba4273526f80660fc274fce9f016e0dc425b502589224092936c27f24d716cc13052698fce12da3edc7db104d499e1f387e7096543060898023078e0f348998bcf013e4302932c4250e8d498e0b1806ca4c300b41f8525fa1020f9a92ec15100d9496e02d805d01c608e28d5c42523551ab637d86f5062a177e31d86968baf175c20885de8d571aac356841ea4b315c441642b38566069c04751f9884605e42654d238e761ce43308d2294e714e48fc4a6f8cba1a3a535c3a10909283638e83b10bfe36ba3a5c65b020a1d2c34646478c72191c23a4a0982620d92503ca6b141a28242b88a0694d729bc2bb857514d529be539857314dd495e8028bb1204649562019253900a112a928c43108961dcc042524f8b5a176a926c6a90df144c62459130a49705e47e95249892e10fc20f52478c2e110c3055245885e112a921c85f0ee63792920c29d0b72110c6048e07083e00540cf923aa47f00b491ed23913b548ee80e90eaa47347fc42f47af8f5e21da91bc50b088d48d62d086bb0bb548ce3c188410b8946be3ab9140891b00b4245848ca05746bc81541c9805a3a543aa87f1100601241f8844901ee141c0e4806d0b2e1d8c40b90230cbe0fa2880c61b220148c620e85d8a45f1274265502f8a2a40ba916c02502f601f2915c4a3245305bc8155227a44a411c905522582ba01b2911d207089148860bc915ea43f127409d502f887e40ba80cd0190ea540b60b4902ca43b1a042cc47438e861d8a90dc4410352022a90cc6d70a36133c20e85d4a42f200c224521587a60b82909c431241e11223b9c773101548463c18800a41f20047e78e10a41b0614041520b8a1a1122904d16d10be481e3ae880aa40b00243a0c7410ee9480e0168e94a4031b5c26451ff8fe6201288bc5ad0c2e0a9422182b1222e17628fed04700d947ee404844aa3f3170c7e3cfc700dd47de823806ea3eb12443e351f38352381a8f8cfcf0f6d47be28a84cea3db3f3c8e451eb894606fa8f4c7e507cd479e2d6860ca3cb10dc70891e3a0da0fa28f0c67105fd446e2dc911aa3bf0fa48eec7eb0fda1eb43ae8207000a012a8edc6bb0bb947663578484a3af09ac8eb50d7884a435a8ebc5a30f8a467a8eacff1040d474e13d91d2836706cc04551d3853a01e40468411002a09728e8cfe7239f14fc7c251cd8a5a19522dec4a10b791f1627c87c4a39714fc1f551c9806610dc041514187ce4504024448d891e12341f8804901ae47228a0c45f228147261f383e907e20fcc23285291fb1471e1f5845f05e9471687883af197d06d622081b521e1470e1478086a38303d452f51bf804246827f5c43d1fd546f6211817300ed46ee23390b90fce420a3d7c7af046d46e60c181289fc341947f88fe0a36f1fa43f686e50eba02ce0598003009146d604b9188875b1ad41d686f6a36700ac8b391b1988e42e28d7c3ab027546b622081b121e146ae1408078a353420c8bc91a78ee6209a2dec5bd083d41c601591670eaa1d4c3c88fcf20e13a1e743805aa34b061470851a384f601f28d0c27b00f1467e29f9196a33b1584424519b884217628ccc32d022e1e228cbc5a30b85465601c8fde90cb08f44325193853a43328c8c4971ff5463e21c8782a31b0d2418147458e8a01ca3c7c2a70f1d116e22d8296a107140c841518b82e2028409d42f58126001c06682f5041546260c39187892a04a287ac3b505b13a560aa90f522cd276e21a8e94835f06bc4ed518588d61f263fe87c8902f114c23f846b101e205a8c1c491030a4054094457b8c1a15ec308518181fe1f3440f517fa2f2073c8bec79f0ee145e621d9178a0e306148388082a2f7025c0595179831e020a8bbc5b304fa18842ec5175806610dc0c2814322e7020c7e8806ca2e3108436c846f09a145be2d68fb6a2db08cc7f2516b805601228b4c74500d9459e07c8048a2cb16e47db5163884a09fc03e516184fe01ea8afc425050201ea8aed05f1d75456e03686e50ec94566134806ea2af07d4298510f8cce443a8aac1931979454e89c8de4a2a310ec0c98086a29f031433980c6a29b1abc1b2514b83521104878514988860ac484690f0a28f00e484d51438a36133a89ec269227714ec80151398eda16c63b0806e8b5f16c42d78654a2670314063912f8ce60bfa895c6710609449e04b814910b5449631191238dae176a88fc3f3050a154c30540c98192081288ec9b50caa16c420f511b855e098a88cc53307d1) (ReplayFast.packedGroup 6 0x351c1398f111c4a455473a46758ec2200c225435b8102255c0de849d093603a40bb8179097e12f433a89770a4e444484e83d105f902064ab81bd082a1064207841d093a126c074817702f20fc425f813f092e198c4bb852722220a1442c80811b763c1c7398f0b04f22c9a040c497093a105420c840f083a126c074817702f20fc425f81bd0cc625dc4ab852722220a1442c835b0ce214cc25e813f0912070c37f808112f617fc3a5497b80da1d84401875f1f963f3c3b384f9137636846e08dc504f2025c809812d085a17241b8844d09ba25ea4ddcde51df1149e4218a6b0e6d020624e8497083a36347148e051a1e198c33881931c5a0a0c13b8b271376149c069808092ef0f4c30e873c92af06f407484bf097a070c37f86151a4219c4331873d03ae1d2a106c22d05f208323a5c9771286268c4ab89af066a02b406a874a93d71854927452793d627cc4f689bb068612ee056874a86b7075c504909d222106f620a8419081e107424e80e902ee05e41f8849709760e0414f8b0d0b3a293c130826503790cce1f482fb9fe208320dec4bf02ee05e409f8d210c2a125c24e8b0d037a0a146c1820705f633d2103c49d040e0bec6854207892e127442c8533040e346417dc2f912ed081e244915103264a643b6800705d6025c04d80990f221e9c5638ac9025626d4105820706b60d74293833305f6088c52f50858a8626d26c1cb491a4132f617c820a969314cc8b44b27a2a2430c3b64b0d89122d245868b9315ce2c9c60a819304da32f2527c0e909760e0414f841d02f21674949499f933625742ba899e935b01cc3af8fcf1f964a54584459d85e207d44da41bd837a0c0c1a5909c87030e042dd44bb893a126c07484bf1086121453587390e6e0c5430c869887e30abc0469241002a097487582ef135a185414140e98936127420a80e9055e0e0494492870dae348480e929b0b750e0620e84150d0a1a0c3084253855e127420e825d04be005480e8fba81d312740f3901d01d2094c24b849d03ce421420e826104be352c00c800f03e60a1414f8249226618644b5825784e6099c42c40e9893a079c80e825701d21b546c181ee84af125c24e81e704a64074842840f001e4abc87581c105520a7c190832b0492091c58282830dae34842a1929b1369094e0f3849d092e10641f8859d04a60eac12b901b0381094e2ce83f103ce03a436a8381099903a624e84970832293c0e0832b01da03a42dd8253003d0e060f383f10b3a12ec6c1838125361994690873d0c3a186494782829b07127424b840f08320f2c1e9807703820cac07680e9003e094c14185bb253634822cec3f10702079c24e8497083a103c80e826104be005417881f5055a070419589b50daa4a6c26685dd0cca4a5c02c83f90b3a0a7c94643f1893a079c20e800f07e2407413043f1801e079c24e83f1053e48ea6a4c53f1b050fc66a483f1081e4ab490c82829a930fc46a481e7093a003c1c08b631fa609fc0f7901d255a1c7c39090eb252e166494643f19a9209940f38497093a003c95781c106560c84244841d082a14cc94d89b50a5a4ac430c85430c160a1414f828316c600940f783b50e3e133422f83f0a56309941c081230dae09fc266845f254e35ba6a4c49703ce127400792af03820cac190841d082a352494d89b50a5a181c30a861902454a6e36a866f0999352613281e7092e127400792af03820cac1908381083a103c20a92ad0c1a181c90c8285053e4a6c36a89b50ac235240f7529b883a10543038497093a421426687350cca4a6c4da52af875e0eac87552ad8c32187430a8265001e0e040f3849d203a43ac0f782851a930ed46a48f628703125c24e81e7210a15bc1c084cd0daa407452781c106420ca419589b50b760a7c12492ad0ade0fda956c56f083a105434c81ef0e3e1cac303852d14d9293e19383af0b750e061c081ee8b9f10c40434381a55a079c24d849d092e107420c83cb14d60704190832b01da03a44da85bb03ea098400f8497093a0f2c0e0840f07a60f4425d84990b9d0dbe1c0836f149d173e2b7869908ea4a5c41f802325620ffc14185cf13394ab625d81e7093a125c31e866f0cca348480e92ad07a20f2c1e981c106524abc888929725630ca42b783f70492281a957c56f16c609241ff8569140d4ab624e901d1a4215bc24b87370e7a1bc42fc85ff0c3a0704888831906522d8c12483ff140d4aae840844aa553497c2254d21883a103c30a85d490b3348467c8d0f012e2162953d06f07cd4a9620e841525471a143418606a543112c2018fc2a3f710c42254e838056012a6a5c41d081e01f4007826094a329441618dc31e4238ac8aa8d4a94a31ee43db87611f9e3a0c6f28a509d0701bc6814d49a3f63c4a528d1511e9921666a48a511a1d0fc61f88859012e3a0c95091fb1c42472c945d023100a217a741ce3918f238b41f28dad988e3f9a1f8c3f110b3216474192a91b59216642c928aa0db41b46f2528b9cf239cc8e88c8290b347ec7388c7f1b4200b492843f190b24a8c1f891fb858601c484c91fa90b30f943f187e91f9e1b949458de51b36052c42c43f187e24a9495392a99bca1db43f283e4a54f052c6c652a5829638821f8c3e50fd21b941f888591c410fc61f88033005a31621f8c42b0fc6408c7e78fcb0fde20146f2812907e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d1a799c267135939f67ae828f1c091d2e7e7874a824310ec0904e05a3e20b026c6c41b0c21360e1a482fc8ed303e43b44d4b8b72184268fc03313b5343e20882609a1739f425a4cf58b16048a60dd211088d251e13d8946962b00bc0c48082894b02847aa84a50dc2453c23880c6809b40c40264b0d886200ac225920700952bae42f92071fc92b2e0168fe52062276a564c42302e62c120cec0a5033a04da559c34705f92a9e0af8bae9537027c08780ca952f40040394a85a0fa498a227c4ff089d072621581c894db103c9184a51885e42e48409236949f084c294855c948f063c0214a07831a38424f9c42f089925de21b897693db16b421092490d66107a4ddc87f0dd526de9559004936b00cc7e787ef223e02124a3c29d136a01e4005800f128e02324dac29d0816104479991d2935b0ef4162499f8922051c094497b82be140c2458aa6906b14a429b85a7106a20b24bbc7ef1f9e00cc937808308f64a0a4b6c02b220d172e210841d0b9613424b3c02d07e5255e138806e927f04fc68f487584e24342403c3e70fce12c23dec4b520d6209a3b4c22b009d145624b851524010c2693f807282170374414410382160c24081471b866e1a32349d2af037d1a46333834b05fd191e0b9922e8c0321643af45bb836204f22bec02b08621d7c3b18fcf0eae0214041804b009203541cd8211067e40da2b1c14f10b114b601584310a4f488c02444bf8032003c065446b88a611aa25ec8070891113e216844e89770be44db43f1805610c40dec1bd1c210f2e0a1806c87030d3c1ec42ad81ce0a5a154c1ff04020e3a12bd1ff0895094e2ca824a840f10dc93741c188621122090c1931c2103a6211817900f5034632d868c817313b41d986fa810314ec29f8e0280af015c2ca83fc808700ac80c804a804f009c36a80d100861b5c24d849d092e1074141825301721674195832703820202068c49d083a105414f861d0702210c3064081804e1b5c02184bf050602040f540b98afa0972040c6d50936127420e872b14d64a942ce82608087407c5b18081093612740218485064a1ef2021c027097e3f4c5b186d50dae0344021838101721a142fd89b50ac214b412583fb14da4a3205cc497093a020401386d507020abc15680e9097e1b5c5b180d1083a105405c89b522ae048c30c86070e3e07aa074c0e3038103867c2804881730cac18d8120804f12642078563004e20fc23a840f004e158c25e80770086127424d86910a4e003c875929712ee2d8c15482471a9609fc33783f9140e02e494640278d22158c021897701a2020424d849d0a4e12ec1e582570c2a0fc4952866f0b76167415480e9040e038408a802684af02040218977093a126c29380d12222095c95280e907f2267212bc6190086127424d852712ee444494b8081097607641e583b50ac6034488882a904ae044c3238fcc84af4444154902707fe267c20a849722220aa424e848904ae306c08a4257a2220a14300929f04ae2942348c5630102010c1a7873d0c3204641ff87370bf20d4c30a831b213a1a4431e9029140e25dc9464563899a05e42b14691893a107420a85bb10861842070c41901ca038400f457d853e0ab4141848504c1158e02180810936127426689770a4e077c25dc73d213a185488840d18c820bbc1c082af050a020407980d117b62c24218802b010a06f63b7875700910436840844881a31904178841d05de09841328381055e0a14040849d092e03440868b63097615f40de84bb0ac62b122bec4bb15d6158e0a789ac89772b2c58a8161135906f68a8876d0ec201bc571410d95662a4c54d8a85152d03460898aac817f10c404240b98c32167a021c081093a125c20c868106ae03442ce81bd02ee044c08686990c3212ec26680bf0172007c2b18043083a0abc3b485bb05de0cb22b1c41d082a158c154860a8977186420e84150e4e1c6c3f0860d055a07040f5420785520ab419641bd81a202041ab86990d0206f40bc8b6302420c8407189b50ac24a740f541bd86ae0c0c34c86190d02167424e841d082a06f42be860b0c0e0a7c421826109760abc10389b48977150c141420784ca186420e84150afa181c38d860b050a1a0424c849d092e11d4266813f135a081c56241bd8b3a10740de89b505de0e04130829f05060fc636b8d20837b15848ab40d1893a125c20e840f0832105436a86650d22198c2668d21027e05dc0bc83f1091226ec13980d081d30aa41568fcc81a321d4948408181d227cc15682a9050a27b404082b712ae06f4320863902ee05e425f84bd027e070c37f806d0ece42644bd86190d221cf434983b507a20344141827305fa259c49f896d057a258c19f84ba92f703a420a8419081e107424e817907e2255c4f6827312f527ce04082b712ae06f431e8415083a127424d80e902f212fc8888843090a149c30883230d2215a24f6c4150832103c20e849d01d205e41f8813f092e26ee6ae8cff1ada349c21888590e972004225435b90021132040c957037a105420c840f083a1274074817702f20fc425f8497091202041ad86910cce1d2c1e9829f0c3a1ce4421825f04ca25ec6b8853f148d25ee0bb849d092e1224948813f093a125c43ac0730ece1d8427c880310ea47ec9508dea90eb3764039875f1d123d8442ccfcb1f9e10ec43a474b9b7a) (ReplayFast.packedGroup 6 0x2e5254cd2db20ce09a48ac87670ec21eb440190a7089e2a648a58b4ea5b70bac17482e500ca09a48ac87670ebe1eb439f90a7040a00a455782210ef92cf659e906717294b662d985dca5af103c20e85dc97331d845cc921d9006113a536c30714da175c35d919b243a2db4845911f1709487690e906725724b5c88fc2e705ca447a96bcb3d21f62c6a845c2e705ca2db48458b59223f09b40b3911ea43b0b9c1728b9504da01bc3b387d9071a05840a78b2921f62d2a5b6cb9516da09b495a911100dd422e912815d0a1a1d949138fff080212d2183c1e9060e2c1a7dfc4410352023a5f8c44101212a6e050813c93af102c20b85dc81db0a9422185ad1536302430682db05ba023c07683b3069a3efa1b2c68524390c1e2d9829d04be097400a89d7011a10a42058bf1060e14cc845836493af16cc14e825d002a097c17182e50c42022404682db05ba0e9420585db0d5e48445358a09033e06b44eb823b02b62a1a84ec10f0f110d9614e825f01120d940cf853b00ca2dc40ad806297e342745f852d58dd226ca183c30725a74b4442f52cf82ce01b2961c15d22d1491e1f4922da102113a90cc53b2581460e35d85d68bcf49145a144a58806179a0b4c16909493b2e0a391829d6f01a475b4a478876291a5e8c42b24152f06210921894e709dc5394bb7885e48da0d5c5190355009e28d802695370a94923409d85d602723a8c2eb0ea1293e0118a9a89a710dc26946a587321a922b9c573149d29be19b8a6e8567110c1594bb383423b2a426c57310992eae211922c860319b41804b5d882e176a59fc3e9153f42048fd47af8a764b12183cbab04174b4422541e983d24b3c5e041e9a59e2a7c02292cf0ade16cc5db92c303d216fc5d992d304ca01bc3b387610f5a1f64401830704ca108459f8b7d16ba12740b6820b0a661ebc2e88bab099e10c486147af88420b9c17285d524322f42183c3070c6a0c3431982e705d20b940ad92b5071a0e141e082050f5e1b2a969d2cf0b662edc21092c304e601bc3b387ad0fb209cc17382e516fa082c29985d90bba187c5e8c6bb17a20efc1c34bb7a5862ecc03382eb05d22e54136806f0ebe1cfc0198bb6a5a342041f452c3a59e4b0c5e0d09d17814b3e03382eb05d200cc967509d8a76427254fc06705d60ba454f802b259f1cfc3af92c984e601ba961c27d2592108431085b30bb214cc84ec273258601ba0f4c14f05d60b9c036875f1f9604b42448127030621643b387d900ce1d0c0158033259e2ecc1728bb7153e2ef42108517213a2c8c089817703d2133c1da86bb0711427617582e700da1d7c7e5812d0912049c0c187670fb20b94417909d08be03cc26486bb07120ed40f652cf85d60b9c0a7806d0ebe3f2c093818516cd4b3624e816d099d4b2e22f838d0d761342417c2eb05ca20bc03652c99766303215ac3a305694b1e30f82c3077e2ce2962d15904d24b0e3b387ad04154b061f492bfa102491295ec5b30bb5416e95c8b228bcf122c27f85e7089e416c27352b584da4ad295dc26515b9421e14f82dc97672f645d9843100ce0bac17480330e7e1d0c3f1880107ce12bc224506782a24974833908698232d9c8168c10910b008c0898884a10f0bac17390868e870bac174874300d9415682a8606a5730bac172926308ce4ae2105c2e905ca082a95cc163105f20bc3b1493f87ce24fc03647498862019c17582e90056112c3a4880aa56f03e405850f382e243ca853c2e905ca429a95ac2e705ca056c1de8384a13b0bac172909ca56700b402452b18856259a8cfc26b233d46ee0ac91baa253122c940505d804644a27f6c033086e41747f652af851e403a82fd05f1e854ab60d388648aab15542bc4bc980462f22950c0211ef94a7e09b929d882a022a94dc27f01d14a6621084caa33716cc8cd5275885a49d294bc02b22f14a5624584b4a26b0f8489a51db846a440c8024f838cda3e0a8dac1412369425e0b780a122811e0625a85a123b502ce286846701f2056484b875d0f0202ca8bdc14122f54a4e1158aeaa5231ea43dd528f8b72186c803528d891610cc3c1528989da1be2816c4a320594a1e259842d097b3ffc25e52838b660972907c23316194076218920f2415191e2118646826704cc80e51d5a3aa0fa293fc22b1619041685c8104a4eb141c224526f8862482a8c7c48b231d45fe01c8c088c1f063c8bf45b58b6a1212304c60f082e18228c6c4db0215030633980c12319490632c857724770d043455231868603428e9c39923a548be06b8104a4230d14900c66d05fd3f8e39383511fc51c6e32e871aa3e30ec437d469f8d3e1baa7e2cfc504151a9635286ea9d33063c74c51d38d4a137437546998cce1a628adc02f00621dda8abc3a507b145561a583028d330d2c34c49b5886e26d27eacfd5020d447e039838d222343a43b25107a20e36cc0c38de8a20f064c0c28ed0a1a3142c6ba50c389fa113284ed15b016110268118408a0fb0f8415650099142007a743c19f02d644b403b80130816022a10bc3af00b6017493a8e87022e085c19646f3858a1996804807287bf19941ef41ab8de606ac27b505da0ba276a1a9c353065941ae0439037a3e20b0a818c3bf0d8a1c5a19cc2c106720b0a814c26702f9409e0b9807ca033016c2ca8058a02708ac13482c4a003218c3474fe582de)) (q (ReplayFast.packedGroup 6 0x84889842300f2099478b900d8a7e4032889ce751e1e1d6471250ed804200e402d90ed07ed0296052801ea1db008401c805900b640642c790a78a7e26a2845c53f04d62eea4d0cffd0a7e408c5dd88050b4649d479241cd885610b477e41b5888e49d42868f1a82fb3b5478a80df02fa44444049099044200840da840b00f209944d641b5997e0a14814417d81be06d48a3817d2046201492292751f6105f606f81b50072008402c80f32222202440590990efe26842058b0500f204fc13281cd03060224142817c9eb3437472941cd839a3f6c0e749a18072008402c80f3238a43c465f818301c6073486e82a721d9085e2f489a0836b06d478a4117822e1e3a0dac441036606d484582170fd2408c3cf88051eb230744324f59888243c40c180210072016407981cd2226429c7ac5113a4163e2a888c44b08563cf210bd08b0882085c0d981b5004200e4853911110ca165445490aaa22300e401080591eb2110465f90f1030606cc0da82a722213d66217842b1eb14446079844b10161dfc0e690dd21d907362118b05027e0ef40e650ed9ca6045c60e832ca1bb42e47c550a788824372845d1470c52419e1fb899ca0c3178c2734217804200e410b889b215511f642f80f5a102419206fd0611ae1025604a803501ea11f406f50619a9e417e215905d0895043e1328bba81e309bc0be409f821e027c0784fa7830e3e9a82ed0811ff9416e7fe853f04d6408c92a8bbaa01b168c5dd4fdb8a0e428a7d3c145175d300e27c919f228e300a775c00703e204be876812e9d7b14fc4514c338b4648ca17ac7910f4e0bd48c44c11800e02da5f0c423204d2ea61e1850903a12e8e17c838e97334a144004b958a22296a5bdc17316db12742684b6789f2171a5acc15916b12d76050816f018d2d66233908296af05cc09cc49d027118d603486349537128c54d4b53874a0f5210bc039004243c410b8cbe969f057c281897b0fbe2eba5a5c15b03a12d0e24e918a967b0f040e84b3b82b6058470942a18542023c1d282dc9673056c0b38ec29663060454d817e836700fc0d94b2d87f6226a594c40f083a176a2e5c4210bae172c2ee4b2382ce058470b4b1f82ce3b8258dd06100e52c5e15081a701111d6685c875920492c4e27f850b19d52b661e6824105c12b0e607846716492ad6089878881db0a947df82b30b5a110c30b860d01da0b7432783d30df12abe82f90b8953b47dc2254a999942142c64b4a958b66444a543c42f08563af2536c4ff0a163baa4ebc3f700b921de210911c905f10842ea841d09911fee2058b5c8f8310d493047af8c46110415285ad226d1e5e96892748d9710b431ac4950f0518ce07c9167000602c22f3c02d13b50e36217842b1e910c3e248848b1d1904ae24a818702550c362d9829d04bd0b8e01c80231fb507a625a84010891066e17982ef0275049e28385111f4d00de0f48b070f2e2f64093826500de1d9c3ec819b006e1b5c35d82e705ca4ad42f3838d070e05841df8b7b0f822ce201bc12704ca01bc3b0880300ca0ba4175875f0e7e1d9c3ec87ad033612a40f4830f0c6a0c3431982e705ca16fc171838d070a0efc3658877214e217c01b42e385c6049c132806f0336108409f8ad902c2053c3d78b4f085a49da3d7c7c116450b8e093826500de1d9c3ec819b08420b9c17285b3258a1ebc29985d505c64ad41c28b71077e187c5bd42e3824e099403787670fb21eb485387fb00ca0ba4175875f0e7e00a40cd82e3027e053c95a8161150e2cec58b849d014245c40118c81094e44d400f47fba56a2a720cdc79703362f6460687fb15322c4a3fdc127181a4ae4132806f0ec2200c3b387ad223e1aec36287fb214e16cc54a8ac3258a1ebc87d8533156a103c30f85d48ff7067c95c914b21e2105487d844f1659066e3cb812704ca066a3cbcb8d04fa049a3a1c1830dce139a093c1e9024e2c1a185c07322220e12183c03920b9049e0938533060e4b145c64127860e049c5c68421061609b403787670fb24b642f3c26d05ce0b9435d86d7071a0e1c0a783bf16ad0ea613083a904b90c2e183812706162e342108a6d05ce0b940b6849d033e1f0409b8019003609b4037876721321f642f38161259620ba2f3c26d084216cc7fd825d0bba110c14286d7258e18b2185c307171a09b40cdc06f0ece1f6495a8b66824f0c1c5ac8127170a2f8488f906725721aec5a18b1f25ae43ea093cb5914da0c1c58d812720ce066c136911f00de1b143b08b57100618542f38b5283374ae4032819f033609b40b3911f0e861aec362802913ae2ce404890f10c3e0a1454a900d1661066e87d840f083a177435d911e824f070c0f4830f05d618d4185863305ce0b942df826d00de1d9c3af87d91f962abc5a5814f024e04b41c68385092a0efc0cd86cb0ff61e5a557c06505d20bac136806f0ebe1cfc01487670fb20b9c172819f25b62ca40b0838d070a1aec1df89d7186643c4048861f155e0a148068c2a96372e5459e8b1b02ce40b45cc806c96bf1d8490e4b59860e2db45ac8b8516be489488892b496b30c1c5b6906714da422c5ac8ba30ece1f645d492b516752ea65d187611006113c82d84510a1a30425d1c06f070601b25accb590d8a48945d487610c2a200c5d1842f24154b7e1f392dda1021142589d06725722c4a58dcb1b2572) (ReplayFast.packedGroup 6 0x3f1c2e441b383661d9a55bcab9156e0cb20dec02b0379402e341860897332e649224fd98d8626c27eacc6f155e33120dac53f036a3ff27adc53f0d861722743cd93155e379a73bc533200539ae8558fcc986710c454e4bb18b462ec260fcf5f08ce38fa5d4c3d30c4a090c7ad44f3881613ca5d0c59b1737154c2694b6d9f9a3e02544c45f23d1171e29f85c6949f050c0c38ba889d71b04275498f8992133c22f813f163517ae33d867d0bd5213e0b88b6c809f213c0278f14929714ec8b4404f97fa013a31fc14323f911662178a9c85ff2e2c661423d848a08f484680890f1e027c240863f08b20bfc527414982921b2c85a484f809e213c5fe8f64928b140c94a484f809e416c134806f0ec2200c88847e78a763e6209cc16d02711d660bb84cc8c0b181472240ab81560122376c4330c6918167978ec724063322065c2ed0195124e2d584930f05166624e813c88a3402c4ab4409a3ee217a0e6c80321c220120d4c345065904562888450811f0bbc17890ea809f0454047804f0fce3a24097cc1f1d0d0456047804f022a002c90d884f03521024034812f092a3d820d4cfd9022b013c3f38069011e437c42781150dda0734248860500e21b241378c331ecd0456427804f0fce437c034808f0352045420481cd092204be7b085991ecd045602781a70306213c3f3808f0562437c5ef8bdb1ebe3ff424887590fc61fa471f8fcb1ffe05d408a82af025e054c36490f9018d213e0478f648fcf023c6ae46cb887218d2302cf0d1dee3ff45d087e2839b3dc40e68f0488133c1c78684390811166621c91d684a717fc3028598811f013c365808f04a625143f3884f0016307c90d8e77085a39d478b840980d212542d18408909f094c4a287e71d0e437c82e90df1d0e094c4a287e703523efc1428e751e2e3c3c77c8069092210bc2d1898f173620043f8884f088e49842f784fd1cd51f9e7ec8fd51e22437c74382b105663c3c5c78b931cea13fc3f38e2502ea0454157909b0026005406390eb202e12124a2d05b04a73c54876800b004a307c84d8f9f248a200c40287e50eae3d640bc8a89008a3a6c0a5822b129625241298944a1db43b488e844f1dd63cf288ed0df1f1543b68768f3d1f3e444e7759244a1db3f547c94e779e4a39dc7fe853f0b461f8c5dd898f04ca03a478d4fe182ea01d23f3d0b90fce12ca60fc00b001a067c0b5929e8af73ff429f82751fc112ce2488467029a12ca047c04f0d96023c2bd8c1f194e023c2bd8c1f039a3362844c29709f5307e8a5802116c63a1c60f905d9e1e3c4422788011cea263c78b4c1fa1122d8c0e68f8c8af7335c8a5857b1f2610b427f921716c61f9486e8c1d183e394c41f8ab520ca102c7cc91c521e2068c4324a71a4be111a2bdcb631f15023e0479147194d023e8768fd9228e437c1fc808f19a24174227408fa136005474382b30886444c04782af0b7243ac42184850d9214fc2bd86af14e1268671e8446811f110c1578fbf011e321c67281831341444e86f8fd519b543b68a38cd6a13f09bc36485c8a1133ff429f826b1fc31b240da4fd98016426a7eac2af1f7d1b2e3658d46881310247fe4f358a16114240fc81f0f1a0412775c8050eae3f9a278c46b09e221326d7c16d0999352e38f8dae9807067c57e410d821a42e2087c3a307ad013e087804f180530fe07c82f902ae30fc7f94c0398063c0a1aec3bf1d99026e0a2918902560d7404d9184997f13f43234c3f800e02c2601ccc317163d925e3c0f91c7d2e9e3f7848d0f052e862d184350f052e6e2d184350f8d2e2e7fe853f04d608ac8ee4b8388ca11847ec4b7981f242e42338159236d262639983da81bf0e9c37d404f821e037c4c4804f1ffa408c402844b08563be24c4cf15009f416c027476988ce3b3a027ced51312013c82d876921123e2a3b4c80921321d3e1158f328e87110c15787e10e860242027d05b009d03265d5874f04ca427a027c9892222200c40287a70fca1d5c1f3845f0ed208ac027804b01e600147298bab02f609940644769900a1d5c3b44a899fce38e24c9c2650585263e0348cbe9317125c8f74989a0b6335a4c2c3c30dd21c5a4adc3bd02be3ccc8148aa703a608a4111828d01aa3f523e4c4530f9211aa44bc26f0d9221a62d185c4907709bc36487fd82be3cd23a7c42302f61342055c0ab0e7d1b2e82d8d708cef20e4434462b80d21b2a314c83310c21a3a278c7fd1075043e08784f117f62e2c7fe8c030fd513c608786830d0e352c010862917422d6c5c1842b02fa2e9c2d18ffd0a7e408c5dd880504ca49d42238079173613f4205840f09e118a682d8bc7085605f461f9245100230fc5448b790d061a0433b832706361a1434383d5077a261444b898d131e264c4c1898b0c52162c2ca862b0bc615644c4895b0dfe1e0c32c924108ae1a8c3a788609a972b9c087417d88861a0c34282af1a95043e0878f03021e05f48a381cd1ecd04be00c8093025d26867fe87e31f9609ac5d88fe1080e3baa0becf65021f037c0be810f13423ab265fc4912509268608791471dae07362d1908a836b1fac0d9c4f90b91045e0868ffc821f416c08781cd228e045c82e81b4822f0084211807904ca2682087d05b21da008401c8441235a06cc8788cbf03060abc08781172225043e8568ba500f214fc2d1810ea227))) (q (q (ReplayFast.packedGroup 6 0x7d42b6815522d214cc8eb85d701221aec0d88945198d05566248c93198a0574641817f10863adc4e685e3139d024e0268a33012600b425480a902aa18145b0905908ba3b1a302c4a90152026c6ae445d8c421084415827d0b662a5400c81f50bb614cc2a286d107d2167432a87e308da11743f7847b0f81026e016843500ca00dc0ad859700da45a43af87630a8214d47e587ef0eae259c3e08049009619f404d4155805a3b245fa8bf91aca256403680650ebe1d8c2cb91691f961fbc3ab85410a6a1f04024804b0137114c23580f703f2204c40b873f01361d42049ca33023e324c6658c49023e056c139806d0ece1d8c3ec902320ca33243108421023e0c3413e85b306b2176c35d86d707160f04667404d809a024c0aa8e131a66438c761415582aa344c5bc8d5e82ab480c71f4093823e31bc6628467198a3124649917118de060417c806d0ec61d9440c8fff016e420c0498097198e320c25181b1026d01365198155005a2ccc210802d023e01347098d3320b22c5c30243898d760aa2026c421005a2cd468980f902ae0be4186827d0b6601341ac8d630c42176c35d86d722ce35a43aa83c10faa0e2259acb3b13b645a490192d71c892cce7648d651d2a391a0aac11f18de312408f8c9302aa332c210806d0ec6408c8328cc9162f1884139882b152a07c42998a02959706c454d44eb8922051c2754a3397fa28ca4edc2331595179e80290690bcd01360168233009a276a25cc6c909712abe7fe87e90dca14fc13a8c3e9467251c6ae4a31833e022c20a813c861b09f41864a27829e01b231fc63f24e92896288844c9447105c205912491a7234c10088da9427055c17c80b081cf039c2434a0382c20be47e28072823f251c08f43ab966a2ccc196411f875645fc08f8d7287570eac4f2c27520190eae1d5811f1ae1274695f8ffc933f141c08b43ab933e090c1fb811f24e60a742d990b515ce0eaa4cfc0392326275c007882b853a44223f3c7911056139a2aac53b0aa91da628684ff1a7119768328d6e8c8b10bc2168d7e8c73360c03044299462280c2ba8a3285f7419429d82fa86af038c899405580aa39aa1a4c3d30a3607ba171d09d23310b5e8f092010bad09463b48e1483b3411c5e8411f84e62ff48ca8429023e0fdc8c98a9d1ec9047e14e827305c6047c8bf81d904a20b5a0ecc1d905c7047c5fe81230fce266216bc039011a110420b917f04fa0c3485a83ab1426288c85986390c8a1a04513854d144a17a451085711875076601c805d001e442208fc29d023e090c0308039162e3f74171808d0112102c20a8417033e07640ed82d709ea09943108bfd04c61214357898f155d047e14e824300c23f74171856f17fa00e4022808d0112485c22080e30c42047c18a8357069206ec20b82b704c6267c09889e513a2271c4ea865d20990eae01c808904fa0c3494183ab001e496a093c50d024d1e2e2878f6a8c87190c3c552178072022416f80e3069e047a8fbc4671c65028e23680a3018d44ee0159166955f394c5578f8a9d0f0d94600c27322752e862338f8a94d300cc82c499f82c2394a439c18510e6267a4b1c15b02ce3b7a4acc15b1d910d964ac83651741172e1f483e70a66117c2e549599bd60d961b28e8712b247dc139896321c630cc7af4a078dd229a24b1ce3f1c2a461472649599802281c1b2827300de1d8c81183e90486188413e8ad912b20bf410089629fab10ac2244c0184e6281c310836500de1d8c81183e90a66485c60091ef1fa93006743921704e601bc3b1902307d24a9c1b28c011c7d485e1398c331d0f09cc5038365242e3a1a870c6d70a3620ba600c06f0ec61d5c3af806518012d2621085d716522d242674e77900620143b090e0980300ac74180ab83f202aa5f7cbef07510d961b292b9174309cc6198f6286cb2e8450392b904e647dc73b836518662ce4039875f1e523f3c6f2828521990d96121862106ca090c011811300b200a403792a70ebe117c7e780cb180213d41428de5010a10c479452d98a223d0296bc62124bd2e8650392b904e64b2c661806f0ebe1d8c3ab902307d214cc74182210fde18841fc8ba11e514b2e95c8ce384e630ca589cb1319b6141467152c784fa176a962c3e90a6647ba54bc167152e1a4295cc273257107a628586c503d11a4636291308b3f1a442cf52b980de1d844018dd910be372a95ac1871b4947de139806f0ec6408c1f4853323ee281a90bc06f0ec6408c90b83e8a3bb10bc6ff4a0784e6281c8ee42d185a20b2c12e4be98a662fa2503cbfd18663d923a0d1a5140e1d0294fc1f304c54a5636284b8837b10ec0de4b49827e2d2292fc533152949560c2899ea48314cc3cb5233a5ba0fa28c1d18303d143b68768a94a4371b3432a51ad9f9e46b290bc53323ef18848f7c421152947a61ff8998a3bb2ff46f651d78c4242c28dbc4d3040e47246f28215105a41048c640cb85e6032a1e7c3cf05b1401e2dc9006a35b0a14043518b8c360a7c16d5185a4de411e8239224a2e305740aa8c72847708ec16d515d81ae205a0d4c2ed0351447e14f90eaa23b1bbc87c51119c2243f60e281c0a1f30a7c87e50eda1da200a7ddcadd002a3eea876c7e5223142d617782f104c53a2e0b3814f1d15423613b8458a0bb20249225017853a3efa7e3c505088d3d0e8ae8f429573) (ReplayFast.packedGroup 6 0x39a44a08c36939b01bc3b08803248a110c61140cb8236273458486410ca60bb417980392156032c44e89cf08ea11c40bb80c4939f1904329811308e9032e01c90ab082643c420c90ad08be032c4e781d503b6132c56149cf85da224c44380ad1649032e08980ca939b30744c1c143102609944bfcc3315c525f6124805892eb047c027497392fe25d41b3898292a316cc85a408f850a023a4a7c2ef05e628c22ccc4ff2251046e08d859922b21d84401885f1769250617882ef223516662cc8ae2927f08b45e148d7a2d201bc09f927690ef4264161487184ca204a40bc50d24fa119c200926690270bc4177926a8b33050c08d905b183912e6215927c87570ef444c437985de0bb44b9897d06e226420dbc22b157d050e17882ef24d904d61bc836b1475046e5c7811b16d218cc5848431036e04d40c281430756099417882ef00da1d7c8d6825a875704d40db8143030a01cc3af8fcf23922ed209ac1b7097216640198b47086204d409f80730ebe1d847e788030756020a2ccc4b9006606dc21882f105de099413b8b51026a04fc12d828510e201b21d5d1790306166490583aa8b330bbc1798598897306dc5fe8bc4836f194432081b715c612e44098021102e00a401990ab178a153c75e481788623f3c0418183168e0bbc179813d081e46fa409c4b90862204c40b803300562a8240bcfcf05e20bbc1798083010a060c14291210279204e0db8b46897320043f1881315c606dc5a3813502de205c43b84b917a22f1243bcbd1163912e6410850d08ce12e240bcffd1859204e57181b7102e2d1a1b6c423237d06de18e8321024a06dc571818505de0bb44a8894f06da09ec4a6463f85e20bbc88f4633839e2e3a09ac31d06420bbc179813523d6066a2ddd1ed0ebd0eae17782f3169a43dc61341d98b7e194432082ed05f209d429f854f1431073e17882ef04fa49aa0e6c28521d507264b6836482372da40e7811b171e047c31981cd03922a345fe863f1575073617782f315aa2c745df90e31772125c2dd81cc83932b8c18f831d06260c845fe920303b22cbc1d58b2b0842125c0e44633839e2e3c177863316862b8c0e6c11f09522ff431f8812839312a421581c90ec21f940e690c3127d204e5e28abb16a2050c82981c88e8f307431fc2f1105518ce57182f105de303c0ec9227085e204c5e541cf928e2e3a08dcb8f063a0c8426a81cf037621dc31f8e070c66407c08d818716aa01345a04633986201345dc411b8e8e047c1898321023624f407c86328c7f2d1c17882ef0c7e235a43bcbb5128e013421682f105de489c43b4747823e2afc0268aa08c672cdc0268b1c839f141c5c781cf0e8e113c401880510161d84882877b0eae1dfc4a09225139a251c563815901f218cc4a2837903a5273608f8aac937f00948d54959854a110c2d686170c1525065c781cf0e8e10b4913844f10061f9417882ef05da0f9c22f883711af2b54026887795e2204e15290ea839f047c17782f316861274409813d02e6060c5718b25027e141c03687650f3e073c07c8aac8e8f2e3c08f80f715d221dc595816f0e8e103c0cd48779562141c26a8313064202a407c811b0a3e25023d1c7a3089120be28f8996902f05cc409c49d0335203686c804e8fcf151443b47c1813a1f048468d4e81ef03dc93a400180024a1225cc15f0971197632e8f608f83027479447519ee6140c7bd465d8a063d7a2acc6e9137d02764a3809d0ab209cc22c4559809a3b0204ecd35009b251c026809d023e312c92280f79006036e3b0827302b601ca04ec11f009a330a04dc3c10e2d024e2a29084809b251c02680db0ab20134049809b013a408c4028bd11ad502762ac804d0126026c91f802d086a0fa42998d6b241620143ab829d061a20ac13e8019002a003c8a0817f026202448eb8d6e813710d408f92ab095200b4054843507ce0fa4299865f0896200440287ef0f961d5c95887c12566012c229846b01ee07e40ff880d102e141c04d86cb092a061c830409b8152027439f91ef0c420fec13e88d68127036c4e88d70809b01345fe815b01362fec049404d95be013204dc5590152024c04d8ade8c0b49e490e4559928e15622cbc6230b2d156608f855901262aa45b28b2124062b7a2acc11f0c0a1d443f3865d18961fb43ae85588fcf1d44302811f189627446b88621086a00b42ac8d150eaa1d5c07c927d0fca20140708d6b07ce2894224853308be35d427e86d7105d1d4669a8605886a07ee1398a9c81b70764032802d240607243b087e500de418c1f383e90ea61d5c2a081fb0fde201439f87c124ea036c40b45978dae175a2acc02d22ce345222ec187236a12543f3415588824642049c947009b28cc026809302aa35740548597005a41640548b3900da1d8c3ab902307d214cc04d8ec70c420a74186882b04fa006400a800f23ae175c04886af1412450204dc06d0ec6408c1f4854107ce1d7c3f787c108a610d44b385590cfa1d5c3e5803700ca00b422e809a8b2f019401684351d922fd45fc8f6f244a05748b485970ebe1d8c2a0853508c21fbc3e587572046259c3e0845d8092012c5d3848d0bc603dc0fc85ab17061cfc31b85030ea2061c2734155823e332c08f8c49192633140ae84350bc209cc036875f0ec61d948118fff20ca3324310829d061a20ac13e801503e6)) (q (ReplayFast.packedGroup 6 0x152429f895e839b0c4c18f805306f2093c32886410c9e073419085c50a92257a0e6c05306f2193c189831f049e08d432886410a920732327d257170d073629c895e80a7014c36e83790ca625d432781cd0c7e2be20e6c2ef05e210dc0e689188c9f194c41a86510c9e19045bf8bc3175a187408d8bd30a922d8c29c8bb90db61b144d549199bca3f3c400844b0c7e2e1a029c6dd06f2014c49f85bf01962eb40198437123124fe15b8021063e0c4c038808f049225e40148033215624fc4464979a4a224665f9808f1231014e36e837900a625e24bfc8af0e1222aa4bcc2b700420c7c1898b0117e600e4855822d04922232029c11b019616fc4a080528dbb250457186dd15f62c0236ec3790dba2b8c4bf8bf3011e42ea48cc22d16491b764a0863f05e20bbc5c38af916fe07349214321863e0c7418983210a722ada329c5bf0c2e032c5c3405396c6008432886410ca62c445878547019a2bdc23b853708ce246453290ab00a608b450845c584560c7c18e8313064208b455b43798c360de45ed8941171e2ab4584843100560bc4177822b039a2c921bcc6190c26186c5698975106a0de478c8af916fe2e1c218811b16c62e5c360850b089a200c400907b1f9e17146f285a1050a42d21bcc8350c9e190418982f105de43ac142810f0dba0de45d68c07160237941df903686f30bbc176811b16c630cc61a83790d9225e41b3898098670efc1bc4ad38c36184c41a82f105de43ac4a0828515a62e1c56d8bad1602432c4ab4ad39866416c5694c3398662bee2048afaa0bb07fc58650558736035481c40e1805603821f5d06f07d51ae635c913487bb42842a743a387460b341ee40e58b5a0392829c7330c5d41361d283a3208d08ee218823a83c7078c39983dc8f4313741cf869e8a271e842894d8d88263632823c039011140ae00c8262a04f1274264498983c6262243cc8790d49403e21285d49ff32fc47674d8382ca054c7044aa98816103c27b4aa195522a8205dc0bb1b053fd620684190995324604e8c909a6334fc04e8d309fbb138c08547358d021a0c39a4fdb89a214920d4c683074e06a27e2c01d04c529ae3578a6a808301040444ccb90be47fc1034b55891613fc6654b1782262c5a4eec061166627745aa4fc1a45a42e27ddc15923513dce29d823323a93dbe36b85229d7b05cc8b141bd831e06f275bcfd122f1207e89c91788a4f10ac0168fd50a4e200c40088050fca1fbc3ab83e724c2012c23080d7067e207c23f4ea1a0aa4932067c033086e033a74ac4230502409c735c00f1f79395e0418fcf100249ba546c02100f10d4e22180390562016c02e8a8d01c60d4a702c4310fc6408c7e787ef100a47246a4c20709b61122691d03b0c11333e14f83b68d631ac437a4ccb88ce4a022d7c61f0b5d30fe2218ff89877441c7368e991b4d30de2d9825e8b5f30dc2d786d30a8a175a61bc5d90bb615142a1921a986330c478e822b19b930c61168233195130b631d864b0a9d309e69182de981f063c0c28ea086470c8c18a824697f709fc5d54bf98326010a561c431158649ba5ead1c90ee63f52517c7e5235d28b60cf90f0945700b429349f592ee10744da49f188622f521a3c347240127be4f78a2b13e2138c51749ef945a27bc26c89f4945b136c26e8a2c97ef45e43b9927495d31084574404d838601325fac2af1f752d4e0eb8b52812b062c04a4bf183863f6a536c50d14d908fe21e823e974f145c5d3445b814240aa04fc03b013d03ae075845a96c3046c5b0483581962fda1fac43f07e914f629e883497971ac420f4bc5a08601b25dfcfcf15612ed601c819f253a43ea5d3c49723f12de67e787ef236d2da6050816f0946060c09b4b6582ea00947be460d80661bbc21f80cf8c1a181c1428553019d2d5659991329587200c561880096a303d42254b4d8a7648ca3f3c5430fcd2d1e13f85dc96871e640cc42a184563a0a11dc44b240e45aa01fcc09007e0a9430d82a104752d065f785dc8a4f10ac2934b3983e22fba59ac43d23852cce0068fc0876317fc1d886f6965f3e3c2338e5685930b241a6810e965714ec6a44b259c0a021258ec42515a92c5e0118168960b12740b884ca95d31b5c8a14adf89fe122c9434ad582d62c12307c0f90c1d2b1e598913e958b05d48b14ac38f223f3c4394abf80ca12443c1875f24b92aee0d08afc93d710fc88e483b80f2003c1d444a1893e128420e843f0dde18544f585d90c0e1b4c8e645698a1a482c401910520f620ea28ac4210a2914be01c8bf08437086c2978568956306148e44731823e0d9234bc3510cc61cc434b40e58ff61832071c0e301ca022a554caa91f1e13fc7b44aa98a0214147af4aa19f2e3d842858f869527200c3b09158951b02341d7808a9477108436b89ea946705d45824a31a4724ac250cc63f18450336012901f02ea190432982ed05e611c4066495180463fd2065cc1d039e032a4a7c16b22bd06de21f91368197032c60e8143102625441328285036e2a34569894f045625041608af11413426482e41b7953a30cc2178a09201e08ac0db8941152528265d2894115f1273e212883e930749143b98f5c929f2b4c93f8ac481973074065800b0046253c4c18b08939b16b42109248929f050c5718b250236253c5a3887100de1d84401811b229649144e690f10306) (ReplayFast.packedGroup 6 0x1c2449049398e261c2c49c48d39cae234a488c9111cfb16441fb492d87c224b272bc479122d11d6335847493af007456e492f85a60f6a166c2d308360074166825c91df0f8c49748eb921a2292469c8d11256080447745fb93ae2cb210ec3e30bf608720fec8d303fa07fc4754d8d84261ec22c6c8fd1b1a16346874d8d8b16162448a49238402443c47747118e2224dc389892284b719ac12d4d2b92721c1449b4bd380b20fe2388c70f0e222482087c41b003a043c1eb83a104c524be2fc8564862f0c5c810492d89d21202471c6830d5244d2164c2c91a56363246fc8e311bd231e46388d0921b2f4c446490787c62432467c907125d231e463870f119d241e496870f120d245647e89150e1e245a68bc8cd11db08044764d0f926624c43878908875724d4382893280c73d041d58d751a1e056c0328f690856018a259c481113d0716259917b038a40925e9c575115513ee20c841320fa13ea486c6630a9904ae1ac812a87571034008807904f62f4c4868ecd07563c62687c90d1db128be3b68a2f0edd30761b888f297a730745e940bb8176224a611c25d050a494260ec90d184630744868c231a1e43646504d0f921a308c9498ebe986b060c3014c339126228c100888c9847243415b83ab87b60eaa60ed05b1de9301e0038204977314cc105490d921a3c6420680112342301c4868bb91e31301e4868f19002e104c7ef4bd39e32103400891a0921b10340088bd321be20fc4864bd397a635d25f9c46725512f4e7b48f41165f09a42044ab782962ada486c473165e227245ac8b511e60dcc48640fd805a42e43f187ed1f9e1fbc3ae8de52392134c02580490736035410980fd17992f0e011816f00e92ee67438d748cbb2fc432e4bb182c201b22dac29f0b692e962198033031e020c8be8bae85e70bcc43d4b9f885a3f1a591cb2302b6057c0ab8d16973b49a475d46338e4e18ca5cbd02b02752a9614e8aa488a309c41478450971f3adc8484b878ba21c942a84b7f869a0b5483c4b378e560d14166810e96472c8c68681651a6d239635786e291c7239438788e2814b00ec0524b279bd6047c66a4b259bda047c66b4b118cb61a3a52cc0d5072640e22e9c5d314b12c3e2e8828293bb131c2a541318262453233ac02313b918c633a807281af0d0c38380d7245e1e143c6903310da11fc318868c961300648754b018b160fda237c5ad0c26181a236c50f2529089e236846f044d1bce1de815b0de5268628589a11fad16d687588430b692bee24c8c3e950310c483f4a7f94fe2a043878a5a95f32ba430f80931781068e0d192ac95ef184c92742f188be0bc2578ca9308992b8e2d187828aab08b42aa46b78c2e493a326c64d0c761adc7f447e786320c540df4499893210543f346cd8d9a1b4c89a45c18fd23ffc3f584f902ca1b2425b84070b81097e0f982a72505024613f85b308860abc941825f002a0074048813310292b4e33683028d4708ac3514ab7812e124423390b90fc61fa47e586e51ffe3a7a03ec42300f917a610a85e910592ab61d281be954b300c0cf8013011129ce1df8267058528662188e56942344143e39235096926ee1409092935710c44db498184f6462a307c5030c1d25e61389197109639fc4ab497788622d424afc27d14463fea4a8c75722d924fe1158e7c923302840b78025145d21c65f785da906b05bc9324773a3921dcc42f48158b66109420f47218e421bda090cfc90241204e3f1902312ee201427e8fd48fff10ec14786e90be11ece01591da8ed73e14741474784fe27fa376c27f25051b7629990be8db7187c89146b18b521572351c02b1d061dac7f54001851e210442584f900021fdc2fa8809047e0b0c38589f28d2b1b240da403f888600fa329d0e722d919462d6851f0a4a193e21f8615226d190632d8fdd102a1a32319c3510d29189e32d8453072d171638f83d68acf199c8aa44298e4e0f5a1eec6b12096176a1bcc431085e341a0ecc1d90c663072178c53307d5096e2608470849f0a04858424d8b4610f43ff41d997b62e3c5fe89d1049a046c5c780cd0c7e09ec0ec8b36839f2e3c17882ef039e09ec12d41cf971e047c0e7836507b9073e1278b8f039e20d42d1837907bb194c56d437994e620d218fc151164d093e50c8b8e849b18fc578405380a6093c18f824d173d014e02982651026014c1358834863f21c4029424f839e093a12dcd0f237d093e41a824d84ea014e12785c50e8e193c127824d15b609ec029864f049a2b6c01082f105de343c03c424d8c9e093c0e7883506f2168c126824e80a7193c1bc824f00a62b6c0e788350b46093685b8a7317e61b0c3128c0680a7193c1bc824f05e20bbc029862116022a9441a843d0056168c29f85c310823f3c13d8fb504b5014e0298567049e1944320831f06261a8c34a83dd049a189c1408bf30a7610a2313c6a300a6189a351c379049e188c5f98bb11069194e0658bfd15c5193e06585c5a01a0de22a4c6ed0ebd0de60298c2286431ecc436923a849f2f6c029824f06410bce7e782f286432e9482d80ca85e72004922424fa01a032a11ac5bf009d000621785a310821fdc2f5884b0bea3f3c147823f1fd6021c1618339072a0004270915b0d4626ea0e6c2ed05e62542029c6dd028620d431f805306f20c7c189824f039a2e7432886410b8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1984336890d114622ac449884d0cee29ba10ec8af1152015c1f1821d046f19a42e6854e843b087414b88a11d7e22ac02e88a3113615dc1638891059217a411b88a485933afc455805d114615dc419886103fe0d0c447888705a62622163c05d0442015c59b8c32852f018c02b8707115622a418185911135087602b80bb8e5622a205cc49308f10176446805d1152015c16a872b11361654316405d911a015c1f188a91bc21cac1644059863a0f5202bc05711520a5c00880170762017420085911155015e45482970022005c1d8805d017208dc05d88ad0dfe011402b865700b2123410e8f1507ee162c29f8926846f160c1fb421d8682084c2ba8321046d016645482970022005c1d8805d017202ec02c888c8177187c1fb4059869e02ec34480b9076a1cdc1d1829711520aec448821d0762007400d8011002e4024456805920fa227c452867900ba106420683e119ea228c6198831113a1324163434f8d122264200856f115a02e4454834f073a2242163c4ad08a63e2c60682c7211502ee14b8011002e0ec405c805d11521ccc580848d113222b414b8011002e0ec402c88a306f6080405d434f8dfe22ac4568657052e22341a0868b10c241dc4548057003a004400b801b0e461ccc4579009069e222c24986a5112a0954447838306fe22245a9834511250e7637f801d0022005c00d82bb11321c8c399872f115e4024455839d0682195c346886120ee0d3c34f888b0927135426c8429113d123614b888c88f3137444543d989c61f4a14bc3d9115103be20c83e10826120414b80ef09ed10a61f080ef09050f661ec840187ee226a0e5c01d0022005c00d81ca817702ec44441cb913240240e5888687b3165444d405780ae22a4168c41b003a0b4202bc011002e22b402b88a90c4a17ea1d8c3f911350e9e344888d056e0f8c30e8565165a229447580451b190e8e1f18211042622447dc88a4839b0734860436b874e17121a5c34b08510d3e38187a086870d0c5884337804a2d72181c6610c650b961d38d4a80af1aec02b42cf801e435a166c40109190b2e175874080ab10dc306405180a20152163c5a30a790ab620784a0843f09cc501415982b2205a107c42f144908360e187c083c710e424941dd84ce083205cc8ad00af018c1078057003a004400b801b11561c3480440578172077445482c7069e148c02b82d320f2078c1d284fa80af22a405c81dd058e0d3c1d1889b00ae005c00e83f70b06087c1fc852316020f841568053059622bc34183a720f213b4196861b013e1bdc31d830303f90b1e44d88a9017207740088017058e2dfc5e942c7859622ba0fec1fd1196231410188c0841f02e41a881dd05960b1c1078934858f02e434d889a841f0e9c1ec40b9841e02e20efc1931cd902e605c81df00c6242c386890303ba148a0efc0b900c6242c386890303be239c19b82e50596243c26a84e909da240445e8c1d01ba02e4485867900c6343c165890f07c60f8435a9035075a0ec42f085f911be233c1cd82150ef20c4441c881124b220a4482866f11fd077e16580b9121e018c1f183e1221e242c32b870d1206077c163903511690b1e05c81dd221e242c32b80630e1a240c0ef8419081a19cc7ed41df8172018c165890f03be23fc48a892d12020b1c31d86711a56241445e80dd07ee02e448580631a1e0b2c487856f0b2a231c1a0868f209e218426a88330bfe1bd2163c90b122a24b448086791a1e0bb434183e307c244d481a869d11e60b9c1fb856f0b1a16542c18905118e233c29483410c4e40020efc3e10186130c49041dd83ba02e444c41dd83ba0b2c0ef831d074e0e841b588fb0cce0dc447841df83be07741a883d683bf0b2c1668935078e07741a881df0bbe1c820efc41b13ae0b1c7e282cb059a24d40ee8419003a004400b84130036210c81d83ad0342401c56e8137059e077c02c89130b0e0fea0eec0b91132018c455870d05960074008801700364024031870d08f204fc20c801b03ba04dc45783731086225223cc47903c2222223cc01d0022005c00d900885970b2c45680630e0222aa1d5c34507420f621b5c41b08320c9c1d086b88597443c03182cb06d6083c34b891308f2345a1b5c9330e06247a165c5891222083c34d820f1a52164c464910f040223a2107c0b9121239f447e40b980c602e437387050e120eac73e891681730ed4031836b1276198c6878937119a24ac05c856f0ae223bc46740b986d624ec0318663076a24dc19e88cd1256196405c86290bfd02e61b5893b00c6198c38883b5126e0cf4466892b122a24b448e86590cf202e41d688bf11f20e4c17380dd0f86018c68783e3041e23442b688c7119e165410a862d0596237a2ffcd0f0bc217fc2fc88df119e085441648cd8cc6018c1da88cd1229234668782130422233c10e88de919b198c03183b51602343a331c36b0cc61624499466386d624cc1b5892b0cc6164c49188d08cc70dac81f88d286d73bd41b545898b12241a1b5ceb700c60f8c1f083ab119a24a4331903506d623da466c91308f2233488788ec9deb3adc75fce7d11353ade031870f115534ae1d992889a2f345c49449218ce611da412c92110491c26695870f0e1224ea74fc91f1caf1a0c3548053226924e61f084709263014c48440af923602bc47849258e2624c2490c939124a) (ReplayFast.packedGroup 6 0x8642c08d7683fb00444af41eb903230420edc6d708422d24132898f11ae072e20e86dc8337064c21d815122e505fe0bd8bab093a04c209dc2f9182232f209bc04f1b8104c600880a1004a04dc22d81bf1902406a087ce891c7e37647b091271ab903be3f38357037d035e8fe820e81a3127494c40c380220eb44e6903a81830c5c15a40bd80221acc5e586f881770cec52c8856815310ac05440b9886e2c548e48de5031a2f32057c78f03b6411a056c22b04663c82054c25707e500062d180010b8501de27f8bd480c725d46f6405d88563f548ff83f280b3200442f40579742394a026ced501f2394a00ecc8b19be32745618c64803734c46b3804d1a99005e1479152802322a475f8011002e226a008c25b0021005e45483f707f201142ca856f03d622ac44e8017111a196c00d83a305761ec200dc0571152014c471866d141a0fdc2ca8b0111ba238410088c2802f07ac00b897f00c5005e02b80110e5222a2008c0591132007400880170036402402e805701ae1c4c164405d80ba015c05484c7113a0f8c1f080630daa1b3c03b889306620d9c44a82ef026240d432a888b115e1a1c340889f0c8222aa054c05d00ae10642068889099619ac0578063018201de02b805d0d9e1b5402c83e307c20bb432a831b15a601dc0e580a9098e07bc5b540a99fea05dc5b5407788321034180905080bb015c008840d00ba01e403b8419003a0f8400b84130036402445485d1170e411445586ff0e3a02a444980b90e361abc098886113ba222c27b9033113a463425940a980ba22a402b840d002201dc03c90450e3a22bc02c8899170e22ac37f85d1003a006c00b90090cda0c0406186e3110e227434e80bb2461017602b805d0152198405780630e4a22a2054c01d0036004400b900900b2226415b805707c622ac38980630152224c176866d11c61cec31186250a8e228c1688659074d02a602c889911560cf438980570e3621b43a683c506ce222c44a813106ee222202ec8a9015a018c054805d00ae1c9438e81eb01a2043c02c805708320f8420980b9026207b427b80bd0c9222ac457888b113a03bc44f40b9803a004400b801b201222ac45788950172224c43c871a821f0d1c02b40d181a2015c054805d00b2106c00e810f060207b40988260821f034402b83e3046e07f2077c33d0c81034658780568187030c10e40bb872a218483b80b90dd502b602c80ad113202ec45040ad80ae198405740a9815a02a4057c0d7114102a603180a900ae22a439288aa815302b402c80570d1203bc03180af16c2238c39d810f01522c3c46c40a9815a03bc03180af16c2015c087888f00ba06040bf8125015a03bc03180af16c20164344805711c61cec05484190ba223943718b310d3a03443e7889507220d7a068c33d10fa218c068813b11f60e5437584d509b210a447a413b90fa0d9c09d80b90d4904ee47880c3123502a602b88e300c6016420c890f02fe049408788d50ba223943718b3111e61a741cc835f0f9e21f435284d5085202a2087c10f16b634bc36682791d61043e1348ad10d9a09bc76a40ef8d12016402b8825021e238c3898930815f015c02e805903960c04450889900ae071c449888b02620d9c44a40ad80ae198405688ab1142018c02c8713113102b605680570cda224a056c0570da619a402c8283015a236c1ba8904815b080c447405d80b2015c008801b00ba072c0f780af01de19ac334866d229e1b4c59188b1116e22e445980ad0a7e386a077c0af00b201740e581ef16c2015c20c841311c6228444488af01de02e48638b6e81df0f8c1f0813b0ca902be450806300b201740f781cb00ae004400d81eb0e260a5c06382c90e162d8402b80ef11c6159c45d891b015e066a14bc06300ae19ac06b41eb80b222620cdc4af1c2d043e02c80571d3e2092077c05900ae249472b882481af016444c80570e1622a472b88ae81771c4c455405d80b2106400d805d0336129c44c8889017603061bb88928177007400d8011002e402402b841907c60f8420980c10cda22744718655095e22bc86380b91851017602e805900ae07ac8a6889511320da444440a992021364487405d8bee222202cc0bb00ba015c00e8011002e006c44e80590386043c0609049068a0dac44380a9115e0a5c1a583d711561cb480480b901ae03bc44f42978176015c087834506d622bc824805d113a030402c82d311121034008807708320f842098325074a116c84481e71116120c26083d9113d043e02b805d113a19ac05d8011003a005c00d8939098240241638297062a043a163c01d0036004400b805700ba227433580591272130480484a91126070c37f871f115e02e428982c6852f015c02e889d0cd602ec03183d706260d4447188ab0e0e22ba02cc05700ba227433582d3111202ec206801100ee0f8c1f083db02760a5c32a831300b10a5e18d832707a902ee02b80bb052d04ee20c801b0d5e1b3c09d85f6852f0adc02b81d905ca19ac47188af052e0b54450425b80ae0f8412d42d580ae0f8412d82e4817b02f416a43038e5624ba172c05d11390b56335821c85a7015c02e83e1113a19ac2638470858f015c031871b0e4e22aa10ec3e1098e11da02ec05d00ae087417282c711510b2633088aa858f178402b86a90d0608841f183e100a617e432a88a50cd2)) (q (ReplayFast.packedGroup 6 0x3e0c41b431d97a220043f78fcf00662fdc50c8de509a60c741034389871217721ecc267077a055c17c8f3320522ebc1c281d3071e08a4108839b0d424702154c53508c211945e8880b0efe202484c88030faa14341ec8c451516314454782a887b314d45e8880b0efe2024429909910061f5428684b908560f646568cb102be09fc01284250856424c0b78c7f00d2124450882ef0c3e3c621ecc3d904fe0f82154c15f077a3ccc8148aa70552074c1148223051a035435f8a5e87c3009421285330a1a424c09f8267077a3ccc55382a903a608a410080d50d761afc08383850bba1e3417385a10bd618da1ecc50d15822af40af83bd1e6640a455381d30452088c82a80d50f0a041a1eac06923e90f1613383bd02ae2e8a1d8c43f069d0e9e14281b68747122c3a1404980923ad21cec14b1cd90e6621f8374814b060c14283f4802300440524395802220521c8c011187d0dfe008916e82ab00440aa4051802201421bbc01113d90dd6008910c86d700448b24369802242aa1abc0110d550d460089248869f00442de434b80223eda129c0111ff504ce008841e803f004400f40bd802216b401c8443187e0abc301813321d6086c30586110c2a0ecc27780bc8093094c024434794da3b8a19ec80310bd0b46559863884b7004430985ad084230fc12d84990c7a15842ce85308093012410ec2730811012610e833d037601246218d3d023e33dc13e82d0868300444e642d18022108421583411a7e273485282d11a710d0690c8d3b0c422ee48cd421d867a0d040248347043a32721a3c47d0e6108762158049192e09cc0b3907f13e213fc54c8c5719321ebc10e4341837634d219ec1bb067a102469a433d84e6099c697433ba4d20f92198cbef0c76192c839431b9f92436a175c61d13d506ee175831b03750bae86c82ea865716cc215885f0416200c299800916721772193c28f24a10c962828a7321a61132190c20b148214cc559859e863b042c143904110590c6e218844b10061f947fe8ed4837706ec6d9431783e2081202ac5ad0c2a015218acb511da50c4e29992d28623064c03b42ef976e1b142858d0a84af40547a541bb928e095a071c0111592110c8e280390042433c15889cd03760c6419580e3058e25f212bc2570122013a12bc23504ae43644ba4257950e012412b8c9c85db187c85f42eb8092325212bc0110b6609fc2128c8f193e2d4422592a90416326c4018533220a17742ec86bb0c3e328412b8bab02aa1b643688c6b0dea32641ed830505f21ba41df8a3e84af325c54c846704ae31aa16ac5b310e10b1e00885ad084a30fc3098443139a096c24c8561201e42fc750846e84f30fa425a85330d76403a024c04904a7417c75a4237805a2004107880105da1fbc33e92b0807f1a14805400b9812002c221861b007e01e420892a280933ad4024823724123bb211bc04905aa0b1c75a842b046e34d412985ad0c2e09e4139865300de41fc3af8fcf0fde26d48e49261087e136c772425399c60bba11bc049058e3ad411b825305b72564149c21b1055094e9048eee8093012476a40cf8aa64a3a024c56f00920b1c08d82eb019e0d9416a8d34819f16b4310844312b24a8c2b0825a80930b5475a8049019e34f44b18866819f0b1c75a82530b5a185c0678279241e17842158b7316e23b741768449089e142c77280551de109e69048db4819f094c1638eb512b2033c10d92ba84a73ad413c82db05de094c4ed8b7316e20a4c922425384a634fa16dceb5058e08dc6988253963e219a024ced5058e18842b782d51d6a0bac2f085ad00920994067831104a60b6c18983650ed10c4e1b28d3685b710ac83f81c1159e2b341768d3684a710ac21f8055136a1d7c400806f089234dc2858d40819f10ac4ac855325621fc43f98761100a01bc2248d370ed2142c3d78d40809315bc0248311153e44642d68621005a175c8eb89b5019e1d4c025822105b60b847f182528093188401682a5088625648f3855325621fc43fa87610fca1d740258049044203cc16c83132232175a189c71f24220c4c591806d1a6e42e468643138d5240f425f8adc85d715bc16a82c71d6a0bac188827d0c422a7c88c81ff95d625ac0ff89a886230d9467b42eb85aa0b1c75a8d311cee217a055c803100220143f2875707d20f9c055804a85ab3ad421582d51b66112c033802d0856200c40088050fca3f3c3f7820f0eae37948e492b124c2012c10a839b01ba19f411783110f9a204441e82eb0bca1e0c22b84df08fd0bae42683e88527019c215880310023f3c3f78de523924ac49308aeb0522179414980dd045e1f1c8c782ea84c7098c1f4430180ce10ac4018801100a1f947e787ef0eae379495882cd0bca1e0a177cdb513b636da176c067005a10ac4018801100a3f3c3f787571bca47249589261009608541cd80dd045e1ddc3e68799107a156c29587c724f212440cc41058f0a0412175c77709222d0a174cbb915290b9621292d685ab251c16342d3808a200c40087e50fde0fa442a92b085a314cc70283e8858f0b1c75642c9892e40ba163d2931d690ad61df82c4852f09fc51d42799dc2276c76e4263988e45b2130d207089d096e00885ad0886108457d884884af20d49328e6d027e49ea11bc09d1d69087608f8c91193d08662d98262841f0ba4175873e8407) (ReplayFast.packedGroup 6 0xfe466a8c710c420be419042ef85e6329c01082f30066019c211827f17562f84712832b012e39d213cc049003a00cc5fb82790dae108c7ca85151316117c0b983e71d3a2efc3f14279809201742888fa2842b026c024803317ee0124254835280bb00cc5fb8bd51faa01740c4880310021f947e787ef07ce0fa46f282070a6a085441490410ab5026e04d82ef04f237b2177cded005a01247cf809d05de3c52189c09d009d0bbe2008aa284f325d4229804e8137108c2d9827f01361b5c18985dc813709fc5d5842b009209e404d81551be231745858b071b26144408a92732552082c4018809101636f432f84630a6a1f5484c877f07b10b961de83c11e31026e04d85110a0e4364675409b84fe2eac2d984231faa200c404880b0faa1f9484c87f90efe0f9c1f485330a8214d415485dd0d760bbc17283430136251c3108c6281373c6465586e901350d0e1a18985078a31f21a1cc7519d60f0417c815704ce0e3a172cc67128e0b92177c27f08462a32172ccb118f6118c1a1427984fe2eac254842904f2251c20d89471faa28ac17780f90f2e0b946cc446b8c420aa2214c4a909aa0d4a20dc5110a0e38021a1cac1157a0f6213cc4a904f20d0c215850705de112a1a1c42b14563f5407c88031012200440282ef0fca1fe43f787570f2e0f9c9308fe70a8211ac78c880f07821ba4431834284f3012c28885071f65012e016842b145601747ea80f91006200440282ef0fca1fbc3ab879707ce4984025854109e1007602484290836007209ed1c91bca060c1428b090279007613c801d1ad510a613c801d1ae10d0e1a18718803b0074237842b009209d42144471985a174a214c6c90a1a482c401910520f61ff2171c86505c510668df8f1487cb46fc716401d809211bc00e842b241620047e78b151bca1fbc0198bf700ce14341f2805d25be081c29a820f0cfa08544148b831036123c41c842918350076031801c869f16e421f834f083111be82f8f8a8277099c09d441b8a7e0f92206c53f024647a21f1d1a712f506f64a38d928277055c09d410b81f206f200ec42b00920f8c28684b917a2200c40087e51f9e1fbc206807f00ce00cc5fb8a191bca2c5426982070306063410a867d02163ff463c801d2456339a206c04907c6106c2064457928e3192229c09d19e1106e5e888030fca3ff44a38dec87c7012420683e3128e379a206c40d0835042e51583e7041e4604085440d97a220043f78fcf10061f94027842b07ca3ff429a83e7081a019c0198bf71bca2c542698207041e20a433e82151706206c24788390f8e10a62d5855a881b31942068dc4883f0f9c1f48fe716f21d4a20dc38907c700cc5fb885f10060bbc3f28ffd19bd0e260278df720b636fa13cc27907120f8c20d92731add106e0248621023e49cc5e88801083616b467f803317ee26d421f8d6c88372f4440087ef1f9e200c3f2811f24e610ac1f2853507ce2b945708cff083635ca1f1c38904f20f8c6b782790c420e241f1842b00922f441fc83a71895106e033803317ee379458a84d3040e2e0c2f2848f0f8d0f8e1f184250502429429983e500910f8e024841b0856482c25c83e31bd63e6c66a8c1718320c0220dc621084a012492f83e4874f20143ab802d222a0e9a1f2d2d117a10f8e04e89bf1cc50e2613c838924e635aa1d3c80310021f943f783e917d20fca1c4c2791ad601244a38de719a20d5e0198bf706a70bbc42f431d887e0d5c20c400b884a0a04005911685df00b42158803100220143f287ef0eae0f9c1f492612566459c2a0915c85a70fa4166c533055310942d98ff684f3012415482cd04f20b4c5e8880b0efe200c3f2850d0bc2351c1f483e7063a33fc01c8d47186a2a9a169c04917a220043f7850d0b5a0fe44cb851f0a4a10fc37786150c0e154c9588c4a84f301245e888030fca14342d685e1023609e41fb83e907ce3c4c18e841b07c637ac30a835284f301243098279228e10945e888030fca4414400850d097216b42f083e907ce14cc22f900f07ca00cc5fb89b5063a10fc788427980922f4440187e5220a14342d683f905a61224286815f04f10b4e21285ad026610fc41742cd85523e2430985ad00923c3c1de82cd228e379c0198bf71f0e01547c7852507b62e52166cf0f00920ef413383f9083e33447f3822b05a61d6c7ea909917e20e9c15e42a980920aa47c48d6f05de3c4a154c2a9008a012416684b90a1a2f44404880b21321dfc86c8d731a8e2b94570895a85df2f4440187e507d214cc212880921321f541de815f1e6616cc13f8388859b43646b542a987f201242148bd11006200440287e50fde1d5c154815f07d2329c78b8b8d17220b34299802d2562012c177855304423c6430f859a855301241fc842917a2200c3f2850d0972106c30f82d307d20f9c1548c7085a720143ab802d222a0b4a20dc52507b6106a214cf0f083e187c4ce441f8a4a0f6c862841b877a295220cc43f25463fbc0994413804a435a206ceeb17a1102613382f90d8a0e3a200c22b0eb60fd684c8f3287cb1aec1f2834b07c2365c0af894487cb057c25a8489092204cc21f89451b510d4e22192a300420d4a1f1c4250bc20f8c2868bd11006201488287e50eae0fa41f38fe70a660c74631815f0722122425a86bb0d8a348467743e399ba30c457543e1866e))) (q (q (ReplayFast.packedGroup 6 0x394c2128281067a06f223cc9471b350cf61888a9f0a4e0fa483285330a1610ac19e83d50b42176431086231cc9114e02c8453156e01140318e532412124c728445388562fcc02280630856383490484930905100603184931c5501660318059080233449398f8a880311cc20092731d3610a655b8e5288030fe44ca846718e10c6e019831a80b301642298e75004212bc24c405980b20084200842b17e6018c86c8e528803435c7c540598802016423c8c5c880310a4031847918ba10041888cd0895f2adc03190d71c59114e031842b08a632a224cd0d71e3d120e5a88e0a88f3120c02744298856322c6428b510926322202cc2f3085610a46708cdf16a216b421f8cdd0c2626d402c442988562fcc03182f3085631e45a8842918ed100666d847918e9018e031817b084600948d1905f0932100478a44ad80d6482400e44a18b420d42206c06b081a007224cd29300c601ac2158b5101362d8c82d840119ad125636b873515f1124e035801d00c60c0403584830039123e3aa848d8fca0b4a241c12f084a10ac105853308ff09fc2d982cf168111e655b8c8688df09fc2d982cf10e10c061808c5d252636f2180c1c3060211ba23bc7e3217111be215842905e6114e5f98c6c885309fc212928b07d242e4299908f18f5109e20c8fd4883f09d44b4440d881a012220dc22d12b9103642f822d07ea20220e6c1850ee506ee14f8ccf108618220d4c27b1785046e11689ac80ef05d408981cc80c7018c23e807700d6103400e406388fa06a408d8063084d06a60358077084a28cc195411b88fa06a403b811b12ea018c035801d1c0605d482d92a11b8506a603b842b035206ec07a840d82ea4a820ddc1a9023601dc031842b037603d607a8048837705d408981ba839b0fdc33a41bb885606ec27e81e703061d2c8e441bb82462f540c181e703ca414c29d89a8835301dc08d806300d600740898175035206ec27e850b03de07341e98c3c8377044c215844917aa200c0c187e503ca3ff461c81cc8353106c82d8f98823701dc2128a3300d600742128a33023606ea03bd05f035201ac03b801d0802482466f41a980d606a403bc40100c60fec20f80770802018c2068fa8884f3ea482d8f1c883f048c29d899880ef11f40ba840100c60fec012840d1292054c75380a1025e40b48968e031f5a060c03b430190be28c43a4867d060208da20dd05f1e4d106654f841e8803273c035832b88fa00720d4c01d0092046e21580f581ea482a02ac05507621b7a031c06b0ade00741958a33084a1044205905f023605d4012806303520162195c06b0ade0074195811b07b305d47e9432b80d615bc00e8175004a458c1ec905f023601ac2b7801d08de0cac66b423780ce08da1ecd05f00d615bc00e817524ca0f160278dec86af37147f38c648353044c7e787ef136a47246f284d32032060c1428553002600ec01e81e50c2206a40624343a292091455a432b838615bc42f80670bc208da190c04f18b1096e0278c5c823701ac2b7801d06420cac08d8a33084a3e7a08dc32b0642096c08d8cf0865701ac2b7801d02ea00947be806b0ade00741958a33084a0c841a182f31e290d0e519842500c50cae190825b023632bc02782f318c90c86190802500d615bc00e81751ef90c862df804f00d615bc00e825b13a20c8482d8cb11466102c2078ffd1c0a204c7924321a0b6371a189c3210ed9096e035856f003a05d40128f7d04b627441894321a0f6225a189d2931e2d096e08d825b00d615bc00e8175004a444c7be8f1484b73e7c08dc02500d615bc562801c8097109c1b5401d8092007404d804b04290176221825a8097417c6b7804b0a0e35b41a08d708097046c2f084a900ba012c1898cff088625d412dc5ad0c264a8c12d4313989e3104548825a842b417c10a42978126094a10ac215013600746b88d731ade4b4c29982f3084245dc6a34215813633fc04d8215003a026c14b83210626047c6a34313813600742548049062602746a34321803a026c14b92d30a6a10ac954865f08be112c405877f1012426440187d500920c845728ae11ada3454283846307b10c8621080491ada141c7d38d27109e3dbc582431398a235fc283804a852f35c40aa8cfe842b0c4c6c440e3892a49c204dc01d0136002e024800b05de417c0198bf70bc23e4c02e8511052e3e5a005c049001616fc177853f20b61e5c09b836d19a6407c195400b8bc212a402482ef0016085459384a90bc2002c10a832117f6038a10ac04b0a0e3e42005c42302360d0c005821506ae05cc24e8de924ea200c3f283e708be191c26885230dae37b2005c11b00162c921abc11b042a06e46f485070f2e14cc6f685ad0c2642fc29182e507b630ec4fb4215842a013a1a9c5ad21790d0e2f084a90096141c6f482151f250cae2df905b0a7e1e5c09b8ffd0fda1d740169167128e365a005c42306820a040059273211e49046304321809e380a071c42302360d0419080e31bf6370c6cc927504ce0ef417c815710061e443ea87e5236a0e3c1f38dab0d76117c5bd432198ee318c672839124ea12744018c890f2246d2177c423058f16e41a842158b5a184c16384432545026e82f801d042a026a13cd0992051026e04d8423095201247cf82f306ae106466b4215803a026c215821504f20bbc14092731756) (ReplayFast.packedGroup 6 0x2a60058c4a80b309c454e400b80b2002a04dc42300c739ac8d14059813605cc02c400b8016301404d400b81360164564809b00b201f40058063064212b4031800b00b204bc6de400b813602a45b1800b00d611f410a40a98016026c02c8173093a108c03580b5015208542b7824b022a18b436b84cf09fa2d3208ac56f07f60452054c09b025e02a205ac00b00b201ac05a812f0836085208ac22d1415002e04d811516c611f400541158136016408a812f0836002a08ac0632526317205ac06320b637b2054c173093a09fc1ca909515761112031c06300b2026c03ec17308464582031c06302363c52031c09b022a2d8c035801d006602a42ab885f10061e9c3bd907b1996200402487730312490c1cd8bf7247a01640b9802100fa09942118063023602d47178e2909423f0a08dc09b022a01640b98b6300d6007442f880921320124010811b00f9045623e8063041208c478a806b003a016404d8423022a0bcc67881bd039a339a08ac2f3022908c62158c791c5a3f9c35184192445082682d820913a23c5a104c06b003a016404d8423037a3c447028ffc808708ac02141cd8856335c7f3822b0ea61d5c02187ef100a35220decabb06a2145c0d080eb0bf903d60278df681731884140915f235610940b58068813711f405c809b00b201ac00e812f02d603d48af8df713a23f4c6fc40f580b201ac00e812f0172026c07a8c5f163a0e2207ac09b00b201ac00e812f01724a4c6df40b98856073407a80b9013606f402c41cd8172026c02c806b003a06f60b592a100b205ac8af812f00c6417c6328d9b21721fb4811875d100a4acc7ea844f01e613f428581e703de06841e98e00817311f404d805900d6007409780b9163a37b402c806b003a04bc82d8dbc81730164035801d025e026c031905f0172124c6e18d9918c603ee6d690b881730d5c8d88d9a813701ac195809b00b200cc0b5827b00f601d4208800f1845026e82f847d0172018c215809b01f638b45f98f1e81f703ec03181bd1c4d03ee022842b17e6100204dc0b90136018c07d9113022a399a07dc0b900b205ac10440b980b2018c0e680b915aa2c74205840f01f5073604d803300b2018c0e6832719e2399c7d58ad52172102c2078e0510263ec20e6c03300fe01640318b1d064e33841808cec813711f404d9293039908268b1800f0dda0a146f2876f0eae0a820e6c09b0bc2070c21581cd08a63c7a0e6c09b0bc20164212837f039a3c6c78e86131c0a0b4a0e6c045038601fc0318301046e113c79041158066019c213409b81361094031842b00ae4aa207dce2d1e3e42e470288131e45026e02c816b00fe10ac56a809b06d6045407d86132552119c66e411599be3f0467340fba2c60aa400785330dda0fa4142906c817332b46548493195d026e0318c7318f20c0463b40598136073408a840d00b2108c05c80fb17ca12b207dc059081a04540e6809b0172108c8df894718a902e62df804f1b41026e04d920908f1026e01981cd022a103402c806300d602e407d804901362fdc42f923d0ee6200c4009251199602a4707839b03121dec3d38557016903ee5b189d1191902e61648033039a045420680590846018c03585e12496012404d8bf710be1dcc401880124a2332c054839b03121dec3d3855708f602d633f8fcf0066019c29c820f052a02e43da80fb05ee08c42af8209000e20a405a447ba37e31a223cc2c900b2108c0358be50039073623c806b013648240e6447985922f9c02c41cd859207341b68058839b01642068115039a01ac04d856f0592322c22b92191919115e14086171f7a0f9610d81ba8593103408a8e74839b2d8c0bc8c7f22be322a08ad05f00b2108c25a91bf00b212cc24181cd07ca045425a920908ad04560a08097156241c418d876f1f9e339c3f988011a3e081c08a8cf108f60b2467943e5839a12d424184b3081a0164211806308f20f9463c447980c611e455889510edd073625a84830966251c9049273039a317225ac4b3081a12d40e684c0896b43642598483081a12d49048cae896b103402c9209243214ec6588797068232aa241c4b30386120a259c059009205e421184b309722f8c20684b50983013c6e244b98296025c02c817908460c6c5f18059081a12d47918ba705f2117c05b901107cd12ce024805902f21034211806309662f8c716448380d60072206c4830819106e2b782b707f6092c20d4483a0b6120c25a8e9a884f02ac2134483856e12d402784b5090601645b184232526025c63282f319e216e41a88ce702960c6a259c05910be42048b1800f04fe16cc2594483856e120c02784b5a5360162241c05916c6018c21584b509061d5c92944b580b22d8c03184b9096a31e43518e66896b16cc25a44b980b22d8c2118063085616e41a884b518f2397c1158bf8896b01640bc916304fe003c12e82851bca1db43f284b397de172a08dc26502350cc68d5800f050216cc198883a895f0d6461b44998a1a0122247c26713fd120e7f38c5288a708dc225405980d60164195433d8c4a485202cd05f00b106f6033833c80d3003c16a4059837a3a5c02c81bd00d107fe2478fe680d307fc034833d805a02ac42f41ff80c639320dec0590856114c5f98063037a383414081ff128e362a0ffc96d153e382c1f486210a6607fa0dec1c300c6)) (q (ReplayFast.packedGroup 6 0x81c019800b1d82207c7b0414d80aa03ec011803906d2184c2d6844325460d0c13191590ebe1d943e5879f0072002c76087e1219e05740c182f71ed21bbc7b0865d08660e8a09dc22905761ddc1c2838f0fa21a841af40fd88c611a41cb40fb80163d7c07d90e306ad03ee13181ff02760b2402a82b30bc2002c07d8b89170a03f465240fb884a184c005830f01f6320c248814d06410c3e21285ad00160dfc187816b01f6331c24583310eda379414286ed001e458a198c467220a1f9475d8533201e1aec0b284b6861f119c019800b01f6331c7dd8c928567184c0058e2318de08ac01982b2827707fc02a82c906ae002c09d8d8300161094198830f06410cc621285ad087e04cc244832184fe0c762338613249e423c35d8533173904ee0058165084a0dfc58e803308ce04ec75591a91e0d04ee0058b1d084a0dfc309846702ca109413f82a9249e14cc35d8ebb173a1fac3f4848b0f5a1b9409d8ec485ef0f0c28781d085e714046b441ff80aa184c00582f31e0a357c86c81ff19890bce16d82c905e6002c0488dbb01f6316a179c0550c26002c71181ff18dd0ace16682b285b74364164405580aa098e0058f5e83373d840cd8e88849f10fc4da405584c601fc16d805506420d9202ac24f05b6098c00582f31ac6109414089cf214a1adc76388350a6619a402a82f685e70bcc1fd82db0c2e267217bd1e30066002c8bc8ab11d190bce12782db0c2e098c01985ad001649cc1798d3320ca1f8c7e789b52392105421f81831ac23d5486d8d2485e749cc30b85ad05e61f8c83242f38066002c7e789b522f210fc6b0424f849e0b6c131803300160bcc722926308ce1d7c3b28fcf1ffe379414282f701523b1a17bc163171e3dd4104846d1efd0bce12782db0152002c59d894a849f0b6c30b82630b5a002c17b82f31c8a358c233831d050210fc12787fb22be3dd429986bb027e122c19d42f385e60d72195c42522be05ac19842f38c2e16b4005832b063a05941d3828122be1fec0b586bb05e50e9e4b68c4886bb185c2d6800b065642e418e87ed087e0d743ae916d19250d768d991bb198d0cae4b68c6e85ef002c9398d5c85b7098c195800b1e120b6c4b68ca485b7002c1958f0904c60b6c17b82c90643059c4a542f78066002c2128a331d5641943f18fcf22f22ac4783837f1ce5095e0c2825685b7002c195835d1c460b242128ab71ce62b541bf8eab23763c1a131c32b0016098c78482db1bbd098e195838905ee0b6c13142f78b7e0bdc005811f0a7602a4190438980163c0a1aec00b21c6388a1abc00b1c7d0d4e7b0917921b63b047aa8e888657002c7b1832b227a0b22195c3f7056e002c13f90d904960b0424742f380160c74179843f061d0c9e2878ec08643376c9618db0803f028400f431d936a11da17bc2f70603002c6ec42f786020bdc00589471ac90bde180804e85830b0417b8cc886230b941ae8eaa8603024416442f7858208b465242f388ce49a485c42c980163572131c53b04c50b0611582331e11098e0058ddf04c6316a159d10307d10ac60278dc2810b1074042429784e218c2145c3f7060d0a1e210861506a5002e23e800a84b310842d68617053e09f454a92830d6e28ec334821b03ea087211bcacb04b214ba10ec29f199e0c7469140a98c2e0a7c13e8add199e0b7410d83c707a6401c304843f0d6a1be2005c00b015102967038c0905660ac4221819f002a16d200ed0d11ad5002e052821d003a002c310804508560fe41d3885e8017002c82f8d70840f10fc4fa401d843a007411b40a9801608746b7401d843a007405441038c42038e13e8102803b087400e80a50016038c82f8d71050e35ac310811f19fe2b9c12182b703b2081c205840f219a09f4409829b15b242e45e7877d1a290a1e3108421040d086614f90cc840f497c96940e3a0be047c0058cff1ae235b431080e31c0a4b120bec00903e2442208ac17d2201040e186882b053a005404680890ff6067c8a640dd852e466a052c0dd043a0292071c00b1c0a35ac1f390b90622117c68a88851a4d0376597800b2526312c133885f10021fbc7e7880921324b4c29a80e30206019c0198de52392134c103820f050e0a2c33e80dd0ab620f410c87cc8207038c59782c90072002c84d8d7281c7099c0058b2f2526312c0058b2f20b60bcc180842b0896202484c92a908be200c00e811501c6340c6bc914b08ce35f468d8885156a34b411083d505820a1417b84a481c710ac22592d30a8214d4400929305e6002c0818d7501c633fa081c42b2552002c30f8cff2296229c0e18d6b15ca2b846b6846708c2078c68a839702261e1c0818942822b002c597905b05e60c04215844b10061e44954845f003a0454681832101c6361a190c4210dae146c8138759099a13246968d1b027e10542448097237243c208ac42b2552117c96985330642045419380e3a29610ac22588010f96202484c800b14e60a148238183033e35b4693850501c50c9e17982c88643187c8704301809e341217bc183208d0aae15581a7834e411a084c78702110b4e36985d48593002c67f4237801635ba118c5051501086611483bb058908560b38690841316b432741cd84d2142c54041bd83e2086208dc269150102960058d46810b00cc7e787ef010a02948e44115801635d205aca9323f5) (ReplayFast.packedGroup 6 0x8c00f42dd88620c52118d22d20c9017e02f825683eb1f9c8ab405f8032017c6e540a985f2055c4e9405f8152017c21285bf019607d4309827f05522bdc2a28543069e1aec010804924e6006477c9163027e09fc16e8a3b1e724b6411842dd97e23ce4118c18f04ce0ef45d7879d0f361f547e7838b0462173a02fc0191b9602a40fa824f00be012400c827300de1d943b0879f10060b741a0926f1e6d0b760ad8f391df2063c2838bae80bf09f466782430c260a7c16c83a12212003c00a8049003203941b182fb0ca20bc421f89eb200e4b641d5838105ba017c25f857f207a175a17dc27d199e090c309829f05b20e84884800f002a16b421086db2336030c1c086090afe017a178c27317e22a0216ecb23030209cc4e542db8a22141c7a941f584ae07d400c8f3a84370ef45a541f5a1b202a402481f50032086c13982671a85086e77c822d0de6353a0fac617053e09f46679109043607d48038609087e1fec858903b0da61532169c53323050b2600c8ef885833bec5618e708153436405442b39eda3dfc54b8f74855f340c6808d090a764b445cf42ad92ee3e22118c285095d06de5a88d6e8153095c05480191a9e00641398dcb003206dc11882a386823ce2118c2311e8106de28d81b6848310c4282885906b506de2d686150dae009c13140a984ae006405482a31a9e006479b80191b9609cc037875f1f9e16fc0658613003216b477c81cd02ce3d041208e7b10b23ce421f8519036e1bbc14286070b9e15840c18aa9069e1514169424197660902151c01901520a8c77b8d4d227a3cba151c0190152086400c8f3b0a76419489e916920463bec0b18151100a3884738844f205a3bf210cccfb12ee3552054c2190151095e00c8f28849f00646a74241a5921d84401844f1e71087e21684311b9d087615186f10792309a103c2a3078e0b72101c5ad087e0ab409941eb85f22ec410f81eb0ec507fe29d8744835f08b413382f905f5054e23382f9180e02da02ac42504fe01540b5807a80ab1094237403f82ca0efc36291310fb6102200cc019056e076401f825900a904f674a81fe807f00fc00c8617027a002c93983f902a620d4239819b983e299a0a9c0e5003104f601f842500320a0435b8617214a19a415b81d90b5a150c51d8e9502a500fe164813d0016080c02a856f040e006415b81d9033600fc0d8827d17e900fe30b829f04fa442401f8ccf002a07cc3f08603207606bc12083ce840704f403f80550ade0d9400c413d801604f46ae41fd8a122cf209ec019056e076412c8421040e12741c8800b1bb2093c103800b027a2cec8798273030616ec037413d84e6081c00c82b703b201cc3b3875f0fb23f3c6f28285093a108430b85ad04fa466c0fe813d0d6e15142a183590d7608741c5820321e9093e00c82b703b209641038019056e076424e816d15d2067421086170b5a0a7c13e919b22122e5c35b85450a8607cc1b0821d0d0a080c19683cd05b1081e00c820701ca01520ddc4370066095a07dc44325464402072c617053e09f40dd8ccf108643e407280fb23ad081e00c82b703b2096400c81ff8842185c2d68a950c7e0a7c127827d0a8a150c0fe81530d6d066e1b28cfc82a7333c10e829f01f729ac10182d88087054c6924019808603ec20980188287184c2d6843f254610940a1827f02f1006600c82c882f30ec482b908e817b108418286730db21342021c0430032002c05e8d45012236ea05ec019008602f40bc800b012237620bcc421001616b467e8c4915b601741a88d631ac20fb421987530fde259c2a98169888616b415786110c1618540618377076621ba05ec043003243640058cfd15b6017421080bc8087002c0218f0280d310842374043803201a40b4800b1aba05cc005827f212a1b840c18cc3086e010a0b4c19b059101a62108019001616b4164835100d23d842d6842106a201fc0dc810f04fe099c4a640698b5a00640ff82c902f2002c8b1806907f2003c309824b058205340b489c683ff006416d41df9fe207720cdc0211d7905a6132838317de283a0a6c27f07f627fa034c42104fe01a48b1410f831e077a047c161029e382200cc169029a0e240cd820703fe023c1788269084216b403792a72006454c3af82b308be14cc1428fcf0fde12740b684d1050e2e5c8e484d30186060c2a98afd0c1200642e89282811f002c6ec800b04da454c047828500de1d7c7e5806b049e0c3c180810e861f093c7e787ef0c2605b409e8ae901862e6c304424f8c261054952824e860301bc3af8fcf2392060c019800b06a50bc6005913d1bbd0ace019876320461d7c7e7800b20ca3dd486d8e8e84c710842ea82f10991093e30984210b5a0dd430580932339081e8a3816883370e248ac8763204641940058f63033613540b4814d071245643b1902307d214cc143852304d24a9c832875f0fde3f3c00585e106220f6c1038987236e3762103c94100b907fe0b483410299066e1c491590ec6408c832875f04d205a40a6800b0bc20fa49538533050e0d047628f7517d63dec02e83c31bba0f6c5bc8523130d05a60058f03001645643b187571fce330a0a6c00b1e06053407d802300aa098c13491590ebe3f3c18091c9030607fc0898169040e0c04019800b0335081e30985ad049d07fe7e780550602379414286130ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x98604882591e210976246880284b302ec2168257859a082a126c42504fe16cc15485db186e1abc43540bb817635b404880bb00323e547888de9051e08ce8ac8767042b426453940bb81220064282842d017608cc1268214849f2a0c06f8a5a849b10b41478324846702440598d46817710b428280bb0a0a3c5c08d8d72842b2bc467f40bb9b8e2bc4683409180aa02ec6ae80bb012235b421090ed173d080e00c8f6681bb09f406e41e98ade0d9206cc2f9149502ce2168505067502460488019017602cc6b692d51ae502ee139827d12d502ce37f80df0dea412c8f884f50c7602cc83a82de8123024405d8d5d0dfe006406f83b5259209cc3b3875f03be1f647e780d9198e37747b5843d17ae1b140b38285071609f425740d984e61ba413e8a34817702446ae92c904e61d9c3af87630eca1eb43ec875710323ffc05d8cc5152e331a05dc01904e6077c7e7803700ca070c0f48bed1bba3dac21e802b17ae1b140b38083050a0a4413e85b3186e097416c835903e208841c5873f008e054c06c80ba83d308547af41df83be3dc2048c0910ade00640f4836504fa080a0f4cc2106ca07a210fc273152d080e21786ff0032082c29985d7209635b437f85050dd2147454141e99a0e31445798d7b032e35fa048c6ff03d20244600821e83d31bfc00c81e90405087e624896d19f9024604882731ac5080e10f8645089a200c3f290650406313210fcb4d06c9080e1b282af1afa35e45778aed032d07a658985050a1637cc4b68fa483bf2a5c7bc41bb92c2263415d897082f3051c0dd41698a160c9a0a6c4210db5050e33f87c8827b019c57141358cfe2e0a099c26d0de5049e033824c81f7012475940e596aa38da014c02901ca03ec3c58ec4824b043c95a8db0805300a43a88ecc81f714242808ec281cb144453685051db502ce4d889af0e1e263203ec07d149a28f41b88a62815b02b41b78a3906e6290a056c9e713b20dc44ea40918566358a03ec13514920d9c529406980d2357c0b28d1280d3059c0b08e4080873a2c0218d5e80bf357c1798d608053049c1a3401980fa0064034805f00520244309827f05522eac2a28e31060a0be409e8ef704ce0fe450a409180d20064014807d06823cb402f8cb31e5e08cc07d8dc9148e3acc9108ef70496099c0a6407d80fa01a400c8f2b175a00a4212827f01663cb424580791c62059418e407d80d200647978f2b005209fc04880ad02d23bdc03c807d1c6102b600c80691b9200a441a8e3102ca02b403e8ef6815b01a400c8029106a38c42d6842506963cb402f8cb30056018c0b5860f1d6501f629d81de80d302b401480e50c2601a4056807d0051039601480ad00be0064092824b01ca32ec6518267045a0532072c019005202b41a080fb043e017c0928b5104963bfc133822b029902ce21285ad087e04cc24f8613254605e2056c0ad005202cc21285ad087e04cc24f8143005216fc06580b301ca03ec02f801904960fec0f4827f040608ac247420392da3bfa0f4cdb91ba214ec115826723bd039621285ad087e04cc1d8861705024a8c0f440b381f600a402f8019016603941018efb24fe3732101c613003200a4101824f04c22e045be8196849f49fc77e42039b9e0b3492340e584960fec101822b04ce1d1a059c01901f600a42128281214a14cc0598b3f1b9902ce05980e508ae00a20b4c61707ca2b72059c029084a0a0435b86bb003203ec0b480b3129e0122059c21f02be143405984bd128902ce0598e34832f0cc40cb42039df63bfc1188efc80f30094212807883d3080c0f44209a14613fc7fc41e98bb221ac5944169804a05bc84940fb812200a6014825681db14ec8ef40ad8032017c65a405d831e056c0fe402980be006465a80191a9e00a42df80cb003202b402e80ed0ade184c216836504e601bc83f876309fa14143ab81db1bae0a8478c40ed80320a8c01440ad815a10b40fd40ad8052049407680fb068202b2092c5bf01960962076c34101da25b489e8dc081db02b407640fb868203b40b48553064103b6790915904d21d9c80190990a660a1c15a8fae805300a400c8f368053017c127812501da0d0c164822b04d22144014909a81db16fc06580190b5a185c076829303d203ec024850d244a05743b2876122d23ffc401827d05a507a61528f4d041247cc024922502ba1d943b08fff100607a2076c42d09fe489c83f804904ca03b2149c9590ade0a4a092c019024a353c79b801900be32d41878dcb22b21d7c7e78431039a2f5c14283151e7108267a682091ead098613082a0824b017c00c8d4f024a32dc6e68efb241e0d92092c05f0032353c092834f006e0d946518db9170239c416090e30afa49721a7c3430032483c6e54343803232d2092c019024a0d0c6dc8efb1dfa46148718049205a38821a1c019069e00641b290650a76408c8b4880502ba3cd4024834312da373c5d98dd6868732e45d98cc0824b00dc09280190686328c6dc8efb1702065a1a1c01906860d3e65b81c91b990d0e1188364867709cc83f4331832613fc90941978056019c27f844f2426200c40280ab032a065c3f2875707ce0fa47418461045e08940fc9204864314ec2bc431584123d0202fd14700bd0c3e5af915883bf077c75d4301a0ca08b41fa87ea85f710c40c7850709c90bc6300806c803f) (ReplayFast.packedGroup 6 0xa8e6ec801905133d9c14790bb1ec509863e687830be220f435841cb8dae10844c781cb0e8909662dd8072837f05d408986748123043c781407b80f60244087c00b1df10246781807b80f6024412b4083821e020a0ddc00b19f504960058dca8123416c03dcf6504c20a8c048825900f2013c0df807b03720494144901f077a254c38a81a7127901ee21191bd02e6003403d921f0dc21f9c0dd8329048e101415241bf84d6013c144818f055106ee0df8aad064606ea154c283077a2594202894c85130a24649409180f20964151826101be00841378091009e04947608e89028a21643f18f290a7e472c8e4831b08be1db404b8e3f02f60bd2048c0df05523b040108be1009e05fc24e817304de10ec3f38183080a0bf41de8c8120d60044349828f01210aa606f8173009e05fc760818f1386055c71f41bb875e06ea152c25503750a8e17f8f6904b22d8c03c8d5d009e3764135806f0ebe146c2b1853f01ae0fac35d8e8908be36ba150cb631ab90966150825904ad0a867b28259854207f412c42a184b201e4227880320f60a4e29f909e8513474407d4261809e376212ccf5f04de1b244b589b108e2429a11fc23f0279095e0058f3c84a713fc79b423f847e138459a424fa5220b1209cc45f027109360058e328467141c69a421f80163d02109c00b1a9d07f60058f3683eb122c0ae8503061107ae0ab84ba83671d7c7e7876710a6426406c41a7978e330a09cc16103d5016e01c805a81b32f645ee8dd901b23d9a080c00b1e9901e603c8f60800309ac29f800081bf09ac3df40d984e2168c147843d12f211447f5823f10f62cd419c85ed042615cc017839f215d035e13881b312ad02a6005802980323cfa00dc6ff00be006c01480b301523b1478383c307b609fc1338a1c815302a401486ff00be144408040b38052006c02f86ff01663b1478383c307b62632059c01b0152002c00c80b31aa603060ad80d68053006c0148f60817b10f48d240298052006c00c8f9523de14cc96040b380163d42014c05f0dfe148401489a48153017c00d8ed0812302a4724406d82e6108403d401b8122017c059801b04061bfc17286e90a120064291824e80bb293c82183ca8037006c21080b30a12024402f86ff00320f0402e927305022eac06c86e9087201b404e807b02e638c422e8e7880db108400c828107ba2eac036849d02e6425405e86e10fce455c4f18a1f06fa28fa036c0191e8e04940dc80c100d903665d58ccd1c92055c09c405d84fa006c02f80910166006402e84210dfe1ba4284852300320f744d340c188420f744e284c5257901b609281b900da037c4fb406d824a06e44fd405d878214246b3815b00ba378c08f8ccd00da1d943cf8b4b03a6060c0c380f91d2643cc724401b8166142402f86ff0a42036405980910782017c37f85210a12006400d842505020f740608f710dd229744a38ddb031e07d44fd40c18dfe00641e085090182057c9398019199a04e609c89471bc5006e059809100be3d7c0d384390dd2142400c848b02be1a4441088270f9639fc273818f03fa087c00d41fd82be01b467e41a78a1200647b88d670916057c36287bc8273063c94b917d03f90306374824e8167017c76080918122030415b850500be02ca080c52301b1030602f804881671bfc29186ff01b1024602f86ff003202cc0608101034e02440248421085a141437f80190271069e0058d428203017c06081010091024637485230a0a1bfc048413985ca09fc5d58a8d1c5e32c407c81570f450406210925f0f2d030602f86ff0a42030206cc3db05ca296a060c5051349017602e815b1789017e02f8f6100be01e60058f3880bf017c37f801900f2037c82580bb0d5a0fe453b8a790e1e295a03cd2d500f102ee37d91f1034d02461278a83076a412c3568a7e80f3080c03c801900aa024205bd04d07ad0246216850515e235ca03cc05f0032038c78b405f8032024403c805f1ef23774783828f077e099c12c8d61016e2d8c49f8cc6816f3c1c37f8267077e006413f824d0182287202fc05500f21bfc05d86e904a6017c06c8cfd077e04e4142828d051216cc134801925921d9c3af87632132206480982c5045202dc6d2816d093a2e5c1d689b2816f01940f18fcb0872053c31a85a9016e064404c9186816f316c57f8b03038640e43ba8785016e36440808177022626e205bc2f9012e03f405b4139846633f206cc0790176094c02f84390dd21bfc1478257077e099c83580190306064c692816d093a43cc09c80bd1a260eb406c425984da16c202fc253017601e402f8ddb043e33f202fc6e90dfe095c6af805f091600fc36290311a26220c44091051f9e1a442588f5d0086117c4428c4884af0a3c21c86e9006e42ec1349159255e454c3b3875f0452088c84c88531f9e0b0c3ff85ef166a0ee433e852b0aba0654857425380f2024412b8d4504e636ec00c806f0ebe158c1298e7284af024403c8d45043e3c1205dc079012200647868de31ace45643af80bb0ac63a4c129c49d088a094a05dc01904d2077a03cc091003202ec12c807916c6095c1304287851e28245394257885e095a130cf251bfe49fc674407984b237a41308019017609647ca83bf21b249141478809050e42644c98078850f200c40087e51f9e3d7466d8c75059a3aea10ac2151011)) (q (ReplayFast.packedGroup 6 0x2060ba811308be44bc1a281ef09fa29c203bc03f00e2010c0178431001601dc22588030fca42e482d8e3880ef10c4010811302ea406400980c708be4aa2038c03f00e201dc00c838d016901de0218077007e01c406682ad01ea02046fa826b045a0be419940cd9b2a25dc72c40718086008486b8043007e01dc0388bf30016363c4bb8e36808700fc0fe80432296013c00c803f019a191401780e50046187c0b081391b02294468c41619afe3f0468e40e58086452c0278019007e033432283f7060e04e46b640df9a36155468840cd807e00bc0058043009e00648a587dd019a008c30f8e330016119c54285990a163d4a066c043007e0a2c8a5804f00321f745a8800b01ca3d3205ac00b16a23d1204fc1611ae101566fc92191be9010e0218d6b0086379c05a803e808700fc109802f0086015430f8019007e027c6f781951be1027e017861f039a087a02ac043003200fc02a8379036d015601f8043003209cc22c809e808700fc0058f37007e095c10981670d9221d414b403f807e008486b8f5f04ce1a547b2403f805e010c37f806900aa452c01180cd1a26357c01f8d60804700e40118113203103368a58f5f04da2a5c7b040559aba09a46ec80cd0032010c06f80551ecd037e03787672132077c1478a72819b3d7c13480431eca1b0406640698c5e00643164043805e010c03480df009d01a66ae8269005e010c03480d901bf187c7b440d980de1d7c7e7876710a6426406c8f6480d318647b4404380d235741348043183e4a9a021cbb5008607fc7b140699aba01641348f5f00de1d9c27c801905263d9202cc2891bc637242aa8dde805f00bc087802f1e050156147806904da1994539402f80b20064017805f00aa037c8a5800b1b960a1c0058b63016a356202ac05900aa037c005802f00b2017c8a58019034a33ec6e68dd5032b142c0ca41a581be002c0178059003210c40d28d511ab248dc1478214834b002c0e68f3681bf0164017805f0032452c06f8dd91ece35748ac875f1f9e21ec79440df80aa016606f805904ad037e7b28059805e01640d280df021d069606f8f02834310c42168d0080b32d8c02c419b9b9a363c0a7c53f029d06662158116832b10bc578416195c20582075c00b0431033629f8ab880b31bfc2a88fd8805f0164017805516c63e3c2a88fa10d9226c2042cda7156e364a017c08500b22d8c01780cd08e6002c4d191f71e6d016607580850016353c042805902c700640518a9324890166075808504ae021402c821282c300046b94059810a00bc8a5800b21fe0162075c10f010b3da4017808516c63d7c066851901d638fc55b8e8881d705ac56a84a3034203ac87240cd8a32008441f811302ea03340df840b081e43240f781e703560f440d28f8110ca0fda0a7c4670b823aea042cf03010a357203ec7390e7a210c34c807c810b00bc0428019229609b47b38f29002e3762042cf03010a3572034c043205a01a2042cf691eca00bc8a58dd9005e02141388163029e05840ca85a3051e255c85b876706f621da0cace93205a3922075c0eb09e5058e138914b036601ca042cf65005e452c1388bb31e523a246ec814f0dde146421b825900e6060c3af808510b900be03d8055005d05460058d588117002c79d402f805e084c04541399ad6345427f810c81173574017c07b011600bc83381391e3216fc06581510a36125409f81cb04ca16cc0a641519e2216fc065803917263c3c5aa823d1c4904e6045807b0032207409c800b025a3d0209cc00b02723ce20a4c4ff13e500be03d808b005e052478c851b0032058c21681da829300bc045814900f616fc0658195182a3e5c28d86d702a1065603d842d006e15bc0058065003206646f88fa3184a0a3c134915915e24abc3b3875f0452088c84c88531f9e0b0c59a839309ae13740ca8260833316fc065851b0dae1cd40a8c5b304da42fc04982628293022c017807b029205420b1c1db086247720a8cde91f2e10c4096414980f610b400c809f025a48647ce412d8a36076a017c08b021e022c03d8019038605240b1856f001600dc7c38c131bd23e54218828f04d2456457892af0ece1d7c11482232132214c7e78fcb05862cd47f58393000600bc8ad87cd10fe1e6441e81990922054455f812d0b52474c2ae85f082c73e4490c8f948293022c09cc00b061e3cda051c00b1e7d027e6f789771f35022e7818f610406066c0b1807b013e3da400c851b08421b5c96680391ece3a2471f826d1cd205240c185a1011642fc20a85330272132204fc0390046044c183878902ee028c1b4858f09022f0460581a303ca027c826886482c73d840cd820300f600e400c8f5f1ece122c1518e89054a38fc134848b1cd205240c185a10116102c0b142a597b62f7c01c823d822608f43c442a3833e2c5c5168e3f0816105c136816388ce058c0398f430eca14cc7ff90a88337066c03d84211ed2146c36b92cd1d1209b40a781ca8337080c0cd8f5f1d123d8c0a881ff84d207fa0cdc19f162e11cc1fb819a840701ec7b48f030546080c6ec851b0dae1cd41528f61051e146c21086d7259a0abc74442a58a36108436b92cd00323de45ff8e9315f204fc1784203840637647b0828f054a0aa2157d1591fa24542154cf5f1d1209a418f42a59ebe45643b1902307ce438c22f88851c7d) (ReplayFast.packedGroup 6 0x16c06e806100e6014400c842900b101865b280d300c2006402c8ac31da9034e01582090382484c4018805123230ea05cc0551bce006406e8f8a80c310c4915818307e23844079876d15120cda02bc4310a7e3ff407087e320463f3c402911080ab015402d80571bde018405c80cd9b6605646c940b981620a042128061004a20d44dd813f017210bc066850d2416200c3f283e90a66034c90c8daa81a74414248878107a9033690c8db481731884217804904ba482a058c9d11bd9020690c8d9880c32d9421787d72551015e02a805b0056015c030808101623ba4198844f1cda200c40287e50eae42e405c8e1c816300ac0ac8ac324de2fdc7528803100a246473040818056034c05880cd02b22fdc040896d1cb9020641a808081a702c431080d304ba49ba069c0d31c2a10c45f940d3906a39b41988ed08163034c01580b1158649bc5fb8ea3100620143f287570172056472f40b9804a425a058c0d316ea2ddc0cb8ee680c3016c02a80570162018405c80e501be3b5a072c8351dae2b0c74e40df82b2395205ccef302b22b0c80e8e6716d23aa2039ced502b2394a030c05b00aa015c05880b9001625b40308e3723660122030c96d001601cc41a80cd15860182066c96d08622dcc5b880cc80e701cc776922b0306407205cc05b00aa015c05c80b1257e0fa4299846b1eb102e602d805500ae4afc1f48533016211ac76a8ac3203a060c9158e9a8163034c7fe9023100a49bc76b405781ba015c195896d1f31015e13d80b1153e0f9c05c805681bb2a7c7fe40d38862019c9228b992552082c40184ab20f64174434405580b6034c02a800b12da3d12069c0dd01ca379c06f802b00ce4aa4225820b161a08ec40080ab0a6608bc11281f91f9e1cfc22a80d308d630bc1658ede81cb27447c640dd81ba03941958df7241e3ea2072c0b91bee09ec0588a9f21ba396a06fc431085e37e206ec9d11ffa2a7c6fc405b80b60064109800b17fa3cf206cc499018f14fc91940a38292354a02dc0c7018a084c0fe8257014610bc913804900164914401876124ba016c73d40d7a4323552063c0c701ae07246f740d7818e35ca066c02b00ce112c1058b0d0476200c400822f044a07e43f28fcf0012384405f80d30199031e063921906c9031e0628d6b018e10bc67f8d3515ca35c4033802b0a1a0564905901d0a5a200c400818901fe1f947e783e7017e11841428291059605f2063c42f19fe2b8457281971ada00ac03381c30896082c586823b10062004055822f044a07e43f28fcf0e7e031c70880bf0132033682a8104818f34548168d26818b2ff405dc9d11ae502de2a48a26816b093400590711cf502c60128fe0815f188406e40898dae188c04440ad8016355a04fcd6d0c56349a02dc19f00b5023e0058cb4811b006466b40898b664b1a040d01d241e303a039c081158601ca040d20f1dd901de9078e1880e7483c753406fa41e3552030ce81241e368a02dc29d10560054044405980323a6a029c0191ba501460b58fd2808714fc09189548083225c147884b0bea03c201bc6c90a7e472c01b87eb080e2d9a01fc6ff0c3201ea01bd269239500be01c81b1046e007a009c1b100260954297402387420e9454d401389462b1a006c013001a043a009cf03001b010c01b800d002600bc011856f009e187c1508b63229635d401c909b01760efc68a8d731ada14143748b9f15c22b9440188090fca1fe41f383e90e2e1c6432f84630d7a0be429a839710c61a3c19782fd016e28fa01bc01316c6010c01c909b001a0fdc1838037035e35ba01bc0df1a39003600680430072426c8a5881d03f5003602180392136452c017805900b6187c05d8023006e0aac0298f6717be01042c185910b2a003408c811100a21e3c737400da29609b47b08065002600bc0e18045007e0034601808f00e62c6c3a2875f03c63da41df86e900c20c64197848714fa023c039876310323a2471f8535012e39a417c80fd01620644084406185fa02dc51f820114090106017826d00a6004c30f8bdf22963d8401c909b1ece02ec0208061023204440574061a29600bc011826d00263d840308b33044209142c28c03016e023c03987670ebe426474486cb1ed20efc37482bf0bca2982020c02f0c3e452c03780e70222046401c909b2296187c05d80230556014c02085d104be27bc7e68183033e2d147348b20808310849668bdf0b661084196878f00824a7c0ea864d090901be017805300c2091405b81ed17be068a02dc01300b200bc03486d70a36108402182ab0072426c8a5826d07ee263c18382d1082a126c885808d21e21bf405682a703ae075439b806106aa092202cc9750087004c021805900b601bc5b1802f01d6187c5b181bb16c6002c6ac82871ab501be5b1809f19fd016e965805980260a8401780590026010c02d8dd90c3e09b4037876721323d9c1478a731ed1016e5b1805b01b10166021801316c6016467e8d6716c6358c7f68d4c80870064021807184ae3d92021d05b00262d8c6ae801316c600bc00c805b050601c430c804280e30fdc091853f1441016e13582691ac9010e29f80d70d863da201fc03920320fdc02d401380862034021802121ae00fc0fe8071008600fc01780770026002c0cd8dd28027008408981752032004c06380c50102100c215908b1ba5))) (q (q (ReplayFast.packedGroup 6 0x9d429f91cb0b92117c35d8b7b1f4e368a03ec01b015a00044ba8de880ef02b402b800101a6006c09b850712ea06646dc40739cda052c04b885910b61e943c98cbd0ee2001404140018036015c0068049000210c44cf4059893a030a000c0ad004e015c218801b001a01240058bbd1dfa00041358f51007e0b6c7a9844d1c7a3d6a02bc053004e02b44e8807300b2006c5b1800b04a601dc24582430d92053c719817500ae2f2203bc01b0486031a039c9d10036090c00589811ea1014e056805300360034039805980b20122039c00b1aa5014e03980591a6a02b46b68027003609d48068d731a9e06642828ba91ae9009e056802700ee006c4ba80d101aa01f402982b1011a37d2029c0770176034406a9275100201f4401910520f61e9c3e587e5239614fc4bd8c2b00a501f6068801b00ee00344ba80bb01aa49d440187e52396117c83d853f084609d42e486bb16f606e403e8dea81ab006c0068ed281a302ec2168077003625d44cf80d08177040403b80bb13560c0409b40bb8036003482d8eae80fb063c0214077824602ea039c0ad1ad9009e82d802680a72fdc002827500ee014c65e84070b4a169c363814305f5009e00d8975015a0684013808f022d009e06b801b039e2cac4ba8027167e33e2013c01b12ea02b40d080270466045a013c117003613f428280d515ce35d44f2807307a635cc35d807d043a0a7c013816d033a08e416f40d7803625d405681a1136e35f206ac5051aea279430e8d72818b09ec84340ad81aa0314056808d8a1a0232056c0ad03f90316062810e81ab0314069c0b50035034600d800d12ee36ca066c00d1d5903162bd801b0426031412180ad00162794063c9811e9103160918213017714fc13d841e815b125c05d843f015a0314005905b1a85031600d836d042502ee05d89d120b6002c78040c382e6133a05dc01b06da02ea05fc2751eb502e61168132816b003402440a9901242640548dca8167141c79c40b19a8602a61479028814f002c00d92731a9d027e7e7823e811f35ac27f8d6c811b09bc2b4815f0be5018691381fc809b10fc026401b80c210c422588030fca3ff4047801b0119023e00d809f19b10186047801b014e018200dc01b24fe02a2056c42306e902a600d905b011e02a400d409f813e018405880ad15560002058c08f00c20adc027809f18b902b60478cd7013f006c047809e81530adc1e240a7856e096a04fc983056e013c058408f811e02a404f80ad085e082c29980a6815b006c0568049001600640598f4909320ef413390d48167491440490990e9e0122056c09f015a02cc04f800b003237547a48a9f2172104c71d40b38036027c056800b085e260c9548dcd08ce273c6c740ad801600644e7812f015a3d2471d8ab71d0902b6217820b0a6602ae212847e813f027c10940a7884216cc13f82cf014e01b45f740a78b662d1a052cd1508ce35aa04fc1630035021633d867d0be1020601280a102de468c207922908b603ba03bc275228901d655d80a70a2e05b4816842101a211d4966407384ea06d2030c01b011d016e012816f1fca01d4207813080af117c403404d8dde1864303401b821e006c4a3804c80a714fc2e4404d8036014c026801902aa015c005881d00c20b6c224880301b6002c00c8d591ab602cc31080d680af055400c804900ae002c08183fb1e7e006440e8073053a09f412f830d12de15ac06182171335015e00c815102aa012408183fb0032040c02b829d04fa097c552830d0ad6030c6ba8d6d173e1ba44008a3714ea179404f40578032188c36b851b07a61cf439c90b300ae159c4b940578a3605dc3ac83df0691013600d81d9009a015c005805b1e9e03dc6ab405b80162ff402c8d5280af095c024805b17fa029402b405b822a031202bcd731a9e179c6b7404d809a002c79e800b17fa02ec17580c70a22356a026c01b202e012200dc05300b6013402b8077010a0a045d58de90f2e49d42998803100a165c3bd87570036459c00180f91425006e00c8d9d1b3e0204310801a810b48846d9407780b609ec029805b009a015c5d58077010a01dc07c80ab24ea200c402877b0eae459c0018a1281572abc6fe40859b3601646cb407784f603a46d94057809a016c02981d90056015c1408bab00ee2fdc72780f9047501de1408bab244201dc015843100ce02ac2254077963201dc31080af0036288c70f4057809a016c029808504f62eac0158bf7015a03e489d90710a5a1d5427e87e507ce117c32380571d4502b60158bf700ae397a042c05300b609ec0748048809b0494029805b009a2f9c1408bab009202d40b9909521ca060c1f880f90499013602d827b00a6016c0268be700a62eac24b8423073202141f3845f1dae395407c90710a5a32fc74e408588621f8c3f690231f9e1d744028e1122d643f476b404d93a209ec5d58be7009a08ea039c62302590186210808880b73a1c0dd805b00c101be00c8d7280c3002c037405b80b6014c0568621084210c4174405b97fa002c67d89d1005610c4033800b17fa14fc7fe876b01c21f8c112822f1f9e083c70880bf01aa0e6c14a87b515ae1dda029c05b128e014a02cc53f0f2d01561ff847314c9014e02a805900c2002c029406180b6015405c805900c20334028808480c302e402d8b6501b1016605c80550032) (ReplayFast.packedGroup 6 0x1c01e91d10121004601d8011087e001c01e843721721f8c3f780cf12cd00ee00a801105de002a008cbfd000e00ec057801101a61ecc0538fbd03e209d47b94011807602cc00880b1015e00fc0038b8b014d00fe003803f0152186c028807d03260a7c13d8fd3018a0edc10391d903ae14fc24286c9185a27f201fc3e3252d00ee00880fe804f0004091805480232ff40084021a1de00f2008c0071716004402b8011000e024402c804917ce026c07d8075012e05040904011800e004405780b3014e00845f380a88043063c29f91e48023001c0058091002200845f380b48043473c89d4011886e042c5f3842300c605cc29f827500e5001e014800717fa01c2003c1050212002c2118007019600cc163800d018602ec060807f018e063c8bc876d0f2246d403b817301be055c1de82f9138210140864007801600340038057015200cc2dc80fd016645e43b6907b0fca02fc83280ad01ce034a003c00b001a004400380cd035e017a003c423058e14fc13a80070076014c07a83bd049e0772003c157000e13f40488ba500f1001e01f86ff00f60034010827500d201fc00383bd008604341818026800f055c29f808f00da0be40c79065036a2eec7f987e30d76101c0038fcb004e04a4037406980fe2f84021c0ef0372010a01fc00d00fe01a41ed82e5007e03bc0dc89f8807f055c0b989de8023002c2118275021e0b1c17c853f0042003403f803f01b6023436180bf108a211c3d490e9197a0e3c1c381f102020d64008869316ad043e21182c7001a00fc1ed82e5021a003403f80ef0372254a086c15702e6037c17c89d2820b0414084c07101fe0292082c36d001504060ab839c81ff053c00a40fd88460d4201bc001006d008e01280a1004605bc4f040f98a960f8207bc14709d61f7c17b40f5845a014a079c42306d605fa04dc173013503c6410827b199e3f2c095409f8fee027a077c1851d3103ae1ea876d2419006e248801a817b0ae405e409f887a027a074c16502a500de13a803681cf006401f40e584ce0ce205ec2110275011e23381c4803710f409e40098036002c072800901ae407c0e1811d01ba02940b980df03d50026014802b00ce02f43b6876f0eae407c3bd802901ba0294023809702824adc0fb800881cb2b2421180d7030a10f48df8091051e0ef4070c26720d5037e21183050cda19cc5bd40018002307a06ec001034d036e000831081b3000441140d780023a2206ac00117b5034e0008e4481a300045ef40cb80023cc2063c0011eed030e0008ec88183000472340bb80023c2a05ac0011d8902ce0008e428163000472040af8002344a056c0011c9502a60008e12814f000471140a5800238fa051c0011ecd023e0008f06811b0004766408b80023da2044c00117b1020e0008bdc80fb0004704407780023a4203ac0011cf101be0008e7280db0004784406180023d8a02fc0011d8d01660008f2c80af0004718405380023cba024c0011a9900f60008f288077000477b40298002330a00ec0011bb1006e0008f5f00023b0400580011bb22f9c00d86a30121006e0008b63198500560008f5e801f0004760400b9aba000600a80010036003c08f800d007610bc0308048800300740008507007610bc19d4001800200ec00e800b085e00a40598af08003006c007811f00020554788403b8036000486c8212805300040aa800e803b006c007811f0169003e092800f002b002c0148000801f003c00a801d021e0a3c21881fd241609e4404401d802a003c005801d1df2046c8ac82690ece1d7c84c8fcf00a5007600a800f003a00ec000800b086201fc2d9827f029a043c96c80a9089900ee00a800f001610c42258809213202c200ed2190115005600a801b000249cc01d800f086200f4030801c807b0074007800b0002108404480c11e8100760538000802b10c403f8b5106c9003e671800f002a007401e82091da2006c01084310002458c09f844d10022164736883504a22b7c767403d801e005400e82dd1da2000400d80210b6609fc8b1806d029a04fc73682411db100760078d35002b006c000800d24e6007401e808f048610c422388030fca0f9c22f80a5110a005201ec01b00020034939801d003200f46bd8d7f0462361201ec01b00020034939801d007a35546a890652102028a01ec01b00020034939843100ce00cc82c8d7d1af2181427f848b089e043440188011a361f943f787cb07ce0fcc22f85e3110a139c0c98d2c803b006c0068001003201fc22280570c42017c0008421003649cc2df80cb015e022457a400f8092015c007801c807701bc000401d80360034121801d205a00563be8015007a00ec00d800d000218842d9827d219a2b641d4829b0c85007600d800d000249cc052827d0036003423980010c42090c939833d05c22b64514801d05ae29ec52281e106fa27a2007c05700360004006927315ce0004210801b001a188412185bf019609f403a90cd05aa2b6414d8299001e2db202bc01b0002003493980191a9e35bc5348d728003002c79e8bfd0001014e1478b35038e0b0a013c42300b10006056802700ae0004029807700360034024800b12ea01f493a880320f6467c29f826b085a37346ea89a1007e375a029c001015a015c00d80530846034c03b800b12ea373c28392751006202c83d87e50efe)) (q (ReplayFast.packedGroup 5 0x188485983fd00f2022c28e8aa1140d000602780130016000494d800f012243642d9827f02aa2eac08e80dd04ce0244014822b00f2028c4de824b0646053437d855901150006009800b21b202441338021012200a41158001004a110421280d501a209fc1ca825f093e16bc00f4025805203b4030401f812200a4115800f002a022c2928169003d0086048802904560004007851f0cba09fc12f8267003f2804123834d077a286a000c091025e273c052826705f209fc055800108e644ac50b4013846a01c40518025003e0244007806b04d245643af87630eca3f2c40c8fff02aa00540ae80270042055400a800f000211cc052804701ae060400989c8804309a48ac8767213205543af87ef005e035c007801502ba135404483bd007a10d455f85a90b562c6c01085e5058500861f983ef006a04d200fc091004a003c051807900e200ec00f80b900c1007e010802922b21d9c3b2879f0fb21eb484c876304d203540688089010600fc06b83bd02b6007c05282f9007a0c2c04a835900720af41028285037900e6161828d0179007e24e803921e605c400f845b035a07cc171403f8b660354068805d030e022c30f86d705da024c10d84fd04c500ee8ac87651ffe1e7c03280790ebe078c3b387ad213209a40448083002a19745ac815d03ea463c052846508c216a431b878d077a07440e99013030e062c014810701ae00e400f833f066a0c5a013c03b00510096048800d004200a2011c0a5092240b406b4011803201c2003c01900e2001c5fe800a800f004401e801900e2001c1ec8091001a47440144011807a00fc008800f001600648ba80d7006610dc025800721e6060c0ad9172802300fc26a800f007a00cc21b801900e2022400380110122008c06b8ab1030a1db43b7907b0fca1fcc012801502f23b2c07580f70d4e02642d085a5011641948e58061026a3ae40264025887e0354068801900e203f421184970b4216dc11380c88047003c0488007003201c403f816f014203cc00a84a7004603e41de86c91321004601f803d001e001c1778015004a035c0088178804b00940d4816f014248ac0148183004d00fe007803d006600640388079007e002c13b881e807f00f4019801900e2001c021803f0121010e0078079031e45e43b687910f4e1f940218b4f0029010e007802500f201fc0bd8bab02fe099406b81450a7e471c8c4403f80f2003c00c8071000e01fc80f805b002a036406b80f112f5009e0158a2f239100461ac827b199d001e00c8071014a2ff40088007008a002c03087b3200a14dc04887ed0eba44ec0078be7004d00465fe80108077008404840118022) (q (ReplayFast.packedGroup 4 0xc038400d937e00160098091051e001421e800d0036008491581830626021a010c01b0122004c44b80210082210404f80b480370014006883500e100360488013001a225c01080411082006c736400d802602441478005087a01c406b926502ea003c1de818501c1000e24885a3087a03ac09380030f2a4952002c091001a003c05282f9077a057c1338013051e10f400287a50f561ea47e78fcb21d21eec7f58b35162a21cc1c7838501ca00c40c686bf05ce0d7c3e880830eed001617c83bd02be099c009828f087a40a483587b90f6e06140c681890faa3f3c3fb838f070a3fac04286bf05ce0d7c00280310fa208141148776801b0034012802b0051009604880131fd61db43d3877b001a099c0528029045603a2010c00d0026225c4208fcf1eba00a200fc2750b8d005e009803d0066005c82c8060802f005c03f81e8802f001c051809104d2005c01e4013800e028a000c01d01460004009801f00e20094010800e804b00945f3800a804b00f42d1829d154a3efc06b80b700f1007e00080a3003e0004051811f005200f4016905902060182010c9470419004e000894700020054051800b002601c4106800f0b46019414e8fbf007a01e4946875f259d004e00080a30026007e04e803c8027000408f80a3053a038c1868fbf0c46) (ReplayFast.packedGroup 3 0x10032000c027800717fa0012003c00b128e000e001801c800b0044000c0010007000c00a80070146000c00b807f0011000e00b800b001a00141958002801b01c400985a3000610f403386c9001e053c011800c801f004c2d18003000a10f4033814f16ca1b24059848b0019000e00780030036057c25480368037001400d80292366029200dd27300e1000e001800e801b1f1400f40038026003400180d70036003401086c90026168c002843d00fe028404090e5030638443b6907b003d008600292a1005100360068070803705bc06b800d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30183 : (runProg 6 (evenMask 217) (s30183,get4 s30183 0) p30183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h30 h34 h36 h38 h44 h56 h72 h82 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s30183 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z898 18),Z5320,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 Z1879 37),(R Z6623 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2843,Z7166,Z2843,Z2843⟩⟩,⟨⟨Z317,Z3887,Z317,Z317⟩,⟨Z1137,(R Z5848 u56 56),Z1137,Z1137⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6770 u99 99),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7366 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z586,Z4524,Z586,Z586⟩,⟨(R Z1356 u94 94),(R Z6138 u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2438,Z6896,Z2438,Z2438⟩,⟨Z3265,(R Z7658 u99 99),Z3265,Z3265⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4847 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1519 30),(R Z6459 u99 99),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2677,Z7030,Z2677,Z2677⟩,⟨Z3420,(R Z7815 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z5467 u36 36),Z989,Z989⟩,⟨(R u101 Z1939 101),(R (R Z6645 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2898,(R Z7229 u99 99),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4024 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1182,(R Z5994 u99 99),Z1182,Z1182⟩,⟨(R u101 Z2316 101),Z6792,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),Z7388,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4664,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1385 91),(R Z6204 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2485 u104 104),Z6920,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3297,Z7678,Z3297,Z3297⟩⟩,⟨⟨Z754,(R (R (R Z4867 u8 8) u36 36) u72 72),Z754,Z754⟩,⟨(R u91 Z1580 91),Z6484,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2700,Z7056,Z2700,Z2700⟩,⟨Z3473,(R (R Z7831 u44 44) u108 108),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1033,(R (R Z5613 u36 36) u56 56),Z1033,Z1033⟩,⟨(R u101 Z1999 101),Z6713,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),(R Z7266 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z501,Z4256,Z501,Z501⟩,⟨(R (R Z1224 u8 8) u56 56),Z6023,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2367,(R Z6855 u99 99),Z2367,Z2367⟩,⟨Z3172,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z672,(R (R Z4744 u8 8) u72 72),Z672,Z672⟩,⟨(R u27 Z1403 27),(R Z6258 u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z6945,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨Z3319,(R (R (R Z7781 u44 44) u99 99) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z776,Z5060,Z776,Z776⟩,⟨(R u30 Z1622 30),(R Z6585 u99 99),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7113,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3551⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3858,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5746,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u34 Z2122 34),Z6743,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2973 121),Z7285,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4400,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1253 u72 72),(R (R Z6073 u44 44) u108 108),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2398,Z6872,Z2398,Z2398⟩,⟨(R Z3208 u94 94),Z7477,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u30 Z688 30),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u85 Z1487 85),(R Z6318 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2621,(R Z7011 u104 104),Z2621,Z2621⟩,⟨Z3373,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z819,Z5146,Z819,Z819⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6605 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,(R Z7149 u104 104),Z2806,Z2806⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3694,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R u18 (R Z907 u2 2) 18),(R Z5377 u36 36),(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6627 u104 104),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2854,(R Z7180 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z3980 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1155,Z5942,Z1155,Z1155⟩,⟨Z2276,Z6775,Z2276,Z2276⟩,⟨Z3052,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R Z590 u44 44),(R Z4540 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1365 27),(R (R Z6142 u44 44) u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2445,Z6900,Z2445,Z2445⟩,⟨Z3271,(R Z7663 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z729,(R (R Z4853 u8 8) u72 72),Z729,Z729⟩,⟨(R u30 Z1523 30),(R Z6463 u104 104),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2684,Z7034,Z2684,Z2684⟩,⟨Z3434,(R (R Z7819 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨(R u18 Z1000 18),(R Z5477 u56 56),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1958,Z6656,Z1958,Z1958⟩,⟨(R Z2908 u104 104),Z7233,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z459,(R (R (R Z4036 u8 8) u56 56) u72 72),Z459,Z459⟩,⟨(R u85 Z1187 85),(R Z6000 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2329,Z6823,Z2329,Z2329⟩,⟨(R u121 Z3132 121),Z7395,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z640,(R Z4680 u56 56),Z640,Z640⟩,⟨(R u91 Z1390 91),Z6209,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2490 57),Z6926,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3304,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),Z3304,Z3304⟩⟩,⟨⟨Z759,(R (R (R Z4890 u8 8) u56 56) u72 72),Z759,Z759⟩,⟨(R u91 Z1590 91),Z6489,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2712 37),Z7063,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3491,Z7837,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3816,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R Z1037 u82 82),(R Z5648 u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6723 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2938 121),(R Z7270 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z508,(R Z4276 u36 36),Z508,Z508⟩,⟨Z1232,Z6035,Z1232,Z1232⟩,⟨Z2376,(R Z6859 u104 104),Z2376,Z2376⟩,⟨(R u30 Z3178 30),(R Z7465 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z676,(R (R (R Z4758 u8 8) u36 36) u72 72),Z676,Z676⟩,⟨(R u91 Z1423 91),(R (R Z6268 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2589 u82 82),Z6977,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3327,(R Z7785 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z790,Z5093,Z790,Z790⟩,⟨Z1641,(R Z6593 u99 99),Z1641,Z1641⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7137 u99 99) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3577⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3862,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u18 Z1107 18),(R Z5773 u36 36),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u34 Z2137 34),Z6748,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2977 121),(R Z7298 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4432 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6078,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2414,Z6876,Z2414,Z2414⟩,⟨Z3219,Z7481,Z3219,Z3219⟩⟩,⟨⟨Z698,(R (R Z4807 u8 8) u72 72),Z698,Z698⟩,⟨(R u30 Z1503 30),(R (R Z6322 u44 44) u108 108),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2644 u99 99),(R Z7015 u104 104),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3380,(R (R (R Z7802 u44 44) u104 104) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z826,(R Z5161 u56 56),Z826,Z826⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z6609 u104 104),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2824,(R (R Z7153 u44 44) u108 108),Z2824,Z2824⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),Z5384,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1892 101),(R (R Z6633 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2858,(R Z7193 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z3996 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1167,Z5956,Z1167,Z1167⟩,⟨(R u37 Z2285 37),(R Z6784 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3089,(R Z7374 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z596,(R Z4568 u36 36),Z596,Z596⟩,⟨(R u27 Z1377 27),Z6154,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2455,(R Z6908 u99 99),Z2455,Z2455⟩,⟨Z3280,(R (R Z7668 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨Z737,(R (R Z4857 u8 8) u72 72),Z737,Z737⟩,⟨(R u27 Z1554 27),(R (R Z6467 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2690,(R Z7045 u104 104),Z2690,Z2690⟩,⟨Z3443,(R (R Z7823 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1004 18),Z5494,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u37 Z1962 37),Z6666,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2917 57),(R (R Z7257 u99 99) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z480 u2 2),Z4052,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1193,Z6006,Z1193,Z1193⟩,⟨(R Z2350 u38 38),Z6827,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3142 121),Z7431,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z647,(R Z4712 u56 56),Z647,Z647⟩,⟨(R u27 Z1395 27),Z6217,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2537,(R Z6937 u99 99),Z2537,Z2537⟩,⟨Z3309,(R (R Z7773 u99 99) u104 104),Z3309,Z3309⟩⟩,⟨⟨Z765,(R (R (R Z4899 u8 8) u56 56) u72 72),Z765,Z765⟩,⟨(R u91 Z1597 91),(R (R Z6572 u99 99) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2734 101),(R Z7074 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3512,Z7846,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,⟨(R Z1041 u82 82),(R Z5694 u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6729,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z512,Z4308,Z512,Z512⟩,⟨Z1240,Z6044,Z1240,Z1240⟩,⟨Z2380,(R (R Z6863 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3192,(R (R Z7469 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z680,(R (R Z4772 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1427 91),Z6282,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z7003 u99 99),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3343,(R Z7789 u99 99),Z3343,Z3343⟩⟩,⟨⟨(R Z801 u8 8),(R Z5105 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1651,(R Z6597 u99 99),Z1651,Z1651⟩,⟨Z2794,(R Z7141 u99 99),Z2794,Z2794⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3868,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1111,(R Z5777 u36 36),Z1111,Z1111⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6757 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),(R Z7334 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z4468,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6094,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2429,Z6881,Z2429,Z2429⟩,⟨Z3246,Z7485,Z3246,Z3246⟩⟩,⟨⟨Z704,(R (R (R Z4822 u8 8) u56 56) u72 72),Z704,Z704⟩,⟨(R u30 Z1507 30),Z6333,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2649,(R (R Z7019 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3386,(R Z7806 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z830,Z5215,Z830,Z830⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6613 u104 104),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2831 u56 56),(R (R Z7157 u44 44) u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z5437,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),(R (R Z6639 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2890,Z7198,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4008 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1175 85),Z5965,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2307 101),Z6788,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3102 u108 108),(R (R Z7378 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z608,Z4600,Z608,Z608⟩,⟨(R u91 Z1381 91),Z6176,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2471,Z6912,Z2471,Z2471⟩,⟨(R Z3289 u56 56),(R (R Z7672 u44 44) u108 108),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z747,(R (R (R Z4862 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨(R u27 Z1566 27),Z6473,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2695,Z7049,Z2695,Z2695⟩,⟨Z3463,(R (R Z7827 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,(R Z5588 u36 36),Z1021,Z1021⟩,⟨(R u37 Z1972 37),Z6692,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),(R Z7262 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z489,Z4168,Z489,Z489⟩,⟨Z1202,Z6016,Z1202,Z1202⟩,⟨(R Z2355 u38 38),(R Z6851 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3155,(R Z7456 u99 99),Z3155,Z3155⟩⟩,⟨⟨(R Z668 u69 69),Z4728,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1399 27),Z6229,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u18 Z2554 18),Z6941,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3314,(R (R (R Z7777 u44 44) u99 99) u108 108),Z3314,Z3314⟩⟩,⟨⟨Z772,(R Z4917 u56 56),Z772,Z772⟩,⟨Z1615,(R Z6578 u99 99),Z1615,Z1615⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7109 u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3546⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3835,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1079 85),Z5730,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u121 Z2093 121),Z6736,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),Z7279,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4344,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1249,(R Z6068 u99 99),Z1249,Z1249⟩,⟨Z2388,(R (R Z6867 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3201,(R (R Z7473 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z684,(R (R Z4784 u8 8) u72 72),Z684,Z684⟩,⟨Z1447,Z6301,Z1447,Z1447⟩,⟨Z2606,(R Z7007 u99 99),Z2606,Z2606⟩,⟨Z3355,(R Z7794 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z809,(R Z5128 u36 36),Z809,Z809⟩,⟨(R Z1655 u94 94),(R (R (R Z6601 u44 44) u104 104) u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2802,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2802,Z2802⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3880,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u30 Z1115 30),(R (R Z5784 u36 36) u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6761,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7362 u99 99) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z576,Z4508,Z576,Z576⟩,⟨(R u30 (R u18 Z1324 18) 30),Z6122,(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2433,Z6889,Z2433,Z2433⟩,⟨Z3260,(R (R (R Z7653 u44 44) u99 99) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z712,(R (R Z4836 u8 8) u72 72),Z712,Z712⟩,⟨(R u30 Z1513 30),Z6340,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7023,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3410,(R Z7810 u104 104),Z3410,Z3410⟩⟩,⟨⟨(R u18 Z887 18),(R Z5264 u56 56),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108),(R Z6619 u104 104),(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108),(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108)⟩,⟨Z2837,Z7161,Z2837,Z2837⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z901 18),Z5321,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u37 Z1880 37),(R Z6624 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2847,Z7167,Z2847,Z2847⟩⟩,⟨⟨(R Z322 u8 8),Z3888,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z5849 u56 56),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R Z2219 u108 108),(R Z6771 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7367 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z587 u44 44),Z4528,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1357 u82 82),(R Z6139 u104 104),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2439,Z6897,Z2439,Z2439⟩,⟨Z3267,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z724,(R (R (R Z4849 u8 8) u36 36) u72 72),Z724,Z724⟩,⟨(R u30 Z1520 30),(R Z6460 u99 99),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2679,Z7031,Z2679,Z2679⟩,⟨Z3425,(R Z7816 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3743,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z990 18),(R Z5468 u36 36),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1940 101),(R (R Z6646 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2900,(R Z7230 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4028 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1183,(R Z5996 u99 99),Z1183,Z1183⟩,⟨(R u101 Z2317 101),(R Z6820 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3117 57),Z7389,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4668,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1387 91),(R (R Z6205 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6923 u99 99),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3299,Z7679,Z3299,Z3299⟩⟩,⟨⟨Z755,(R (R (R Z4872 u8 8) u56 56) u72 72),Z755,Z755⟩,⟨(R u91 Z1584 91),Z6485,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2703 37),(R Z7059 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3475,(R (R Z7832 u44 44) u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3811,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1034,(R Z5615 u36 36),Z1034,Z1034⟩,⟨(R u101 Z2000 101),Z6716,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),(R Z7267 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z504,Z4260,Z504,Z504⟩,⟨(R (R Z1225 u8 8) u56 56),Z6025,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2368,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2368,Z2368⟩,⟨(R u30 Z3173 30),(R Z7462 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z673,(R (R (R Z4747 u8 8) u56 56) u72 72),Z673,Z673⟩,⟨(R u27 Z1404 27),(R Z6261 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2568,(R Z6973 u99 99),Z2568,Z2568⟩,⟨Z3321,(R Z7782 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z777,(R Z5069 u56 56),Z777,Z777⟩,⟨Z1626,(R Z6586 u99 99),Z1626,Z1626⟩,⟨(R (R Z2776 u38 38) u56 56),Z7114,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3572⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3859,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5748 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u34 Z2126 34),Z6744,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2974 121),Z7288,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4412,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1254,(R (R Z6074 u44 44) u108 108),Z1254,Z1254⟩,⟨Z2401,Z6873,Z2401,Z2401⟩,⟨(R Z3209 u94 94),Z7478,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z689,(R (R Z4800 u8 8) u72 72),Z689,Z689⟩,⟨(R u85 Z1493 85),(R Z6319 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2627,(R Z7012 u104 104),Z2627,Z2627⟩,⟨Z3375,(R (R (R Z7799 u44 44) u104 104) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z822,Z5147,Z822,Z822⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6606 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2817,(R Z7150 u104 104),Z2817,Z2817⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 (R Z908 u2 2) 18),(R (R Z5378 u36 36) u56 56),(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨(R u101 Z1889 101),(R Z6628 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2855,Z7184,Z2855,Z2855⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z3984 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1156,Z5953,Z1156,Z1156⟩,⟨(R u37 Z2278 37),Z6776,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3074,(R Z7371 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z591 u44 44),Z4544,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1367 27),(R (R Z6143 u44 44) u108 108),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2449,Z6901,Z2449,Z2449⟩,⟨Z3274,(R Z7664 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z731,(R (R Z4854 u8 8) u72 72),Z731,Z731⟩,⟨(R u30 Z1524 30),(R Z6464 u104 104),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2685,Z7037,Z2685,Z2685⟩,⟨Z3437,(R (R Z7820 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3752,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1001 18),Z5481,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1959 37),Z6657,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2909 u104 104),Z7234,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z463,(R (R Z4040 u8 8) u72 72),Z463,Z463⟩,⟨(R u85 Z1188 85),(R (R Z6001 u44 44) u108 108),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2335,Z6824,Z2335,Z2335⟩,⟨(R u121 Z3136 121),(R Z7426 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z642,Z4688,Z642,Z642⟩,⟨(R u91 Z1392 91),Z6210,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2499 57),Z6927,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3305,(R (R Z7770 u99 99) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z760,(R (R Z4892 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1591 91),(R (R Z6569 u99 99) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2714 37),Z7064,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3493,Z7840,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3817,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R Z1038 u82 82),(R Z5649 u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6724 u44 44) u108 108),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),(R Z7271 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z509,Z4292,Z509,Z509⟩,⟨Z1234,Z6038,Z1234,Z1234⟩,⟨Z2377,(R Z6860 u104 104),Z2377,Z2377⟩,⟨Z3179,(R Z7466 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u30 Z677 30),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1424 91),Z6269,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2590 u82 82) u98 98),Z6978,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3337,(R Z7786 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z796,Z5095,Z796,Z796⟩,⟨Z1642,(R Z6594 u99 99),Z1642,Z1642⟩,⟨Z2781,(R (R (R Z7138 u44 44) u99 99) u108 108),Z2781,Z2781⟩,Z3578⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u18 Z1108 18),(R Z5774 u36 36),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R Z2140 u44 44),Z6749,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7299 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4448,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6082,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2415,Z6877,Z2415,Z2415⟩,⟨Z3234,Z7482,Z3234,Z3234⟩⟩,⟨⟨Z699,(R (R (R Z4809 u8 8) u56 56) u72 72),Z699,Z699⟩,⟨(R u30 Z1504 30),(R (R Z6324 u44 44) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2645 u99 99),(R (R Z7016 u44 44) u108 108),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3382,(R Z7803 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z827 u72 72),Z5209,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z6610 u104 104),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R Z2827 u56 56),(R (R Z7154 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),(R Z5421 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1894 101),(R (R Z6635 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2886,(R Z7194 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z406,(R (R Z4000 u8 8) u72 72),Z406,Z406⟩,⟨Z1168,Z5958,Z1168,Z1168⟩,⟨(R u37 Z2290 37),(R Z6785 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3096,(R Z7375 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z602,(R (R Z4576 u36 36) u56 56),Z602,Z602⟩,⟨(R u91 Z1378 91),Z6169,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2458 u44 44),(R Z6909 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3283,(R (R Z7669 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z739,(R (R Z4858 u8 8) u72 72),Z739,Z739⟩,⟨(R u27 Z1559 27),(R (R Z6468 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2691,(R (R Z7046 u44 44) u108 108),Z2691,Z2691⟩,⟨Z3446,(R (R Z7824 u44 44) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3784,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z1005 18),Z5496,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z1969 37),Z6669,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2918 57),(R (R (R Z7258 u44 44) u99 99) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z481 u2 2),Z4140,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1194,Z6010,Z1194,Z1194⟩,⟨(R Z2351 u38 38),(R (R Z6848 u99 99) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3143 121),(R (R Z7453 u99 99) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z660,(R Z4716 u56 56),Z660,Z660⟩,⟨(R u27 Z1396 27),Z6222,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2541,(R Z6938 u104 104),Z2541,Z2541⟩,⟨Z3310,(R (R Z7774 u99 99) u104 104),Z3310,Z3310⟩⟩,⟨⟨Z768,(R (R (R Z4900 u8 8) u56 56) u72 72),Z768,Z768⟩,⟨(R u91 Z1598 91),(R (R (R Z6573 u44 44) u99 99) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7075 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3515,Z7848,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z177,Z3824,Z177,Z177⟩,⟨(R u85 Z1069 85),(R Z5703 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u57 Z2067 57),Z6731,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4320,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1242,Z6054,Z1242,Z1242⟩,⟨Z2381,(R (R Z6864 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3195,(R (R Z7470 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u30 Z681 30),(R (R Z4773 u8 8) u72 72),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1428 91),Z6285,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2594,(R Z7004 u99 99),Z2594,Z2594⟩,⟨Z3351,(R Z7790 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z803 u8 8),Z5116,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1652,(R Z6598 u99 99),Z1652,Z1652⟩,⟨Z2797,(R Z7142 u99 99),Z2797,Z2797⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3874,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u30 (R u18 Z1112 18) 30),(R Z5780 u36 36),(R u30 (R u18 Z1112 18) 30),(R u30 (R u18 Z1112 18) 30)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6758,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),(R Z7335 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6095,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2430,Z6882,Z2430,Z2430⟩,⟨Z3247,Z7486,Z3247,Z3247⟩⟩,⟨⟨Z706,(R (R Z4827 u8 8) u72 72),Z706,Z706⟩,⟨(R u30 Z1510 30),Z6335,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2651,(R (R Z7020 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3390,(R Z7807 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5219,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6614 u104 104),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2833,Z7158,Z2833,Z2833⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z977 91),Z5457,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),(R (R Z6640 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2892,Z7199,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1176 85),Z5966,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2310 101),Z6789,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3103 u108 108),(R (R Z7380 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z612,Z4620,Z612,Z612⟩,⟨(R u91 Z1382 91),Z6185,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2477,Z6913,Z2477,Z2477⟩,⟨Z3291,Z7673,Z3291,Z3291⟩⟩,⟨⟨Z749,(R (R (R Z4863 u8 8) u36 36) u72 72),Z749,Z749⟩,⟨(R u27 Z1570 27),Z6476,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2696,Z7050,Z2696,Z2696⟩,⟨Z3469,(R (R Z7828 u44 44) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1022,(R Z5594 u56 56),Z1022,Z1022⟩,⟨(R u37 Z1973 37),Z6696,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),(R Z7263 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z497,Z4188,Z497,Z497⟩,⟨Z1206,Z6018,Z1206,Z1206⟩,⟨Z2361,(R Z6852 u99 99),Z2361,Z2361⟩,⟨Z3158,(R Z7458 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R Z669 u69 69),Z4732,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1400 27),Z6233,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z6942,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨Z3315,(R (R (R Z7778 u44 44) u99 99) u108 108),Z3315,Z3315⟩⟩,⟨⟨Z773,Z4922,Z773,Z773⟩,⟨(R u30 Z1617 30),(R Z6580 u99 99),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7110 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3547⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3840,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5734 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2106 121),(R Z6740 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),Z7280,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4348,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1250 u72 72),(R Z6070 u104 104),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2389,Z6869,Z2389,Z2389⟩,⟨Z3205,Z7474,Z3205,Z3205⟩⟩,⟨⟨(R u30 Z685 30),(R (R Z4788 u8 8) u72 72),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1450 30),Z6304,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2616,(R Z7008 u99 99),Z2616,Z2616⟩,⟨Z3357,(R Z7795 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z810,Z5140,Z810,Z810⟩,⟨(R Z1656 u94 94),(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2803,(R Z7146 u104 104),Z2803,Z2803⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3881,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),(R Z5798 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2170,Z6762,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7363 u44 44) u99 99) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z577,Z4512,Z577,Z577⟩,⟨(R u30 (R u18 Z1325 18) 30),(R Z6134 u99 99),(R u30 (R u18 Z1325 18) 30),(R u30 (R u18 Z1325 18) 30)⟩,⟨Z2434,(R Z6892 u99 99),Z2434,Z2434⟩,⟨Z3262,(R Z7654 u99 99),Z3262,Z3262⟩⟩,⟨⟨Z715,(R (R Z4837 u8 8) u72 72),Z715,Z715⟩,⟨(R u30 Z1516 30),Z6345,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2674,Z7025,Z2674,Z2674⟩,⟨Z3413,(R Z7811 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u18 Z890 18),Z5297,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R (R Z1867 u98 98) u99 99) u104 104),(R Z6620 u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104)⟩,⟨Z2839,Z7163,Z2839,Z2839⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 (R Z904 u2 2) 18),Z5372,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R u37 Z1881 37),(R Z6625 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2850,Z7176,Z2850,Z2850⟩⟩,⟨⟨(R Z323 u8 8),Z3891,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,(R Z5858 u56 56),Z1148,Z1148⟩,⟨(R (R Z2220 u99 99) u108 108),Z6773,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7368 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4532,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1358 u82 82) u94 94),(R Z6140 u104 104),(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2443,Z6898,Z2443,Z2443⟩,⟨Z3268,(R Z7661 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z726,(R (R Z4851 u8 8) u72 72),Z726,Z726⟩,⟨(R u30 Z1521 30),(R Z6461 u104 104),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2680,Z7032,Z2680,Z2680⟩,⟨Z3432,(R Z7817 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z992 18),(R Z5470 u36 36),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1941 101),(R (R Z6651 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2903,(R (R Z7231 u44 44) u108 108),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4032 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1184,(R Z5998 u104 104),Z1184,Z1184⟩,⟨(R u101 Z2320 101),(R Z6821 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),Z7390,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨(R u91 Z1388 91),(R (R Z6206 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6924 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3301,Z7680,Z3301,Z3301⟩⟩,⟨⟨Z757,(R (R (R Z4885 u8 8) u56 56) u72 72),Z757,Z757⟩,⟨(R u91 Z1585 91),Z6486,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2706 37),(R Z7060 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3488,Z7833,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1035,(R Z5621 u56 56),Z1035,Z1035⟩,⟨(R (R Z2009 u99 99) u104 104),Z6719,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u121 Z2936 121),(R Z7268 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z506,Z4264,Z506,Z506⟩,⟨(R (R Z1227 u8 8) u56 56),Z6030,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2371,(R Z6857 u104 104),Z2371,Z2371⟩,⟨(R u30 Z3174 30),(R Z7463 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u30 Z674 30),(R (R Z4752 u8 8) u72 72),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1421 91),(R Z6264 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2578,(R Z6974 u104 104),Z2578,Z2578⟩,⟨Z3322,(R Z7783 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z784,Z5072,Z784,Z784⟩,⟨Z1631,(R Z6590 u99 99),Z1631,Z1631⟩,⟨(R (R Z2777 u38 38) u56 56),Z7115,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3574⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3860,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1095,(R Z5755 u36 36),Z1095,Z1095⟩,⟨(R u34 Z2134 34),Z6745,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2975 121),Z7289,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4416,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6075 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2404,Z6874,Z2404,Z2404⟩,⟨(R Z3210 u94 94),Z7479,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4802 u8 8) u72 72),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1496 u94 94),(R Z6320 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2641 u99 99),(R Z7013 u104 104),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3376,(R (R (R Z7800 u44 44) u104 104) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z824 u72 72),(R Z5154 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z6607 u104 104),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2819,(R Z7151 u104 104),Z2819,Z2819⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 (R Z909 u2 2) 18),(R Z5379 u36 36),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u101 Z1890 101),(R (R Z6629 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2856,Z7185,Z2856,Z2856⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z3988 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1157,Z5954,Z1157,Z1157⟩,⟨(R u37 Z2281 37),Z6777,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3075 u44 44),(R Z7372 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z592,Z4548,Z592,Z592⟩,⟨(R u27 Z1368 27),(R (R Z6144 u44 44) u108 108),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2450,Z6902,Z2450,Z2450⟩,⟨Z3276,(R Z7665 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z732,(R (R (R Z4855 u8 8) u56 56) u72 72),Z732,Z732⟩,⟨(R u30 Z1525 30),(R (R Z6465 u44 44) u108 108),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2687,Z7041,Z2687,Z2687⟩,⟨Z3439,(R (R Z7821 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z1002 18),Z5487,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u37 Z1960 37),Z6662,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2910 u104 104),Z7235,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z475,(R (R Z4044 u8 8) u72 72),Z475,Z475⟩,⟨(R u85 Z1189 85),(R (R Z6002 u44 44) u108 108),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2341,Z6825,Z2341,Z2341⟩,⟨(R u121 Z3137 121),(R (R Z7427 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z643,Z4700,Z643,Z643⟩,⟨(R u91 Z1393 91),Z6213,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),Z6928,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3306,(R (R Z7771 u99 99) u104 104),Z3306,Z3306⟩⟩,⟨⟨Z761,(R (R Z4896 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1592 91),(R (R Z6570 u99 99) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2729 101),Z7065,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3495,Z7843,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3818,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R Z1039 u82 82),(R Z5659 u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6727,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z510,(R Z4300 u56 56),Z510,Z510⟩,⟨Z1236,Z6041,Z1236,Z1236⟩,⟨Z2378,(R Z6861 u104 104),Z2378,Z2378⟩,⟨Z3186,(R Z7467 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z678,(R (R Z4769 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1425 91),Z6270,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z7001 u99 99) u104 104),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3339,(R Z7787 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z798 u8 8),Z5097,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1649,(R Z6595 u99 99),Z1649,Z1649⟩,⟨Z2790,(R Z7139 u99 99),Z2790,Z2790⟩,Z3579⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3864,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u30 Z1109 30),(R (R Z5775 u36 36) u56 56),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2150,Z6752,Z2150,Z2150⟩,⟨(R u121 Z2979 121),(R (R Z7300 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4456 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6085,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2418,Z6879,Z2418,Z2418⟩,⟨Z3236,Z7483,Z3236,Z3236⟩⟩,⟨⟨Z701,(R (R Z4810 u8 8) u72 72),Z701,Z701⟩,⟨(R u30 Z1505 30),Z6325,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2646 u99 99),(R (R Z7017 u44 44) u108 108),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3384,(R Z7804 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z828 u72 72),Z5213,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1782,(R Z6611 u104 104),Z1782,Z1782⟩,⟨(R Z2829 u56 56),(R (R Z7155 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),(R Z5433 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1895 101),(R (R Z6636 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2887,(R (R Z7195 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4004 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1170 u21 21),Z5961,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z2291 37),(R (R Z6786 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,(R Z7376 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z603,(R Z4580 u36 36),Z603,Z603⟩,⟨(R u91 Z1379 91),Z6170,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2464,(R (R Z6910 u44 44) u108 108),Z2464,Z2464⟩,⟨(R Z3286 u56 56),(R (R Z7670 u44 44) u108 108),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z742,(R (R (R Z4859 u8 8) u36 36) u72 72),Z742,Z742⟩,⟨(R u27 Z1560 27),Z6469,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2692,Z7047,Z2692,Z2692⟩,⟨Z3449,(R (R Z7825 u44 44) u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3786,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1008,(R Z5505 u56 56),Z1008,Z1008⟩,⟨(R u37 Z1970 37),Z6670,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2925 57),(R Z7260 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z483 u2 2),Z4148,(R Z483 u2 2),(R Z483 u2 2)⟩,⟨Z1199,Z6013,Z1199,Z1199⟩,⟨(R Z2353 u38 38),(R (R (R Z6849 u44 44) u99 99) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3144 121),(R (R (R Z7454 u44 44) u99 99) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4720 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1397 27),Z6224,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u34 (R u18 Z2551 18) 34),(R (R Z6939 u44 44) u108 108),(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨Z3311,(R (R Z7775 u99 99) u104 104),Z3311,Z3311⟩⟩,⟨⟨Z770,(R (R Z4903 u8 8) u72 72),Z770,Z770⟩,⟨Z1606,(R (R (R Z6574 u44 44) u99 99) u108 108),Z1606,Z1606⟩,⟨(R u101 Z2738 101),Z7078,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3539⟩⟩,⟨⟨⟨Z182,Z3830,Z182,Z182⟩,⟨(R u85 Z1070 85),(R Z5710 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u57 Z2074 57),Z6732,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2945 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4328,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1245,(R Z6066 u99 99),Z1245,Z1245⟩,⟨Z2382,(R (R Z6865 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3196,(R (R Z7471 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z682,(R (R Z4778 u8 8) u72 72),Z682,Z682⟩,⟨(R u91 Z1429 91),Z6286,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2600,(R Z7005 u99 99),Z2600,Z2600⟩,⟨Z3352,(R Z7791 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z804,(R Z5117 u36 36),Z804,Z804⟩,⟨(R Z1653 u94 94),(R Z6599 u99 99),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2800,(R Z7143 u99 99),Z2800,Z2800⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3875,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u30 (R u18 Z1113 18) 30),(R Z5782 u36 36),(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6759,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2998,(R (R Z7336 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z566,Z4484,Z566,Z566⟩,⟨Z1307,Z6100,Z1307,Z1307⟩,⟨Z2431,Z6884,Z2431,Z2431⟩,⟨Z3258,Z7487,Z3258,Z3258⟩⟩,⟨⟨Z708,(R (R (R Z4828 u8 8) u36 36) u72 72),Z708,Z708⟩,⟨(R u30 Z1511 30),Z6337,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2656,(R (R Z7021 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3401,(R Z7808 u104 104),Z3401,Z3401⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5221,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1791 u33 33),(R Z6617 u104 104),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2834,Z7159,Z2834,Z2834⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),(R Z5460 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),(R (R Z6642 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2894,Z7200,Z2894,Z2894⟩⟩,⟨⟨Z429,(R (R Z4016 u8 8) u72 72),Z429,Z429⟩,⟨(R u85 Z1177 85),Z5969,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2311 101),Z6790,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,(R (R Z7381 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R Z613 u108 108),Z4644,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1383 91),(R Z6198 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6915,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3292,Z7674,Z3292,Z3292⟩⟩,⟨⟨Z751,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z751,Z751⟩,⟨(R u27 Z1571 27),Z6478,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2697,Z7051,Z2697,Z2697⟩,⟨Z3470,(R (R Z7829 u44 44) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R Z5604 u56 56),Z1025,Z1025⟩,⟨(R u37 Z1974 37),Z6700,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),(R Z7264 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z498,Z4212,Z498,Z498⟩,⟨(R Z1222 u8 8),Z6021,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2362,(R Z6853 u99 99),Z2362,Z2362⟩,⟨(R u30 Z3162 30),(R Z7459 u99 99),(R u30 Z3162 30),(R u30 Z3162 30)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4734 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1401 27),Z6245,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u34 Z2558 34),Z6943,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3316,(R (R (R Z7779 u44 44) u99 99) u108 108),Z3316,Z3316⟩⟩,⟨⟨Z774,Z4937,Z774,Z774⟩,⟨(R u30 Z1620 30),(R Z6581 u99 99),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7111 u44 44) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3548⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3841,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5737,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2112,(R (R Z6741 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u57 Z2950 57),Z7283,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4372,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1251 u72 72),(R Z6071 u104 104),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2392,Z6870,Z2392,Z2392⟩,⟨(R Z3206 u94 94),Z7475,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z686,(R (R (R Z4789 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨(R u30 Z1457 30),(R Z6313 u99 99),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2618,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2618,Z2618⟩,⟨Z3359,(R Z7796 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z813,Z5143,Z813,Z813⟩,⟨Z1657,(R (R (R Z6603 u44 44) u104 104) u108 108),Z1657,Z1657⟩,⟨Z2804,(R Z7147 u104 104),Z2804,Z2804⟩,Z3613⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3882,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1125 85),Z5829,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2188,Z6763,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7364 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z579,(R Z4516 u36 36),Z579,Z579⟩,⟨(R (R Z1354 u82 82) u94 94),(R Z6136 u99 99),(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2435,(R Z6893 u104 104),Z2435,Z2435⟩,⟨Z3263,(R Z7655 u99 99),Z3263,Z3263⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4838 u8 8) u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1517 30),(R Z6457 u99 99),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2675,Z7027,Z2675,Z2675⟩,⟨Z3415,(R Z7812 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u18 Z894 18),Z5301,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z6621 u104 104),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2840,Z7164,Z2840,Z2840⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u18 (R Z906 u2 2) 18),(R Z5376 u36 36),(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨(R u37 Z1885 37),(R Z6626 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2853,(R Z7179 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z3976 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1154,Z5894,Z1154,Z1154⟩,⟨(R (R Z2221 u99 99) u108 108),Z6774,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7369 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4536,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1362 27),(R (R Z6141 u44 44) u108 108),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2444,Z6899,Z2444,Z2444⟩,⟨Z3270,(R Z7662 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z728,(R (R Z4852 u8 8) u72 72),Z728,Z728⟩,⟨(R u30 Z1522 30),(R Z6462 u104 104),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2681,Z7033,Z2681,Z2681⟩,⟨Z3433,(R (R Z7818 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3749,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z995,(R Z5472 u36 36),Z995,Z995⟩,⟨(R (R Z1957 u98 98) u104 104),Z6654,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2906 u104 104),Z7232,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1186 85),(R Z5999 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2322 101),(R (R Z6822 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3123 57),Z7392,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z639,Z4676,Z639,Z639⟩,⟨(R u91 Z1389 91),(R (R Z6208 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2488,(R (R Z6925 u44 44) u108 108),Z2488,Z2488⟩,⟨Z3303,Z7682,Z3303,Z3303⟩⟩,⟨⟨Z758,(R (R Z4888 u8 8) u72 72),Z758,Z758⟩,⟨(R u91 Z1586 91),Z6488,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2708 37),(R (R Z7061 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3489,Z7836,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3814,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R Z1036 u82 82),(R Z5639 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6722 u99 99),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2937 121),(R Z7269 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z507,Z4272,Z507,Z507⟩,⟨Z1229,Z6034,Z1229,Z1229⟩,⟨Z2374,(R Z6858 u104 104),Z2374,Z2374⟩,⟨(R u30 Z3176 30),(R Z7464 u104 104),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z675,(R (R Z4757 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1422 91),(R (R Z6266 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2588 u98 98),(R (R Z6975 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3326,(R Z7784 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z787,(R Z5078 u36 36),Z787,Z787⟩,⟨Z1640,(R Z6592 u99 99),Z1640,Z1640⟩,⟨(R Z2778 u38 38),Z7116,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3861,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u30 (R u18 Z1106 18) 30),(R (R Z5757 u36 36) u56 56),(R u30 (R u18 Z1106 18) 30),(R u30 (R u18 Z1106 18) 30)⟩,⟨(R u34 Z2135 34),Z6746,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2976 121),Z7290,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4428,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6076 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2406,Z6875,Z2406,Z2406⟩,⟨Z3211,Z7480,Z3211,Z3211⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4804 u8 8) u72 72),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1501 30),(R (R Z6321 u44 44) u108 108),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2642,(R Z7014 u104 104),Z2642,Z2642⟩,⟨Z3378,(R (R (R Z7801 u44 44) u104 104) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z825 u72 72),(R Z5155 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z6608 u104 104),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2821,(R (R Z7152 u44 44) u108 108),Z2821,Z2821⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R Z5380 u36 36),Z936,Z936⟩,⟨(R u101 Z1891 101),(R (R Z6630 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2857,Z7186,Z2857,Z2857⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z3992 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1158,Z5955,Z1158,Z1158⟩,⟨(R u37 Z2284 37),Z6781,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3076 u44 44),(R Z7373 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z593,Z4552,Z593,Z593⟩,⟨(R u27 Z1369 27),Z6146,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2451,Z6905,Z2451,Z2451⟩,⟨Z3277,(R (R Z7667 u44 44) u108 108),Z3277,Z3277⟩⟩,⟨⟨Z733,(R (R Z4856 u8 8) u72 72),Z733,Z733⟩,⟨(R u30 Z1526 30),(R (R Z6466 u44 44) u108 108),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2689,(R Z7044 u99 99),Z2689,Z2689⟩,⟨Z3441,(R (R Z7822 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1003 18),Z5493,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u37 Z1961 37),Z6663,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2911 u104 104),Z7236,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z478,(R (R Z4048 u8 8) u72 72),Z478,Z478⟩,⟨(R u85 Z1190 85),Z6005,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2342,Z6826,Z2342,Z2342⟩,⟨(R u121 Z3138 121),Z7429,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z644,Z4704,Z644,Z644⟩,⟨Z1394,Z6214,Z1394,Z1394⟩,⟨(R u121 Z2529 121),Z6934,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3308,(R (R Z7772 u99 99) u104 104),Z3308,Z3308⟩⟩,⟨⟨Z764,(R (R (R Z4898 u8 8) u56 56) u72 72),Z764,Z764⟩,⟨(R u91 Z1596 91),(R (R Z6571 u99 99) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2732 101),(R Z7073 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3510,Z7845,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3820,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1040,(R Z5670 u36 36),Z1040,Z1040⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6728,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2941 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z511,Z4304,Z511,Z511⟩,⟨Z1238,Z6043,Z1238,Z1238⟩,⟨Z2379,(R Z6862 u104 104),Z2379,Z2379⟩,⟨Z3187,(R (R Z7468 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z4771 u8 8) u72 72),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1426 91),Z6273,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R (R Z7002 u44 44) u99 99) u108 108),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3341,(R Z7788 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z799 u8 8),Z5101,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1650,(R Z6596 u99 99),Z1650,Z1650⟩,⟨Z2792,(R Z7140 u99 99),Z2792,Z2792⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3866,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u30 Z1110 30),(R Z5776 u36 36),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2162,(R Z6756 u104 104),Z2162,Z2162⟩,⟨(R u121 Z2980 121),Z7301,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4464,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6087,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2424,Z6880,Z2424,Z2424⟩,⟨Z3245,Z7484,Z3245,Z3245⟩⟩,⟨⟨Z702,(R (R (R Z4816 u8 8) u36 36) u72 72),Z702,Z702⟩,⟨(R u30 Z1506 30),Z6332,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2647,(R (R Z7018 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3385,(R Z7805 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z829 u72 72),Z5214,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6612 u104 104),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2830 u56 56),(R (R Z7156 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z967 91),Z5434,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1896 101),(R (R Z6637 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2889,Z7196,Z2889,Z2889⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4005 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1174 u21 21),Z5962,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2304 101),Z6787,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3101 u108 108),(R (R Z7377 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z605,(R Z4584 u36 36),Z605,Z605⟩,⟨(R u91 Z1380 91),Z6173,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2465,Z6911,Z2465,Z2465⟩,⟨(R Z3288 u56 56),(R (R Z7671 u44 44) u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z744,(R (R (R Z4861 u8 8) u36 36) u72 72),Z744,Z744⟩,⟨(R u27 Z1564 27),Z6470,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2693,Z7048,Z2693,Z2693⟩,⟨Z3462,(R (R Z7826 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z113,Z3787,Z113,Z113⟩,⟨Z1014,(R Z5550 u36 36),Z1014,Z1014⟩,⟨(R u37 Z1971 37),Z6682,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2929 57),(R Z7261 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z484 u2 2),Z4156,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1201,Z6014,Z1201,Z1201⟩,⟨(R Z2354 u38 38),(R Z6850 u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3150 121),(R Z7455 u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4724,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1398 27),Z6226,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u34 Z2553 34),Z6940,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3313,(R (R (R Z7776 u44 44) u99 99) u108 108),Z3313,Z3313⟩⟩,⟨⟨Z771,Z4908,Z771,Z771⟩,⟨(R u30 Z1608 30),(R Z6577 u99 99),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u101 Z2740 101),Z7080,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3545⟩⟩,⟨⟨⟨Z187,Z3833,Z187,Z187⟩,⟨(R u85 Z1073 85),(R (R Z5713 u36 36) u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u57 Z2076 57),Z6733,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2947 57),(R (R Z7277 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4329 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1248 u72 72),(R Z6067 u99 99),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2386,(R (R Z6866 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3198,(R (R Z7472 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u30 Z683 30),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1430 91),Z6289,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2604,(R Z7006 u99 99),Z2604,Z2604⟩,⟨Z3353,(R Z7793 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z806,(R Z5123 u56 56),Z806,Z806⟩,⟨(R Z1654 u94 94),(R Z6600 u99 99),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2801,(R Z7144 u99 99),Z2801,Z2801⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3876,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u18 Z1114 18),(R (R Z5783 u36 36) u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R Z2168 u98 98),Z6760,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2999,Z7338,Z2999,Z2999⟩⟩,⟨⟨Z570,(R Z4500 u56 56),Z570,Z570⟩,⟨(R u18 Z1321 18),Z6102,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2432,Z6886,Z2432,Z2432⟩,⟨Z3259,(R (R Z7652 u99 99) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z710,(R (R (R Z4834 u8 8) u56 56) u72 72),Z710,Z710⟩,⟨(R u30 Z1512 30),Z6339,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2662,Z7022,Z2662,Z2662⟩,⟨Z3403,(R Z7809 u104 104),Z3403,Z3403⟩⟩,⟨⟨(R u18 Z885 18),Z5261,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),(R Z6618 u104 104),(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108)⟩,⟨Z2836,Z7160,Z2836,Z2836⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3724,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,Z5463,Z985,Z985⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6644 u44 44) u108 108),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2896,Z7201,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4020 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1178 85),(R Z5993 u99 99),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2313 101),Z6791,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),Z7383,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4660 u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1384 91),(R Z6201 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6917,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3294,Z7675,Z3294,Z3294⟩⟩,⟨⟨Z752,(R (R (R Z4865 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨(R u27 Z1572 27),Z6482,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2699,Z7052,Z2699,Z2699⟩,⟨Z3472,(R (R Z7830 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,Z5607,Z1032,Z1032⟩,⟨(R u101 Z1998 101),Z6704,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z500,Z4248,Z500,Z500⟩,⟨(R Z1223 u56 56),Z6022,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2365,(R Z6854 u99 99),Z2365,Z2365⟩,⟨(R u30 Z3168 30),(R Z7460 u99 99),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z671,(R (R Z4736 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1402 27),(R Z6257 u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z6944,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨Z3317,(R (R (R Z7780 u44 44) u99 99) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z775,Z4965,Z775,Z775⟩,⟨(R u30 Z1621 30),(R Z6582 u99 99),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2753,Z7112,Z2753,Z2753⟩,Z3550⟩⟩,⟨⟨⟨Z191,Z3854,Z191,Z191⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5745,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2117,Z6742,Z2117,Z2117⟩,⟨(R u57 Z2954 57),Z7284,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z534,Z4380,Z534,Z534⟩,⟨(R Z1252 u72 72),(R Z6072 u104 104),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2395,Z6871,Z2395,Z2395⟩,⟨(R Z3207 u94 94),Z7476,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z4793 u8 8) u72 72),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R Z1473 u21 21),(R Z6317 u104 104),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2619,(R Z7010 u104 104),Z2619,Z2619⟩,⟨Z3372,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z815,(R Z5144 u56 56),Z815,Z815⟩,⟨(R Z1658 u94 94),(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2805,(R Z7148 u104 104),Z2805,Z2805⟩,Z3619⟩⟩,⟨⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u85 Z1131 85),(R Z5847 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2193 u44 44),Z6767,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7365 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z582,Z4520,Z582,Z582⟩,⟨(R (R Z1355 u82 82) u94 94),(R Z6137 u104 104),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2437,(R (R Z6894 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3264,(R Z7656 u99 99),Z3264,Z3264⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1518 30),(R Z6458 u99 99),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2676,Z7029,Z2676,Z2676⟩,⟨Z3417,(R Z7814 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u18 Z896 18),(R Z5317 u36 36),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6622 u104 104),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2841,Z7165,Z2841,Z2841⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30183 ok30183)
